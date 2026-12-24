//! Reordering on a path: which declared losses were spurious, how wide the
//! reordering window is, and when a congestion cut is undone.
//!
//! A packet that arrives after packets sent later than it is reordered, not
//! lost. RFC 9002's thresholds (three packets, 9/8 of the RTT) declare it lost
//! all the same, and the congestion controller cuts its window for a loss that
//! never happened; on a path that reorders steadily the window never grows.
//! Following RACK (RFC 8985 6.2) and Linux's undo (`tcp_try_undo_*`):
//!
//! - **Spurious loss** ([`Reordering::on_ack`]): a packet declared lost and
//!   later acknowledged was reordered. Every declared loss is remembered for
//!   one PTO after it was declared; an acknowledgement after that is not
//!   expected, and the loss was real ([`Reordering::expire`]). Only then does
//!   MTU black-hole detection hear of it.
//! - **The window follows it** ([`Reordering::loss_delay`],
//!   [`Reordering::packet_threshold`]): once reordering is seen, the time
//!   threshold is the RTT plus `reo_wnd = min(mult * srtt / 4, srtt)`, the
//!   multiplier rising by one per round trip in which a spurious loss was
//!   found, and the packet threshold is one more than the largest reordering
//!   distance seen. After [`PERSIST`] loss recoveries with no spurious loss
//!   both return to their start ([`Reordering::decay`]).
//! - **Undo** ([`Reordering::on_lost`], [`Reordering::on_ack`]): the
//!   controller's state just before a cut is kept with the number of losses
//!   that recovery declared. When every one of them proves spurious the cut is
//!   undone: the earlier state is restored if its window is the larger. A loss
//!   that expires unacknowledged was real, and so is persistent congestion or
//!   an ECN mark: the cut stands.

use std::{
    collections::BTreeMap,
    ops::RangeInclusive,
    time::{Duration, Instant},
};

use super::paths::RttEstimator;
use crate::congestion::Controller;

/// Loss recoveries without a spurious loss after which the window returns to
/// its start (RFC 8985 6.2, `reo_wnd_persist`).
pub(super) const PERSIST: u32 = 16;

/// See the module docs.
#[derive(Default)]
pub(super) struct Reordering {
    /// Data packets declared lost, by number: when, and for an ack-eliciting
    /// one the recovery whose cut it caused or joined.
    lost: BTreeMap<u64, Lost>,
    /// A spurious loss was ever found on this path.
    seen: bool,
    /// `reo_wnd_mult`; 0 until reordering is seen.
    mult: u32,
    /// When `mult` last rose: at most once per round trip.
    raised: Option<Instant>,
    /// The largest reordering distance seen, in packets.
    degree: u64,
    /// Loss recoveries since the last spurious loss.
    clean_recoveries: u32,
    /// The cut that may yet be undone.
    undo: Option<Undo>,
    recoveries: u64,
}

struct Lost {
    declared: Instant,
    size: u16,
    recovery: Option<u64>,
}

/// A data packet declared lost.
#[derive(Debug, Clone, Copy)]
pub(super) struct Declared {
    pub(super) pn: u64,
    pub(super) ack_eliciting: bool,
    pub(super) size: u16,
}

struct Undo {
    recovery: u64,
    /// The controller just before the cut.
    prior: Box<dyn Controller>,
    /// Losses of this recovery not yet shown spurious.
    outstanding: u64,
}

/// What an acknowledgement showed.
#[derive(Default)]
pub(super) struct Spurious {
    /// Declared losses it acknowledged.
    pub(super) losses: u64,
    /// The controller to restore: every loss of the last cut was spurious.
    pub(super) undo: Option<Box<dyn Controller>>,
}

impl Reordering {
    /// THE time threshold: how long after its send a packet is lost when a
    /// later one was acknowledged. RFC 9002's `time_threshold` of the RTT until
    /// reordering is seen; then the RTT plus the reordering window, never less.
    pub(super) fn loss_delay(&self, rtt: &RttEstimator, time_threshold: f32) -> Duration {
        let base = rtt.conservative().mul_f32(time_threshold);
        if !self.seen {
            return base;
        }
        // From the smoothed RTT, not RFC 8985's min_rtt: quinn's minimum is
        // the connection's lowest sample ever, and a path that got slower
        // keeps it (a link up before its path was shaped: 0.6 ms from the
        // handshake on a 200 ms path). Its quarter left no window at all, and
        // every reordering past 9/8 of the RTT was a loss: 205 spurious losses
        // in a 1 MB transfer, against 9 with this.
        let reo_wnd = (rtt.get() / 4)
            .saturating_mul(self.mult.max(1))
            .min(rtt.get());
        base.max(rtt.conservative() + reo_wnd)
    }

    /// THE packet threshold: how many later packets acknowledged make a packet
    /// lost. The configured one, or one more than the largest reordering
    /// distance seen.
    pub(super) fn packet_threshold(&self, configured: u32) -> u64 {
        (configured as u64).max(self.degree + 1)
    }

    /// Data packets `lost` were declared lost at `now`. `cut` is the controller as it was before it cut
    /// its window for them (a new recovery), `None` when it did not (they join
    /// the current one); after persistent congestion nothing is undone. Only
    /// ack-eliciting losses count against an undo.
    pub(super) fn on_lost(
        &mut self,
        now: Instant,
        lost: &[Declared],
        cut: Option<Box<dyn Controller>>,
        persistent: bool,
    ) {
        if persistent {
            self.undo = None;
        } else if let Some(prior) = cut {
            self.decay();
            self.recoveries += 1;
            self.undo = Some(Undo {
                recovery: self.recoveries,
                prior,
                outstanding: 0,
            });
        }
        let recovery = self.undo.as_ref().map(|u| u.recovery);
        for d in lost {
            let recovery = recovery.filter(|_| d.ack_eliciting);
            if let Some(u) = self.undo.as_mut().filter(|_| recovery.is_some()) {
                u.outstanding += 1;
            }
            self.lost.insert(
                d.pn,
                Lost {
                    declared: now,
                    size: d.size,
                    recovery,
                },
            );
        }
    }

    /// An acknowledgement of `ranges` (its largest `largest`) arrived at `now`:
    /// what it showed of the losses declared before.
    pub(super) fn on_ack(
        &mut self,
        now: Instant,
        ranges: impl Iterator<Item = RangeInclusive<u64>>,
        largest: u64,
        rtt: &RttEstimator,
    ) -> Spurious {
        let mut found = Spurious::default();
        for range in ranges {
            let acked: Vec<u64> = self.lost.range(range).map(|(&pn, _)| pn).collect();
            for pn in acked {
                let lost = self.lost.remove(&pn).expect("listed above");
                found.losses += 1;
                self.degree = self.degree.max(largest.saturating_sub(pn));
                if let Some(u) = self
                    .undo
                    .as_mut()
                    .filter(|u| Some(u.recovery) == lost.recovery)
                {
                    u.outstanding -= 1;
                }
            }
        }
        if found.losses == 0 {
            return found;
        }
        self.seen = true;
        self.clean_recoveries = 0;
        if self
            .raised
            .is_none_or(|t| now.saturating_duration_since(t) >= rtt.get())
        {
            self.mult = self.mult.saturating_add(1);
            self.raised = Some(now);
        }
        if self.undo.as_ref().is_some_and(|u| u.outstanding == 0) {
            found.undo = self.undo.take().map(|u| u.prior);
        }
        found
    }

    /// Losses declared more than `pto` before `now` were real: forget them,
    /// and the cut they belong to stands. Returns them (number and size, in
    /// number order) for what must hear only of real losses: MTU black-hole
    /// detection, which a burst of reordered full-size packets would
    /// otherwise take for a black hole.
    pub(super) fn expire(&mut self, now: Instant, pto: Duration) -> Vec<(u64, u16)> {
        let Some(horizon) = now.checked_sub(pto) else {
            return Vec::new();
        };
        let undo = self.undo.as_ref().map(|u| u.recovery);
        let mut real = Vec::new();
        let mut cut_stands = false;
        self.lost.retain(|&pn, l| {
            if l.declared > horizon {
                return true;
            }
            cut_stands |= l.recovery.is_some() && l.recovery == undo;
            real.push((pn, l.size));
            false
        });
        if cut_stands {
            self.undo = None;
        }
        real
    }

    /// A congestion signal that is not a loss (an ECN mark): the cut stands.
    pub(super) fn congestion_marked(&mut self) {
        self.undo = None;
    }

    /// One more loss recovery: after [`PERSIST`] with no spurious loss the
    /// window returns to its start.
    fn decay(&mut self) {
        if !self.seen {
            return;
        }
        self.clean_recoveries += 1;
        if self.clean_recoveries >= PERSIST {
            self.mult = 1;
            self.degree = 0;
            self.clean_recoveries = 0;
        }
    }

    /// Declared losses not yet acknowledged or expired.
    #[cfg(test)]
    fn remembered(&self) -> usize {
        self.lost.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::congestion::{Cubic, CubicConfig};
    use std::sync::Arc;

    fn rtt(ms: u64) -> RttEstimator {
        let mut r = RttEstimator::new(Duration::from_millis(ms));
        r.update(Duration::ZERO, Duration::from_millis(ms));
        r
    }

    fn d(pn: u64) -> Declared {
        Declared {
            pn,
            ack_eliciting: true,
            size: 1200,
        }
    }

    fn cubic(now: Instant) -> Box<dyn Controller> {
        Box::new(Cubic::new(Arc::new(CubicConfig::default()), now, 1200))
    }

    #[test]
    fn until_reordering_is_seen_the_thresholds_are_rfc_9002s() {
        let r = Reordering::default();
        let est = rtt(200);
        assert_eq!(r.loss_delay(&est, 9.0 / 8.0), Duration::from_millis(225));
        assert_eq!(r.packet_threshold(3), 3);
    }

    #[test]
    fn a_lost_packet_acknowledged_later_was_spurious_and_its_cut_is_undone() {
        let now = Instant::now();
        let est = rtt(200);
        let mut r = Reordering::default();
        r.on_lost(now, &[d(10), d(11)], Some(cubic(now)), false);
        let first = r.on_ack(now, [10..=10, 14..=20].into_iter(), 20, &est);
        assert_eq!(first.losses, 1);
        assert!(first.undo.is_none(), "11 is still unaccounted for");
        let second = r.on_ack(now, std::iter::once(11..=11), 21, &est);
        assert_eq!(second.losses, 1);
        assert!(second.undo.is_some(), "every loss of the cut was spurious");
        assert_eq!(r.remembered(), 0);
        // The window follows what was measured: 10 arrived behind 20.
        assert_eq!(r.packet_threshold(3), 11);
        assert_eq!(r.loss_delay(&est, 9.0 / 8.0), Duration::from_millis(250));
    }

    #[test]
    fn a_loss_that_expires_unacknowledged_was_real_and_the_cut_stands() {
        let now = Instant::now();
        let est = rtt(200);
        let mut r = Reordering::default();
        r.on_lost(now, &[d(10), d(11)], Some(cubic(now)), false);
        let real = r.expire(now + Duration::from_millis(500), Duration::from_millis(400));
        assert_eq!(
            real,
            vec![(10, 1200), (11, 1200)],
            "black-hole detection hears of them now"
        );
        assert_eq!(r.remembered(), 0);
        let late = r.on_ack(now, std::iter::once(10..=11), 30, &est);
        assert_eq!(late.losses, 0);
        assert!(late.undo.is_none());
    }

    #[test]
    fn losses_joining_a_recovery_must_all_be_spurious_for_its_undo() {
        let now = Instant::now();
        let est = rtt(200);
        let mut r = Reordering::default();
        r.on_lost(now, &[d(10)], Some(cubic(now)), false);
        r.on_lost(now, &[d(12)], None, false);
        assert!(
            r.on_ack(now, std::iter::once(10..=10), 20, &est)
                .undo
                .is_none()
        );
        assert!(
            r.on_ack(now, std::iter::once(12..=12), 20, &est)
                .undo
                .is_some()
        );
    }

    #[test]
    fn persistent_congestion_and_ecn_marks_are_never_undone() {
        let now = Instant::now();
        let est = rtt(200);
        let mut r = Reordering::default();
        r.on_lost(now, &[d(10)], Some(cubic(now)), true);
        assert!(
            r.on_ack(now, std::iter::once(10..=10), 20, &est)
                .undo
                .is_none()
        );
        r.on_lost(now, &[d(30)], Some(cubic(now)), false);
        r.congestion_marked();
        assert!(
            r.on_ack(now, std::iter::once(30..=30), 40, &est)
                .undo
                .is_none()
        );
    }

    #[test]
    fn the_window_rises_once_per_round_trip_and_is_bounded_by_srtt() {
        let now = Instant::now();
        let est = rtt(200);
        let mut r = Reordering::default();
        for i in 0..20u64 {
            r.on_lost(now, &[d(i * 10)], Some(cubic(now)), false);
            // Within one round trip: one rise.
            r.on_ack(now, std::iter::once(i * 10..=i * 10), i * 10 + 1, &est);
        }
        assert_eq!(r.loss_delay(&est, 9.0 / 8.0), Duration::from_millis(250));
        for i in 0..20u64 {
            let at = now + Duration::from_millis(200) * (i as u32 + 1);
            r.on_lost(at, &[d(1000 + i)], Some(cubic(now)), false);
            r.on_ack(at, std::iter::once(1000 + i..=1000 + i), 1001 + i, &est);
        }
        // reo_wnd never exceeds srtt.
        assert_eq!(r.loss_delay(&est, 9.0 / 8.0), Duration::from_millis(400));
    }

    #[test]
    fn after_persist_clean_recoveries_the_window_returns_to_its_start() {
        let now = Instant::now();
        let est = rtt(200);
        let mut r = Reordering::default();
        r.on_lost(now, &[d(1)], Some(cubic(now)), false);
        r.on_ack(now, std::iter::once(1..=1), 40, &est);
        assert_eq!(r.packet_threshold(3), 40);
        for i in 0..PERSIST as u64 {
            assert_eq!(r.packet_threshold(3), 40, "recovery {i}");
            r.on_lost(now, &[d(100 + i)], Some(cubic(now)), false);
        }
        assert_eq!(r.packet_threshold(3), 3);
        assert_eq!(r.loss_delay(&est, 9.0 / 8.0), Duration::from_millis(250));
    }
}
