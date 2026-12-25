//! Timers of the derivation's phases, which a compiler test starts on its
//! thread to see where the derivation spends its time with the shortcut on
//! and off. Nothing is timed outside a test build, and a test build times
//! nothing until a test calls [`start`].

#[cfg(test)]
use std::cell::Cell;
#[cfg(test)]
use std::time::{Duration, Instant};

/// Temporary (#1853): the bindings of function members parsed.
#[cfg(test)]
pub(crate) static EXPANSIONS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Temporary (#1853): the pairs of reads compared at the start of a search.
#[cfg(test)]
pub(crate) static COMPARED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Temporary (#1853): whether the tried changes are on.
#[cfg(test)]
pub(crate) fn trial() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("WF_GROWTH_TRIAL").is_some())
}

/// A part of one obligation's derivation. The decision on the connected part
/// is timed apart, by [`time_decision`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum Phase {
    /// The state's facts at the obligation's point, with its joins' bounds.
    Facts,
    /// Forming the obligation's problem and judging it against the ceilings
    /// [DER-2].
    Formed,
    /// Taking the part of the problem connected to the goal.
    Part,
    /// The decision on the whole problem: the problem with the goal's
    /// negation, the one with the goal where that is not contradictory, and
    /// the joins left undecided.
    Search,
}

/// The time spent in each phase since [`start`].
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Seconds {
    pub(crate) facts: Duration,
    pub(crate) formed: Duration,
    pub(crate) part: Duration,
    pub(crate) part_decision: Duration,
    /// The part of `part_decision` spent on decisions that proved the goal.
    pub(crate) part_decision_proved: Duration,
    pub(crate) search: Duration,
    /// The decisions on a connected part, and those that proved the goal.
    pub(crate) parts_tried: usize,
    pub(crate) parts_proved: usize,
}

#[cfg(test)]
thread_local! {
    static TIMING: Cell<Option<Seconds>> = const { Cell::new(None) };
}

/// Times this thread's derivation from now on.
#[cfg(test)]
pub(crate) fn start() {
    TIMING.set(Some(Seconds::default()));
}

/// The time spent since [`start`], and no more timing on this thread.
#[cfg(test)]
pub(crate) fn take() -> Seconds {
    TIMING.take().unwrap_or_default()
}

/// Runs `work`, adding its time to `phase` where this thread is timed.
#[cfg(test)]
pub(crate) fn time<T>(phase: Phase, work: impl FnOnce() -> T) -> T {
    if TIMING.get().is_none() {
        return work();
    }
    let began = Instant::now();
    let value = work();
    let spent = began.elapsed();
    if let Some(mut seconds) = TIMING.get() {
        match phase {
            Phase::Facts => seconds.facts += spent,
            Phase::Formed => seconds.formed += spent,
            Phase::Part => seconds.part += spent,
            Phase::Search => seconds.search += spent,
        }
        TIMING.set(Some(seconds));
    }
    value
}

/// Runs the decision [DER-1] on a connected part, adding its time to the
/// time of the decisions on a part and, where it proves the goal, to the
/// time of those that proved, where this thread is timed.
#[cfg(test)]
pub(crate) fn time_decision<W>(work: impl FnOnce() -> (bool, W)) -> (bool, W) {
    if TIMING.get().is_none() {
        return work();
    }
    let began = Instant::now();
    let decided = work();
    let spent = began.elapsed();
    if let Some(mut seconds) = TIMING.get() {
        seconds.part_decision += spent;
        seconds.parts_tried += 1;
        if decided.0 {
            seconds.part_decision_proved += spent;
            seconds.parts_proved += 1;
        }
        TIMING.set(Some(seconds));
    }
    decided
}

/// Runs the decision on a connected part; nothing is timed outside a test
/// build.
#[cfg(not(test))]
#[inline]
pub(crate) fn time_decision<W>(work: impl FnOnce() -> (bool, W)) -> (bool, W) {
    work()
}

/// Runs `work`; nothing is timed outside a test build.
#[cfg(not(test))]
#[inline]
pub(crate) fn time<T>(_phase: Phase, work: impl FnOnce() -> T) -> T {
    work()
}
