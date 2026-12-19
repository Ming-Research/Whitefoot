//! Exclusive time on the case thread. If the thread reserved nested workers,
//! its time can include waiting for them, so those cases have separate totals.
use std::cell::RefCell;
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Phase {
    Case,
    CopyContracts,
    CopyInventory,
    CopyForm,
    OtherSites,
    CompareSources,
    Redundancy,
    DropForms,
    DropCertificates,
    ContractsSnapshot,
    CaseCheck,
    Syntax,
    LexParse,
    Finalize,
    Resolve,
    Semantic,
    Program,
    Templates,
    CheckBodies,
    OpenGroup,
    Analysis,
    AnalysisForm,
    Relation,
    KeepContract,
    RelationDetails,
    Property,
    CollectTypes,
    Placement,
    Apart,
    PermissionOld,
    Spell,
    Certificate,
    Observe,
    State,
    AuditWithRanges,
    Judgments,
    ActiveAnswers,
    FinishStates,
    Derivation,
    Names,
    JudgeSources,
    KeepBody,
    FinishPermissions,
    Permissions,
    FinishProperties,
    FinishRelations,
    SaveRelation,
    FinishCertificates,
}

const PHASES: [Phase; 48] = [
    Phase::Case,
    Phase::CopyContracts,
    Phase::CopyInventory,
    Phase::CopyForm,
    Phase::OtherSites,
    Phase::CompareSources,
    Phase::Redundancy,
    Phase::DropForms,
    Phase::DropCertificates,
    Phase::ContractsSnapshot,
    Phase::CaseCheck,
    Phase::Syntax,
    Phase::LexParse,
    Phase::Finalize,
    Phase::Resolve,
    Phase::Semantic,
    Phase::Program,
    Phase::Templates,
    Phase::CheckBodies,
    Phase::OpenGroup,
    Phase::Analysis,
    Phase::AnalysisForm,
    Phase::Relation,
    Phase::KeepContract,
    Phase::RelationDetails,
    Phase::Property,
    Phase::CollectTypes,
    Phase::Placement,
    Phase::Apart,
    Phase::PermissionOld,
    Phase::Spell,
    Phase::Certificate,
    Phase::Observe,
    Phase::State,
    Phase::AuditWithRanges,
    Phase::Judgments,
    Phase::ActiveAnswers,
    Phase::FinishStates,
    Phase::Derivation,
    Phase::Names,
    Phase::JudgeSources,
    Phase::KeepBody,
    Phase::FinishPermissions,
    Phase::Permissions,
    Phase::FinishProperties,
    Phase::FinishRelations,
    Phase::SaveRelation,
    Phase::FinishCertificates,
];

pub(crate) struct Totals {
    calls: [u64; PHASES.len()],
    nanos: [u64; PHASES.len()],
    pub(crate) nested: bool,
}

impl Totals {
    pub(crate) const fn new() -> Self {
        Self { calls: [0; PHASES.len()], nanos: [0; PHASES.len()], nested: false }
    }

    pub(crate) fn add(&mut self, other: &Self) {
        for i in 0..PHASES.len() {
            self.calls[i] += other.calls[i];
            self.nanos[i] += other.nanos[i];
        }
    }

    pub(crate) fn report(&self, group: &str) -> String {
        use std::fmt::Write;
        let mut report = format!("cases {group} {} worker_s={:.6}",
            self.calls[Phase::Case as usize], self.nanos.iter().sum::<u64>() as f64 * 1e-9);
        for (i, phase) in PHASES.iter().enumerate() {
            write!(report, "\nphase {group} {phase:?} {} {:.6}", self.calls[i], self.nanos[i] as f64 * 1e-9).unwrap();
        }
        report
    }
}

struct Timer {
    totals: Totals,
    since: Instant,
    current: Phase,
}

impl Timer {
    fn switch(&mut self, next: Phase) -> Phase {
        let now = Instant::now();
        let elapsed = now.duration_since(self.since);
        self.since = now;
        self.totals.nanos[self.current as usize] += elapsed.as_nanos() as u64;
        std::mem::replace(&mut self.current, next)
    }
}

thread_local! {
    static TIMER: RefCell<Option<Timer>> = const { RefCell::new(None) };
}

pub(crate) fn nested() {
    TIMER.with_borrow_mut(|timer| {
        if let Some(timer) = timer {
            timer.totals.nested = true;
        }
    });
}

pub(crate) struct Scope(Phase);

pub(crate) fn enter(phase: Phase) -> Option<Scope> {
    TIMER.with_borrow_mut(|timer| {
        let timer = timer.as_mut()?;
        timer.totals.calls[phase as usize] += 1;
        Some(Scope(timer.switch(phase)))
    })
}

impl Drop for Scope {
    fn drop(&mut self) {
        TIMER.with_borrow_mut(|timer| {
            timer.as_mut().unwrap().switch(self.0);
        });
    }
}

pub(crate) fn on_case<T>(work: impl FnOnce() -> T) -> (T, Totals) {
    let mut totals = Totals::new();
    totals.calls[Phase::Case as usize] = 1;
    TIMER.with_borrow_mut(|timer| {
        assert!(timer.replace(Timer { totals, since: Instant::now(), current: Phase::Case }).is_none());
    });
    let result = work();
    let mut timer = TIMER.with_borrow_mut(Option::take).unwrap();
    timer.switch(Phase::Case);
    (result, timer.totals)
}
