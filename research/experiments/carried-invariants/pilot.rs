//! Runs as a child of the compiler's invariant source tests in a scratch copy.
use super::*;
use super::super::{Recording, Relations, with_semantics};
use crate::semantic::kernel::derive::Shortcuts;
use crate::semantic::kernel::sources::derivation::One;
use std::{fmt::Write, hint::black_box, time::Instant};

/// The compiler's own derivation for the fact sources, counting the goals
/// it is asked and the ones it declines.
struct Counting {
    one: One,
    calls: usize,
    declined: usize,
    declined_goals: Vec<(Point, Goal)>,
}

impl Counting {
    fn new() -> Self {
        Self { one: One::new(Shortcuts::On), calls: 0, declined: 0, declined_goals: Vec::new() }
    }
}

impl Derivation for Counting {
    fn interval(
        &mut self, state: &mut State<'_>, at: Point, value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        self.one.interval(state, at, value)
    }

    fn judge(&mut self, state: &mut State<'_>, at: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure> {
        self.calls += 1;
        let judged = self.one.judge(state, at, goal)?;
        self.declined += usize::from(judged.is_none());
        if judged.is_none() {
            self.declined_goals.push((at, goal.clone()));
        }
        Ok(judged)
    }

    fn contradictory_with_no_split(&mut self, state: &mut State<'_>, at: Point) -> Result<bool, StateFailure> {
        self.one.contradictory_with_no_split(state, at)
    }

    fn contradictory(&mut self, state: &mut State<'_>, at: Point) -> Result<bool, StateFailure> {
        self.one.contradictory(state, at)
    }
}

// These timings characterize the size of the pilot only. The counter is
// off during the three separate elapsed samples. No output is formatted
// and no compiler is built within a measured interval.
fn sample<T>(report: &mut String, name: &str, mut run: impl FnMut() -> T) {
    let (result, (requests, bytes)) = carry_meter::measure(&mut run);
    drop(black_box(result));
    let repeats = if std::env::var_os("CARRY_ELAPSED").is_some() { 3 } else { 0 };
    let times: Vec<_> = (0..repeats).map(|_| {
        let start = Instant::now();
        let result = black_box(run());
        let elapsed = start.elapsed().as_nanos();
        drop(result);
        elapsed
    }).collect();
    writeln!(report, "{name} requests={requests} bytes={bytes} ns={times:?}").unwrap();
}

fn compare(expected: &[Claim], answers: &[&Answer], outcomes: &[Outcome]) -> Result<(), &'static str> {
    if expected.len() != answers.len() || expected.len() != outcomes.len() {
        return Err("missing or extra path");
    }
    for ((answer, claim), outcome) in answers.iter().zip(expected).zip(outcomes) {
        if &answer.goal.claim != claim {
            return Err("wrong field");
        }
        if &answer.outcome != outcome {
            return Err("wrong outcome");
        }
        if *outcome == Outcome::Proved {
            if answer.payload.is_some() {
                return Err("unexpected payload");
            }
        } else {
            let payload = answer.payload.as_ref().ok_or("missing payload")?;
            if payload.rule != "REL-6" || payload.place != Some(Place::TypeInvariant(TypeSite::Call))
                || payload.clause.as_deref() != Some("leaf.v <= 9_u64")
                || payload.disposition != Disposition::Refuted || payload.first_not_derived.is_none()
            {
                return Err("wrong payload");
            }
        }
    }
    Ok(())
}

fn answers_unchecked(sources: &Sources, at: Point) -> Vec<&Answer> {
    sources.draft_only.iter()
        .filter(|d| d.point == at && d.kind == DraftKind::CarriedInvariant)
        .map(|d| &d.answer).collect()
}

fn answers(sources: &Sources, at: Point) -> Vec<&Answer> {
    assert!(sources.unformed.is_empty(), "{:?}", sources.unformed);
    assert!(sources.unanswered.is_empty() && sources.unrecorded.is_empty());
    answers_unchecked(sources, at)
}

#[test]
fn carry_observation_pilot() {
    assert_eq!(carry_meter::measure(|| ()).1, (0, 0));
    let (bytes, reading) = carry_meter::measure(|| Vec::<u8>::with_capacity(black_box(41)));
    drop(black_box(bytes));
    assert_eq!(reading, (1, 41));
    let relations = Relations::start();
    let recording = Recording::keeping(&["empty", "good", "right_bad", "both_bad", "pass_row"]);
    with_semantics(include_bytes!("pilot.wf"), |result| {
        assert!(matches!(result, crate::SemanticOutcome::Complete(_)), "{result:?}");
    });
    let (_, forms) = recording.finish();
    drop(relations.finish());
    let mut report = String::new();
    let empty = kept(&forms, "empty");
    assert!(carried(nominal(empty, "EmptyPair"), empty.types(), &empty.contracts).is_empty());
    let mut counting = Counting::new();
    let empty_sources = empty.sources(&mut empty.state().unwrap(), &mut counting).unwrap();
    assert!(empty_sources.draft_only.is_empty() && empty_sources.unformed.is_empty());
    assert_eq!(counting.calls, 0);
    writeln!(report, "empty paths=0 derivations=0 work={:?}", counting.one.work).unwrap();

    let row = kept(&forms, "pass_row");
    let (site, _, _) = call_of(row, "check_row");
    let mut state = row.state().unwrap();
    let recorded = row.sources(&mut state, &mut proved()).unwrap();
    let clauses = answers(&recorded, site);
    assert_eq!(clauses.len(), 1);
    let Claim::Clause { clause, .. } = &clauses[0].goal.claim else { panic!("expected a range clause") };
    assert_eq!(clause.binders.len(), 1);
    let mut altered = recorded.clone();
    let row_goal = altered.draft_only.iter_mut().find(|d| d.point == site && d.kind == DraftKind::CarriedInvariant).unwrap();
    let Claim::Clause { clause, .. } = &mut row_goal.answer.goal.claim else { panic!("missing clause") };
    clause.guards.push(crate::semantic::kernel::relation::Relation::False);
    let changed_goal = row_goal.answer.goal.clone();
    assert_ne!(recorded, altered, "altered clause guard was missed");
    writeln!(report, "recorded clause guard mutation detected before derivation").unwrap();
    let facts = state.facts(site).unwrap();
    assert_eq!(facts.iter().filter(|f| matches!(f, Fact::Clause { .. })).count(), 1);
    // The one derivation declines a range clause's goal; the walk lists it
    // as not formed and gives it no answer.
    let mut counting = Counting::new();
    let declined = row.sources(&mut row.state().unwrap(), &mut counting).unwrap();
    assert_eq!(declined.unformed, vec![Unsupported::RangeClause]);
    assert!(answers_unchecked(&declined, site).is_empty(), "a clause received an answer");
    assert_eq!((counting.calls, counting.declined), (1, 1));
    assert_eq!(counting.declined_goals, [(site, clauses[0].goal.clone())]);
    assert_ne!(counting.declined_goals[0].1, changed_goal);
    writeln!(report, "row facts=1 clauses=1 asked=1 declined=1 unformed={:?} roots=NA", declined.unformed).unwrap();

    let mut controls = Vec::new();
    use Outcome::{Proved, Refuted};
    for (name, outcomes) in [
        ("good", [Proved, Proved]), ("right_bad", [Proved, Refuted]), ("both_bad", [Refuted, Refuted]),
    ] {
        let form = kept(&forms, name);
        let ty = nominal(form, "Pair");
        let paths = carried(ty, form.types(), &form.contracts);
        assert_eq!(paths.len(), 2);
        assert_eq!(paths[0].declaring, paths[1].declaring);
        let (at, _, _) = call_of(form, "need");
        let root = storage_root(form, "pair");
        let mut state = form.state().unwrap();
        let mut real = Counting::new();
        let sources = form.sources(&mut state, &mut real).unwrap();
        let held = state.facts(at).unwrap();
        let expected = [0, 1].map(|field| {
            assert_eq!(paths[field as usize].path, [ReadStep::Field(field)]);
            let read = [Step::Field(field), Step::Field(0)];
            let old = state.entry_value(root, &read).unwrap().unwrap();
            assert!(held.contains(&at_most(old, 9)));
            let now = state.value_at(at, root, &read).unwrap().unwrap();
            at_most_claim(now, 9)
        });
        assert_ne!(expected[0], expected[1]);
        let live = answers(&sources, at);
        assert_eq!((real.calls, real.declined), (2, 0));
        assert_eq!(compare(&expected, &live, &outcomes), Ok(()), "{name} {live:?}");
        let direct = form.sources(&mut form.state().unwrap(), &mut proved()).unwrap();
        let fixed = answers(&direct, at);
        assert_eq!(carried_drafts(&direct, at), expected);
        let failed = live.iter().position(|a| a.payload.is_some());
        let orders: Vec<_> = live.iter().map(|a| a.order).collect();
        writeln!(report, "{name} site={at:?} facts=2 drafts={} actual={} orders={orders:?} roots=NA first={failed:?} work={:?}",
            live.len(), real.calls, real.one.work).unwrap();
        if name == "right_bad" {
            let target = sources.draft_only.iter().position(|d| d.point == at && d.answer.payload.is_some()).unwrap();
            for change in ["order", "point", "outcome", "repair", "claim", "mapping"] {
                let mut bad = sources.clone();
                let draft = &mut bad.draft_only[target];
                match change {
                    "order" => draft.answer.order = live[0].order,
                    "point" => draft.point.index += 1,
                    "outcome" => draft.answer.outcome = Proved,
                    "repair" => draft.answer.payload.as_mut().unwrap().repairs.push("wrong".to_owned()),
                    "claim" => draft.answer.goal.claim = live[0].goal.claim.clone(),
                    "mapping" => { bad.draft_only.remove(target); }
                    _ => unreachable!(),
                };
                assert_ne!(sources, bad, "altered {change} was missed");
                writeln!(report, "answer mutation detected: {change}").unwrap();
            }
            let failure = live[1].payload.as_ref().unwrap();
            writeln!(report, "rule={} call={} clause={:?} instance={:?} atom={:?} {:?}",
                failure.rule, failure.construct, failure.clause, failure.instance,
                failure.first_not_derived, failure.disposition).unwrap();
            controls.push(compare(&expected, &live[..1], &outcomes));
            controls.push(compare(&expected, &[live[0], live[0]], &outcomes));
            controls.push(compare(&expected, &fixed, &outcomes));
        }
        if name == "good" {
            let subject = Subject { root: Root::Parameter(0), version: Version::Entry, referent: false };
            sample(&mut report, "enumerate", || carried(ty, form.types(), &form.contracts));
            sample(&mut report, "lift", || paths.iter().map(|path| lift(path, &subject).unwrap().unwrap()).collect::<Vec<_>>());
            sample(&mut report, "state+sources+derive", || {
                form.sources(&mut form.state().unwrap(), &mut Counting::new()).unwrap()
            });
            sample(&mut report, "derive-two-again", || {
                let mut again = Counting::new();
                for answer in &live {
                    let judged = again.judge(&mut state, at, &answer.goal).unwrap().unwrap();
                    assert_eq!(judged.outcome, Proved);
                }
            });
        }
    }
    assert_eq!(controls, [Err("missing or extra path"), Err("wrong field"), Err("wrong outcome")]);
    writeln!(report, "negative controls {controls:?}").unwrap();
    eprint!("{report}");
    std::fs::write(std::env::var_os("CARRY_REPORT").unwrap(), report).unwrap();
    if std::env::var_os("CARRY_NEGATIVE").is_some() {
        assert!(controls.iter().all(Result::is_ok), "rejected altered observations {controls:?}");
    }
}
