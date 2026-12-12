//! Runs as a child of the compiler's invariant source tests in a scratch copy.
use super::*;
use super::super::{Recording, Relations, with_semantics};
use crate::semantic::kernel::derive;
use std::{fmt::Write, hint::black_box, time::Instant};

#[derive(Default)]
struct Replay {
    calls: usize,
}

impl Derivation for Replay {
    fn interval(
        &mut self, _: &mut State<'_>, _: Point, _: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        Err(StateFailure("pilot does not implement operation rows".into()))
    }

    fn judge(&mut self, state: &mut State<'_>, at: Point, goal: &Goal) -> Result<Judged, StateFailure> {
        let Claim::Relation(relation) = &goal.claim else {
            return Err(StateFailure("no clause judgment".into()));
        };
        let answer = derive::judge_with(state, at, &goal.assuming, relation, derive::Shortcuts::On)?;
        self.calls += 1;
        Ok(Judged { outcome: answer.outcome, residual: answer.residual })
    }

    fn contradictory(&mut self, state: &mut State<'_>, at: Point) -> Result<bool, StateFailure> {
        Ok(derive::contradictory(state, at)?.0)
    }
}

// These timings characterize the size of the pilot only. The counter is
// off during the three separate elapsed samples. No output is formatted
// and no compiler is built within a measured interval.
fn sample<T>(report: &mut String, name: &str, mut run: impl FnMut() -> T) {
    let (result, (requests, bytes)) = carry_meter::measure(&mut run);
    drop(black_box(result));
    let times: [u128; 3] = std::array::from_fn(|_| {
        let start = Instant::now();
        let result = black_box(run());
        let elapsed = start.elapsed().as_nanos();
        drop(result);
        elapsed
    });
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

fn answers(sources: &Sources, at: Point) -> Vec<&Answer> {
    assert!(sources.unformed.is_empty(), "{:?}", sources.unformed);
    assert!(sources.unanswered.is_empty() && sources.unrecorded.is_empty());
    sources.draft_only.iter()
        .filter(|d| d.point == at && d.kind == DraftKind::CarriedInvariant)
        .map(|d| &d.answer).collect()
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
    let mut replay = Replay::default();
    let empty_sources = empty.sources(&mut empty.state().unwrap(), &mut replay).unwrap();
    assert!(empty_sources.draft_only.is_empty() && empty_sources.unformed.is_empty());
    assert_eq!(replay.calls, 0);
    writeln!(report, "empty paths=0 derivations=0").unwrap();

    let row = kept(&forms, "pass_row");
    let (site, _, _) = call_of(row, "check_row");
    let mut state = row.state().unwrap();
    let recorded = row.sources(&mut state, &mut proved()).unwrap();
    let clauses = answers(&recorded, site);
    assert_eq!(clauses.len(), 1);
    let Claim::Clause { clause, .. } = &clauses[0].goal.claim else { panic!("expected a range clause") };
    assert_eq!(clause.binders.len(), 1);
    let facts = state.facts(site).unwrap();
    assert_eq!(facts.iter().filter(|f| matches!(f, Fact::Clause { .. })).count(), 1);
    let Err(why) = row.sources(&mut row.state().unwrap(), &mut replay) else { panic!("a clause received an answer") };
    assert_eq!(why.0, "no clause judgment");
    writeln!(report, "row facts=1 clauses=1 derivations=NA roots=NA").unwrap();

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
        let mut real = Replay::default();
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
        assert_eq!(real.calls, 2);
        assert_eq!(compare(&expected, &live, &outcomes), Ok(()), "{name} {live:?}");
        let direct = form.sources(&mut form.state().unwrap(), &mut proved()).unwrap();
        let fixed = answers(&direct, at);
        assert_eq!(carried_drafts(&direct, at), expected);
        let failed = live.iter().position(|a| a.payload.is_some());
        writeln!(report, "{name} site={at:?} facts=2 drafts={} actual={} roots=NA first={failed:?}",
            live.len(), real.calls).unwrap();
        if name == "right_bad" {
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
                form.sources(&mut form.state().unwrap(), &mut Replay::default()).unwrap()
            });
            sample(&mut report, "derive-two-again", || {
                let mut replay = Replay::default();
                for answer in &live {
                    let judged = replay.judge(&mut state, at, &answer.goal).unwrap();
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
