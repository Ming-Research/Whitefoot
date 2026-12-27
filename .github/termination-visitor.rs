//! Trial only. Keep the active source verdict independent of draft obligations.
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::sources::{self, Vacuity, own::OwnSlot};
use crate::semantic::kernel::state::recording::Recording as States;
use crate::{CompilerLimits, ModuleEntry, RuleSet, SourceInput};
use std::path::PathBuf;

#[test]
fn observe_original() {
    let on = std::env::var("WF_STUDY").unwrap() == "on";
    let recording = on.then(|| States::visiting(|f, form, inputs| {
        let names = sources::Names::of(f, form, inputs);
        let (s, _) = match sources::judged(f, form, inputs, Shortcuts::On, Vacuity::Asked) {
            Ok(pair) => pair,
            Err(error) => {
                eprintln!("UNAVAILABLE {} {} {} {error:?}", f.id.0, names.module, f.name);
                return;
            }
        };
        let failed = |a: &sources::Answer| !matches!(a.outcome, Outcome::Proved) || a.contradictory == Some(true);
        let shared = s.answers.iter().flat_map(|slot| slot.answers()).filter(|a| failed(a)).count();
        let own = s.own_answers.iter().filter(|slot| match slot {
            OwnSlot::Missing | OwnSlot::Unanswered(_) => true,
            OwnSlot::Judged(j) => failed(&j.answer),
            _ => false,
        }).count();
        let gaps = shared + own + s.unanswered.len() + s.unmatched.len() + s.unformed.len()
            + s.unjudged.len() + s.unselected.len() + s.unselected_clauses.len() + usize::from(s.uninhabited);
        eprintln!("PREMISE {} {gaps}", sources::study::key(f));
        let loops = form.analysis.loops.values().filter(|p| p.binder.is_none());
        let edges: usize = loops.clone().map(|p| p.next.len()).sum();
        eprintln!("VIEW {} {} {} {} {edges} {gaps} {shared} {own} {:?}", f.id.0, names.module,
            f.name, loops.count(), f.function_actuals);
    }));
    let relations = on.then(Relations::contracts_only);
    let case = std::env::var("WF_INPUT").unwrap();
    let limits = CompilerLimits::default();
    if case == "firn" {
        let path = PathBuf::from(std::env::var("FIRN").unwrap()).join("firn/modules.wfg");
        let graph = crate::form_module_program_graph(&path, limits).unwrap();
        let sources = crate::discover_module_sources(path.parent().unwrap(), &graph).unwrap();
        let inputs = sources.iter().map(|s| SourceInput::new(&s.logical_path, &s.bytes)
            .in_module(s.module, s.role)).collect::<Vec<_>>();
        crate::check_module_entry_under(&graph, &inputs, ModuleEntry::Named("firn"), limits, RuleSet::Active).unwrap();
    } else {
        let path = PathBuf::from(std::env::var("RUNNER_TEMP").unwrap()).join(format!("{case}.wf"));
        let bytes = std::fs::read(path).unwrap();
        crate::check_under(&[SourceInput::new("study.wf", &bytes)], limits, RuleSet::Active).unwrap();
    }
    drop(recording);
    if let Some(r) = relations { drop(r.finish()); }
}
