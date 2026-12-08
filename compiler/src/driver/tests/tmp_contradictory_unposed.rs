//! Temporary, for work 475 only, removed before its full check: lists each
//! condition of the corpus whose state the basis finds contradictory and
//! whose edges the stand-in states no relation for, which asking for
//! contradiction first [OP-5] moves from not posed to admitted, and fails
//! with that list so that the research record can say what it changes.

use super::conformance_walk::{check_case, conformance_cases, over_cases};
use crate::semantic::kernel::derive::basis;
use crate::semantic::kernel::redundancy::{self, EdgeRelations, Instance};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::tests::kernel_derive::redundancy::instance;
use crate::semantic::tests::kernel_derive::stand_in::{Edges, try_walk};

#[test]
fn tmp_contradictory_unposed() {
    let cases = conformance_cases(|path| path.is_dir() || path.extension().is_some_and(|extension| extension == "wf"));
    let found = over_cases(&cases, |path| {
        let states = Recording::keeping_all();
        let relations = Relations::start();
        let _ = check_case(path);
        let records = relations.finish();
        let (_, kept) = states.finish();
        let mut forms: Vec<&KeptForm> = Vec::new();
        for form in &kept {
            if !forms.iter().any(|known| known.function.id == form.function.id) {
                forms.push(form);
            }
        }
        let mut moved = Vec::new();
        let mut conditions = 0_usize;
        for form in &forms {
            if instance(&forms, form) == Instance::Concrete {
                continue;
            }
            let Ok(mut state) = form.state() else {
                continue;
            };
            if try_walk(&form.form, &form.function, &records, &mut state).is_err() {
                continue;
            }
            let mut edges = Edges { form: &form.form };
            for condition in redundancy::conditions(&form.form, &form.function) {
                if !state.reachable(condition.block) {
                    continue;
                }
                conditions += 1;
                let missing = matches!(edges.edge(&mut state, condition.block, 1), Ok(None))
                    || matches!(edges.edge(&mut state, condition.block, 0), Ok(None));
                let point = state.end(condition.block);
                if missing && basis(&mut state, point, None).unwrap_or(false) {
                    moved.push(form.function.name.clone());
                }
            }
        }
        (moved, conditions)
    });
    let total: usize = found.iter().map(|(_, (_, conditions))| conditions).sum();
    let lines = found
        .iter()
        .filter(|(_, (moved, _))| !moved.is_empty())
        .map(|(case, (moved, _))| format!("{}: {}", case.display(), moved.join(",")))
        .collect::<Vec<_>>();
    let moved: usize = found.iter().map(|(_, (moved, _))| moved.len()).sum();
    panic!("MOVED {moved} of {total} conditions, in {} cases\n{}", lines.len(), lines.join("\n"));
}
