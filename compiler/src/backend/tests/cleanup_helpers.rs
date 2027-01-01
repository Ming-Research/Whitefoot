//! The release helpers of run types, as the emitted LLVM text shows them.
//!
//! Reference: LLVM's language reference (a called function is defined or
//! declared in the module, a function is defined once) and [MOD-8] (a run
//! type's helper is named by the digest of the type's stable spelling, so
//! it is one helper however many releases name it). These cases hold of the
//! text whatever the emitter does to find the run types, so they pass on the
//! code that collected the types for every lookup and on the code that
//! collects them once.

use std::collections::{BTreeMap, BTreeSet};

use crate::backend::emitter::{emit_prepared_llvm, prepare_dispatch_layout};
use crate::target::TargetLayout;

use super::{compile, match_dispatch::handler_words::HANDLER_CELLS, system::with_ir};

const PREFIX: &str = "@wf.drop.run.";

/// For each run release helper symbol of `llvm`: how many lines define it and
/// how many lines call it.
fn helper_uses(llvm: &str) -> BTreeMap<String, (usize, usize)> {
    let mut uses: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for line in llvm.lines() {
        let Some(at) = line.find(PREFIX) else {
            continue;
        };
        let symbol: String = line[at..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '.' || *c == '@')
            .collect();
        let entry = uses.entry(symbol).or_default();
        if line.starts_with("define ") {
            entry.0 += 1;
        } else if line.contains("call ") {
            entry.1 += 1;
        }
    }
    uses
}

/// Every helper the text names is defined exactly once. Returns the set of
/// helper symbols.
fn assert_helpers_defined_once(llvm: &str, what: &str) -> BTreeSet<String> {
    let uses = helper_uses(llvm);
    for (symbol, (defined, called)) in &uses {
        assert_eq!(
            *defined, 1,
            "{what}: {symbol} is defined {defined} times and called {called} times"
        );
    }
    uses.into_keys().collect()
}

/// A `main` that drops `wide` owned runs of `Box<u64>` and `narrow` owned
/// runs of `Box<u32>`: two distinct run types.
fn two_run_types(wide: usize, narrow: usize) -> String {
    let mut source = String::from("fn main() -> status: std::process::ExitStatus pure {\n");
    for index in 0..wide {
        source.push_str(&format!(
            "  let w{index} = box_slots_new::<Box<u64>>(capacity: 2_u64);\n  let wb{index} = box_new::<u64>(value: 7_u64);\n  place_back(window: &w{index}.inner, value: move wb{index});\n"
        ));
    }
    for index in 0..narrow {
        source.push_str(&format!(
            "  let n{index} = box_slots_new::<Box<u32>>(capacity: 2_u64);\n  let nb{index} = box_new::<u32>(value: 7_u32);\n  place_back(window: &n{index}.inner, value: move nb{index});\n"
        ));
    }
    source.push_str("  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

#[test]
fn every_called_run_release_helper_is_defined_once_and_added_sites_add_no_helper() {
    let one_each = assert_helpers_defined_once(&compile(two_run_types(1, 1).as_bytes()), "1+1");
    let many_each =
        assert_helpers_defined_once(&compile(two_run_types(20, 20).as_bytes()), "20+20");
    assert!(
        !one_each.is_empty(),
        "the fixture must release through a run helper"
    );
    assert_eq!(
        one_each, many_each,
        "the helpers are named by the run type, not by the number of releases"
    );
}

#[test]
fn a_second_run_type_adds_exactly_one_run_release_helper() {
    let wide = assert_helpers_defined_once(&compile(two_run_types(3, 0).as_bytes()), "wide only");
    let narrow =
        assert_helpers_defined_once(&compile(two_run_types(0, 3).as_bytes()), "narrow only");
    let both = assert_helpers_defined_once(&compile(two_run_types(3, 3).as_bytes()), "both");
    assert!(
        !wide.is_empty() && !narrow.is_empty(),
        "each fixture must release through a run helper"
    );
    assert!(
        wide.is_disjoint(&narrow),
        "distinct run types, distinct helpers"
    );
    // [MOD-8]: a helper keeps its name when other types come and go.
    let union: BTreeSet<String> = wide.union(&narrow).cloned().collect();
    assert_eq!(
        both, union,
        "the two types' helpers are the same in either program"
    );
}

/// A resource enum whose variant owns a run of owned boxes, dropped `sites`
/// times: the enum's own release helper reaches the run helper.
fn enum_owning_run(sites: usize) -> String {
    let mut source = String::from(
        "enum Owner {\n  Empty();\n  Full(value: Box<Slots<Box<u64>>>);\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n",
    );
    for index in 0..sites {
        source.push_str(&format!(
            "  let s{index} = box_slots_new::<Box<u64>>(capacity: 2_u64);\n  let b{index} = box_new::<u64>(value: 7_u64);\n  place_back(window: &s{index}.inner, value: move b{index});\n  let o{index} = Owner::Full(value: move s{index});\n"
        ));
    }
    source.push_str("  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

#[test]
fn an_enum_release_helper_reaches_the_same_run_release_helper_at_any_number_of_sites() {
    let one = assert_helpers_defined_once(&compile(enum_owning_run(1).as_bytes()), "1 enum");
    let many = assert_helpers_defined_once(&compile(enum_owning_run(20).as_bytes()), "20 enums");
    assert!(
        !one.is_empty(),
        "the enum's variant must release through a run helper"
    );
    assert_eq!(one, many);
}

/// The dispatch-loop fixture with `sites` owned runs created at the top of
/// its `run`.
fn dispatch_with_releases(sites: usize) -> Vec<u8> {
    let source = String::from_utf8(HANDLER_CELLS.to_vec()).expect("the fixture is text");
    let anchor = "  let n = code^.inner.len;\n";
    assert!(
        source.contains(anchor),
        "the fixture's `run` begins as expected"
    );
    let mut locals = String::from(anchor);
    for index in 0..sites {
        locals.push_str(&format!(
            "  let held{index} = box_slots_new::<Box<u64>>(capacity: 1_u64);\n"
        ));
    }
    source.replacen(anchor, &locals, 1).into_bytes()
}

/// The planned module is emitted from the program whose nominal storage the
/// plan chose, and its helpers are those that program needs: every call has
/// its definition, and the helper set does not depend on the number of sites.
#[test]
fn a_planned_dispatch_module_defines_every_run_release_helper_it_calls() {
    let emit = |sites: usize| {
        with_ir(&dispatch_with_releases(sites), |program| {
            let target = TargetLayout::host().expect("host target");
            let prepared =
                prepare_dispatch_layout(program, target, false).expect("composition plan");
            emit_prepared_llvm(&prepared, target)
                .expect("emission")
                .into_string()
        })
    };
    let one = assert_helpers_defined_once(&emit(1), "dispatch, 1 site");
    let many = assert_helpers_defined_once(&emit(20), "dispatch, 20 sites");
    assert!(
        !one.is_empty(),
        "the fixture must release through a run helper"
    );
    assert_eq!(one, many);
}
