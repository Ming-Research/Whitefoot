//! The analysis phase built from checked functions: joins carry exactly the
//! roots whose contents differ, loops exactly the roots a backedge changes,
//! writes and calls give a new content to every root they may reach, every
//! obligation record is owed once, a symbolic instance builds, and building
//! is deterministic.

use crate::SemanticOutcome;
use crate::ir::validate::validate_function;
use crate::ir::{
    IrAnalysisInstruction, IrFunction, IrInstruction, IrParameterOf, IrProof, IrRegionKind,
    IrRootId, IrRootKey, IrTerminator,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::analysis_form::{AnalysisInputs, build};
use crate::semantic::calls::EntailmentCallee;
use crate::semantic::model::{BindingId, CheckedFunction, CheckedStatement, CheckedType};
use crate::semantic::obligations::ObligationSubject;

use super::with_semantics;

const SOURCE: &[u8] = br#"struct Inner {
  x: u64;
}

struct Outer {
  a: Inner;
  b: u64;
}

fn joined(flag: Bool) -> result: u64 pure {
  let kept = 1_u64;
  let changed = 2_u64;
  if flag {
    set changed = kept;
  }
  return changed;
}

fn carried(limit: u64) -> result: u64 pure {
  let total = 0_u64;
  let fixed = 5_u64;
  loop @walk {
    if total == limit {
      break @walk;
    }
    set total = fixed;
  }
  return total;
}

fn prefix(flag: Bool) -> result: u64 pure {
  let start = Inner(x: 1_u64);
  let s = Outer(a: start, b: 2_u64);
  if flag {
    set s.a = Inner(x: 3_u64);
  }
  let r = &s.a.x;
  return r^;
}

fn through(first: &Inner, second: &Inner, flag: Bool) -> result: unit writes(first), writes(second) {
  let target = if flag {
    give first;
  } else {
    give second;
  }
  set target^.x = 3_u64;
  return unit;
}

fn bump(value: &Inner) -> result: unit writes(value) {
  set value^.x = 7_u64;
  return unit;
}

fn look(value: &Inner) -> result: u64 reads(value) {
  return value^.x;
}

fn calls() -> result: u64 pure {
  let item = Inner(x: 1_u64);
  bump(value: &item);
  return look(value: &item);
}

fn indexed(values: &Array<u64, 4>, i: u64) -> result: u64 reads(values) contract {
  requires i < 4_u64;
} {
  return values^[i];
}

fn pass<T>(value: T) -> result: T pure {
  return move value;
}

fn relay() -> result: u64 pure {
  return pass::<u64>(value: 1_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Every function of the checked program that has a body, symbolic
/// instances included, with its analysis phase built and validated.
fn with_forms(run: impl FnOnce(&[(&CheckedFunction, IrFunction)], &[CheckedFunction])) {
    with_forms_of(SOURCE, run);
}

/// [`with_forms`] over another source.
fn with_forms_of(
    source: &[u8],
    run: impl FnOnce(&[(&CheckedFunction, IrFunction)], &[CheckedFunction]),
) {
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("the analysis-form fixture must check: {outcome:?}");
        };
        let functions = &program.data.functions;
        let callees = functions
            .iter()
            .map(|function| {
                EntailmentCallee::from_signature(
                    function
                        .parameters
                        .iter()
                        .map(|parameter| (parameter.declaration, parameter.mode, parameter.ty)),
                    &function.declared_state_writes,
                    None,
                )
            })
            .collect::<Vec<_>>();
        let contracts = crate::semantic::kernel::sources::contracts::ContractTable::default();
        let inputs = AnalysisInputs {
            callees: &callees,
            contracts: &contracts,
            constants: &program.data.constants,
            cancel_state: None,
            nominals: &program.data.nominals,
            elements: &program.data.elements,
            derived_consts: &program.data.derived_consts,
            names: crate::semantic::analysis_form::SourceNames {
                node: &|_: &crate::NodePath| -> Option<String> { None },
                location: &|_: &crate::NodePath| None,
                taken: &|_: crate::semantic::model::FunctionId| {
                    crate::semantic::analysis_form::Taken::default()
                },
                function: &|_: crate::semantic::model::FunctionId| -> Option<String> { None },
                module: &|_: crate::ModuleId| -> Option<String> { None },
                supplied: &|_: crate::semantic::model::FunctionId| false,
                judged_at_template: &|_: crate::semantic::model::FunctionId| false,
                generics: &crate::semantic::analysis_form::GenericNames::default(),
            },
        };
        let forms = functions
            .iter()
            .filter(|function| function.body.is_some())
            .map(|function| {
                let form = build(function, &inputs)
                    .unwrap_or_else(|failure| panic!("{} builds: {failure:?}", function.name));
                assert_eq!(
                    validate_function(&form),
                    Ok(()),
                    "{}'s analysis phase is valid",
                    function.name
                );
                assert_eq!(
                    build(function, &inputs).as_ref(),
                    Ok(&form),
                    "building {} twice gives equal IR",
                    function.name
                );
                (function, form)
            })
            .collect::<Vec<_>>();
        run(&forms, functions);
    });
}

fn named<'f>(
    forms: &'f [(&CheckedFunction, IrFunction)],
    name: &str,
) -> (&'f CheckedFunction, &'f IrFunction) {
    let (function, form) = forms
        .iter()
        .find(|(function, _)| function.name == name)
        .unwrap_or_else(|| panic!("{name} is built"));
    (function, form)
}

fn root(form: &IrFunction, key: IrRootKey) -> IrRootId {
    let index = form
        .analysis
        .roots
        .iter()
        .position(|root| root.key == key)
        .unwrap_or_else(|| panic!("{key:?} is a root"));
    IrRootId(u32::try_from(index).unwrap())
}

fn storage(binding: BindingId) -> IrRootKey {
    IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))
}

fn let_binding(function: &CheckedFunction, position: usize) -> BindingId {
    match &function.body.as_ref().unwrap()[position] {
        CheckedStatement::Let { binding, .. } | CheckedStatement::ValueMatchLet { binding, .. } => {
            *binding
        }
        other => panic!("statement {position} of {} binds: {other:?}", function.name),
    }
}

/// Every block parameter's role, in block order.
fn parameter_roles(form: &IrFunction) -> Vec<IrParameterOf> {
    form.blocks
        .iter()
        .flat_map(|block| block.parameter_roles.iter().map(|role| role.of))
        .collect()
}

fn analysis_instructions(form: &IrFunction) -> impl Iterator<Item = &IrAnalysisInstruction> {
    form.blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(instruction) => Some(instruction),
            _ => None,
        })
}

/// A join gets a parameter only for the root an arm changed.
#[test]
fn a_join_carries_only_the_root_an_arm_changes() {
    with_forms(|forms, _| {
        let (function, form) = named(forms, "joined");
        let changed = root(form, storage(let_binding(function, 1)));
        assert_eq!(parameter_roles(form), vec![IrParameterOf::Content(changed)]);
    });
}

/// [F3] a loop header keeps a parameter for the binding its backedge
/// rewrites, and none for the bindings the loop only reads.
#[test]
fn a_loop_carries_only_the_root_its_backedge_changes() {
    with_forms(|forms, _| {
        let (function, form) = named(forms, "carried");
        let total = root(form, storage(let_binding(function, 0)));
        assert_eq!(parameter_roles(form), vec![IrParameterOf::Content(total)]);
        let header = form
            .blocks
            .iter()
            .find(|block| !block.parameters.is_empty())
            .unwrap();
        let region = &form.analysis.regions[header.parameter_roles[0].region.index()];
        assert!(matches!(region.kind, IrRegionKind::Loop(_)), "{region:?}");
    });
}

/// [F5] a write to `s.a` gives the root `s` a new content, which the join
/// carries, and a later read through `&s.a.x` reaches that root.
#[test]
fn a_prefix_write_gives_its_root_a_content_a_later_reference_reads() {
    with_forms(|forms, _| {
        let (function, form) = named(forms, "prefix");
        let s = root(form, storage(let_binding(function, 1)));
        let reference = root(form, IrRootKey::Holder(let_binding(function, 3)));
        let writes = analysis_instructions(form)
            .filter_map(|instruction| match instruction {
                IrAnalysisInstruction::Write {
                    place,
                    new_contents,
                    declares: false,
                    ..
                } => Some((&form.analysis.places[place.index()], new_contents)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(writes.len(), 1, "one write to s.a");
        let (place, new_contents) = writes[0];
        assert_eq!(place.base, s);
        assert_eq!(
            new_contents
                .iter()
                .map(|write| write.root)
                .collect::<Vec<_>>(),
            vec![s]
        );
        assert!(parameter_roles(form).contains(&IrParameterOf::Content(s)));
        let read = analysis_instructions(form)
            .find_map(|instruction| match instruction {
                IrAnalysisInstruction::Read { place, .. }
                    if form.analysis.places[place.index()].base == reference =>
                {
                    Some(&form.analysis.places[place.index()])
                }
                _ => None,
            })
            .expect("the return reads through the reference");
        assert_eq!(read.possible_roots, vec![s]);
    });
}

/// A write through a reference two arms bound gives both roots it may name
/// a new content.
#[test]
fn a_write_through_a_joined_reference_reaches_every_root() {
    with_forms(|forms, _| {
        let (function, form) = named(forms, "through");
        let first = root(form, storage(function.parameters[0].binding));
        let second = root(form, storage(function.parameters[1].binding));
        let write = analysis_instructions(form)
            .find_map(|instruction| match instruction {
                IrAnalysisInstruction::Write {
                    place,
                    new_contents,
                    ..
                } if form.analysis.places[place.index()].steps.len() > 1 => Some(new_contents),
                _ => None,
            })
            .expect("the write through the joined reference");
        let mut roots = write.iter().map(|write| write.root).collect::<Vec<_>>();
        roots.sort();
        assert_eq!(roots, vec![first, second]);
    });
}

/// A call whose row writes its reference gives the actual's root a new
/// content; a call that only reads gives none.
#[test]
fn only_a_writing_call_gives_new_contents() {
    with_forms(|forms, functions| {
        let (function, form) = named(forms, "calls");
        let item = root(form, storage(let_binding(function, 0)));
        let mut seen = Vec::new();
        for instruction in analysis_instructions(form) {
            if let IrAnalysisInstruction::Call { call, .. } = instruction {
                let name = functions[call.callee.0 as usize].name.as_str();
                let roots = call
                    .new_contents
                    .iter()
                    .map(|write| write.root)
                    .collect::<Vec<_>>();
                seen.push((name, roots));
            }
        }
        assert_eq!(seen, vec![("bump", vec![item]), ("look", Vec::new())]);
    });
}

/// Every obligation record but a postcondition is owed exactly once, and
/// every postcondition at every return.
#[test]
fn every_obligation_record_is_owed_once() {
    with_forms(|forms, _| {
        let mut owed = 0;
        for (function, form) in forms {
            let mut counts = vec![0_usize; function.obligations.len()];
            for instruction in analysis_instructions(form) {
                if let IrAnalysisInstruction::Proof(
                    IrProof::Obligation { record } | IrProof::Postcondition { record, .. },
                ) = instruction
                {
                    counts[*record as usize] += 1;
                }
            }
            let returns = form
                .blocks
                .iter()
                .filter(|block| matches!(block.terminator, IrTerminator::Return { .. }))
                .count();
            for (record, count) in function.obligations.iter().zip(counts) {
                let expected = match record.subject {
                    ObligationSubject::Postcondition { .. } => returns,
                    _ => 1,
                };
                assert_eq!(count, expected, "{}: {record:?}", function.name);
            }
            owed += function.obligations.len();
        }
        assert!(owed > 0, "the fixture owes at least its subscript");
    });
}

/// The canonical symbolic instance of a generic body has its own analysis
/// phase, with its checked types symbolic.
#[test]
fn a_symbolic_instance_builds_and_validates() {
    with_forms(|forms, _| {
        let (_, form) = forms
            .iter()
            .find(|(function, _)| {
                function.name == "pass"
                    && matches!(function.parameters[0].ty, CheckedType::Generic(_))
            })
            .expect("the symbolic instance of pass is built");
        assert!(
            form.analysis
                .types
                .iter()
                .any(|ty| matches!(ty, CheckedType::Generic(_)))
        );
    });
}

const COUNTED: &[u8] = br#"fn skip_all() -> result: u64 pure {
  let visits = 0_u64;
  for (i in 0_u64..4_u64) {
    set visits = visits +wrap 1_u64;
    continue;
  }
  return visits;
}

fn skip_some() -> result: u64 pure {
  let visits = 0_u64;
  for (i in 0_u64..4_u64) {
    if i == 2_u64 {
      continue;
    }
    set visits = visits +wrap 1_u64;
  }
  return visits;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The binder of the first counted loop among a function's statements.
fn counted_binder(function: &CheckedFunction) -> BindingId {
    function
        .body
        .as_ref()
        .unwrap()
        .iter()
        .find_map(|statement| match statement {
            CheckedStatement::CountedRange { binder, .. } => Some(*binder),
            _ => None,
        })
        .unwrap_or_else(|| panic!("{} has a counted loop", function.name))
}

/// [STATE-5] Every incoming source site must survive in the input list,
/// even when all continues and the body end share one counter update.
fn check_loop_inputs(form: &IrFunction, count: usize) {
    use crate::ir::validate::IrInvariant;
    assert_eq!(validate_function(form), Ok(()));
    assert_eq!(form.analysis.loops.len(), 1);
    let (&header, inputs) = form.analysis.loops.first_key_value().unwrap();
    assert_eq!(inputs.next.len(), count);
    let invalid = |broken: &IrFunction| {
        assert_eq!(
            validate_function(broken).unwrap_err().invariant,
            IrInvariant::Phase
        );
    };
    for index in 0..count {
        let mut broken = form.clone();
        broken
            .analysis
            .loops
            .get_mut(&header)
            .unwrap()
            .next
            .remove(index);
        invalid(&broken);
    }
    let mut broken = form.clone();
    broken.analysis.loops.get_mut(&header).unwrap().next.clear();
    invalid(&broken);
    broken.analysis.loops.clear();
    invalid(&broken);
}

#[test]
fn an_ordinary_loop_cannot_omit_its_backedge() {
    with_forms(|forms, _| check_loop_inputs(named(forms, "carried").1, 1));
}

#[test]
fn a_counted_loop_cannot_omit_an_input_to_its_update() {
    with_forms_of(COUNTED, |forms, _| {
        check_loop_inputs(named(forms, "skip_some").1, 2)
    });
}

#[test]
fn loops_that_always_break_have_no_next_input() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  loop {
    break;
  }
  for (i in 0_u64..2_u64) {
    break;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    with_forms_of(source, |forms, _| {
        let form = named(forms, "main").1;
        assert_eq!(form.analysis.loops.len(), 2);
        assert!(
            form.analysis
                .loops
                .values()
                .all(|inputs| inputs.next.is_empty())
        );
        assert_eq!(validate_function(form), Ok(()));
    });
}

/// [FN-1, STOR-3] "On normal body fallthrough and on a `continue` resolved
/// to that counted loop, body-scope cleanup completes first, then the
/// compiler updates the binder exactly once to its mathematical value plus
/// one and returns to the header", and "a `continue_stmt` has only the
/// next-iteration edge of its resolved target: ... the compiler-owned update
/// for a counted loop". So every edge into a counted loop's header but the
/// one from before the loop carries the binder's content from its update,
/// a write of the binder; none carries the content the header gave it.
#[test]
fn a_continue_to_a_counted_loop_reaches_its_binder_update() {
    with_forms_of(COUNTED, |forms, _| {
        for name in ["skip_all", "skip_some"] {
            let (function, form) = named(forms, name);
            let binder = root(form, storage(counted_binder(function)));
            let mut written = std::collections::HashMap::new();
            for instruction in analysis_instructions(form) {
                if let IrAnalysisInstruction::Write {
                    new_contents,
                    declares,
                    ..
                } = instruction
                {
                    for write in new_contents.iter().filter(|write| write.root == binder) {
                        written.insert(write.content, *declares);
                    }
                }
            }
            let (header, slot) = form
                .blocks
                .iter()
                .enumerate()
                .find_map(|(index, block)| {
                    block
                        .parameter_roles
                        .iter()
                        .position(|role| role.of == IrParameterOf::Content(binder))
                        .map(|slot| (index, slot))
                })
                .unwrap_or_else(|| {
                    panic!(
                        "{name}: the counted loop's header carries its binder, which each \
                         iteration's update changes"
                    )
                });
            let mut entering = 0;
            for (index, block) in form.blocks.iter().enumerate() {
                let IrTerminator::Jump {
                    target, arguments, ..
                } = &block.terminator
                else {
                    continue;
                };
                if target.index() != header {
                    continue;
                }
                let argument = arguments[slot];
                match written.get(&argument) {
                    Some(true) => entering += 1,
                    Some(false) => {}
                    None => panic!(
                        "{name}: the edge from block {index} to the header carries {argument:?} \
                         as the binder, a content no update of the binder gave"
                    ),
                }
            }
            assert_eq!(
                entering, 1,
                "{name}: one edge enters the loop from before it"
            );
        }
    });
}

const SITES: &[u8] = br#"fn need(x: u64) -> result: u64 pure contract {
  requires x < 10_u64;
} {
  return x;
}

fn sites(values: &Array<u64, 4>, limit: u64) -> result: u64 reads(values) {
  let total = 0_u64;
  for (i in 0_u64..4_u64) {
    if limit > 3_u64 {
      let v = values^[i];
      let next = i + 1_u64;
      if v < 10_u64 {
        let got = need(x: v);
        set total = got +wrap next;
      }
    }
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [DER-1, REL-6, OP-5] an obligation is judged at its site, in the state that
/// reaches it: a record whose site is inside a counted loop's body is owed in
/// a block of that loop, at an instruction whose origin is its site, never at
/// the function's entry.
#[test]
fn an_obligation_in_a_loop_body_is_owed_inside_the_loop() {
    with_forms_of(SITES, |forms, _| {
        let (function, form) = named(forms, "sites");
        let region = form
            .analysis
            .regions
            .iter()
            .find(|region| matches!(region.kind, IrRegionKind::CountedLoop(_)))
            .expect("the counted loop has its region");
        let mut owed = Vec::new();
        for (index, block) in form.blocks.iter().enumerate() {
            for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
                if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(
                    IrProof::Obligation { record },
                )) = instruction
                {
                    let record = &function.obligations[*record as usize];
                    assert_eq!(
                        form.analysis.nodes[origin.node.index()],
                        record.site,
                        "an obligation's origin is its site: {record:?}"
                    );
                    let inside =
                        u32::try_from(index).is_ok_and(|index| region.blocks.contains(&index));
                    assert!(
                        inside,
                        "{record:?} is owed in block {index}, outside the loop's blocks {:?}",
                        region.blocks
                    );
                    owed.push(record.rule);
                }
            }
        }
        assert_eq!(
            owed.len(),
            function.obligations.len(),
            "every record of the loop body is owed: {:?}",
            function.obligations
        );
        assert!(
            !owed.is_empty(),
            "the loop body owes its subscript and its call's requirement"
        );
    });
}

const PATHS: &[u8] = br#"struct Inner {
  x: u64;
}

fn bump(value: &Inner) -> result: unit writes(value) {
  set value^.x = 7_u64;
  return unit;
}

fn forward(value: &Inner) -> result: unit writes(value) {
  bump(value: value);
  return unit;
}

fn via_local() -> result: u64 pure {
  let item = Inner(x: 1_u64);
  let r = &item;
  bump(value: r);
  return item.x;
}

fn retarget() -> result: u64 pure {
  let a = Inner(x: 1_u64);
  let b = Inner(x: 2_u64);
  let r = &a;
  set r = &b;
  set r^.x = 5_u64;
  return a.x +wrap b.x;
}

fn reread(first: &Array<u64, 4>, second: &Array<u64, 4>) -> result: u64 reads(second) {
  let r = &first^;
  set r = &second^;
  return r^[0_u64];
}

fn chosen(flag: Bool) -> result: u64 pure {
  let a = Inner(x: 1_u64);
  let b = Inner(x: 2_u64);
  let c = Inner(x: 3_u64);
  let r = &a;
  if flag {
    set r = &b;
  }
  set r^.x = 5_u64;
  set r = &c;
  set r^.x = 6_u64;
  let s = a.x +wrap b.x;
  return s +wrap c.x;
}

fn steady() -> result: u64 pure {
  let a = Inner(x: 1_u64);
  let b = Inner(x: 2_u64);
  let r = &a;
  set r = &b;
  for (i in 0_u64..2_u64) {
    set r^.x = i;
  }
  return a.x +wrap b.x;
}

fn moving() -> result: u64 pure {
  let a = Inner(x: 1_u64);
  let b = Inner(x: 2_u64);
  let r = &a;
  for (i in 0_u64..2_u64) {
    set r^.x = i;
    set r = &b;
  }
  return a.x +wrap b.x;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The roots each call of `form` gives a new content, in call order.
fn call_writes(form: &IrFunction) -> Vec<Vec<IrRootId>> {
    analysis_instructions(form)
        .filter_map(|instruction| match instruction {
            IrAnalysisInstruction::Call { call, .. } => {
                Some(call.new_contents.iter().map(|write| write.root).collect())
            }
            _ => None,
        })
        .collect()
}

/// [EFF-2, REF-1] a call whose callee writes its reference parameter writes
/// the storage the actual's path names: a reference parameter passed on
/// names the caller's own parameter storage, and a reference variable passed
/// names the local it was bound to.
#[test]
fn a_call_through_a_passed_on_reference_writes_the_named_storage() {
    with_forms_of(PATHS, |forms, _| {
        let (function, form) = named(forms, "forward");
        let value = root(form, storage(function.parameters[0].binding));
        assert_eq!(call_writes(form), vec![vec![value]]);

        let (function, form) = named(forms, "via_local");
        let item = root(form, storage(let_binding(function, 0)));
        assert_eq!(call_writes(form), vec![vec![item]]);
    });
}

/// [REF-1, SET-1] after `set r = &b`, `r` names the path `b`, so a write
/// through `r` gives `b` a new content and leaves `a`'s content as it was
/// (decision reference-places-carry-their-exact-path: the analysis phase's
/// written roots read the exact path at the occurrence).
#[test]
fn a_write_through_a_rebound_reference_reaches_only_its_current_path() {
    with_forms_of(PATHS, |forms, _| {
        let (function, form) = named(forms, "retarget");
        let b = root(form, storage(let_binding(function, 1)));
        let writes = analysis_instructions(form)
            .filter_map(|instruction| match instruction {
                IrAnalysisInstruction::Write {
                    new_contents,
                    declares: false,
                    ..
                } => Some(
                    new_contents
                        .iter()
                        .map(|write| write.root)
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(writes, vec![vec![b]]);
    });
}

/// The roots each write through reference variable `binding` gives a new
/// content, sorted, in write order.
fn writes_through(form: &IrFunction, binding: BindingId) -> Vec<Vec<IrRootId>> {
    let holder = root(form, IrRootKey::Holder(binding));
    analysis_instructions(form)
        .filter_map(|instruction| match instruction {
            IrAnalysisInstruction::Write {
                place,
                new_contents,
                ..
            } if form.analysis.places[place.index()].base == holder => {
                let mut roots = new_contents
                    .iter()
                    .map(|write| write.root)
                    .collect::<Vec<_>>();
                roots.sort_by_key(|root| root.0);
                Some(roots)
            }
            _ => None,
        })
        .collect()
}

/// [REF-1] a reference variable names, after a join, any path an arm left it
/// holding; inside a loop that never gives it another path, the path it held
/// on entry; and inside one that does, any path it is ever given.
#[test]
fn a_write_through_a_reference_reaches_the_paths_it_may_hold_there() {
    with_forms_of(PATHS, |forms, _| {
        let (function, form) = named(forms, "chosen");
        let [a, b, c] =
            [0, 1, 2].map(|position| root(form, storage(let_binding(function, position))));
        let r = let_binding(function, 3);
        let mut joined = vec![a, b];
        joined.sort_by_key(|root| root.0);
        assert_eq!(writes_through(form, r), vec![joined, vec![c]]);

        let (function, form) = named(forms, "steady");
        let b = root(form, storage(let_binding(function, 1)));
        assert_eq!(
            writes_through(form, let_binding(function, 2)),
            vec![vec![b]]
        );

        let (function, form) = named(forms, "moving");
        let [a, b] = [0, 1].map(|position| root(form, storage(let_binding(function, position))));
        let mut both = vec![a, b];
        both.sort_by_key(|root| root.0);
        assert_eq!(writes_through(form, let_binding(function, 2)), vec![both]);
    });
}

/// [REF-1, SET-1] after `set r = &second^`, `r` names the path `second^`, so
/// an element read through `r` reads a place whose only possible root is
/// `second`'s storage, as a write through it would write only there.
#[test]
fn an_element_read_through_a_rebound_reference_reads_only_its_current_path() {
    with_forms_of(PATHS, |forms, _| {
        let (function, form) = named(forms, "reread");
        let second = root(form, storage(function.parameters[1].binding));
        let holder = root(form, IrRootKey::Holder(let_binding(function, 0)));
        let reads = analysis_instructions(form)
            .filter_map(|instruction| match instruction {
                IrAnalysisInstruction::Read { place, .. }
                    if form.analysis.places[place.index()].base == holder
                        && !form.analysis.places[place.index()].steps.is_empty() =>
                {
                    Some(form.analysis.places[place.index()].possible_roots.clone())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(reads, vec![vec![second]]);
    });
}

/// Every form that writes or empties a place, each once.
const WRITTEN: &[u8] = br#"struct Two {
  left: Box<u64>;
  right: Box<u64>;
}

struct Cells {
  row: Array<u64, 4>;
  sum: u64;
}

fn eat(value: Box<u64>) -> result: u64 pure {
  return value.inner;
}

fn total(cells: &Cells) -> result: unit writes(cells.sum) {
  set cells^.sum = 1_u64;
  return unit;
}

fn store_at(cells: &Cells, at: u64) -> result: unit writes(cells.row[at]) contract {
  requires at < 4_u64;
} {
  set cells^.row[at] = 1_u64;
  return unit;
}

fn stores(cells: &Cells) -> result: unit writes(cells) {
  set cells^.row[2_u64] = 5_u64;
  let one = 1_u64;
  set one = 3_u64;
  total(cells: cells);
  store_at(cells: cells, at: one);
  return unit;
}

fn moves(two: Two, cell: Box<Two>) -> result: u64 pure {
  let left = move two.left;
  let seen = eat(value: move left);
  let both = move cell.inner;
  let again = eat(value: move both.right);
  return seen +wrap again;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The instructions record what a `set` writes, what a move empties and what
/// a call writes through a reference actual, as the source names each, with
/// its literal indices and with a position the callee's row names by a
/// parameter left unknown. The initialization of a `let` records nothing.
#[test]
fn instructions_record_the_places_they_write() {
    with_forms_of(WRITTEN, |forms, _| {
        assert_eq!(
            recorded(forms, "stores"),
            ["cells.0[2]", "local", "cells.1", "cells.0[?]"]
        );
        assert_eq!(
            recorded(forms, "moves"),
            ["two.0", "local", "cell.inner", "local.1"]
        );
    });
}

/// The places the instructions of the function `name` record as written, in
/// their order, each from its parameter's name down.
fn recorded(forms: &[(&CheckedFunction, IrFunction)], name: &str) -> Vec<String> {
    use crate::semantic::places::sets::Listing;
    use crate::semantic::places::{CapturedTerm, PlaceStep};
    let (function, form) = named(forms, name);
    let mut texts = Vec::new();
    for places in analysis_instructions(form).flat_map(IrAnalysisInstruction::written_places) {
        for place in places.list(Listing::Rejection) {
            let parameter = function
                .parameters
                .iter()
                .find(|parameter| place.root == CheckedPlaceRoot::Binding(parameter.binding));
            let mut text = parameter
                .map_or("local", |parameter| parameter.name.as_str())
                .to_owned();
            for step in &place.path {
                text += &match step {
                    PlaceStep::Field(field) => format!(".{field}"),
                    PlaceStep::Deref => ".inner".to_owned(),
                    PlaceStep::Range(_) => "[..]".to_owned(),
                    PlaceStep::Index(index) => match index.term {
                        CapturedTerm::Literal(value) => format!("[{value}]"),
                        _ => "[?]".to_owned(),
                    },
                    other => format!("{other:?}"),
                };
            }
            texts.push(text);
        }
    }
    texts
}

/// Writes through references of every other kind: a run and a range of it, a
/// variable that two assignments bind, and a call of a function parameter.
const WRITTEN_THROUGH: &[u8] = br#"struct Cells {
  row: Array<u64, 4>;
  sum: u64;
}

fn total(cells: &Cells) -> result: unit writes(cells.sum) {
  set cells^.sum = 1_u64;
  return unit;
}

fn fill(run: &[u64]) -> result: unit writes(run) {
  for (i in 0_u64..run^.len) {
    set run^[i] = i;
  }
  return unit;
}

fn runs(run: &[u64]) -> result: unit writes(run) contract {
  requires 2_u64 < run^.len;
} {
  set run^[2_u64] = 1_u64;
  let part = &run^[0_u64..2_u64];
  set part^[1_u64] = 2_u64;
  fill(run: part);
  return unit;
}

fn either(one: &Cells, other: &Cells, pick: u64) -> result: unit writes(one), writes(other) {
  let sum = &one^.sum;
  if pick > 0_u64 {
    set sum = &other^.sum;
  }
  set sum^ = 4_u64;
  return unit;
}

fn each<fn act(cells: &Cells) -> result: unit writes(cells.sum)>(kept: &Cells) -> result: unit writes(kept.sum) {
  act(cells: kept);
  return unit;
}

fn applies(cells: &Cells) -> result: unit writes(cells.sum) {
  each::<fn total>(kept: cells);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// [EFF-5, REF-1, REF-4] a write through a reference is recorded below every
/// place the reference may name, in the storage it was formed over: through a
/// range below the range step, through a variable bound twice below both
/// places, and through a function parameter by the written signature's row.
/// Binding the variable again writes no storage it names.
#[test]
fn a_write_through_a_reference_is_recorded_in_the_storage_it_names() {
    with_forms_of(WRITTEN_THROUGH, |forms, _| {
        assert_eq!(recorded(forms, "runs"), ["run[2]", "run[..][1]", "run[..]"]);
        assert_eq!(recorded(forms, "either"), ["one.1", "other.1"]);
        assert_eq!(recorded(forms, "applies"), ["cells.1"]);
        assert_eq!(recorded(forms, "each"), ["kept.1"]);
    });
}
