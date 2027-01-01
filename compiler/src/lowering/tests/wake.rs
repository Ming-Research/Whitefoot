//! [SHARE-3] Wake tests (compiler/waiting-contexts/state-locks): the
//! condition a guard's watch registers for one object, derived from the
//! guard, and the write flag each release passes. A guard is one comparison
//! of two atoms, one Bool atom, or one call over atoms [GRAM-5, GRAM-6].

use super::*;
use crate::{IrConstant, IrPlaceStep, IrWakeCode, IrWakeComparison, IrWakeOperand, IrWakeTest};

/// A join without a planned statement follows nonusing siblings and its
/// description names the owning block's end.
#[test]
fn an_unplaced_join_description_matches_the_emitted_instruction_order() {
    let source = br#"fn delayed() -> result: unit pure waits {
  return unit;
}

fn marker() -> result: unit pure {
  return unit;
}

fn witness() -> result: unit pure waits {
  for @body (index in 0_u64..1_u64) {
    let pending = spawn delayed();
    marker();
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  witness();
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_checked(source, |checked| {
        let witness = checked
            .data
            .functions
            .iter()
            .find(|function| function.name == "witness")
            .unwrap();
        let [plan] = witness.waiting.context_awaits.as_slice() else {
            panic!("the fixture has one bound spawn");
        };
        assert_eq!(plan.before, None, "no later statement names the binding");
        let program = lower_checked(checked, OverlapLowering::Off).unwrap();
        let witness = function(&program, "witness");
        let markers = witness
            .blocks()
            .iter()
            .flat_map(IrBlock::instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation: IrOperation::Call { function, .. },
                    ..
                } if program.functions()[*function as usize].name() == "marker" => Some(*result),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [marker] = markers.as_slice() else {
            panic!("the fixture calls its nonusing sibling once");
        };
        let (await_index, site, marker_index) = witness
            .blocks()
            .iter()
            .find_map(|block| {
                let instructions = block.instructions();
                let marker_index = instructions.iter().position(|instruction| {
                    matches!(instruction, IrInstruction::Define { result, .. } if result == marker)
                })?;
                let (await_index, site) =
                    instructions
                        .iter()
                        .enumerate()
                        .find_map(|(index, instruction)| match instruction {
                            IrInstruction::Define {
                                operation: IrOperation::ContextAwait { site, .. },
                                ..
                            } => Some((index, site)),
                            _ => None,
                        })?;
                Some((await_index, site, marker_index))
            })
            .expect("the join and its sibling share one IR block");
        assert!(
            marker_index < await_index,
            "the nonusing sibling must finish before the block-end await"
        );
        assert_eq!(
            site.to_string(),
            "waits at test.wf:13:3 to join the context spawned at test.wf:11:5 (implicit join at the end of this loop iteration)"
        );
    });
}

/// A program whose one guarded statement waits on `guard` over the state
/// `g` of a `Gate`, with the locals `mine`, `yes` and `shut` in scope.
fn guarded(guard: &str) -> String {
    format!(
        r#"enum Phase {{
  Open();
  Shut();
}}

struct Gate {{
  turn: u64;
  stop: u64;
  level: i32;
  ready: Bool;
  phase: Phase;
  open: Bool;
}}

fn is_ready(gate: &Gate) -> result: Bool reads(gate) repeatable {{
  return gate^.ready;
}}

fn is_not_ready(gate: &Gate) -> result: Bool reads(gate.ready) repeatable {{
  return bnot(gate^.ready);
}}

fn main() -> status: std::process::ExitStatus pure waits {{
  let no = False();
  let opened = Phase::Open();
  let start = Gate(turn: 0_u64, stop: 0_u64, level: 0_i32, ready: no, phase: opened, open: no);
  let state = shared_new::<Gate>(value: start);
  let mine = 1_u64;
  let yes = True();
  let shut = Phase::Shut();
  atomic g = &state when {guard} {{
    set g^.stop = mine;
    set g^.ready = yes;
    set g^.phase = shut;
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

/// The function whose statements a fixture asks about: `wait` where it has
/// one, and otherwise `main`.
fn waiting(program: &IrProgram) -> &IrFunction {
    program
        .functions()
        .iter()
        .find(|function| function.name() == "wait")
        .unwrap_or_else(|| function(program, "main"))
}

/// The tests every watch in `main` registers, in order.
fn watch_tests(program: &IrProgram) -> Vec<Option<IrWakeTest>> {
    waiting(program)
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction {
            IrInstruction::Define {
                operation:
                    IrOperation::SharedWatch { test, .. } | IrOperation::WatchObject { test, .. },
                ..
            } => Some(test.clone()),
            _ => None,
        })
        .collect()
}

/// The operation defining `value` in `main`.
fn definition(program: &IrProgram, value: IrValueId) -> IrOperation {
    waiting(program)
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find_map(|instruction| match instruction {
            IrInstruction::Define {
                result, operation, ..
            } if *result == value => Some(operation.clone()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("main defines {value:?}"))
}

/// What one atom compares, as the test reads: the field index of its
/// scalar, its comparison, and its operand as a field index, an integer
/// constant's bits, `Bool` false, or another value. An expected `Any`
/// stands for any operand that is not a field.
#[derive(Clone, Copy, Debug)]
enum Read {
    Field(u32),
    Bits(u64),
    False,
    Other,
    Any,
}

impl PartialEq for Read {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Any, Self::Field(_)) | (Self::Field(_), Self::Any) => false,
            (Self::Any, _) | (_, Self::Any) => true,
            (Self::Field(left), Self::Field(right)) => left == right,
            (Self::Bits(left), Self::Bits(right)) => left == right,
            (Self::False, Self::False) | (Self::Other, Self::Other) => true,
            _ => false,
        }
    }
}

fn field_index(program: &IrProgram, value: IrValueId) -> u32 {
    match definition(program, value) {
        IrOperation::ProjectAddress {
            projection: IrPlaceStep::Field { field, .. },
            ..
        } => field,
        other => panic!("an atom's scalar is a field address: {other:?}"),
    }
}

fn atoms(program: &IrProgram, test: &IrWakeTest) -> Vec<(u32, IrWakeComparison, Read)> {
    test.atoms
        .iter()
        .map(|atom| {
            let operand = match atom.operand {
                IrWakeOperand::Field(position) => {
                    Read::Field(field_index(program, test.values[position]))
                }
                IrWakeOperand::Value(position) => {
                    match definition(program, test.values[position]) {
                        IrOperation::Constant(IrConstant::Integer {
                            ty: IrType::Integer { .. },
                            bits,
                        }) => Read::Bits(bits),
                        IrOperation::Constant(IrConstant::Bool(false)) => Read::False,
                        _ => Read::Other,
                    }
                }
            };
            (
                field_index(program, test.values[atom.field]),
                atom.comparison,
                operand,
            )
        })
        .collect()
}

fn only_test(guard: &str, check: impl FnOnce(&IrProgram, Option<&IrWakeTest>)) {
    with_ir(guarded(guard).as_bytes(), |program| {
        let tests = watch_tests(program);
        assert_eq!(tests.len(), 1, "one watch for `{guard}`");
        check(program, tests[0].as_ref());
    });
}

const TURN: u32 = 0;
const STOP: u32 = 1;
const LEVEL: u32 = 2;
const READY: u32 = 3;
const PHASE: u32 = 4;
const OPEN: u32 = 5;

#[test]
fn each_kept_comparison_becomes_one_atom() {
    use IrWakeComparison::{Equal, Greater, GreaterEqual, Less, NotEqual};
    for (guard, expected) in [
        // A field against a constant.
        ("g^.turn == 3_u64", (TURN, Equal, Read::Bits(3))),
        // The constant on the left: the scalar goes left, the order mirrors.
        ("3_u64 < g^.turn", (TURN, Greater, Read::Bits(3))),
        // A signed field.
        ("g^.level >= 2_i32", (LEVEL, GreaterEqual, Read::Bits(2))),
        // A local the registration captures.
        ("g^.turn != mine", (TURN, NotEqual, Read::Any)),
        // Another field of the same object.
        ("g^.turn < g^.stop", (TURN, Less, Read::Field(STOP))),
        // A bare Bool field reads as "not false".
        ("g^.ready", (READY, NotEqual, Read::False)),
        // A Bool field compared with a Bool local.
        ("g^.ready == yes", (READY, Equal, Read::Any)),
        // A tag-only enum field compared with a variant held in a local.
        ("g^.phase != shut", (PHASE, NotEqual, Read::Any)),
    ] {
        only_test(guard, |program, test| {
            let test = test.unwrap_or_else(|| panic!("`{guard}` registers a test"));
            assert_eq!(atoms(program, test), [expected], "{guard}");
            assert_eq!(test.program, [IrWakeCode::Atom(0)], "{guard}");
        });
    }
}

#[test]
fn a_captured_local_is_read_where_the_watch_registers() {
    only_test("g^.turn == mine", |program, test| {
        let test = test.expect("a comparison with a local registers a test");
        let IrWakeOperand::Value(position) = test.atoms[0].operand else {
            panic!("a local is a captured value: {test:?}");
        };
        assert!(
            !matches!(
                definition(program, test.values[position]),
                IrOperation::ProjectAddress { .. }
            ),
            "{test:?}"
        );
    });
}

#[test]
fn every_dropped_form_registers_no_test() {
    for guard in [
        // Exclusive or keeps no atom polarity.
        "bxor(g^.ready, g^.open)",
        // A guard over locals alone reads nothing a write can change.
        "mine == 1_u64",
        "yes",
    ] {
        only_test(guard, |_, test| {
            assert!(test.is_none(), "`{guard}` registers no test: {test:?}");
        });
    }
}

#[test]
fn a_helper_returning_a_bool_field_keeps_the_inline_atom() {
    for (guard, comparison) in [
        ("g^.ready", IrWakeComparison::NotEqual),
        ("is_ready(gate: g)", IrWakeComparison::NotEqual),
        ("bnot(g^.ready)", IrWakeComparison::Equal),
        ("is_not_ready(gate: g)", IrWakeComparison::Equal),
    ] {
        only_test(guard, |program, test| {
            let test = test.expect("the returned field registers a test");
            assert_eq!(atoms(program, test), [(READY, comparison, Read::False)]);
            assert_eq!(test.program, [IrWakeCode::Atom(0)]);
        });
    }
}

/// `written` can satisfy the guard; changing `unrelated` alone cannot.
/// The helpers deliberately reuse the caller's names in different roles:
/// checked binding IDs are local to their function, so substitution must
/// resolve the caller's actual argument before entering another helper.
fn progress_guard(guard: &str) -> String {
    format!(
        r#"struct Progress {{
  written: u64;
  unrelated: u64;
}}

fn covered(progress: &Progress, target: u64) -> ready: Bool reads(progress.written) repeatable {{
  return progress^.written >= target;
}}

fn forwarded(p: u64, target: &Progress) -> ready: Bool reads(target.written) repeatable {{
  return covered(progress: target, target: p);
}}

fn scalar_covered(value: u64, limit: u64) -> ready: Bool pure repeatable {{
  return value >= limit;
}}

fn several_statements(progress: &Progress, target: u64) -> ready: Bool reads(progress.written) repeatable {{
  let observed = progress^.written >= target;
  return observed;
}}

fn recursive(value: u64) -> ready: Bool pure repeatable {{
  return recursive(value: value);
}}

fn main() -> status: std::process::ExitStatus pure waits {{
  let initial = Progress(written: 0_u64, unrelated: 0_u64);
  let state = shared_new::<Progress>(value: initial);
  let target = 7_u64;
  atomic p = &state when {guard} {{
    set p^.unrelated = 1_u64;
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

#[test]
fn helper_inline_forwarded_and_scalar_guards_keep_the_same_progress_filter() {
    for guard in [
        "p^.written >= 7_u64",
        "covered(progress: p, target: 7_u64)",
        "forwarded(p: 7_u64, target: p)",
        "scalar_covered(value: p^.written, limit: 7_u64)",
    ] {
        with_ir(progress_guard(guard).as_bytes(), |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1, "{guard}: {tests:?}");
            let test = tests[0]
                .as_ref()
                .expect("each spelling keeps the progress filter");
            // The complete filter is written >= 7, with no atom over
            // unrelated: written below 7 refuses every unrelated write,
            // and written reaching 7 admits the wake.
            assert_eq!(
                atoms(program, test),
                [(0, IrWakeComparison::GreaterEqual, Read::Bits(7))],
                "{guard}"
            );
            assert_eq!(test.program, [IrWakeCode::Atom(0)], "{guard}");
        });
    }
}

#[test]
fn forwarded_helper_captures_the_callers_local_despite_binding_name_collisions() {
    for (guard, comparison) in [
        ("p^.written >= target", IrWakeComparison::GreaterEqual),
        (
            "covered(progress: p, target: target)",
            IrWakeComparison::GreaterEqual,
        ),
        (
            "forwarded(p: target, target: p)",
            IrWakeComparison::GreaterEqual,
        ),
    ] {
        with_ir(progress_guard(guard).as_bytes(), |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1, "{guard}: {tests:?}");
            let test = tests[0]
                .as_ref()
                .expect("a local actual argument stays captured");
            assert_eq!(
                atoms(program, test),
                [(0, comparison, Read::Bits(7))],
                "{guard}"
            );
            assert_eq!(test.program, [IrWakeCode::Atom(0)], "{guard}");
            let IrWakeOperand::Value(position) = test.atoms[0].operand else {
                panic!("the caller's target is a captured value: {test:?}");
            };
            assert_eq!(
                function(program, "main").value_type(test.values[position]),
                Some(IrType::Integer {
                    signed: false,
                    width: 64,
                }),
                "the captured actual argument is the caller's scalar, not its state reference"
            );
        });
    }
}

#[test]
fn a_helper_with_local_statements_registers_the_full_guard_callback() {
    with_ir(
        progress_guard("several_statements(progress: p, target: 7_u64)").as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1, "{tests:?}");
            let test = tests[0].as_ref().expect("a full guard filter");
            let callback = test.callback.expect("statements use a callback");
            assert!(test.atoms.is_empty() && test.program.is_empty(), "{test:?}");
            assert_eq!(
                test.values.len(),
                1,
                "only the live state is captured: {test:?}"
            );
            assert!(matches!(
                function(program, "main").value_type(test.values[0]),
                Some(IrType::Address(_))
            ));
            let thunk = &program.functions()[callback as usize];
            let parameters = thunk.parameters();
            assert_eq!(
                parameters.len(),
                1,
                "the literal needs no capture: {thunk:?}"
            );
            assert!(matches!(parameters[0].1, IrType::Address(_)));
            let arguments = thunk
                .blocks()
                .iter()
                .flat_map(IrBlock::instructions)
                .find_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation:
                            IrOperation::Call {
                                function: callee,
                                arguments,
                                ..
                            },
                        ..
                    } if program.functions()[*callee as usize].name() == "several_statements" => {
                        Some(arguments)
                    }
                    _ => None,
                })
                .expect("the callback computes the source guard");
            assert_eq!(arguments.len(), 2, "state and literal target: {thunk:?}");
            assert_eq!(arguments[0], parameters[0].0);
            assert!(
                thunk.blocks().iter().flat_map(IrBlock::instructions).any(
                    |instruction| matches!(instruction,
                        IrInstruction::Define {
                            result,
                            operation: IrOperation::Constant(IrConstant::Integer { bits: 7, .. }),
                            ..
                        } if *result == arguments[1])
                ),
                "the callback defines its literal target directly: {thunk:?}"
            );
        },
    );
}

const MULTI_STATEMENT_HELPERS: &str = r#"struct Progress {
  written: u64;
  unrelated: u64;
  failure: Option<u64>;
  stopping: Bool;
}

fn reply_ready(progress: &Progress, sequence: u64) -> ready: Bool reads(progress.failure), reads(progress.written) repeatable {
  let covered = progress^.written >= sequence;
  if covered {
    return True();
  }
  match progress^.failure {
    None() => {
      return False();
    }
    Some(..) => {
      return True();
    }
  }
}

fn rebuilding_ready(progress: &Progress, sequence: u64) -> ready: Bool reads(progress.failure), reads(progress.stopping), reads(progress.written) repeatable {
  let stopping = progress^.stopping;
  if stopping {
    return True();
  }
  return reply_ready(progress: progress, sequence: sequence);
}

fn external_ready(progress: &Progress, sequence: &u64) -> ready: Bool reads(progress.written), reads(sequence) repeatable {
  let covered = progress^.written >= sequence^;
  return covered;
}

"#;

fn multi_statement_guard(guard: &str) -> String {
    format!(
        r#"{MULTI_STATEMENT_HELPERS}fn main() -> status: std::process::ExitStatus pure waits {{
  let clear = None<u64>();
  let no = False();
  let initial = Progress(written: 0_u64, unrelated: 0_u64, failure: clear, stopping: no);
  let state = shared_new::<Progress>(value: initial);
  let sequence = 19_u64;
  atomic p = &state when {guard} {{
    set p^.unrelated = 1_u64;
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

#[test]
fn full_guard_callbacks_keep_matches_nested_calls_and_the_waiters_sequence() {
    for helper in ["reply_ready", "rebuilding_ready"] {
        let guard = format!("{helper}(progress: p, sequence: sequence)");
        with_ir(multi_statement_guard(&guard).as_bytes(), |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1);
            let test = tests[0]
                .as_ref()
                .expect("multi-statement guard is filtered");
            let thunk = &program.functions()[test.callback.expect("full guard callback") as usize];
            assert!(test.atoms.is_empty() && test.program.is_empty(), "{test:?}");
            assert_eq!(test.values.len(), 2, "state and scalar sequence: {test:?}");
            assert!(
                matches!(
                    function(program, "main").value_type(test.values[0]),
                    Some(IrType::Address(_))
                ),
                "the state must be read at wake time"
            );
            assert!(
                matches!(
                    definition(program, test.values[1]),
                    IrOperation::Constant(IrConstant::Integer { bits: 19, .. })
                ),
                "capture the caller's sequence, not a helper-local binding"
            );
            let parameters = thunk.parameters();
            assert_eq!(parameters.len(), 2, "{thunk:?}");
            assert_eq!(
                parameters[1].1,
                IrType::Integer {
                    signed: false,
                    width: 64,
                }
            );
            let call = thunk
                .blocks()
                .iter()
                .flat_map(IrBlock::instructions)
                .find_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation:
                            IrOperation::Call {
                                function: callee,
                                arguments,
                                ..
                            },
                        ..
                    } if program.functions()[*callee as usize].name() == helper => Some(arguments),
                    _ => None,
                })
                .expect("callback calls the actual source guard");
            assert_eq!(call.as_slice(), [parameters[0].0, parameters[1].0]);
            assert!(
                function(program, "reply_ready").blocks().len() > 1,
                "the helper keeps its if and match control flow"
            );
            assert!(
                function(program, "rebuilding_ready")
                    .blocks()
                    .iter()
                    .flat_map(IrBlock::instructions)
                    .any(|instruction| matches!(instruction,
                        IrInstruction::Define { operation: IrOperation::Call { function: callee, .. }, .. }
                            if program.functions()[*callee as usize].name() == "reply_ready")),
                "nested calls remain ordinary checked helper calls"
            );
        });
    }
}

#[test]
fn a_guard_capturing_an_external_reference_stays_unfiltered() {
    with_ir(
        multi_statement_guard("external_ready(progress: p, sequence: &sequence)").as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1);
            assert!(
                tests[0].is_none(),
                "external references are not immutable captures: {tests:?}"
            );
        },
    );
}

/// Helpers whose bodies the callback audit must refuse, each beside the
/// `reply_ready` control of [`MULTI_STATEMENT_HELPERS`].
const REFUSED_HELPERS: &str = r#"struct Pair {
  a: u64;
  b: u64;
}

fn repeated_ready(progress: &Progress, sequence: u64) -> ready: Bool reads(progress.written) repeatable {
  let seen = progress^.written;
  let total = 0_u64;
  for (step in 0_u64..3_u64) {
    set total = total +wrap seen;
  }
  return total >= sequence;
}

fn scratch_ready(progress: &Progress, sequence: u64) -> ready: Bool reads(progress.written) repeatable {
  let scratch = slots_new::<u8, 8>();
  let room = scratch.len;
  let covered = progress^.written >= sequence;
  let empty = room == 0_u64;
  return band(covered, empty);
}

fn within_ready(progress: &Progress, limit: Pair) -> ready: Bool reads(progress.written) repeatable {
  let bound = limit.a;
  let covered = progress^.written >= bound;
  return covered;
}

"#;

/// Two guarded statements over one state: the first waits on `reply_ready`,
/// which the audit admits, the second on `refused`, with `locals` in scope.
/// Each statement registers one watch, so the pair shows that the refusal
/// comes from the second guard's own helper and not from the surrounding
/// program.
fn control_and_refused_guard(refused: &str, locals: &str) -> String {
    let locals = if locals.is_empty() {
        String::new()
    } else {
        format!("  {locals}\n")
    };
    format!(
        r#"{MULTI_STATEMENT_HELPERS}{REFUSED_HELPERS}fn main() -> status: std::process::ExitStatus pure waits {{
  let clear = None<u64>();
  let no = False();
  let initial = Progress(written: 0_u64, unrelated: 0_u64, failure: clear, stopping: no);
  let state = shared_new::<Progress>(value: initial);
  let sequence = 19_u64;
{locals}  atomic p = &state when reply_ready(progress: p, sequence: sequence) {{
    set p^.unrelated = 1_u64;
  }}
  atomic q = &state when {refused} {{
    set q^.unrelated = 2_u64;
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

fn assert_refused_beside_control(refused: &str, locals: &str, why: &str) {
    with_ir(
        control_and_refused_guard(refused, locals).as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 2, "{tests:?}");
            assert!(
                tests[0]
                    .as_ref()
                    .is_some_and(|test| test.callback.is_some()),
                "the control guard registers a callback: {tests:?}"
            );
            assert!(tests[1].is_none(), "{why}: {tests:?}");
        },
    );
}

#[test]
fn a_helper_with_a_loop_registers_no_filter() {
    assert_refused_beside_control(
        "repeated_ready(progress: q, sequence: sequence)",
        "",
        "a loop has no bounded cost under the writer's hold",
    );
}

#[test]
fn a_helper_calling_a_supplied_definition_registers_no_filter() {
    assert_refused_beside_control(
        "scratch_ready(progress: q, sequence: sequence)",
        "",
        "the audit reads no body of a definition the build supplies",
    );
}

#[test]
fn a_guard_capturing_a_struct_local_registers_no_filter() {
    assert_refused_beside_control(
        "within_ready(progress: q, limit: pair)",
        "let pair = Pair(a: 19_u64, b: 4_u64);",
        "only scalar locals are captured at registration",
    );
}

#[test]
fn a_multi_statement_guard_reads_boxed_storage_length_from_the_written_state() {
    let source = br#"struct Logged {
  pending: Box<Slots<u8>>;
  written: u64;
}

fn drained(progress: &Logged, sequence: u64) -> ready: Bool reads(progress.pending), reads(progress.written) repeatable {
  let covered = progress^.written >= sequence;
  let empty = progress^.pending.inner.len == 0_u64;
  return band(covered, empty);
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = box_slots_new::<u8>(capacity: 8_u64);
  let initial = Logged(pending: move pending, written: 0_u64);
  let state = shared_new::<Logged>(value: move initial);
  let sequence = 19_u64;
  atomic progress = &state when drained(progress: progress, sequence: sequence) {
    set progress^.written = sequence;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let tests = watch_tests(program);
        assert_eq!(tests.len(), 1);
        let test = tests[0]
            .as_ref()
            .expect("boxed storage length remains a live read");
        let thunk = &program.functions()[test.callback.expect("full helper callback") as usize];
        assert_eq!(
            test.values.len(),
            2,
            "capture only state and sequence: {test:?}"
        );
        assert!(
            thunk.blocks().iter().flat_map(IrBlock::instructions).any(
                |instruction| matches!(instruction,
                    IrInstruction::Define { operation: IrOperation::Call { function: callee, .. }, .. }
                        if program.functions()[*callee as usize].name() == "drained")
            ),
            "the filter calls the source helper: {thunk:?}"
        );
    });
}

#[test]
fn a_full_guard_reading_another_target_stays_unfiltered_for_both_objects() {
    const HELPER: &str = r#"fn differing(left: &Left, fired: Bool) -> ready: Bool reads(left.ready) repeatable {
  let unlike = bxor(left^.ready, fired);
  if unlike {
    return True();
  }
  return False();
}

"#;
    let source = two_targets("differing(left: p, fired: q^.fired)")
        .replace("fn main()", &format!("{HELPER}fn main()"));
    with_ir(source.as_bytes(), |program| {
        let tests = watch_tests(program);
        assert_eq!(tests.len(), 2);
        assert!(
            tests.iter().all(Option::is_none),
            "a wake scan has only the written object's state: {tests:?}"
        );
    });
}

#[test]
fn a_recursive_helper_stops_expansion_and_registers_no_filter() {
    with_ir(
        progress_guard("recursive(value: p^.written)").as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1, "{tests:?}");
            assert!(
                tests[0].is_none(),
                "a call cycle must weaken to no filter: {tests:?}"
            );
        },
    );
}

#[test]
fn a_helper_reference_argument_preserves_its_projected_state_path() {
    for guard in [
        "p^.progress.written >= 7_u64",
        "covered(progress: &p^.progress, target: 7_u64)",
        "forwarded(p: 7_u64, target: &p^.progress)",
    ] {
        let source = progress_guard(guard)
            .replace(
                "fn main()",
                "struct Envelope {\n  unrelated: u64;\n  progress: Progress;\n}\n\nfn main()",
            )
            .replace(
                "let state = shared_new::<Progress>(value: initial);",
                "let envelope = Envelope(unrelated: 0_u64, progress: initial);\n  let state = shared_new::<Envelope>(value: envelope);",
            );
        with_ir(source.as_bytes(), |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 1, "{guard}: {tests:?}");
            let test = tests[0]
                .as_ref()
                .expect("the projected argument keeps its filter");
            assert_eq!(
                atoms(program, test),
                [(0, IrWakeComparison::GreaterEqual, Read::Bits(7))]
            );
            assert_eq!(test.program, [IrWakeCode::Atom(0)]);
            let IrOperation::ProjectAddress { address, .. } =
                definition(program, test.values[test.atoms[0].field])
            else {
                panic!("the scalar field has a projected address: {test:?}");
            };
            assert_eq!(
                field_index(program, address),
                1,
                "the scalar is inside progress, not the envelope's unrelated field"
            );
        });
    }
}

#[test]
fn and_or_and_not_combine_atoms_and_dropped_parts_become_true() {
    use IrWakeComparison::{Equal, NotEqual};
    for (guard, expected, program) in [
        (
            "band(g^.ready, g^.open)",
            vec![
                (READY, NotEqual, Read::False),
                (OPEN, NotEqual, Read::False),
            ],
            vec![IrWakeCode::Atom(0), IrWakeCode::Atom(1), IrWakeCode::And],
        ),
        (
            "bor(g^.ready, g^.open)",
            vec![
                (READY, NotEqual, Read::False),
                (OPEN, NotEqual, Read::False),
            ],
            vec![IrWakeCode::Atom(0), IrWakeCode::Atom(1), IrWakeCode::Or],
        ),
        // A negation flips the comparison.
        (
            "bnot(g^.ready)",
            vec![(READY, Equal, Read::False)],
            vec![IrWakeCode::Atom(0)],
        ),
        // A conjunct that reads no field leaves the other.
        (
            "band(yes, g^.open)",
            vec![(OPEN, NotEqual, Read::False)],
            vec![IrWakeCode::Atom(0)],
        ),
    ] {
        only_test(guard, |ir, test| {
            let test = test.unwrap_or_else(|| panic!("`{guard}` registers a test"));
            assert_eq!(atoms(ir, test), expected, "{guard}");
            assert_eq!(test.program, program, "{guard}");
        });
    }
    // A disjunct that implies nothing makes the disjunction imply nothing.
    only_test("bor(g^.ready, yes)", |_, test| {
        assert!(test.is_none(), "{test:?}");
    });
}

/// An object beside a cancellation state, so each is its own group and
/// watched as an object of a watch of several units [SHARE-2].
fn two_targets(guard: &str) -> String {
    format!(
        r#"struct Left {{
  n: u64;
  ready: Bool;
}}

fn wait(early: Bool) -> result: unit pure waits {{
  let no = False();
  let first = Left(n: 0_u64, ready: no);
  let left = shared_new::<Left>(value: first);
  let source = std::time::cancel_source();
  let watch = std::time::cancel_watch(source: &source);
  let right = std::time::cancel_state(watch: &watch);
  atomic p = &left, q = &right when {guard} {{
    if early {{
      set p^.n = 1_u64;
    }}
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure waits {{
  let yes = True();
  wait(early: yes);
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

/// The one-atom test of each watch in `main`, by the index of the field the
/// atom reads: `ready` is field 1 of `Left`, and `fired` field 0 of a
/// cancellation state.
fn assert_each_target_tests_its_own_flag(
    program: &IrProgram,
    tests: &[Option<IrWakeTest>],
    guard: &str,
) {
    let mut fields = Vec::new();
    for test in tests {
        let test = test
            .as_ref()
            .expect("each conjunct belongs to its own object");
        let [(field, IrWakeComparison::NotEqual, Read::False)] = atoms(program, test)[..] else {
            panic!("{guard}: {test:?}");
        };
        assert_eq!(test.program, [IrWakeCode::Atom(0)]);
        fields.push(field);
    }
    fields.sort_unstable();
    assert_eq!(fields, [0, 1], "{guard}: {tests:?}");
    let states = tests
        .iter()
        .flatten()
        .map(|test| test.values[0])
        .collect::<Vec<_>>();
    assert_ne!(
        states[0], states[1],
        "{guard}: each test reads its own object's state"
    );
}

#[test]
fn each_object_of_several_gets_the_condition_on_its_own_state() {
    with_ir(
        two_targets("band(p^.ready, q^.fired)").as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 2, "{tests:?}");
            assert_each_target_tests_its_own_flag(program, &tests, "band");
        },
    );
    // A disjunction across the two objects can become true by a write to
    // either, so neither object's writes are filtered.
    with_ir(
        two_targets("bor(p^.ready, q^.fired)").as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 2, "{tests:?}");
            assert!(tests.iter().all(Option::is_none), "{tests:?}");
        },
    );
    // A comparison of one object's field with the other's is checkable on
    // neither state alone.
    with_ir(
        two_targets("bxor(p^.ready, q^.fired)").as_bytes(),
        |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 2, "{tests:?}");
            assert!(tests.iter().all(Option::is_none), "{tests:?}");
        },
    );
}

#[test]
fn helpers_over_several_targets_preserve_conjuncts_and_weaken_disjuncts() {
    const HELPERS: &str = r#"fn both(left: &Left, fired: Bool) -> ready: Bool reads(left.ready) repeatable {
  return band(left^.ready, fired);
}

fn either(left: &Left, fired: Bool) -> ready: Bool reads(left.ready) repeatable {
  return bor(left^.ready, fired);
}

fn unlike(left: &Left, fired: Bool) -> ready: Bool reads(left.ready) repeatable {
  return bxor(left^.ready, fired);
}

"#;
    for (guard, kept) in [
        ("band(p^.ready, q^.fired)", true),
        ("both(left: p, fired: q^.fired)", true),
        ("bor(p^.ready, q^.fired)", false),
        ("either(left: p, fired: q^.fired)", false),
        ("bxor(p^.ready, q^.fired)", false),
        ("unlike(left: p, fired: q^.fired)", false),
    ] {
        let source = two_targets(guard).replace("fn main()", &format!("{HELPERS}fn main()"));
        with_ir(source.as_bytes(), |program| {
            let tests = watch_tests(program);
            assert_eq!(tests.len(), 2, "{guard}: {tests:?}");
            if kept {
                assert_each_target_tests_its_own_flag(program, &tests, guard);
            } else {
                assert!(
                    tests.iter().all(Option::is_none),
                    "a write to either target may satisfy {guard}: {tests:?}"
                );
            }
        });
    }
}

/// The write flag of every object release in `main`.
fn unlock_flags(program: &IrProgram) -> Vec<bool> {
    waiting(program)
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction {
            IrInstruction::Define {
                operation: IrOperation::SharedUnlock { wrote, .. },
                ..
            } => Some(*wrote),
            _ => None,
        })
        .collect()
}

#[test]
fn a_release_passes_whether_the_statement_may_have_written() {
    let source = br#"struct Gate {
  turn: u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let start = Gate(turn: 0_u64);
  let state = shared_new::<Gate>(value: start);
  let seen = 0_u64;
  atomic g = &state {
    set seen = g^.turn;
  }
  atomic g = &state {
    set g^.turn = seen;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        assert_eq!(unlock_flags(program), [false, true]);
    });
    // A false guard over two objects releases both unwritten although the
    // block writes one; leaving the block releases the written one as
    // written and the read one as unwritten: one written release of four.
    with_ir(
        two_targets("band(p^.ready, q^.fired)").as_bytes(),
        |program| {
            let mut flags = unlock_flags(program);
            flags.sort_unstable();
            assert_eq!(flags, [false, false, false, true]);
        },
    );
}

#[test]
fn a_write_through_a_called_helper_releases_written() {
    // The block writes the target only inside `advance`, whose row declares
    // the write, and reads it only inside `peek`: the first release passes
    // that it may have written, so it wakes watchers, and the second that
    // it wrote nothing.
    let source = br#"struct Gate {
  turn: u64;
}

fn advance(gate: &Gate) -> result: unit writes(gate) {
  set gate^.turn = 1_u64;
  return unit;
}

fn peek(gate: &Gate) -> result: u64 reads(gate) {
  return gate^.turn;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let start = Gate(turn: 0_u64);
  let state = shared_new::<Gate>(value: start);
  let seen = 0_u64;
  atomic g = &state {
    advance(gate: g);
  }
  atomic g = &state {
    set seen = peek(gate: g);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        assert_eq!(unlock_flags(program), [true, false]);
    });
}

/// The write flag of every release of a map's entry or hold in `name`.
fn map_release_flags(program: &IrProgram, name: &str) -> Vec<bool> {
    let mut flags = function(program, name)
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction {
            IrInstruction::Define {
                operation:
                    IrOperation::TableUnlockEntry { wrote, .. }
                    | IrOperation::TableHoldRelease { wrote, .. },
                ..
            } => Some(*wrote),
            _ => None,
        })
        .collect::<Vec<_>>();
    flags.sort_unstable();
    flags
}

#[test]
fn a_maps_release_passes_whether_the_statement_may_have_written() {
    // The runtime learns nothing of a write below an entry it only looked
    // up, and a guarded read holds its entry as a write does, so the release
    // says which it was. A false guard's release is unwritten.
    let source = br#"const names: Array<u8, 1> =[97_u8];

fn holds(map: &ConcurrentHashMap<u64>, key: &[u8]) -> result: Bool reads(map), reads(key) repeatable {
  match map^[key] {
    Some(value: found) => {
      return found^ == 1_u64;
    }
    None() => {
      return False();
    }
  }
}

fn full(slot: &Option<u64>) -> result: Bool reads(slot) repeatable {
  match slot^ {
    Some(value: found) => {
      return found^ == 1_u64;
    }
    None() => {
      return False();
    }
  }
}

fn raise(map: &ConcurrentHashMap<u64>, key: &[u8]) -> result: unit reads(key), writes(map) {
  match map^[key] {
    Some(value: v) => {
      set v^ = 2_u64;
    }
    None() => {
    }
  }
  return unit;
}

fn reads_whole(map: Shared<ConcurrentHashMap<u64>>) -> result: Bool pure waits {
  let key = &names[0_u64..1_u64];
  let seen = False();
  atomic t = &map {
    set seen = holds(map: t, key: key);
  }
  return seen;
}

fn writes_below(map: Shared<ConcurrentHashMap<u64>>) -> result: unit pure waits {
  let key = &names[0_u64..1_u64];
  atomic t = &map {
    match t^[key] {
      Some(value: v) => {
        set v^ = 2_u64;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn writes_in_a_callee(map: Shared<ConcurrentHashMap<u64>>) -> result: unit pure waits {
  let key = &names[0_u64..1_u64];
  atomic t = &map {
    raise(map: t, key: key);
  }
  return unit;
}

fn guarded_write(map: Shared<ConcurrentHashMap<u64>>) -> result: unit pure waits {
  let key = &names[0_u64..1_u64];
  atomic t = &map when holds(map: t, key: key) {
    raise(map: t, key: key);
  }
  return unit;
}

fn guarded_entry_read(map: Shared<ConcurrentHashMap<u64>>) -> result: Bool pure waits {
  let key = &names[0_u64..1_u64];
  let seen = False();
  atomic t = &map when full(slot: &t^[key]) {
    set seen = full(slot: &t^[key]);
  }
  return seen;
}

fn guarded_entry_write(map: Shared<ConcurrentHashMap<u64>>) -> result: unit pure waits {
  let key = &names[0_u64..1_u64];
  atomic t = &map when full(slot: &t^[key]) {
    set t^[key] = None<u64>();
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let map_map = map_new::<u64>(capacity: 1_u64);
  let map = shared_new::<ConcurrentHashMap<u64>>(value: move map_map);
  let first = shared_share::<ConcurrentHashMap<u64>>(shared: &map);
  let second = shared_share::<ConcurrentHashMap<u64>>(shared: &map);
  let third = shared_share::<ConcurrentHashMap<u64>>(shared: &map);
  let fourth = shared_share::<ConcurrentHashMap<u64>>(shared: &map);
  let fifth = shared_share::<ConcurrentHashMap<u64>>(shared: &map);
  let whole = reads_whole(map: move first);
  writes_below(map: move second);
  writes_in_a_callee(map: move third);
  guarded_write(map: move fourth);
  let single = guarded_entry_read(map: move fifth);
  guarded_entry_write(map: move map);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let flags = |name| map_release_flags(program, name);
        assert_eq!(flags("reads_whole"), [false]);
        assert_eq!(flags("writes_below"), [true]);
        assert_eq!(flags("writes_in_a_callee"), [true]);
        assert_eq!(flags("guarded_write"), [false, true]);
        assert_eq!(flags("guarded_entry_read"), [false, false]);
        assert_eq!(flags("guarded_entry_write"), [false, true]);
    });
}
