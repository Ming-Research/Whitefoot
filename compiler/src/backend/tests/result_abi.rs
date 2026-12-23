//! The callable result ABI (compiler/src/backend/abi.rs). A stored aggregate
//! whose scalar leaves fit the return registers returns as its first-class
//! value, and a larger one returns through the caller's destination. A
//! register-returned definition is a public entry over its internal
//! destination-form body.
//!
//! The classification is checked against the leaves of the LLVM types the
//! module actually emits, counted here from the module text, so a
//! representation change that the classifier misses fails these tests
//! instead of silently sending a result through a hidden pointer or, for a
//! third floating leaf on x86-64, through the x87 stack.

use super::system::with_ir;
use super::{compile, compile_and_run, emitted_body, emitted_function};
use crate::backend::abi::{FunctionAbi, ResultAbi};
use crate::backend::emitter::llvm_type;
use crate::{IrProgram, ORDINARY_VALUES_LLVM};

/// Both sides of the x86-64 budget of three integer-class words and two
/// floating leaves, which every admitted target meets. `Four` is 16 bytes
/// and still exceeds it; `Mixed` is 40 bytes and fits it.
const BUDGET_SIDES: &[u8] = br#"struct Three {
  a: u32;
  b: u32;
  c: u32;
}

struct Four {
  a: u32;
  b: u32;
  c: u32;
  d: u32;
}

struct Floats {
  x: f64;
  y: f64;
}

struct MoreFloats {
  x: f64;
  y: f64;
  z: f64;
}

struct Mixed {
  a: u64;
  b: u64;
  c: u64;
  x: f64;
  y: f64;
}

fn three(seed: u32) -> result: Three pure {
  let b = seed +wrap 1_u32;
  let c = seed +wrap 2_u32;
  return Three(a: seed, b: b, c: c);
}

fn four(seed: u32) -> result: Four pure {
  let b = seed +wrap 1_u32;
  let c = seed +wrap 2_u32;
  let d = seed +wrap 3_u32;
  return Four(a: seed, b: b, c: c, d: d);
}

fn floats(x: f64) -> result: Floats pure {
  let y = fadd.strict(x, 1.0_f64);
  return Floats(x: x, y: y);
}

fn more_floats(x: f64) -> result: MoreFloats pure {
  let y = fadd.strict(x, 1.0_f64);
  let z = fadd.strict(x, 2.0_f64);
  return MoreFloats(x: x, y: y, z: z);
}

fn mixed(seed: u64, x: f64) -> result: Mixed pure {
  let b = seed +wrap 1_u64;
  let c = seed +wrap 2_u64;
  let y = fadd.strict(x, 1.0_f64);
  return Mixed(a: seed, b: b, c: c, x: x, y: y);
}

fn found(key: u64) -> result: Option<u64> pure {
  if key == 0_u64 {
    return None<u64>();
  }
  return Some<u64>(value: key);
}

fn sum(a: u32, b: u32) -> result: Result<u32, Overflow> pure {
  return a +checked b;
}

fn wide_result(value: u64) -> result: Result<u64, u64> pure {
  if value == 0_u64 {
    return Err<u64, u64>(error: 9000000000000000000_u64);
  }
  return Ok<u64, u64>(value: value);
}

fn tiny_result(value: u8) -> result: Result<u8, u8> pure {
  if value == 0_u8 {
    return Err<u8, u8>(error: 239_u8);
  }
  return Ok<u8, u8>(value: value);
}

fn empty_result(value: u8) -> result: Result<unit, unit> pure {
  if value == 0_u8 {
    return Err<unit, unit>(error: unit);
  }
  return Ok<unit, unit>(value: unit);
}

fn bytes(value: u8) -> result: Array<u8, 16> pure {
  return array_filled::<u8, 16>(value: value);
}

fn main() -> status: std::process::ExitStatus pure {
  let small = three(seed: 5_u32);
  if small.a != 5_u32 {
    return std::process::exit_status(code: 1_u8);
  }
  if small.c != 7_u32 {
    return std::process::exit_status(code: 2_u8);
  }
  let large = four(seed: 9_u32);
  if large.a != 9_u32 {
    return std::process::exit_status(code: 3_u8);
  }
  if large.d != 12_u32 {
    return std::process::exit_status(code: 4_u8);
  }
  let pair = floats(x: 1.5_f64);
  if fne(pair.x, 1.5_f64) {
    return std::process::exit_status(code: 5_u8);
  }
  if fne(pair.y, 2.5_f64) {
    return std::process::exit_status(code: 6_u8);
  }
  let triple = more_floats(x: 4.0_f64);
  if fne(triple.z, 6.0_f64) {
    return std::process::exit_status(code: 7_u8);
  }
  let blend = mixed(seed: 40_u64, x: 0.25_f64);
  if blend.a != 40_u64 {
    return std::process::exit_status(code: 8_u8);
  }
  if blend.c != 42_u64 {
    return std::process::exit_status(code: 9_u8);
  }
  if fne(blend.x, 0.25_f64) {
    return std::process::exit_status(code: 10_u8);
  }
  if fne(blend.y, 1.25_f64) {
    return std::process::exit_status(code: 11_u8);
  }
  match found(key: 17_u64) {
    Some(value: present) => {
      if present != 17_u64 {
        return std::process::exit_status(code: 12_u8);
      }
    }
    None() => {
      return std::process::exit_status(code: 13_u8);
    }
  }
  match found(key: 0_u64) {
    Some(value: unexpected) => {
      return std::process::exit_status(code: 14_u8);
    }
    None() => {
    }
  }
  match sum(a: 4000000000_u32, b: 300000000_u32) {
    Ok(value: wrapped) => {
      return std::process::exit_status(code: 15_u8);
    }
    Err(error: overflow) => {
    }
  }
  match sum(a: 7_u32, b: 8_u32) {
    Ok(value: total) => {
      if total != 15_u32 {
        return std::process::exit_status(code: 16_u8);
      }
    }
    Err(error: overflow) => {
      return std::process::exit_status(code: 17_u8);
    }
  }
  match wide_result(value: 18446744073709551615_u64) {
    Ok(value: wide) => {
      if wide != 18446744073709551615_u64 {
        return std::process::exit_status(code: 19_u8);
      }
    }
    Err(error: wide_error) => {
      return std::process::exit_status(code: 20_u8);
    }
  }
  match wide_result(value: 0_u64) {
    Ok(value: wide) => {
      return std::process::exit_status(code: 21_u8);
    }
    Err(error: wide_error) => {
      if wide_error != 9000000000000000000_u64 {
        return std::process::exit_status(code: 22_u8);
      }
    }
  }
  match tiny_result(value: 251_u8) {
    Ok(value: tiny) => {
      if tiny != 251_u8 {
        return std::process::exit_status(code: 23_u8);
      }
    }
    Err(error: tiny_error) => {
      return std::process::exit_status(code: 24_u8);
    }
  }
  match tiny_result(value: 0_u8) {
    Ok(value: tiny) => {
      return std::process::exit_status(code: 25_u8);
    }
    Err(error: tiny_error) => {
      if tiny_error != 239_u8 {
        return std::process::exit_status(code: 26_u8);
      }
    }
  }
  match empty_result(value: 1_u8) {
    Ok(value: nothing) => {
    }
    Err(error: nothing) => {
      return std::process::exit_status(code: 27_u8);
    }
  }
  match empty_result(value: 0_u8) {
    Ok(value: nothing) => {
      return std::process::exit_status(code: 28_u8);
    }
    Err(error: nothing) => {
    }
  }
  let filled = bytes(value: 3_u8);
  if filled[15_u64] != 3_u8 {
    return std::process::exit_status(code: 18_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn stored_results_return_in_registers_exactly_when_their_leaves_fit() {
    let expected = [
        ("three", true),
        ("four", false),
        ("floats", true),
        ("more_floats", false),
        ("mixed", true),
        ("found", true),
        ("sum", true),
        ("wide_result", true),
        ("tiny_result", true),
        ("empty_result", true),
        ("bytes", false),
        ("main", false),
    ];
    with_ir(BUDGET_SIDES, |program| {
        let module = crate::emit_llvm(program)
            .expect("both result forms emit")
            .into_string();
        assert_classification_matches_emitted_leaves(program, &module);
        let main = emitted_function(&module, "main");
        for (name, registers) in expected {
            let function = program
                .functions()
                .iter()
                .find(|function| function.name() == name)
                .expect("fixture function");
            let result = FunctionAbi::build(program, function)
                .expect("callable ABI")
                .result();
            let entry = emitted_function(&module, name);
            let body_symbol = format!("@wf_{name}.body(");
            if !registers {
                assert!(matches!(result, ResultAbi::Destination(_)), "{name}");
                assert!(
                    entry.starts_with(&format!("define void @wf_{name}(ptr %wf.result")),
                    "{entry}"
                );
                assert!(!module.contains(&body_symbol), "{name}");
                continue;
            }
            assert!(matches!(result, ResultAbi::StoredValue(_)), "{name}");
            let ty = llvm_type(program, result.ty()).expect("result type");
            assert!(
                entry.starts_with(&format!("define {ty} @wf_{name}(")),
                "{entry}"
            );
            let header = entry.lines().next().expect("definition header");
            assert!(!header.contains("%wf.result"), "{header}");
            // The entry gives its body one slot, calls it, and returns the
            // value the body constructed there.
            assert!(entry.contains("  %wf.result = "), "{entry}");
            assert!(
                entry.contains(&format!("  call void {body_symbol}ptr %wf.result")),
                "{entry}"
            );
            assert!(
                entry.ends_with(&format!(
                    "\n  %wf.returned = load {ty}, ptr %wf.result\n  ret {ty} %wf.returned\n}}\n"
                )),
                "{entry}"
            );
            assert_eq!(entry.matches("\n  ret ").count(), 1, "{entry}");
            // The body is the destination-form definition, internal and
            // called only by its entry, so the host simplifies it on its
            // own before it inlines it there. Nothing marks it always-inline.
            let body = emitted_body(&module, name);
            assert!(
                body.starts_with(&format!(
                    "define internal void @wf_{name}.body(ptr %wf.result"
                )),
                "{body}"
            );
            assert!(
                body.lines()
                    .filter(|line| line.starts_with("  ret "))
                    .all(|line| line == "  ret void"),
                "{body}"
            );
            assert_eq!(module.matches(&body_symbol).count(), 2, "{name}");
            assert!(
                main.contains(&format!(" = call {ty} @wf_{name}(")),
                "{name}: {main}"
            );
        }
        // The selected tag width changes bytes, not the three-leaf budget.
        // These expectations come from ordinary aligned declaration-order
        // products: [i8, u64, u64] is 24 bytes; three bytes are 3 bytes.
        for (name, fields, size, align) in [
            ("wide_result", "{ i8, i64, i64 }", 24, 8),
            ("tiny_result", "{ i8, i8, i8 }", 3, 1),
            ("empty_result", "{ i8, i8, i8 }", 3, 1),
        ] {
            let function = program
                .functions()
                .iter()
                .find(|function| function.name() == name)
                .expect("narrow result fixture");
            let ty = function.result();
            assert_eq!(
                expanded(&module, &llvm_type(program, ty).expect("result type")),
                fields
            );
            let layout = crate::target::validate_static_storage(
                crate::target::TargetLayout::host().expect("supported test target"),
                program,
                &crate::target::TargetStorageType::source(ty),
            )
            .expect("qualified narrow result");
            assert_eq!((layout.size(), layout.align()), (size, align), "{name}");
        }
        assert!(!module.contains("alwaysinline"), "{module}");
    });
}

/// The values themselves cross call boundaries that host optimization may
/// not remove, on both sides of the budget and for both register classes.
#[test]
fn results_on_both_sides_of_the_budget_cross_retained_calls() {
    let module = super::owned_places::retain_calls(&compile(BUDGET_SIDES));
    let output = compile_and_run(&module);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

/// Signaling NaNs with distinct payloads, each checked bit for bit after it
/// crosses a call. `Pair` returns its two floating leaves in registers from
/// its entry; `Triple` keeps its destination. On x86-64 a third floating leaf
/// would return through the x87 stack, whose load quiets a signaling NaN.
const NAN_PAYLOADS: &[u8] = br#"struct Pair {
  x: f64;
  y: f64;
}

struct Triple {
  x: f64;
  y: f64;
  z: f64;
}

fn pair(x_bits: u64, y_bits: u64) -> result: Pair pure {
  let x = reinterpret::<u64, f64>(x_bits);
  let y = reinterpret::<u64, f64>(y_bits);
  return Pair(x: x, y: y);
}

fn triple(x_bits: u64, y_bits: u64, z_bits: u64) -> result: Triple pure {
  let x = reinterpret::<u64, f64>(x_bits);
  let y = reinterpret::<u64, f64>(y_bits);
  let z = reinterpret::<u64, f64>(z_bits);
  return Triple(x: x, y: y, z: z);
}

fn main() -> status: std::process::ExitStatus pure {
  let two = pair(x_bits: 9218868437227405313_u64, y_bits: 18442240474082181122_u64);
  let two_x = reinterpret::<f64, u64>(two.x);
  if two_x != 9218868437227405313_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  let two_y = reinterpret::<f64, u64>(two.y);
  if two_y != 18442240474082181122_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  let three = triple(x_bits: 9218868437227405315_u64, y_bits: 18442240474082181124_u64, z_bits: 9218868437227405317_u64);
  let three_x = reinterpret::<f64, u64>(three.x);
  if three_x != 9218868437227405315_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  let three_y = reinterpret::<f64, u64>(three.y);
  if three_y != 18442240474082181124_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  let three_z = reinterpret::<f64, u64>(three.z);
  if three_z != 9218868437227405317_u64 {
    return std::process::exit_status(code: 5_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// A signaling NaN keeps every payload bit, `0x7ff0000000000001` and the
/// others above, through a register-returned result's entry and body and
/// through a destination, across calls host optimization may not remove.
/// The exit code names the first leaf whose bits changed. Admitting a third
/// floating leaf to the register budget would send `Triple` through the x87
/// stack on x86-64 and quiet its `z`.
#[test]
fn signaling_nan_payloads_cross_both_result_forms_unchanged() {
    let module = compile(NAN_PAYLOADS);
    let output = compile_and_run(&super::owned_places::retain_calls(&module));
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    // The payloads crossed both forms: `Pair`'s entry returns the value its
    // body constructed, and `Triple` returns through its destination.
    let pair = emitted_function(&module, "pair");
    assert!(pair.starts_with("define %wf.t."), "{pair}");
    assert!(
        pair.contains("  call void @wf_pair.body(ptr %wf.result, "),
        "{pair}"
    );
    let triple = emitted_function(&module, "triple");
    assert!(
        triple.starts_with("define void @wf_triple(ptr %wf.result, "),
        "{triple}"
    );
}

/// A linked definition shares its declaration's callable ABI, so every
/// linked implementation of a result returned in registers must return the
/// same first-class value, one register per leaf, whatever its C body writes.
/// The program names `std::process`, whose interface reaches `std::io`,
/// `std::text` and `std::fs`, and aliases a `std::net` type, so every host
/// module's declarations are checked.
#[test]
fn linked_definitions_return_their_declared_register_results() {
    with_ir(
        b"alias SocketAddress = std::net::SocketAddress;\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        |program| {
            let module = crate::emit_llvm(program)
                .expect("prelude declarations emit")
                .into_string();
            assert_classification_matches_emitted_leaves(program, &module);
            let mut linked = Vec::new();
            let mut waiting = Vec::new();
            for function in program.functions() {
                let result = FunctionAbi::build(program, function)
                    .expect("callable ABI")
                    .result();
                if !function.blocks().is_empty() || !matches!(result, ResultAbi::StoredValue(_)) {
                    continue;
                }
                if function.waits() {
                    // A waiting host entry constructs its result through a
                    // destination whatever its ordinary ABI, so its linked
                    // start and finish both take the result pointer first.
                    for part in ["start", "finish"] {
                        let symbol = format!(" @wf_{}.{part}(ptr %result, ", function.name());
                        assert!(
                            ORDINARY_VALUES_LLVM
                                .lines()
                                .any(|line| line.starts_with("define ") && line.contains(&symbol)),
                            "{} has no {part} definition taking its result pointer",
                            function.name()
                        );
                    }
                    waiting.push(function.name().to_owned());
                    continue;
                }
                let declared = llvm_type(program, result.ty()).expect("result type");
                let symbol = format!(" @wf_{}(", function.name());
                let definition = ORDINARY_VALUES_LLVM
                    .lines()
                    .find_map(|line| {
                        line.strip_prefix("define ")
                            .and_then(|header| header.split_once(&symbol))
                            .map(|(ty, _)| ty)
                    })
                    .unwrap_or_else(|| {
                        panic!(
                            "{} returns in registers but has no LLVM definition",
                            function.name()
                        )
                    });
                assert_eq!(
                    expanded(&module, &declared),
                    expanded(ORDINARY_VALUES_LLVM, definition),
                    "{}",
                    function.name()
                );
                linked.push(function.name().to_owned());
            }
            // The two Instant producers, the four cancellation constructors, whose
            // results are one-field structs over a shared handle [PRE-2],
            // `Result<u64, Utf8Error>`, the local offset's `Option<i64>` and
            // the resident reading's `Option<u64>` fit the register-result
            // budget.
            assert_eq!(
                linked,
                [
                    "std.time.now",
                    "std.time.instant_after",
                    "std.time.local_offset_seconds",
                    "std.time.cancel_source",
                    "std.time.cancel_share",
                    "std.time.cancel_watch",
                    "std.time.cancel_never",
                    "std.text.host_utf8_len",
                    "std.process.resident_bytes",
                ]
            );
            // `sleep_until`'s `Result<unit, unit>` fits the budget too, and
            // reaches its caller only through the waiting entry's destination.
            assert_eq!(waiting, ["std.time.sleep_until"]);
        },
    );
}

/// The linked bodies that can meet their result's storage at a by-value
/// input: each returns a stored aggregate through memory, a waiting one
/// through its entry's destination, and takes by value an aggregate of the
/// result's type or of a field of a struct result. `ordinary_values.h` has
/// such a body read its inputs before it writes; a name added here needs a
/// probe that calls it with one address for both.
#[test]
fn no_linked_body_takes_an_input_its_result_may_overlay() {
    with_ir(
        b"alias SocketAddress = std::net::SocketAddress;\nalias Reserve = std::snapshot::Reserve;\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        |program| {
            let mut linked = 0;
            let mut overlaid = Vec::new();
            for function in program.functions() {
                let result = FunctionAbi::build(program, function)
                    .expect("callable ABI")
                    .result();
                let through_memory = result.uses_destination()
                    || matches!(result, ResultAbi::StoredValue(_)) && function.waits();
                if !function.blocks().is_empty() || !through_memory {
                    continue;
                }
                linked += 1;
                if overlays_an_input(program, function) {
                    overlaid.push(function.name());
                }
            }
            assert!(linked > 20, "the host modules' bodies are linked: {linked}");
            assert_eq!(overlaid, Vec::<&str>::new());
        },
    );
}

/// The judgment above finds an input of the result's own type and one of a
/// field of it, and passes a reference and an unrelated type.
#[test]
fn the_overlay_judgment_reads_the_results_type_and_its_fields() {
    with_ir(LINKED_ROTATION.as_bytes(), |program| {
        for (name, expected) in [
            ("rotate", true),
            ("paired", true),
            ("copied", false),
            ("counted", false),
        ] {
            let function = program
                .functions()
                .iter()
                .find(|function| function.name() == name)
                .expect("overlay fixture");
            assert_eq!(overlays_an_input(program, function), expected, "{name}");
        }
    });
}

fn overlays_an_input(program: &IrProgram, function: &crate::IrFunction) -> bool {
    let result = function.result();
    let mut places = vec![result];
    if let crate::IrType::Nominal(id) = result
        && let crate::IrNominalKind::Struct { fields } =
            program.nominal(id).expect("result nominal").kind()
    {
        places.extend(fields.iter().map(|field| field.ty()));
    }
    function.parameters().iter().any(|(_, ty)| {
        places.contains(ty)
            && crate::backend::storage::is_stored_aggregate(program, *ty).expect("parameter type")
    })
}

const LINKED_ROTATION: &str = r#"struct Wide {
  a: u64;
  b: u64;
  c: u64;
  d: u64;
}

struct Pair {
  wide: Wide;
  count: u64;
}

fn rotate(value: Wide) -> result: Wide pure {
  return Wide(a: value.b, b: value.c, c: value.d, d: value.a);
}

fn paired(value: Wide) -> result: Pair pure {
  return Pair(wide: value, count: 1_u64);
}

fn copied(value: &Wide) -> result: Wide reads(value) {
  return value^;
}

fn counted(value: Pair) -> result: Wide pure {
  return value.wide;
}

fn main() -> status: std::process::ExitStatus pure {
  let start = Wide(a: 1_u64, b: 2_u64, c: 3_u64, d: 4_u64);
  let once = rotate(value: start);
  let twice = rotate(value: once);
  if twice.a != 3_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if twice.b != 4_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if twice.c != 1_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  if twice.d != 2_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// A linked C body called with one address for its by-value input and its
/// result gives the right fields when it reads before it writes, as
/// `ordinary_values.h` requires, and a wrong one when it does not. The C body
/// stands in for `rotate`, whose emitted definition is removed.
#[test]
fn a_linked_body_reads_an_input_that_shares_its_results_storage() {
    use super::BoundedOutput;
    let module = compile(LINKED_ROTATION.as_bytes());
    let main = emitted_body(&module, "main");
    let overlaid = main
        .lines()
        .filter_map(|line| line.split_once("call void @wf_rotate(")?.1.split_once(')'))
        .any(|(arguments, _)| {
            let addresses: Vec<_> = arguments
                .split(',')
                .filter_map(|argument| argument.split_whitespace().next_back())
                .collect();
            matches!(addresses[..], [result, value] if result == value)
        });
    assert!(overlaid, "one call shares its input's storage:\n{main}");
    let linked = module.replacen(
        emitted_function(&module, "rotate"),
        "declare void @wf_rotate(ptr, ptr)\n\n",
        1,
    );
    for (body, right) in [
        (
            "wide input = *value; for (int i = 0; i < 4; i++) result->word[i] = input.word[(i + 1) % 4];",
            true,
        ),
        // `word[0]` is written before `word[3]` reads it.
        (
            "for (int i = 0; i < 4; i++) result->word[i] = value->word[(i + 1) % 4];",
            false,
        ),
    ] {
        let host = format!(
            "#include <stdint.h>\ntypedef struct {{ uint64_t word[4]; }} wide;\nvoid wf_rotate(wide *result, const wide *value) {{ {body} }}\n"
        );
        let directory = super::test_directory();
        let executable =
            super::build_linked_executable_with_library_defines(&linked, Some(&host), &[], &[], &directory);
        let output = std::process::Command::new(executable)
            .bounded_output()
            .expect("run the linked rotation");
        let code = output.status.code().expect("the rotation exits");
        assert_eq!(code == 0, right, "{output:?}");
        std::fs::remove_dir_all(directory).expect("remove the linked rotation");
    }
}

/// Every stored result is by value exactly when the leaves of the type the
/// module emits for it fit three integer-class words and two floating
/// leaves. The count is taken from the text, not from the classifier.
fn assert_classification_matches_emitted_leaves(program: &IrProgram, module: &str) {
    for function in program.functions() {
        let result = FunctionAbi::build(program, function)
            .expect("callable ABI")
            .result();
        if matches!(result, ResultAbi::Value(_)) {
            continue;
        }
        let ty = llvm_type(program, result.ty()).expect("result type");
        let (integer_words, floating) = leaves(&expanded(module, &ty));
        assert_eq!(
            matches!(result, ResultAbi::StoredValue(_)),
            integer_words <= 3 && floating <= 2,
            "{}: {ty} has {integer_words} integer words and {floating} floating leaves",
            function.name()
        );
    }
}

/// One LLVM type with every named type replaced by its body.
fn expanded(module: &str, ty: &str) -> String {
    let ty = ty.trim();
    if let Some(body) = module.lines().find_map(|line| {
        line.strip_prefix(ty)
            .and_then(|rest| rest.strip_prefix(" = type "))
    }) {
        return expanded(module, body);
    }
    if let Some(inner) = ty.strip_prefix('{').and_then(|rest| rest.strip_suffix('}')) {
        let fields: Vec<_> = top_level_fields(inner)
            .into_iter()
            .map(|field| expanded(module, field))
            .collect();
        return if fields.is_empty() {
            "{}".to_owned()
        } else {
            format!("{{ {} }}", fields.join(", "))
        };
    }
    if let Some(inner) = ty.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
        let (count, element) = inner.split_once(" x ").expect("array type");
        return format!("[{count} x {}]", expanded(module, element));
    }
    ty.to_owned()
}

/// Integer-class words and floating leaves of one expanded type, as LLVM's
/// return lowering assigns them: one register per scalar, two for `i128`.
fn leaves(ty: &str) -> (u64, u64) {
    let ty = ty.trim();
    if let Some(inner) = ty.strip_prefix('{').and_then(|rest| rest.strip_suffix('}')) {
        return top_level_fields(inner)
            .into_iter()
            .map(leaves)
            .fold((0, 0), |(words, floats), (more_words, more_floats)| {
                (words + more_words, floats + more_floats)
            });
    }
    if let Some(inner) = ty.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
        let (count, element) = inner.split_once(" x ").expect("array type");
        let count: u64 = count.parse().expect("array length");
        let (words, floats) = leaves(element);
        return (words * count, floats * count);
    }
    match ty {
        "i1" | "i8" | "i16" | "i32" | "i64" | "ptr" => (1, 0),
        "i128" => (2, 0),
        "float" | "double" => (0, 1),
        other => panic!("unexpected emitted scalar {other}"),
    }
}

fn top_level_fields(inner: &str) -> Vec<&str> {
    let mut fields = Vec::new();
    let mut depth = 0_u32;
    let mut start = 0;
    for (index, character) in inner.char_indices() {
        match character {
            '{' | '[' => depth += 1,
            '}' | ']' => depth -= 1,
            ',' if depth == 0 => {
                fields.push(inner[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    let last = inner[start..].trim();
    if !last.is_empty() {
        fields.push(last);
    }
    fields
}
