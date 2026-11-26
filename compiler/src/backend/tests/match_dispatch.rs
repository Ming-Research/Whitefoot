//! compiler/match-dispatch-lowering: a loop whose header ends in a `match`
//! is emitted as one function per arm, chained by guaranteed tail calls.

use super::{compile_and_run, emit, emitted_body};

/// A four-instruction interpreter written as a `loop` whose body is one
/// `match`, each looping arm ending in `continue`:
/// `Add 3; Dec; Jnz 0; Halt` with a count of 1000 returns 3000. `RESULT`
/// is the result type and `DONE(x)` constructs it from the accumulator.
const INTERPRETER: &str = r#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Add(k: u64);
  Dec();
  Jnz(t: u64);
  Halt();
}

enum Outcome {
  Done(value: u64);
  Failed();
}

fn run(code: &Box<Slots<Op>>, start: u64, seed: u64, steps: u64) -> r: RESULT reads(code) contract {
  requires start < code^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  let acc = seed;
  let count = steps;
  loop (
    invariant code_bound: pc < n
  ) {
    match code^.inner[pc] {
      Add(k: kv) => {
        let next = pc + 1_u64;
        let sum = acc +wrap kv^;
        if next < n {
          set pc = next;
          set acc = sum;
          continue;
        }
        return FAILED;
      }
      Dec() => {
        let next = pc + 1_u64;
        let left = count -wrap 1_u64;
        if next < n {
          set pc = next;
          set count = left;
          continue;
        }
        return FAILED;
      }
      Jnz(t: tv) => {
        let next = pc + 1_u64;
        if count != 0_u64 {
          set next = tv^;
        }
        if next < n {
          set pc = next;
          continue;
        }
        return FAILED;
      }
      Halt() => {
        let done = DONE;
        return done;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 4_u64);
  let c0 = Op::Add(k: 3_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Dec();
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Jnz(t: 0_u64);
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Halt();
  let p3 = push(code: &code, op: c3);
  if code.inner.len > 0_u64 {
    let r = run(code: &code, start: 0_u64, seed: 0_u64, steps: 1000_u64);
    CHECK
  }
  return exit_status(code: 2_u8);
}
"#;

fn scalar_interpreter() -> String {
    INTERPRETER
        .replace("RESULT", "u64")
        .replace("FAILED", "0_u64")
        .replace("DONE", "acc")
        .replace(
            "CHECK",
            "if r == 3000_u64 {\n      return exit_status(code: 0_u8);\n    }\n    return exit_status(code: 1_u8);",
        )
}

fn enum_interpreter() -> String {
    INTERPRETER
        .replace("RESULT", "Outcome")
        .replace("FAILED", "Outcome::Failed()")
        .replace("DONE", "Outcome::Done(value: acc)")
        .replace(
            "CHECK",
            "match r {\n      Done(value: v) => {\n        if v == 3000_u64 {\n          return exit_status(code: 0_u8);\n        }\n        return exit_status(code: 1_u8);\n      }\n      Failed() => {\n        return exit_status(code: 3_u8);\n      }\n    }",
        )
}

fn definition<'module>(module: &'module str, symbol: &str) -> &'module str {
    let needle = format!(" @{symbol}(");
    let start = module
        .match_indices("define ")
        .map(|(at, _)| at)
        .find(|&at| {
            module[at..]
                .lines()
                .next()
                .is_some_and(|line| line.contains(&needle))
        })
        .unwrap_or_else(|| panic!("missing definition of {symbol}: {module}"));
    let end = module[start..]
        .find("\n}\n")
        .map(|offset| start + offset + 2)
        .expect("definition closes");
    &module[start..end]
}

/// The calling convention the host's assembler admits at run time and its
/// integer argument registers, as compiler/match-dispatch-lowering records
/// them.
fn host_convention() -> (&'static str, usize) {
    let preserve_none = crate::toolchain::facts().preserve_none;
    match (preserve_none, cfg!(target_arch = "aarch64"), cfg!(windows)) {
        (true, true, _) => ("preserve_nonecc ", 24),
        (true, false, true) => ("preserve_nonecc ", 12),
        (true, false, false) => ("preserve_nonecc ", 11),
        (false, _, true) => ("", 4),
        (false, true, false) => ("", 8),
        (false, false, false) => ("", 6),
    }
}

/// The attribute the parts' ABI carries on this host: the host's probed
/// facts on x86-64, nothing elsewhere.
fn host_attribute() -> &'static str {
    let facts = crate::toolchain::facts();
    if cfg!(target_arch = "x86_64") && facts.preserve_none && facts.no_callee_saved_registers {
        " \"no_callee_saved_registers\""
    } else {
        ""
    }
}

/// Decision `dispatch-parts-save-no-rbp-where-the-host-honors-it`: the
/// attribute is chosen with the calling convention, only for the x86-64
/// targets whose host probe passed, and an absent attribute leaves every
/// text unchanged.
#[test]
fn the_parts_attribute_needs_x86_64_preserve_none_and_the_probed_fact() {
    use crate::backend::emitter::dispatch::convention_for;
    let host = *crate::toolchain::facts();
    for preserve_none in [false, true] {
        for no_callee_saved_registers in [false, true] {
            let facts = crate::toolchain::ToolchainFacts {
                preserve_none,
                no_callee_saved_registers,
                ..host
            };
            for triple in [
                "x86_64-unknown-linux-gnu",
                "x86_64-apple-darwin",
                crate::target::WINDOWS_X86_64_TRIPLE,
                "aarch64-apple-darwin",
            ] {
                let abi = convention_for(&facts, triple);
                let expected = if triple.starts_with("x86_64")
                    && preserve_none
                    && no_callee_saved_registers
                {
                    " \"no_callee_saved_registers\""
                } else {
                    ""
                };
                assert_eq!(
                    abi.attribute, expected,
                    "{triple}, preserve_none={preserve_none}, \
                     no_callee_saved_registers={no_callee_saved_registers}"
                );
                assert_eq!(
                    abi.convention,
                    if preserve_none { "preserve_nonecc " } else { "" },
                    "the attribute never changes the convention: {triple}"
                );
            }
        }
    }
}

/// The function the enclosing function of the split loop `base` calls to
/// reach the chain: the entry function where the parts carry the attribute,
/// the dispatch function itself otherwise.
fn entry_symbol(base: &str) -> String {
    if host_attribute().is_empty() {
        format!("{base}.dispatch")
    } else {
        format!("{base}.enter")
    }
}

/// The calls of `symbol` that are not guaranteed tail calls, in one function's
/// text.
fn plain_calls(text: &str, symbol: &str) -> Vec<String> {
    let callee = format!("@{symbol}(");
    text.lines()
        .filter(|line| line.contains(&callee) && line.contains("call ") && !line.contains("musttail"))
        .map(str::to_owned)
        .collect()
}

/// The attribute is on every part's definition and on every call between the
/// parts, direct or through the table or handler word, and on the one call
/// the entry function makes into the chain. The enclosing function never
/// calls a part: where the parts have the attribute it calls the entry
/// function, which has their convention and not the attribute and which is
/// never inlined or turned into a jump, so the one save of RBP is in that
/// function.
fn assert_part_attribute(module: &str, base: &str, arms: usize) {
    let attribute = host_attribute();
    let (convention, _) = host_convention();
    let enclosing = definition(module, base);
    let header = enclosing.lines().next().expect("a definition header");
    assert!(
        !header.contains("no_callee_saved_registers"),
        "the enclosing function keeps its ordinary ABI: {header}"
    );
    if attribute.is_empty() {
        assert!(
            !plain_calls(enclosing, &format!("{base}.dispatch")).is_empty(),
            "the enclosing function enters the chain: {enclosing}"
        );
        assert!(!module.contains(&format!("@{base}.enter")), "{module}");
    } else {
        let entries = plain_calls(enclosing, &format!("{base}.enter"));
        assert!(!entries.is_empty(), "the enclosing function enters the chain: {enclosing}");
        for line in &entries {
            assert!(
                !line.contains("no_callee_saved_registers"),
                "the entry function's convention keeps RBP, so its call needs no attribute: {line}"
            );
        }
        for part in std::iter::once(format!("{base}.dispatch"))
            .chain((0..arms).map(|arm| format!("{base}.arm.{arm}")))
        {
            assert!(
                !enclosing.contains(&format!("@{part}(")),
                "the enclosing function names no part, so none of its calls is under the attribute: {enclosing}"
            );
        }
        let entry = definition(module, &format!("{base}.enter"));
        let entry_header = entry.lines().next().expect("a definition header");
        assert!(
            entry_header.starts_with(&format!("define internal {convention}"))
                && entry_header.contains(" noinline")
                && entry_header.contains("\"disable-tail-calls\"=\"true\"")
                && !entry_header.contains("no_callee_saved_registers"),
            "the entry function has the parts' convention, is never inlined or made a jump, \
             and carries no attribute: {entry_header}"
        );
        let inner = plain_calls(entry, &format!("{base}.dispatch"));
        assert_eq!(inner.len(), 1, "the entry function calls the chain once: {entry}");
        assert!(
            inner[0].trim_end().ends_with(attribute),
            "its one call is under the attribute: {}",
            inner[0]
        );
        assert!(!entry.contains("musttail"), "{entry}");
    }
    for symbol in std::iter::once(format!("{base}.dispatch"))
        .chain((0..arms).map(|arm| format!("{base}.arm.{arm}")))
    {
        let part = definition(module, &symbol);
        let header = part.lines().next().expect("a definition header");
        assert_eq!(
            header.contains("no_callee_saved_registers"),
            !attribute.is_empty(),
            "{header}"
        );
        assert!(attribute.is_empty() || header.contains(attribute), "{header}");
        for call in part.lines().filter(|line| line.contains("musttail call ")) {
            assert_eq!(
                call.contains("no_callee_saved_registers"),
                !attribute.is_empty(),
                "each transfer matches its callee's ABI: {call}"
            );
            assert!(attribute.is_empty() || call.trim_end().ends_with(attribute), "{call}");
        }
    }
}

fn assert_split(module: &str, base: &str, arms: usize) {
    assert_split_with_table_slots(module, base, arms, arms);
}

fn assert_split_with_table_slots(module: &str, base: &str, arms: usize, table_slots: usize) {
    assert_part_attribute(module, base, arms);
    let (convention, _) = host_convention();
    let dispatch = definition(module, &format!("{base}.dispatch"));
    assert!(
        dispatch.starts_with(&format!("define internal {convention}"))
            && dispatch.contains("alwaysinline"),
        "the dispatch function is internal, inlined and of the parts' convention: {dispatch}"
    );
    let word = module.contains(&format!("{base}: dispatches through the handler word"));
    if word {
        assert!(dispatch.contains("load ptr, ptr "), "{dispatch}");
        assert!(!dispatch.contains("x ptr], ptr "), "{dispatch}");
        assert!(
            !module.contains(&format!("@{base}.dispatch.table")),
            "{module}"
        );
    } else {
        // Keep the original table checks for every unthreaded split.
        let through_parameter = dispatch.contains("x ptr], ptr %wf.dispatch.base");
        assert!(
            through_parameter || dispatch.contains(&format!("x ptr], ptr @{base}.dispatch.table")),
            "the header transfers through the handler table: {dispatch}"
        );
        assert!(!through_parameter || module.contains(&format!("ptr @{base}.dispatch.table")));
        let table = module
            .lines()
            .find(|line| line.starts_with(&format!("@{base}.dispatch.table = ")))
            .expect("the handler table is emitted");
        let entries = table
            .split_once(&format!("[{table_slots} x ptr] ["))
            .and_then(|(_, entries)| entries.split_once(']'))
            .map(|(entries, _)| entries.split(", ").collect::<Vec<_>>())
            .expect("the handler table has the declared number of tag slots");
        assert_eq!(entries.len(), table_slots, "{table}");
        let prefix = format!("ptr @{base}.arm.");
        let targets = entries
            .iter()
            .map(|entry| {
                entry.strip_prefix(&prefix)
                    .and_then(|arm| arm.parse::<usize>().ok())
                    .expect("every tag slot names an arm of this split")
            })
            .collect::<Vec<_>>();
        assert!(targets.iter().all(|arm| *arm < arms)
            && (0..arms).all(|arm| targets.contains(&arm)), "{table}");
    }
    assert!(
        dispatch.contains(&format!("musttail call {convention}")),
        "{dispatch}"
    );
    assert!(!dispatch.contains("switch "), "{dispatch}");
    for arm in 0..arms {
        let arm = definition(module, &format!("{base}.arm.{arm}"));
        assert!(
            arm.starts_with(&format!("define internal {convention}")),
            "{arm}"
        );
        assert!(
            !arm.contains("%wf.frame = alloca"),
            "only the enclosing function allocates the frame: {arm}"
        );
    }
    assert!(
        !module.contains(&format!("@{base}.arm.{arms}(")),
        "one function per arm"
    );
}

/// The ledger's verdict on one function's loop.
fn verdict<'module>(module: &'module str, symbol: &str) -> &'module str {
    module
        .lines()
        .find_map(|line| {
            line.strip_prefix(crate::DISPATCH_LEDGER_PREFIX)
                .and_then(|line| line.strip_prefix(&format!("{symbol}: ")))
                .filter(|line| line.starts_with("split") || line.starts_with("not split"))
        })
        .unwrap_or_else(|| panic!("the ledger has a verdict for {symbol}: {module}"))
}

/// The four-instruction interpreter's split: its three looping arms tail-call
/// the dispatch function, the halting arm returns, and the scrutinee's copy,
/// which only the dispatch function reads, is that function's own
/// allocation.
fn assert_interpreter_split(module: &str, base: &str) {
    let (convention, _) = host_convention();
    assert_split(module, base, 4);
    for arm in 0..3 {
        let arm = definition(module, &format!("{base}.arm.{arm}"));
        assert!(
            arm.contains(&format!("musttail call {convention}"))
                && arm.contains(&format!("@{base}.dispatch(")),
            "every looping arm ends in a guaranteed tail call of the dispatch function: {arm}"
        );
    }
    let halt = definition(module, &format!("{base}.arm.3"));
    assert!(
        !halt.contains("musttail"),
        "the halting arm returns: {halt}"
    );
    let dispatch = definition(module, &format!("{base}.dispatch"));
    assert!(
        dispatch.contains(" = alloca "),
        "a slot only the dispatch function uses is its own: {dispatch}"
    );
}

#[test]
fn a_header_match_loop_is_split_into_one_function_per_arm() {
    let module = emit(scalar_interpreter().as_bytes());
    let (convention, _) = host_convention();
    let verdict = verdict(&module, "wf_run");
    if !convention.is_empty() {
        // Seven parameters: pc, acc, count, the hoisted code length and
        // box referent (the run), the cell's address and the frame. Jnz's
        // absolute predecessor still needs the run to form its address;
        // the fall-through predecessor now advances the received cursor.
        assert!(
            verdict.starts_with(
                "split: the loop over Op into 4 arms, taking 7 integer and 0 floating"
            ),
            "{verdict}"
        );
    }
    if verdict.starts_with("split") {
        assert_interpreter_split(&module, "wf_run");
        // `code` is read-only and passed through unchanged, so its box's
        // referent and length are computed once before the loop and no part
        // loads a pointer out of a pointer it receives.
        let dispatch = definition(&module, "wf_run.dispatch");
        let header = dispatch.lines().next().expect("a definition header");
        for parameter in header
            .split(", ")
            .filter(|parameter| parameter.contains("ptr"))
        {
            let name = parameter
                .rsplit(' ')
                .next()
                .expect("a named parameter")
                .trim_end_matches(')');
            assert!(
                !dispatch.contains(&format!("load ptr, ptr {name}\n")),
                "the dispatch function reloads {name}: {dispatch}"
            );
        }
        let enclosing = emitted_body(&module, "run");
        let entered = entry_symbol("wf_run");
        assert!(
            enclosing.contains(&format!("call {convention}i64 @{entered}("))
                && !enclosing.contains("musttail"),
            "the enclosing function calls the chain's entry once and returns its result: {enclosing}"
        );
    } else {
        assert!(!module.contains("@wf_run.dispatch"), "{module}");
    }
    // Main rebases Jnz's scalar phi, so the pointer phi and received-cursor
    // advance asserted here fail on main. Runtime takes 999 absolute jumps,
    // then the mixed join's fall-through, checking both pointer paths.
    assert_mixed_cursor_join(&module);
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn split_dispatch_keeps_one_struct_and_passes_its_pointer_to_every_part() {
    let module = emit(
        br#"enum Step {
  Again(left: u64);
  Done();
}

fn run(first: Step) -> result: u64 pure {
  let step = first;
  loop @steps {
    match step {
      Again(left: n) => {
        let left = n;
        if left == 0_u64 {
          return 0_u64;
        }
        let next = left -wrap 1_u64;
        set step = Step::Again(left: next);
        continue;
      }
      Done() => {
        break @steps;
      }
    }
  }
  return 1_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = Step::Again(left: 2_u64);
  let result = run(first: first);
  if result == 0_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#,
    );
    assert_split(&module, "wf_run", 2);
    let enclosing = emitted_body(&module, "run");
    assert_eq!(enclosing.matches("%wf.frame = alloca {").count(), 1);
    assert_eq!(enclosing.matches(" = alloca ").count(), 1, "{enclosing}");
    assert!(enclosing.contains(", ptr %wf.frame, i32 0, i32 "));
    let entered = entry_symbol("wf_run");
    let call = enclosing
        .lines()
        .find(|line| line.contains(&format!("@{entered}(")))
        .expect("the enclosing function calls the chain's entry");
    assert!(call.contains("ptr %wf.frame"), "{call}");
    let mut parts = vec!["wf_run.dispatch", "wf_run.arm.0", "wf_run.arm.1"];
    if entered.ends_with(".enter") {
        parts.push(&entered);
    }
    for symbol in parts {
        let part = definition(&module, symbol);
        let signature = part.lines().next().expect("a part signature");
        assert_eq!(signature.matches("ptr %wf.frame").count(), 1, "{part}");
        assert!(!part.contains("%wf.frame = alloca"), "{part}");
    }
}

#[test]
fn a_result_returned_through_its_destination_threads_the_destination_through_every_part() {
    let module = emit(enum_interpreter().as_bytes());
    let base = if module.contains(" @wf_run.body(") {
        "wf_run.body"
    } else {
        "wf_run"
    };
    let (convention, _) = host_convention();
    let verdict = verdict(&module, base);
    assert!(
        convention.is_empty() || verdict.starts_with("split"),
        "{verdict}"
    );
    if verdict.starts_with("split") {
        assert_interpreter_split(&module, base);
        let dispatch = definition(&module, &format!("{base}.dispatch"));
        assert!(
            base != "wf_run.body" || dispatch.contains("(ptr %wf.result, "),
            "a destination-form body passes its destination to every part: {dispatch}"
        );
    } else {
        assert!(!module.contains(&format!("@{base}.dispatch")), "{module}");
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// Read one emitted LLVM block, excluding its following block.
fn cursor_block<'body>(body: &'body str, label: &str) -> &'body str {
    let start = body
        .find(&format!("\n{label}:\n"))
        .expect("the cursor predecessor exists")
        + 1;
    let rest = &body[start..];
    let mut end = rest.len();
    let mut offset = rest.lines().next().expect("the block has a label").len() + 1;
    for line in rest[offset..].lines() {
        if !line.starts_with(' ') && line.ends_with(':') {
            end = offset;
            break;
        }
        offset += line.len() + 1;
    }
    &rest[..end]
}

fn assert_transported_joins(module: &str, count: usize) {
    let entry = format!(
        "{}wf_run: transports the matched element's address through {count} mixed joins",
        crate::DISPATCH_LEDGER_PREFIX
    );
    assert!(
        module.lines().any(|line| line == entry),
        "the ledger reports {count} transported joins: {module}"
    );
}

/// The scalar join's bounds test is distributed once per reached path,
/// before either pointer is formed. The qualified predecessors then join
/// their pointers; the original scalar guard block contains no second test.
fn assert_mixed_cursor_join(module: &str) {
    let (convention, _) = host_convention();
    let split = verdict(module, "wf_run").starts_with("split");
    assert!(convention.is_empty() || split, "{module}");
    if !split {
        return;
    }
    let arm = definition(module, "wf_run.arm.2");
    let phis = arm
        .lines()
        // Ordinary pointer phis also name cursor predecessor labels on
        // their right-hand side. Count only cursor definitions.
        .filter(|line| {
            line.trim_start().starts_with("%wf.cursor.v") && line.contains(" = phi ptr ")
        })
        .collect::<Vec<_>>();
    assert_eq!(phis.len(), 1, "one mixed join transports an address: {arm}");
    assert_transported_joins(module, 1);
    let (pointer, inputs) = phis[0]
        .trim()
        .split_once(" = phi ptr ")
        .expect("the cursor phi");
    let run = cursor_run(module);
    let mut advancing = 0;
    let mut rebasing = 0;
    for input in inputs.split("],") {
        let (_, predecessor) = input.split_once(", %").expect("the phi predecessor");
        let label = predecessor.trim().trim_end_matches(']').trim();
        assert!(
            label.ends_with(".valid"),
            "every pointer is formed after the bound: {arm}"
        );
        let qualified = cursor_block(arm, label);
        let source = label
            .rsplit_once(".from.b")
            .expect("the source block")
            .1
            .trim_end_matches(".valid");
        let predecessor = cursor_block(arm, &format!("bb{source}"));
        assert!(
            predecessor.contains(" = icmp ult i64 ")
                && predecessor.contains(&format!("label %{label}")),
            "the original bounds test qualifies this predecessor: {arm}"
        );
        assert!(
            !predecessor.contains(".nonnegative =")
                && !predecessor.contains(&format!(", ptr {run},")),
            "no loaded target is addressed or assumed in-domain before its guard: {arm}"
        );
        if let Some(step) = qualified
            .lines()
            .find(|line| line.contains(" = getelementptr %") && line.ends_with(", i64 1"))
        {
            advancing += 1;
            let (_, operands) = step
                .split_once(", ptr ")
                .expect("the step's pointer operand");
            let (received, _) = operands.split_once(',').expect("the step's offset");
            assert!(
                received != run
                    && arm
                        .lines()
                        .next()
                        .expect("the arm's signature")
                        .contains(&format!("ptr {received}")),
                "the fall-through advances the received cursor: {qualified}"
            );
            assert!(
                !qualified.contains(&format!(", ptr {run},")),
                "fall-through never rebases: {qualified}"
            );
        } else {
            rebasing += 1;
            assert!(
                qualified
                    .lines()
                    .any(|line| line.contains(" = getelementptr inbounds {")
                        && line.contains(&format!(", ptr {run},"))),
                "the qualified absolute target rebases: {qualified}"
            );
        }
    }
    assert_eq!((advancing, rebasing), (1, 1), "{arm}");
    assert!(
        arm.lines().any(|line| {
            line.contains("musttail call ") && line.contains(&format!("ptr {pointer}"))
        }),
        "the continuing edge uses the joined pointer: {arm}"
    );
    let join_label = arm[..arm.find(phis[0]).expect("the phi is in the arm")]
        .lines()
        .rev()
        .find(|line| line.ends_with(':'))
        .expect("the join's label")
        .trim_end_matches(':');
    assert!(
        !cursor_block(arm, join_label).contains("icmp ult"),
        "the guard is moved, never duplicated dynamically: {arm}"
    );
}

/// Nested branches forward the unchanged pc through distinct SSA parameters.
/// The failure continuation reads that pc, so recognizing only literally
/// identical incoming values would discard this mixed join.
fn nested_mixed_interpreter() -> String {
    scalar_interpreter()
        .replace(
            "          set next = tv^;",
            "          if count < 1001_u64 {\n            set next = tv^;\n          }",
        )
        .replace("return 0_u64;", "return pc;")
}

#[test]
fn nested_forwarding_joins_keep_the_failure_value_and_transport_the_cursor() {
    let module = emit(nested_mixed_interpreter().as_bytes());
    assert_mixed_cursor_join(&module);
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_guard_written_bound_above_index_transports_the_cursor() {
    // `n > next` is `next < n` with its operands swapped: the same test, so
    // the same join carries the address.
    let source = scalar_interpreter().replace(
        "        }\n        if next < n {",
        "        }\n        if n > next {",
    );
    assert!(source.contains("if n > next {"));
    let module = emit(source.as_bytes());
    assert_mixed_cursor_join(&module);
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn an_out_of_bounds_mixed_target_reaches_the_original_failure_without_addressing_it() {
    // A full-width target would poison an inbounds GEP or its nonnegative
    // assumption before the guard. Keep it on the original safe failure path.
    for source in [scalar_interpreter(), nested_mixed_interpreter()] {
        let source = source
            .replace("Op::Jnz(t: 0_u64)", "Op::Jnz(t: 18446744073709551615_u64)")
            .replace("return 0_u64;", "return pc;")
            .replace("r == 3000_u64", "r == 2_u64");
        assert!(
            source.contains("Op::Jnz(t: 18446744073709551615_u64)")
                && source.contains("r == 2_u64")
        );
        let module = emit(source.as_bytes());
        assert_mixed_cursor_join(&module);
        let output = compile_and_run(&module);
        assert!(
            output.status.success(),
            "the invalid target returns its original pc through the failure aliases: {output:?}"
        );
    }
}

#[test]
fn two_absolute_join_predecessors_keep_run_based_cursor_formation() {
    // This control already passes main. Neither incoming value is a known
    // step, so B1 must not revive the arbitrary index-delta optimization.
    let source = scalar_interpreter().replace(
        "let next = pc + 1_u64;\n        if count != 0_u64 {\n          set next = tv^;",
        "let next = tv^;\n        if count != 0_u64 {\n          set next = 0_u64;",
    );
    let module = emit(source.as_bytes());
    let (convention, _) = host_convention();
    let split = verdict(&module, "wf_run").starts_with("split");
    assert!(convention.is_empty() || split, "{module}");
    if split {
        let arm = definition(&module, "wf_run.arm.2");
        let run = cursor_run(&module);
        assert_transported_joins(&module, 0);
        assert!(
            !arm.contains("%wf.cursor.v"),
            "all-absolute joins have no cursor phi: {arm}"
        );
        assert!(
            arm.lines()
                .any(|line| line.contains(" = getelementptr inbounds {")
                    && line.contains(&format!(", ptr {run},"))),
            "the continuing edge still rebases: {arm}"
        );
        assert!(!arm.contains("sub i64"), "no arbitrary index delta: {arm}");
    }
}

#[test]
fn equal_nonzero_steps_through_a_join_advance_without_a_pointer_phi() {
    // Distinct additions in the two predecessors carry the same step.
    // Main only propagates step zero through joins, then rebases this pc+1.
    // Jnz now falls through to Halt, so the run returns the first Add's 3.
    let source = scalar_interpreter()
        .replace(
            "set next = tv^;",
            "let same_next = pc + 1_u64;\n          set next = same_next;",
        )
        .replace("r == 3000_u64", "r == 3_u64");
    assert!(source.contains("set next = same_next;") && source.contains("r == 3_u64"));
    let module = emit(source.as_bytes());
    let (convention, _) = host_convention();
    let split = verdict(&module, "wf_run").starts_with("split");
    assert!(convention.is_empty() || split, "{module}");
    if split {
        let arm = definition(&module, "wf_run.arm.2");
        let run = cursor_run(&module);
        assert!(
            !arm.contains("%wf.cursor.v"),
            "an equal step needs no pointer phi: {arm}"
        );
        assert!(
            arm.lines()
                .any(|line| line.contains(" = getelementptr %") && line.ends_with(", i64 1")),
            "the common nonzero step advances the received address: {arm}"
        );
        assert!(
            !arm.contains(&format!(", ptr {run},")),
            "equal steps never rebase: {arm}"
        );
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// An interpreter whose path tells a carried element address from a wrong
/// one: it enters at `pc` 1, past an `Add 1000` no correct path reaches,
/// jumps forward to 3, repeats `Rep 5` three times in place, then jumps back
/// to 2 and halts with 15. `Halt` adds 100 times its `pc`, so an address
/// that reaches it while `pc` names another operation also changes the
/// result, 215.
const CURSOR_INTERPRETER: &str = r#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Add(k: u64);
  Jump(t: u64);
  Rep(k: u64);
  Halt();
}

fn run(code: &Box<Slots<Op>>, start: u64, seed: u64, steps: u64) -> r: u64 reads(code) contract {
  requires start < code^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  let acc = seed;
  let count = steps;
  loop (
    invariant code_bound: pc < n
  ) {
    match code^.inner[pc] {
      Add(k: kv) => {
        let next = pc + 1_u64;
        let sum = acc +wrap kv^;
        if next < n {
          set pc = next;
          set acc = sum;
          continue;
        }
        return 0_u64;
      }
      Jump(t: tv) => {
        let target = tv^;
        if target < n {
          set pc = target;
          continue;
        }
        return 0_u64;
      }
      Rep(k: kv) => {
        if count != 0_u64 {
          let sum = acc +wrap kv^;
          let left = count -wrap 1_u64;
          set acc = sum;
          set count = left;
          continue;
        }
        let next = pc + 1_u64;
        if next < n {
          set pc = next;
          continue;
        }
        return 0_u64;
      }
      Halt() => {
        let at = pc *wrap 100_u64;
        let r = acc +wrap at;
        return r;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 5_u64);
  let c0 = Op::Add(k: 1000_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Jump(t: 3_u64);
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Halt();
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Rep(k: 5_u64);
  let p3 = push(code: &code, op: c3);
  let c4 = Op::Jump(t: 2_u64);
  let p4 = push(code: &code, op: c4);
  if code.inner.len > 1_u64 {
    let r = run(code: &code, start: 1_u64, seed: 0_u64, steps: 3_u64);
    if r == 215_u64 {
      return exit_status(code: 0_u8);
    }
    return exit_status(code: 1_u8);
  }
  return exit_status(code: 2_u8);
}
"#;

#[test]
fn the_matched_element_s_address_travels_between_the_parts() {
    // The header matches `code^.inner[pc]` and the arms read the operation
    // through its address, so the parts carry that address: the dispatch
    // function no longer forms it from `pc`. A known step moves the received
    // address; a jump forms its address from the run. The result checks the
    // entering address, forward and backward jumps, and an in-place edge.
    let module = emit(CURSOR_INTERPRETER.as_bytes());
    if verdict(&module, "wf_run").starts_with("split") {
        assert_handler_load(&module, "wf_run", 16, 8);
        assert!(
            module.contains(&format!(
                "{}wf_run: carries the matched Op's address between the parts",
                crate::DISPATCH_LEDGER_PREFIX
            )),
            "the ledger reports the carried address: {module}"
        );
        let dispatch = definition(&module, "wf_run.dispatch");
        assert!(
            !dispatch
                .lines()
                .any(|line| line.contains("= getelementptr inbounds {")
                    && !line.contains("%wf.frame")),
            "the dispatch function receives the element's address instead of forming it: {dispatch}"
        );
        let add = definition(&module, "wf_run.arm.0");
        let step = add
            .lines()
            .find(|line| line.contains(" = getelementptr %") && line.ends_with(", i64 1"))
            .expect("Add moves the received address by one element");
        let (_, operands) = step.split_once(", ptr ").expect("the cursor GEP's pointer");
        let (place, _) = operands.split_once(',').expect("the cursor GEP's index");
        assert!(
            !add.contains("sub i64")
                && add
                    .lines()
                    .next()
                    .expect("the part's signature")
                    .contains(&format!("ptr {place}")),
            "Add moves a received address without subtracting indices: {add}"
        );
        let jump = definition(&module, "wf_run.arm.1");
        let (_, jump_body) = jump
            .split_once("  br label ")
            .expect("the part's prelude ends");
        let run = cursor_run(&module);
        assert!(
            !jump.contains("sub i64")
                && jump_body.lines().any(|line| {
                    line.contains(" = getelementptr inbounds {")
                        && line.contains(&format!(", ptr {run},"))
                }),
            "Jump forms the target address from the run after the prelude: {jump}"
        );
        let rep = definition(&module, "wf_run.arm.2");
        assert!(
            rep.lines().any(|line| {
                line.contains(" = getelementptr %")
                    && line.ends_with(&format!(", ptr {place}, i64 1"))
            }) && rep.lines().any(|line| {
                line.contains("musttail call ") && line.contains(&format!(", ptr {place},"))
            }),
            "Rep advances by one element on exit and passes the received address unchanged in place: {rep}"
        );
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn the_cursor_s_run_address_is_passed_when_a_jump_needs_it() {
    // Jump's target is read from the operation, so its edge forms an address
    // from the run. The cursor execution test above covers this program.
    let module = emit(CURSOR_INTERPRETER.as_bytes());
    let (convention, _) = host_convention();
    let verdict = verdict(&module, "wf_run");
    assert!(
        convention.is_empty() || verdict.starts_with("split"),
        "{verdict}"
    );
    if verdict.starts_with("split") {
        let run = cursor_run(&module);
        let mut symbols = vec!["wf_run.dispatch".to_owned()];
        symbols.extend((0..4).map(|arm| format!("wf_run.arm.{arm}")));
        for symbol in symbols {
            let part = definition(&module, &symbol);
            // A smaller C convention may spill the run; preserve_none has
            // room for this fixture's common parameter list.
            assert!(
                part.lines()
                    .next()
                    .expect("the part's signature")
                    .split(|c: char| c.is_whitespace() || c == ',' || c == ')')
                    .any(|word| word == run)
                    || (convention.is_empty() && part.contains(&format!("  {run} = load ptr,"))),
                "each part receives the run for Jump, in a parameter or a C-convention spill: {part}"
            );
        }
    }
}

/// The final element GEP forms the entering cursor. The length may use
/// another projection, so identify the run by this GEP's operand.
fn cursor_run(module: &str) -> &str {
    let enclosing = definition(module, "wf_run");
    let run = enclosing
        .lines()
        .rev()
        .find(|line| {
            line.contains(" = getelementptr inbounds ")
                && line.contains(", i32 ")
                && line
                    .rsplit(", ")
                    .next()
                    .is_some_and(|index| index.starts_with("i64 "))
        })
        .and_then(|line| line.split_once(", ptr "))
        .and_then(|(_, operands)| operands.split_once(','))
        .map(|(value, _)| value)
        .expect("the enclosing function forms the entering cursor from the run");
    assert!(
        enclosing.contains(&format!("\n  {run} = ")),
        "the enclosing function still computes the run the entering cursor needs: {enclosing}"
    );
    run
}

#[test]
fn known_steps_leave_the_cursor_s_run_in_the_enclosing_function() {
    // Enter at 1, skip Add 1000, add 7 and 3, repeat Rep 5 three times,
    // then halt at 4: 7 + 3 + 3 * 5 + 4 * 100 = 425. Every edge is pc or
    // pc + 1, so no part needs the run, and advancing edges use a literal
    // step rather than subtracting indices. Only this distinct program gets
    // an additional execution; the Jump program still runs once above.
    let source = CURSOR_INTERPRETER
        .replace("  Jump(t: u64);\n", "")
        .replace(
            r#"      Jump(t: tv) => {
        let target = tv^;
        if target < n {
          set pc = target;
          continue;
        }
        return 0_u64;
      }
"#,
            "",
        )
        .replace("Op::Jump(t: 3_u64)", "Op::Add(k: 7_u64)")
        .replace("let c2 = Op::Halt();", "let c2 = Op::Add(k: 3_u64);")
        .replace("Op::Jump(t: 2_u64)", "Op::Halt()")
        .replace("r == 215_u64", "r == 425_u64");
    let module = emit(source.as_bytes());
    let (convention, _) = host_convention();
    let split = verdict(&module, "wf_run").starts_with("split");
    let mut known_steps_without_run = convention.is_empty();
    if split {
        let run = cursor_run(&module);
        let parts = [
            "wf_run.dispatch",
            "wf_run.arm.0",
            "wf_run.arm.1",
            "wf_run.arm.2",
        ];
        let run_absent = parts.iter().all(|symbol| {
            !definition(&module, symbol)
                .split(|c: char| c.is_whitespace() || c == ',' || c == ')')
                .any(|word| word == run)
        });
        let add = definition(&module, "wf_run.arm.0");
        known_steps_without_run = run_absent
            && !add.contains("sub i64")
            && add
                .lines()
                .any(|line| line.contains(" = getelementptr %") && line.ends_with(", i64 1"));
    }
    let output = compile_and_run(&module);
    assert!(
        known_steps_without_run && output.status.success(),
        "known steps need no run parameter and execute to 425: {module}\n{output:?}"
    );
}

const PARITY_TABLE: &str = r#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Parity {
  Even();
  Odd();
}

fn run(steps: u64, first: Parity) -> r: u64 pure {
  let n = steps;
  let acc = 0_u64;
  let step = first;
  loop {
    match step {
      Even() => {
        if n == 0_u64 {
          return acc;
        }
        let left = n -wrap 1_u64;
        let sum = acc +wrap 2_u64;
        let next = Parity::Odd();
        set n = left;
        set acc = sum;
        set step = next;
        continue;
      }
      Odd() => {
        if n == 0_u64 {
          return acc;
        }
        let left = n -wrap 1_u64;
        let sum = acc +wrap 3_u64;
        let next = Parity::Even();
        set n = left;
        set acc = sum;
        set step = next;
        continue;
      }
    }
  }
}

fn same_parity(left: Parity, right: Parity) -> result: Bool pure {
  return left == right;
}

fn different_parity(left: Parity, right: Parity) -> result: Bool pure {
  return left != right;
}

fn parity_kind(value: &Parity) -> result: u8 reads(value) {
  match value^ {
    Even() => {
      return 0_u8;
    }
    Odd() => {
      return 1_u8;
    }
  }
}

fn main() -> status: ExitStatus pure {
  let first = Parity::Even();
  let high = Parity::Odd();
  let observed = array_filled::<Parity, 2>(value: first);
  set observed[1_u64] = high;
  let kind = parity_kind(value: &observed[1_u64]);
  if kind != 1_u8 {
    return exit_status(code: 2_u8);
  }
  let equal = same_parity(left: observed[1_u64], right: high);
  let unequal = different_parity(left: observed[0_u64], right: high);
  if equal {
  } else {
    return exit_status(code: 3_u8);
  }
  if unequal {
  } else {
    return exit_status(code: 4_u8);
  }
  let r = run(steps: 10_u64, first: high);
  if r == 25_u64 {
    return exit_status(code: 0_u8);
  }
  return exit_status(code: 1_u8);
}
"#;

#[test]
fn a_two_variant_tag_indexes_the_handler_table_unsigned() {
    // A tag-only enum of two variants has a one-bit tag, which must index
    // the table as 0 or 1, never as -1. Ten alternating steps add 25.

    let module = emit(PARITY_TABLE.as_bytes());
    assert_split(&module, "wf_run", 2);
    assert!(
        !module.contains("transports the matched element's address"),
        "a loop that carries no address reports no mixed joins: {module}"
    );
    let dispatch = definition(&module, "wf_run.dispatch");
    assert!(
        dispatch.contains("zext i1 "),
        "the one-bit tag is zero-extended before indexing: {dispatch}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// Expand the checked two-state fixture in IR, keeping dense declarations and
/// exhaustive matches. All added variants share Even's existing block, so
/// dispatch still has two arms rather than thousands of copies of one arm.
/// This isolates representation from the cost of parsing/checking a large enum.
fn high_tag_program(high: u32) -> crate::IrProgram {
    super::system::with_ir(PARITY_TABLE.as_bytes(), |original| {
        let mut program = original.clone();
        let id = program.nominals.iter().find(|n| n.name() == "Parity").unwrap().id();
        let nominal = &mut program.nominals[id.index()];
        nominal.kind = crate::IrNominalKind::Enum {
            variants: (0..=high).map(|tag| crate::IrVariant {
                tag,
                fields: Vec::new(),
            }).collect(),
        };
        // OP-9 remains four bytes for every tag-only enum with >2 variants.
        program.nominal_ceilings[id.index()] = crate::IrLayoutCeiling {
            size: crate::IrLayoutMagnitude::Finite(4),
            align: 4,
            stride: crate::IrLayoutMagnitude::Finite(4),
        };
        for function in &mut program.functions {
            for block in &mut function.blocks {
                for instruction in &mut block.instructions {
                    if let crate::IrInstruction::Define {
                        operation: crate::IrOperation::ConstructEnum { nominal, variant, .. },
                        ..
                    } = instruction
                        && *nominal == id
                    {
                        *variant = if *variant == 0 { high - 1 } else { high };
                    }
                }
                if let crate::IrTerminator::Match {
                    enum_type: crate::IrEnumType::Nominal(matched), targets, ..
                } = &mut block.terminator
                    && *matched == id
                {
                    assert_eq!(targets.len(), 2, "the source has two exhaustive arms");
                    let even = targets.iter().find(|t| t.tag == 0).unwrap().block;
                    let odd = targets.iter().find(|t| t.tag == 1).unwrap().block;
                    *targets = (0..=high).map(|tag| crate::IrMatchTarget {
                        tag,
                        block: if tag == high { odd } else { even },
                    }).collect();
                }
            }
        }
        program
    })
}

#[test]
fn high_tags_keep_their_bits_through_construction_storage_match_and_dispatch() {
    for (high, width) in [(128, 8), (32768, 16)] {
        let program = high_tag_program(high);
        let mut module = crate::emit_llvm(&program).expect("dense high-tag enums emit");
        // Direct IR emission has the callable ABI; executable builds add
        // their selected entry's launcher after emission.
        module.append(crate::driver::launcher::render(&program, "main")
            .expect("the high-tag fixture's main has an executable launcher"))
            .expect("the launcher module appends");
        let module = module.into_string();
        let slots = usize::try_from(high).unwrap() + 1;
        assert_split_with_table_slots(&module, "wf_run", 2, slots);
        let table = module.lines().find(|line| line.starts_with("@wf_run.dispatch.table = "))
            .expect("the high-tag handler table is emitted");
        assert_eq!(table.matches("ptr @wf_run.arm.0").count(), slots - 1, "{table}");
        assert!(table.contains("ptr @wf_run.arm.1]"), "the highest tag selects Odd: {table}");
        let dispatch = definition(&module, "wf_run.dispatch");
        assert!(dispatch.contains(&format!("zext i{width} ")), "{dispatch}");
        assert!(!dispatch.contains(&format!("sext i{width} ")), "{dispatch}");
        let main = emitted_body(&module, "main");
        assert!(main.contains(&format!("or i{width} 0, {high}")), "{main}");
        assert!(main.contains(&format!("store i{width} ")), "{main}");
        let kind = emitted_body(&module, "parity_kind");
        assert!(kind.contains(&format!("load i{width},")), "{kind}");
        assert!(kind.contains(&format!("switch i{width} ")), "{kind}");
        assert!(kind.contains(&format!("i{width} {high}, label")), "{kind}");
        for (name, predicate) in [("same_parity", "eq"), ("different_parity", "ne")] {
            let body = emitted_body(&module, name);
            assert!(body.contains(&format!("icmp {predicate} i{width} ")), "{body}");
        }
        // Only the 129-variant module is sent to clang. The 32769-variant
        // module has emission assertions, avoiding a large native build while
        // detecting truncation and signed table indexing at the i16 boundary.
        if high == 128 {
            assert!(definition(&module, "wf__main_body").contains("wf_main"),
                "the executable launcher invokes the mutated fixture's main");
            let output = compile_and_run(&module);
            assert_eq!(output.status.code(), Some(0), "{output:?}");
        }
    }
}

/// A two-arm loop over thirty `u64` values. With `changing`, every arm adds
/// one to each of them, so all thirty change on every dispatch; otherwise
/// only the counter `p0` changes and the rest stay as they entered. Starting
/// from p0 = 7 and the others at 1, it returns the sum of p1 to p29 once p0
/// reaches zero: 232 when they change, 29 when they stay.
fn thirty_values(changing: bool) -> String {
    let names: Vec<String> = (0..30).map(|index| format!("p{index}")).collect();
    let parameters = names
        .iter()
        .map(|name| format!("s{}: u64", &name[1..]))
        .collect::<Vec<_>>()
        .join(", ");
    let bindings = names
        .iter()
        .map(|name| format!("  let {name} = s{};\n", &name[1..]))
        .collect::<String>();
    let steps = if changing {
        names[1..]
            .iter()
            .map(|name| format!("        let n{name} = {name} +wrap 1_u64;\n"))
            .collect::<String>()
    } else {
        String::new()
    };
    let sum = names[1..]
        .iter()
        .enumerate()
        .map(|(index, name)| {
            if index == 0 {
                format!("          let t1 = {name};\n")
            } else {
                format!("          let t{} = t{index} +wrap {name};\n", index + 1)
            }
        })
        .collect::<String>();
    let updates = names
        .iter()
        .filter_map(|name| {
            if name == "p0" {
                Some("        set p0 = left;\n".to_owned())
            } else if changing {
                Some(format!("        set {name} = n{name};\n"))
            } else {
                None
            }
        })
        .collect::<String>();
    let initial = names
        .iter()
        .map(|name| {
            if name == "p0" {
                "s0: 7_u64".to_owned()
            } else {
                format!("s{}: 1_u64", &name[1..])
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    let expected = if changing { 232 } else { 29 };
    format!(
        r#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Parity {{
  Even();
  Odd();
}}

fn run({parameters}, first: Parity) -> r: u64 pure {{
{bindings}  let step = first;
  loop {{
    match step {{
      Even() => {{
        if p0 == 0_u64 {{
{sum}          return t29;
        }}
        let left = p0 -wrap 1_u64;
{steps}        let next = Parity::Odd();
{updates}        set step = next;
        continue;
      }}
      Odd() => {{
        if p0 == 0_u64 {{
{sum}          return t29;
        }}
        let left = p0 -wrap 1_u64;
{steps}        let next = Parity::Even();
{updates}        set step = next;
        continue;
      }}
    }}
  }}
}}

fn main() -> status: ExitStatus pure {{
  let first = Parity::Even();
  let r = run({initial}, first: first);
  if r == {expected}_u64 {{
    return exit_status(code: 0_u8);
  }}
  return exit_status(code: 1_u8);
}}
"#
    )
}

#[test]
fn a_loop_whose_changing_values_exceed_the_argument_registers_is_emitted_whole() {
    // Thirty values that change on every dispatch exceed every convention's
    // integer argument registers and none can go to the frame.
    let module = emit(thirty_values(true).as_bytes());
    assert!(!module.contains("@wf_run.dispatch"), "{module}");
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn values_the_loop_cannot_change_go_to_the_frame_past_the_registers() {
    // Twenty-nine of the thirty values stay unchanged and are read only when
    // the loop ends, so they can wait in the frame and the loop still splits.
    let module = emit(thirty_values(false).as_bytes());
    assert_split(&module, "wf_run", 2);
    assert!(
        module.contains(&format!("{}wf_run: keeps ", crate::DISPATCH_LEDGER_PREFIX)),
        "the ledger reports the values kept in the frame: {module}"
    );
    let enclosing = emitted_body(&module, "run");
    assert!(
        enclosing.contains("store i64 "),
        "the enclosing function stores them before the loop: {enclosing}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_loop_whose_match_is_not_its_header_is_emitted_whole() {
    // The header is the bounds test, so the match block is entered from
    // inside the loop and the loop is not a dispatch loop.
    let source = scalar_interpreter().replace(
        "fn run(code: &Box<Slots<Op>>",
        r#"fn count(code: &Box<Slots<Op>>) -> r: u64 reads(code) {
  let pc = 0_u64;
  let total = 0_u64;
  loop @scan {
    if pc >= code^.inner.len {
      break @scan;
    }
    match code^.inner[pc] {
      Add(k: kv) => {
        set total = total +wrap kv^;
      }
      Dec() => {
      }
      Jnz(t: tv) => {
      }
      Halt() => {
      }
    }
    set pc = pc + 1_u64;
  }
  return total;
}

fn run(code: &Box<Slots<Op>>"#,
    );
    let module = emit(source.as_bytes());
    assert!(!module.contains("@wf_count.dispatch"), "{module}");
    assert!(
        module.contains(&format!(
            "{}wf_count: not split: the loop over Op: the loop is entered other than at its match, which is therefore not its header\n",
            crate::DISPATCH_LEDGER_PREFIX
        )),
        "the ledger names the condition the loop failed: {module}"
    );
    // The interpreter in the same module still splits where its parameters
    // fit, so the absence above is the recogniser's verdict.
    if verdict(&module, "wf_run").starts_with("split") {
        assert_interpreter_split(&module, "wf_run");
    }
}

/// An interpreter over a register file it writes through `regs`. In `kept`
/// every arm only reads and writes elements, so the loop keeps `regs`'s box;
/// in `touched` one arm hands `regs` itself to a function that writes it,
/// so the box may change. Both return 3000.
const REGISTER_FILE: &str = r#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Add();
  Dec();
  Jnz(t: u64);
  Halt();
}

fn touch(regs: &Box<Slots<u64>>) -> r: u64 writes(regs) contract {
  ensures regs^.inner.len == entry(regs)^.inner.len;
} {
  if regs^.inner.len > 1_u64 {
    let c = regs^.inner[1_u64];
    let d = c -wrap 1_u64;
    set regs^.inner[1_u64] = d;
  }
  return 0_u64;
}

fn NAME(code: &Box<Slots<Op>>, regs: &Box<Slots<u64>>, start: u64) -> r: u64 reads(code), writes(regs) contract {
  requires start < code^.inner.len;
  requires 2_u64 <= regs^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  loop (
    invariant code_bound: pc < code^.inner.len,
    invariant regs_bound: 2_u64 <= regs^.inner.len
  ) {
    match code^.inner[pc] {
      Add() => {
        let a = regs^.inner[0_u64];
        let b = a +wrap 3_u64;
        set regs^.inner[0_u64] = b;
        let next = pc + 1_u64;
        if next < n {
          set pc = next;
          continue;
        }
        return 0_u64;
      }
      Dec() => {
        DECREMENT
        let next = pc + 1_u64;
        if next < n {
          set pc = next;
          continue;
        }
        return 0_u64;
      }
      Jnz(t: tv) => {
        let c = regs^.inner[1_u64];
        let next = pc + 1_u64;
        if c != 0_u64 {
          set next = tv^;
        }
        if next < n {
          set pc = next;
          continue;
        }
        return 0_u64;
      }
      Halt() => {
        let a = regs^.inner[0_u64];
        return a;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 4_u64);
  let c0 = Op::Add();
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Dec();
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Jnz(t: 0_u64);
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Halt();
  let p3 = push(code: &code, op: c3);
  let regs = box_slots_new::<u64>(capacity: 2_u64);
  place_back(window: &regs.inner, value: 0_u64);
  place_back(window: &regs.inner, value: 1000_u64);
  if code.inner.len > 0_u64 {
    let r = NAME(code: &code, regs: &regs, start: 0_u64);
    if r == 3000_u64 {
      return exit_status(code: 0_u8);
    }
    return exit_status(code: 1_u8);
  }
  return exit_status(code: 2_u8);
}
"#;

/// Whether any part of a split loop loads a pointer out of a pointer
/// parameter it receives, as reloading a box's referent does.
fn some_part_reloads_a_box(module: &str, base: &str, arms: usize) -> bool {
    let mut symbols = vec![format!("{base}.dispatch")];
    symbols.extend((0..arms).map(|arm| format!("{base}.arm.{arm}")));
    symbols.iter().any(|symbol| {
        let part = definition(module, symbol);
        let header = part.lines().next().expect("a definition header");
        // A reference reaches a part as a parameter or, past the registers,
        // as a value its prelude loads from the shared frame.
        let parameters = header
            .split(", ")
            .filter(|parameter| parameter.contains("ptr"))
            .filter_map(|parameter| parameter.rsplit(' ').next())
            .map(|name| name.trim_end_matches(')').trim_end_matches(" {"));
        let spilled = part.lines().filter_map(|line| {
            line.trim()
                .split_once(" = load ptr, ptr %wf.slot.")
                .map(|(name, _)| name)
        });
        parameters.chain(spilled).any(|name| {
            let load = format!("load ptr, ptr {name}");
            part.lines().any(|line| {
                line.trim()
                    .split_once(" = ")
                    .is_some_and(|(_, instruction)| {
                        instruction.split(", !tbaa !").next() == Some(load.as_str())
                    })
            })
        })
    })
}

#[test]
fn a_reference_whose_box_the_loop_keeps_is_projected_once() {
    let source = REGISTER_FILE.replace("NAME", "kept").replace(
        "DECREMENT",
        "let c = regs^.inner[1_u64];\n        let d = c -wrap 1_u64;\n        set regs^.inner[1_u64] = d;",
    );
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_kept", 4);
    assert!(
        !some_part_reloads_a_box(&module, "wf_kept", 4),
        "no part reloads a box the loop keeps: {module}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_reference_handed_to_a_writer_is_reloaded_in_the_loop() {
    let source = REGISTER_FILE
        .replace("NAME", "touched")
        .replace("DECREMENT", "let ignored = touch(regs: regs);");
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_touched", 4);
    assert!(
        some_part_reloads_a_box(&module, "wf_touched", 4),
        "a part reloads the box a writer may replace: {module}"
    );
    let dispatch = definition(&module, "wf_touched.dispatch");
    assert!(
        dispatch
            .lines()
            .next()
            .is_some_and(|header| header.contains("ptr noalias nonnull")),
        "the reference the parts receive keeps its checked facts: {dispatch}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_reference_handed_to_a_content_writer_keeps_its_box() {
    // `touch_content` writes only what the box holds, so it cannot replace
    // the box `regs` reaches: each part hands it a slot holding the box the
    // enclosing function projected, and no part loads the box again.
    let source = REGISTER_FILE
        .replace("NAME", "content")
        .replace("DECREMENT", "let ignored = touch_content(regs: regs);")
        .replace(
            "fn touch(regs: &Box<Slots<u64>>) -> r: u64 writes(regs) contract {",
            "fn touch_content(regs: &Box<Slots<u64>>) -> r: u64 writes(regs.inner) contract {",
        );
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_content", 4);
    assert!(
        !some_part_reloads_a_box(&module, "wf_content", 4),
        "no part reloads a box a content writer cannot replace: {module}"
    );
    let handed = (0..4).any(|arm| {
        let part = definition(&module, &format!("wf_content.arm.{arm}"));
        part.contains("= alloca ptr")
            && part
                .lines()
                .any(|line| line.contains("@wf_touch_content(ptr %wf.pin."))
    });
    assert!(handed, "a part hands the callee its pin slot: {module}");
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn rarely_read_values_spill_before_a_box_read_through_projections_and_a_pin() {
    // As in thirty_values, thirty invariant values exceed every host's
    // argument registers. Here they are box projections that Add, Jnz and
    // Halt read (Add and Jnz add zero with them); regs is read by the same
    // three arms through their own projections and by Dec only through its
    // call's pin. Its first projection has the lower ID, so without the pin
    // read regs ties with them at three arms and spills first; counting the
    // pin gives it four, and the frame keeps the rare projections.
    let names: Vec<String> = (0..30).map(|index| format!("rare{index}")).collect();
    let parameters = names
        .iter()
        .map(|name| format!("{name}: &Box<Slots<u64>>"))
        .collect::<Vec<_>>()
        .join(", ");
    let initial = names
        .iter()
        .map(|name| format!("{name}: &rare"))
        .collect::<Vec<_>>()
        .join(", ");
    let effects = names
        .iter()
        .map(|name| format!("reads({name})"))
        .collect::<Vec<_>>()
        .join(", ");
    let reads = names
        .iter()
        .map(|name| format!("        set a = a +wrap {name}^.inner.len;\n"))
        .collect::<String>();
    let zero_reads = |arm: &str, sum: &str| {
        names
            .iter()
            .map(|name| {
                format!(
                    "        let {name}_{arm} = {name}^.inner.len -wrap 1_u64;\n        set {sum} = {sum} +wrap {name}_{arm};\n"
                )
            })
            .collect::<String>()
    };
    let source = REGISTER_FILE
        .replace("NAME", "pressure")
        .replace("DECREMENT", "let ignored = touch_content(regs: regs);")
        .replace(
            "fn touch(regs: &Box<Slots<u64>>) -> r: u64 writes(regs) contract {",
            "fn touch_content(regs: &Box<Slots<u64>>) -> r: u64 writes(regs.inner) contract {",
        )
        .replace("start: u64) ->", &format!("start: u64, {parameters}) ->"))
        .replace("reads(code), writes(regs)", &format!("reads(code), {effects}, writes(regs)"))
        .replace("regs: &regs, start: 0_u64)", &format!("regs: &regs, start: 0_u64, {initial})"))
        .replace("        return a;", &format!("{reads}        return a;"))
        .replace(
            "        let b = a +wrap 3_u64;\n",
            &format!("        let b = a +wrap 3_u64;\n{}", zero_reads("add", "b")),
        )
        .replace(
            "        let c = regs^.inner[1_u64];\n        let next = pc + 1_u64;\n",
            &format!(
                "        let c = regs^.inner[1_u64];\n{}        let next = pc + 1_u64;\n",
                zero_reads("jnz", "c")
            ),
        )
        .replace("r == 3000_u64", "r == 3030_u64")
        .replace(
            "  if code.inner.len > 0_u64 {",
            "  let rare = box_slots_new::<u64>(capacity: 1_u64);\n  place_back(window: &rare.inner, value: 0_u64);\n  if code.inner.len > 0_u64 {",
        );
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_pressure", 4);
    let dispatch = definition(&module, "wf_pressure.dispatch");
    let pinned = dispatch
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix("store ptr ")
                .and_then(|line| line.split_once(", ptr %wf.pin."))
                .map(|(value, _)| value)
        })
        .expect("each part's pin holds the regs projection");
    let enclosing = definition(&module, "wf_pressure");
    let spills: Vec<&str> = enclosing
        .lines()
        .filter_map(|line| {
            line.trim()
                .strip_prefix("store ptr ")
                .and_then(|line| line.split_once(", ptr %wf.slot."))
                .map(|(value, _)| value)
        })
        .collect();
    let (_, registers) = host_convention();
    assert!(
        spills.len() >= names.len() - registers,
        "the rarely read projections exceed the registers and wait in the frame: {enclosing}"
    );
    assert!(
        !spills.contains(&pinned),
        "the box read by all four arms keeps a register ahead of the rare projections: {enclosing}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_read_only_reference_handed_to_a_reader_keeps_its_box() {
    // `code` is read-only, so the header's projection of its box is hoisted
    // by the read-only rule; an arm that also hands `code` to a reader keeps
    // it pinned, and that arm hands the reader a pin slot.
    let source = REGISTER_FILE
        .replace("NAME", "reader")
        .replace(
            "DECREMENT",
            "let seen = peek(code: code);\n        let c = regs^.inner[1_u64];\n        let d = c -wrap 1_u64;\n        set regs^.inner[1_u64] = d;",
        )
        .replace(
            "fn touch(regs: &Box<Slots<u64>>) -> r: u64 writes(regs) contract {",
            "fn peek(code: &Box<Slots<Op>>) -> r: u64 reads(code) {\n  return code^.inner.len;\n}\n\nfn touch(regs: &Box<Slots<u64>>) -> r: u64 writes(regs) contract {",
        );
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_reader", 4);
    assert!(
        !some_part_reloads_a_box(&module, "wf_reader", 4),
        "no part reloads a box a reader cannot replace: {module}"
    );
    let handed = (0..4).any(|arm| {
        definition(&module, &format!("wf_reader.arm.{arm}"))
            .lines()
            .any(|line| line.contains("@wf_peek(ptr %wf.pin."))
    });
    assert!(handed, "the arm hands the reader its pin slot: {module}");
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// An interpreter whose `Dec` arm replaces the box `regs` holds, returning
/// its result through memory and carrying twenty-four values it never
/// changes: `regs` cannot be kept, past the registers the unchanged values
/// wait in the frame, and the result is 404000.
const REPLACING: &str = r#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Add(k: u64);
  Dec();
  Jnz(t: u64);
  Halt();
}

enum Outcome {
  Done(value: u64);
  Failed();
}

fn run(code: &Box<Slots<Op>>, regs: &Box<Slots<u64>>, start: u64, seed: u64, steps: u64, e0: u64, e1: u64, e2: u64, e3: u64, e4: u64, e5: u64, e6: u64, e7: u64, e8: u64, e9: u64, e10: u64, e11: u64, e12: u64, e13: u64, e14: u64, e15: u64, e16: u64, e17: u64, e18: u64, e19: u64, e20: u64, e21: u64, e22: u64, e23: u64) -> r: Outcome reads(code), writes(regs) contract {
  requires start < code^.inner.len;
  requires 1_u64 <= regs^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  let acc = seed;
  let count = steps;
  loop (
    invariant code_bound: pc < n,
    invariant regs_bound: 1_u64 <= regs^.inner.len
  ) {
    match code^.inner[pc] {
      Add(k: kv) => {
        let next = pc + 1_u64;
        let t1 = acc +wrap kv^;
        let a0 = t1 +wrap e0;
        let a1 = a0 +wrap e2;
        let a2 = a1 +wrap e4;
        let a3 = a2 +wrap e6;
        let a4 = a3 +wrap e8;
        let a5 = a4 +wrap e10;
        let a6 = a5 +wrap e12;
        let a7 = a6 +wrap e14;
        let a8 = a7 +wrap e16;
        let a9 = a8 +wrap e18;
        let a10 = a9 +wrap e20;
        let a11 = a10 +wrap e22;
        let cur = regs^.inner[0_u64];
        let upd = cur +wrap 1_u64;
        set regs^.inner[0_u64] = upd;
        if next < n {
          set pc = next;
          set acc = a11;
          continue;
        }
        return Outcome::Failed();
      }
      Dec() => {
        let next = pc + 1_u64;
        let left = count -wrap 1_u64;
        let old0 = regs^.inner[0_u64];
        let bumped = old0 +wrap 100_u64;
        let fresh = box_slots_new::<u64>(capacity: 1_u64);
        place_back(window: &fresh.inner, value: bumped);
        set regs^ = move fresh;
        let d0 = acc +wrap e1;
        let d1 = d0 +wrap e3;
        let d2 = d1 +wrap e5;
        let d3 = d2 +wrap e7;
        let d4 = d3 +wrap e9;
        let d5 = d4 +wrap e11;
        let d6 = d5 +wrap e13;
        let d7 = d6 +wrap e15;
        let d8 = d7 +wrap e17;
        let d9 = d8 +wrap e19;
        let d10 = d9 +wrap e21;
        let d11 = d10 +wrap e23;
        if next < n {
          set pc = next;
          set acc = d11;
          set count = left;
          continue;
        }
        return Outcome::Failed();
      }
      Jnz(t: tv) => {
        let next = pc + 1_u64;
        if count != 0_u64 {
          set next = tv^;
        }
        if next < n {
          set pc = next;
          continue;
        }
        return Outcome::Failed();
      }
      Halt() => {
        let r0 = regs^.inner[0_u64];
        let tot = acc +wrap r0;
        let done = Outcome::Done(value: tot);
        return done;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 4_u64);
  let c0 = Op::Add(k: 3_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Dec();
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Jnz(t: 0_u64);
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Halt();
  let p3 = push(code: &code, op: c3);
  let regs = box_slots_new::<u64>(capacity: 1_u64);
  place_back(window: &regs.inner, value: 0_u64);
  if code.inner.len > 0_u64 {
    let r = run(code: &code, regs: &regs, start: 0_u64, seed: 0_u64, steps: 1000_u64, e0: 1_u64, e1: 2_u64, e2: 3_u64, e3: 4_u64, e4: 5_u64, e5: 6_u64, e6: 7_u64, e7: 8_u64, e8: 9_u64, e9: 10_u64, e10: 11_u64, e11: 12_u64, e12: 13_u64, e13: 14_u64, e14: 15_u64, e15: 16_u64, e16: 17_u64, e17: 18_u64, e18: 19_u64, e19: 20_u64, e20: 21_u64, e21: 22_u64, e22: 23_u64, e23: 24_u64);
    match r {
      Done(value: v) => {
        if v == 404000_u64 {
          return exit_status(code: 0_u8);
        }
        return exit_status(code: 1_u8);
      }
      Failed() => {
        return exit_status(code: 3_u8);
      }
    }
  }
  return exit_status(code: 2_u8);
}
"#;

#[test]
fn a_box_replaced_in_the_loop_is_reloaded_while_unchanged_values_wait_in_the_frame() {
    let module = emit(REPLACING.as_bytes());
    let base = if module.contains(" @wf_run.body(") {
        "wf_run.body"
    } else {
        "wf_run"
    };
    let (convention, _) = host_convention();
    let verdict = verdict(&module, base);
    assert!(
        convention.is_empty() || verdict.starts_with("split"),
        "{verdict}"
    );
    if verdict.starts_with("split") {
        assert_split(&module, base, 4);
        assert!(
            module.contains(&format!("{}{base}: keeps ", crate::DISPATCH_LEDGER_PREFIX)),
            "the unchanged values wait in the frame: {module}"
        );
        assert!(
            some_part_reloads_a_box(&module, base, 4),
            "a part reloads the box an arm replaces: {module}"
        );
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn a_hoisted_projection_an_arm_repeats_is_passed_once() {
    // The header projects `code`'s box for the match and every arm projects
    // it again to read the length: the arms name the hoisted projection,
    // which each part receives once.
    let source = REGISTER_FILE
        .replace("NAME", "kept")
        .replace(
            "DECREMENT",
            "let c = regs^.inner[1_u64];\n        let d = c -wrap 1_u64;\n        set regs^.inner[1_u64] = d;",
        )
        .replace("  let n = code^.inner.len;\n  let pc = start;", "  let pc = start;")
        .replace(
            "        let next = pc + 1_u64;",
            "        let n = code^.inner.len;\n        let next = pc + 1_u64;",
        );
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_kept", 4);
    let dispatch = definition(&module, "wf_kept.dispatch");
    let header = dispatch.lines().next().expect("a definition header");
    let mut names: Vec<&str> = header
        .split(", ")
        .filter_map(|parameter| parameter.rsplit(' ').next())
        .collect();
    let count = names.len();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), count, "no part parameter repeats: {header}");
    assert!(
        !some_part_reloads_a_box(&module, "wf_kept", 4),
        "no arm reloads the box the header projects: {module}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// The explicit next-iteration edge must receive the same split as an
/// implicit backedge. Runtime semantics live in the program test.
#[test]
fn continue_edges_to_a_header_match_split_into_handlers() {
    let source = include_bytes!("../../../../tests/programs/continue_interpreter.wf");
    let module = emit(source);
    let (convention, _) = host_convention();
    if !convention.is_empty() {
        assert!(verdict(&module, "wf_run").starts_with("split:"), "{module}");
        assert_interpreter_split(&module, "wf_run");
    }
}

/// An 8-byte union inside an unchanged 28-byte product ceiling: one word
/// makes 16, two words make 24, three cannot fit. Tags deliberately differ from arm
/// order. Copying Add, then replacing that copy with Sub must compute 18.
const HANDLER_CELLS: &[u8] = br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Cell {
  Halt(first: u8, second: u8, extra: u8, value: u32);
  Add(first: u8, second: u8, extra: u8, value: u32);
  Sub(first: u8, second: u8, extra: u8, value: u32);
}

fn run(code: &Box<Slots<Cell>>) -> result: u32 reads(code) contract {
  requires code^.inner.len > 0_u64;
} {
  let n = code^.inner.len;
  let pc = 0_u64;
  let acc = 0_u32;
  loop (
    invariant bound: pc < n
  ) {
    match code^.inner[pc] {
      Add(extra: e, value: v, ..) => {
        let extra = cvt::<u8, u32>(e^);
        let amount = v^ +wrap extra;
        set acc = acc +wrap amount;
        let next = pc + 1_u64;
        if next < n {
          set pc = next;
          continue;
        }
        return 0_u32;
      }
      Sub(extra: e, value: v, ..) => {
        let extra = cvt::<u8, u32>(e^);
        let amount = v^ +wrap extra;
        set acc = acc -wrap amount;
        let next = pc + 1_u64;
        if next < n {
          set pc = next;
          continue;
        }
        return 0_u32;
      }
      Halt(extra: e, value: v, ..) => {
        let extra = cvt::<u8, u32>(e^);
        let amount = v^ +wrap extra;
        return acc +wrap amount;
      }
    }
  }
}

fn make_add() -> result: Cell pure {
  return Cell::Add(first: 131_u8, second: 197_u8, extra: 2_u8, value: 7_u32);
}

fn copy_cell(cell: &Cell) -> result: Cell reads(cell) {
  return cell^;
}

fn copy_cell_into(cell: &Cell, target: &Cell) -> result: unit reads(cell), writes(target) {
  set target^ = cell^;
  return unit;
}

fn make_cell_into(target: &Cell) -> result: u32 writes(target) {
  let value = Cell::Add(first: 131_u8, second: 197_u8, extra: 2_u8, value: 7_u32);
  set target^ = value;
  match value {
    Add(extra: e, value: v, ..) => {
      let extra = cvt::<u8, u32>(e);
      return v +wrap extra;
    }
    Halt(..) => {
      return 0_u32;
    }
    Sub(..) => {
      return 0_u32;
    }
  }
}

fn tag(cell: &Cell) -> result: u32 reads(cell) {
  match cell^ {
    Add(extra: e, value: v, ..) => {
      return 1_u32;
    }
    Sub(extra: e, value: v, ..) => {
      return 2_u32;
    }
    Halt(extra: e, value: v, ..) => {
      return 3_u32;
    }
  }
}

fn push(code: &Box<Slots<Cell>>, cell: Cell) -> result: unit writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: cell);
  }
  return unit;
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Cell>(capacity: 3_u64);
  let first = make_add();
  let copied = copy_cell(cell: &first);
  let internal_copy = Cell::Halt(first: 0_u8, second: 0_u8, extra: 0_u8, value: 0_u32);
  let made = make_cell_into(target: &internal_copy);
  if made != 9_u32 {
    return exit_status(code: 3_u8);
  }
  match internal_copy {
    Add(extra: e, value: v, ..) => {
      if v != 7_u32 {
        return exit_status(code: 4_u8);
      }
      if e != 2_u8 {
        return exit_status(code: 4_u8);
      }
    }
    Halt(..) => {
      return exit_status(code: 4_u8);
    }
    Sub(..) => {
      return exit_status(code: 4_u8);
    }
  }
  copy_cell_into(cell: &copied, target: &internal_copy);
  push(code: &code, cell: internal_copy);
  push(code: &code, cell: first);
  let third = Cell::Halt(first: 131_u8, second: 197_u8, extra: 3_u8, value: 10_u32);
  push(code: &code, cell: third);
  if code.inner.len == 3_u64 {
    let replacement = Cell::Sub(first: 131_u8, second: 197_u8, extra: 1_u8, value: 3_u32);
    set code.inner[1_u64] = replacement;
    let kind = tag(cell: &code.inner[1_u64]);
    let result = run(code: &code);
    if result == 18_u32 {
      if kind == 2_u32 {
        return exit_status(code: 0_u8);
      }
    }
    return exit_status(code: 1_u8);
  }
  return exit_status(code: 2_u8);
}
"#;

/// Follow the loaded target from the cursor parameter through the word GEP
/// to the indirect call. A tag/table implementation cannot satisfy this.
fn assert_handler_load(module: &str, base: &str, offset: u64, align: u64) {
    let dispatch = definition(module, &format!("{base}.dispatch"));
    // Copies also address the word at this offset, but their loads use align 1.
    // Trace the actual call target backwards instead of taking the first GEP.
    let handler = dispatch
        .lines()
        .find_map(|line| {
            let (_, call) = line.split_once("musttail call ")?;
            let (target, _) = call.split_once('(')?;
            target.split_whitespace().next_back()
        })
        .expect("the dispatcher tail-calls its handler");
    assert!(handler.starts_with('%'), "{dispatch}");
    let slot = dispatch
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix(&format!("{handler} = load ptr, ptr "))?
                .strip_suffix(&format!(", align {align}"))
        })
        .expect("the called target is loaded with the word's alignment");
    let place = dispatch
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix(&format!("{slot} = getelementptr inbounds i8, ptr "))?
                .strip_suffix(&format!(", i64 {offset}"))
        })
        .expect("the called handler word is addressed in the received element");
    assert!(
        dispatch
            .lines()
            .next()
            .unwrap()
            .contains(&format!("ptr {place}")),
        "{dispatch}"
    );
    assert!(
        dispatch
            .lines()
            .any(|line| line.contains("musttail call ") && line.contains(&format!(" {handler}("))),
        "{dispatch}"
    );
    // A bounded copy may load the tag; dispatch must still
    // use the received element's pointer word, never a tag switch or table.
    assert!(!dispatch.contains("switch "), "{dispatch}");
    assert!(!dispatch.contains("x ptr]"), "{dispatch}");
    assert!(
        !module.contains(&format!("@{base}.dispatch.table")),
        "{module}"
    );
    assert!(
        module.contains(&format!("{base}: dispatches through the handler word")),
        "{module}"
    );
}

#[test]
fn handler_words_preserve_copies_replacements_tags_and_four_byte_alignment() {
    let (ty, mut probes) = super::system::with_ir(HANDLER_CELLS, |program| {
        let target = crate::target::TargetLayout::host().expect("host target");
        let prepared = crate::backend::emitter::prepare_dispatch_layout(program, target, false)
            .expect("composition plan");
        let selected = &prepared.program;
        let cell = selected
            .nominals()
            .iter()
            .find(|n| n.name() == "Cell")
            .unwrap();
        let layout = crate::target::union_enum_layout(target, selected, cell.id()).unwrap();
        assert_eq!((layout.size(), layout.handler_offset(), layout.handler_alignment()),
            (16, Some(8), Some(4)));
        // The same shape with exactly two payload variants has OP-9 ceiling
        // 20 rather than 28, and still admits one word in a 16-byte value.
        // This is a layout-only nominal probe; no altered function is emitted.
        let mut halo_two = selected.clone().into_owned();
        if let crate::IrNominalKind::Enum { variants } = &mut halo_two.nominals[cell.id().index()].kind {
            variants.truncate(2);
        }
        halo_two.nominal_ceilings[cell.id().index()] = crate::IrLayoutCeiling {
            size: crate::IrLayoutMagnitude::Finite(20), align: 4,
            stride: crate::IrLayoutMagnitude::Finite(20),
        };
        let two = crate::target::union_enum_layout(target, &halo_two, cell.id()).unwrap();
        assert_eq!((two.size(), two.handler_offset(), two.handler_alignment()),
            (16, Some(8), Some(4)));
        assert!(crate::target::threaded_enum_fits(target, &halo_two, cell.id()).unwrap());
        (format!("wf.t.{}", cell.link_name()), super::payload_enums::enum_layout_probes(selected))
    });
    let module = emit(HANDLER_CELLS);
    assert_handler_load(&module, "wf_run", 8, 4);
    let made = emitted_body(&module, "make_add");
    assert!(
        made.contains("store ptr @wf_run.arm.0,") && made.contains(", align 4"),
        "{made}"
    );
    let fields = [(0, "i8"), (1, "i8"), (2, "i8"), (3, "i8"), (4, "i32"), (8, "ptr")];
    // Incoming and local copies preserve every typed interval and handler word.
    let copied = emitted_body(&module, "copy_cell");
    super::layout_transfers::assert_typed_transfer(copied, &fields);
    assert_eq!(
        super::layout_transfers::transfer_region(copied).2,
        "%wf.result",
        "{copied}"
    );
    assert_eq!(
        copied.matches("  ; layout-bounded transfer from ").count(),
        1,
        "{copied}"
    );
    assert!(
        !copied.contains("@llvm.memmove.") && !copied.contains("@llvm.memcpy."),
        "{copied}"
    );
    let copied_into = emitted_body(&module, "copy_cell_into");
    // Store is an ineligible read-through observation of this Load snapshot,
    // so retain the complete private capture followed by its complete write.
    let copies: Vec<_> = copied_into
        .match_indices("  ; layout-bounded transfer from ")
        .map(|(start, _)| &copied_into[start..])
        .collect();
    assert_eq!(copies.len(), 2, "{copied_into}");
    let (_, source, captured) = super::layout_transfers::transfer_region(copies[0]);
    assert_eq!(source, "%v0", "capture the received Cell: {copied_into}");
    assert!(
        captured.starts_with("%wf.slot.")
            && copied_into.lines().any(|line| {
                line.trim()
                    .starts_with(&format!("{captured} = alloca %{ty}, align "))
            }),
        "the captured Cell has private complete storage: {copied_into}"
    );
    let (_, stored_source, destination) = super::layout_transfers::transfer_region(copies[1]);
    assert_eq!(
        (stored_source, destination),
        (captured, "%v1"),
        "write the same snapshot: {copied_into}"
    );
    for copy in copies {
        super::layout_transfers::assert_typed_transfer(copy, &fields);
    }
    assert!(
        !copied_into.contains("@llvm.memmove.") && !copied_into.contains("@llvm.memcpy."),
        "{copied_into}"
    );
    super::layout_transfers::assert_typed_transfer(
        emitted_body(&module, "make_cell_into"),
        &fields,
    );
    let main = emitted_body(&module, "main");
    assert!(
        main.contains("store ptr @wf_run.arm.1,") && main.contains("store ptr @wf_run.arm.2,"),
        "{main}"
    );
    let tag = emitted_body(&module, "tag");
    assert!(tag.contains("load i8") && tag.contains("switch i8"), "{tag}");
    assert!(!tag.contains("load ptr"), "an ordinary match reads only the tag: {tag}");
    assert!(module.contains(&format!(
        "%{ty} = type {{ i8, [7 x i8], [8 x i8], [0 x i8], [0 x %{ty}.v0] }}"
    )), "{module}");
    // Fixed layout constants plus LLVM DataLayout and the program's result
    // distinguish a coherent wrong layout from the approved representation.
    probes.insert(ty.clone(), (16, 4));
    for tag in 0..3 {
        probes.insert(format!("{ty}.v{tag}"), (8, 4));
    }
    super::payload_enums::assert_llvm_layouts(&module, probes);
}

#[test]
fn each_dispatch_family_gets_a_word_only_when_all_families_fit() {
    super::system::with_ir(HANDLER_CELLS, |program| {
        let target = crate::target::TargetLayout::host().unwrap();
        let owner = program
            .functions()
            .iter()
            .position(|f| f.name() == "run")
            .unwrap();
        let cell = program
            .nominals()
            .iter()
            .find(|n| n.name() == "Cell")
            .unwrap()
            .id();
        let mut two = program.clone();
        let mut other = two.functions[owner].clone();
        other.name = "other_run".to_owned();
        two.functions.push(other.clone());
        let prepared =
            crate::backend::emitter::prepare_dispatch_layout(&two, target, false).unwrap();
        let layout = crate::target::union_enum_layout(target, &prepared.program, cell).unwrap();
        assert_eq!((layout.size(), layout.handler_offset()), (24, Some(8)));
        let module = crate::backend::emitter::emit_prepared_llvm(&prepared, target).unwrap();
        assert_handler_load(&module, "wf_run", 8, 4);
        assert_handler_load(&module, "wf_other_run", 16, 4);
        // The public result and the private target both carry both handler words.
        for name in ["copy_cell", "copy_cell_into"] {
            super::layout_transfers::assert_typed_transfer(
                emitted_body(&module, name),
                &[
                    (0, "i8"),
                    (1, "i8"),
                    (2, "i8"),
                    (3, "i8"),
                    (4, "i32"),
                    (8, "ptr"),
                    (16, "ptr"),
                ],
            );
        }
        let made = emitted_body(&module, "make_add");
        assert!(
            made.contains("store ptr @wf_run.arm.0,")
                && made.contains("store ptr @wf_other_run.arm.0,"),
            "{made}"
        );
        let mut three = two;
        other.name = "third_run".to_owned();
        three.functions.push(other);
        let prepared =
            crate::backend::emitter::prepare_dispatch_layout(&three, target, false).unwrap();
        assert_eq!(prepared.program.nominal(cell).unwrap().handler_words, 0);
        let module = crate::backend::emitter::emit_prepared_llvm(&prepared, target).unwrap();
        for base in ["wf_run", "wf_other_run", "wf_third_run"] {
            assert_split(&module, base, 3);
            assert!(
                module.contains(&format!("@{base}.dispatch.table = ")),
                "{module}"
            );
        }
        assert!(!module.contains("store ptr @wf_run.arm."), "{module}");
    });
}

#[test]
fn unsplit_and_native_owners_leave_enums_unthreaded() {
    super::system::with_ir(HANDLER_CELLS, |program| {
        let target = crate::target::TargetLayout::host().unwrap();
        let owner = program
            .functions()
            .iter()
            .position(|f| f.name() == "run")
            .unwrap();
        let cell = program
            .nominals()
            .iter()
            .find(|n| n.name() == "Cell")
            .unwrap()
            .id();
        let mut unsplit = program.clone();
        unsplit.functions[owner].synthesis = Some(crate::IrSynthesis::Chunk);
        let prepared =
            crate::backend::emitter::prepare_dispatch_layout(&unsplit, target, false).unwrap();
        assert_eq!(prepared.program.nominal(cell).unwrap().handler_words, 0);
        let module = crate::backend::emitter::emit_prepared_llvm(&prepared, target).unwrap();
        assert!(
            verdict(&module, "wf_run").contains("compiler-synthesized"),
            "{module}"
        );
        assert!(!module.contains("store ptr @wf_run.arm."), "{module}");
        let mut foreign = program.clone();
        let mut native = foreign.functions[owner].clone();
        native.name = "native_run".to_owned();
        native.blocks.clear();
        foreign.functions.push(native);
        let prepared =
            crate::backend::emitter::prepare_dispatch_layout(&foreign, target, false).unwrap();
        assert_eq!(prepared.program.nominal(cell).unwrap().handler_words, 0);
    });
}

#[test]
fn handler_words_use_body_symbols_and_fragment_mode_keeps_tables() {
    let source = enum_interpreter();
    let inputs = [crate::SourceInput::new(
        "handler-bodies.wf",
        source.as_bytes(),
    )];
    let compile = |fragments| {
        crate::compile_for_emission(
            &inputs,
            crate::CompilerLimits::default(),
            crate::OverlapLowering::Off,
            None,
            fragments,
        )
        .unwrap()
        .0
    };
    let whole = compile(false);
    let fragments = compile(true);
    // The destination wrapper is for Outcome; Op's selected representation
    // must not make its constructor guess the public wrapper's arm symbols.
    if verdict(&whole, "wf_run.body").starts_with("split") {
        assert!(whole.contains("store ptr @wf_run.body.arm."), "{whole}");
        assert!(!whole.contains("store ptr @wf_run.arm."), "{whole}");
        for module in [&whole, &crate::LlvmModule::decode(&whole.encode()).unwrap()] {
            assert!(crate::split_module(module, crate::FragmentGranularity::Function).is_err());
        }
    } else {
        assert!(!whole.contains("dispatches through the handler word"));
    }
    assert!(!fragments.contains("dispatches through the handler word"));
    assert!(!fragments.contains("store ptr @wf_run.body.arm."));
    if verdict(&fragments, "wf_run.body").starts_with("split") {
        assert_split(&fragments, "wf_run.body", 4);
    }
    for granularity in [
        crate::FragmentGranularity::Function,
        crate::FragmentGranularity::Module,
    ] {
        crate::split_module(&fragments, granularity).expect("ordinary layouts remain splittable");
    }
}

#[test]
fn nested_enum_words_use_the_language_ceiling_not_the_smaller_child_layout() {
    let source = br#"enum Inner {
  A(value: u64);
  B(value: u64);
  C(value: u64);
}

enum Outer {
  Left(inner: Inner);
  Right(inner: Inner);
}

fn walk(op: &Outer, count: u64) -> result: u64 reads(op) {
  let left = count;
  loop {
    match op^ {
      Left(inner: v) => {
        if left > 0_u64 {
          set left = left -wrap 1_u64;
          continue;
        }
        return 1_u64;
      }
      Right(inner: v) => {
        return 2_u64;
      }
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    super::system::with_ir(source, |program| {
        let target = crate::target::TargetLayout::host().unwrap();
        let outer = program
            .nominals()
            .iter()
            .find(|n| n.name() == "Outer")
            .unwrap()
            .id();
        let owner = program
            .functions()
            .iter()
            .find(|f| f.name() == "walk")
            .unwrap();
        let mut three = program.clone();
        for name in ["second_walk", "third_walk"] {
            let mut other = owner.clone();
            other.name = name.to_owned();
            three.functions.push(other);
        }
        let prepared =
            crate::backend::emitter::prepare_dispatch_layout(&three, target, false).unwrap();
        // Inner: selected 16, ceiling 32. Outer: selected union 24,
        // selected-child product 40, language ceiling 72. Three words give
        // 48: legal under OP-9, refused by the prototype's 40-byte bound.
        let layout = crate::target::union_enum_layout(target, &prepared.program, outer).unwrap();
        assert_eq!((layout.size(), layout.handler_offset()), (48, Some(24)));
        assert_eq!(prepared.program.nominal(outer).unwrap().handler_words, 3);
        assert_eq!(
            prepared.program.nominal_ceilings[outer.index()].size,
            crate::IrLayoutMagnitude::Finite(72)
        );
        let module = crate::backend::emitter::emit_prepared_llvm(&prepared, target).unwrap();
        for base in ["wf_walk", "wf_second_walk", "wf_third_walk"] {
            assert!(
                module.contains(&format!("{base}: dispatches through the handler word")),
                "{module}"
            );
            assert!(
                !module.contains(&format!("@{base}.dispatch.table")),
                "{module}"
            );
        }
    });
}

/// The result nominal has room for a handler word (union 16 + word 8,
/// product ceiling 24). Both primitive outcomes reach the split helper.
const CHECKED_HANDLER_RESULT: &str = r#"fn handler_result_make(input: INPUT_TYPE) -> result: Result<OUTPUT_TYPE, ERROR_TYPE> pure {
  return CHECKED_EXPRESSION;
}

fn handler_result_run(value: &Result<OUTPUT_TYPE, ERROR_TYPE>, count: u64) -> result: OUTPUT_TYPE reads(value) {
  let remaining = count;
  loop {
    match value^ {
      Ok(value: payload) => {
        if remaining > 0_u64 {
          set remaining = remaining -wrap 1_u64;
          continue;
        }
        return payload^;
      }
      Err(error: problem) => {
        break;
      }
    }
  }
  return 99_OUTPUT_TYPE;
}

fn main() -> status: std::process::ExitStatus pure {
  let success = handler_result_make(input: SUCCESS_INPUT);
  let failure = handler_result_make(input: FAILURE_INPUT);
  let good = handler_result_run(value: &success, count: 2_u64);
  let bad = handler_result_run(value: &failure, count: 2_u64);
  if good == SUCCESS_OUTPUT {
    if bad == 99_OUTPUT_TYPE {
      return std::process::exit_status(code: 0_u8);
    }
  }
  return std::process::exit_status(code: 1_u8);
}
"#;

fn assert_checked_handler_result(
    input: &str,
    output: &str,
    error: &str,
    expression: &str,
    success: &str,
    failure: &str,
    expected: &str,
) {
    let source = CHECKED_HANDLER_RESULT
        .replace("INPUT_TYPE", input)
        .replace("OUTPUT_TYPE", output)
        .replace("ERROR_TYPE", error)
        .replace("CHECKED_EXPRESSION", expression)
        .replace("SUCCESS_INPUT", success)
        .replace("FAILURE_INPUT", failure)
        .replace("SUCCESS_OUTPUT", expected);
    let module = emit(source.as_bytes());
    assert_split(&module, "wf_handler_result_run", 2);
    assert!(
        module.contains("wf_handler_result_run: dispatches through the handler word"),
        "{module}"
    );
    let producer = emitted_body(&module, "handler_result_make");
    for arm in 0..2 {
        assert!(
            producer.contains(&format!("store ptr @wf_handler_result_run.arm.{arm},")),
            "{producer}"
        );
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn checked_integer_results_initialize_handler_words() {
    // Before F1 this fails during emission with InvalidIr, before linking.
    assert_checked_handler_result(
        "u64",
        "u64",
        "Overflow",
        "input +checked 1_u64",
        "6_u64",
        "18446744073709551615_u64",
        "7_u64",
    );
}

#[test]
fn checked_conversion_results_initialize_handler_words() {
    // i64 -> u64 has both outcomes while retaining room for the word.
    // Before F1 the checked-conversion producer fails with InvalidIr.
    assert_checked_handler_result(
        "i64",
        "u64",
        "NarrowError",
        "cvt.checked::<i64, u64>(input)",
        "7_i64",
        "-1_i64",
        "7_u64",
    );
}

#[test]
fn checked_absolute_results_initialize_handler_words() {
    // A different intrinsic producer, formerly another insertvalue path.
    assert_checked_handler_result(
        "i64",
        "i64",
        "Overflow",
        "iabs.checked(input)",
        "-7_i64",
        "-9223372036854775808_i64",
        "7_i64",
    );
}

#[test]
fn checked_division_results_initialize_handler_words() {
    // The successful division remains guarded; both branches construct the
    // same planned layout. Before F1 emission refuses its memory-only result.
    assert_checked_handler_result(
        "i64",
        "i64",
        "DivError",
        "14_i64 /checked input",
        "2_i64",
        "0_i64",
        "7_i64",
    );
}

const RUNTIME_HANDLER_RESULT: &[u8] = br#"const handler_map_key: Array<u8, 1> =[97_u8];

enum HandlerMapInner {
  First(value: u64);
  Second(value: u64);
  Third(value: u64);
}

enum HandlerMapOuter {
  Left(inner: HandlerMapInner);
  Right(inner: HandlerMapInner);
}

enum HandlerIndependent {
  First(value: u64);
  Second(value: u64);
  Third(value: u64);
}

fn handler_map_run(value: &Option<HandlerMapInner>, count: u64) -> result: u64 reads(value) {
  let remaining = count;
  loop {
    match value^ {
      Some(value: payload) => {
        if remaining > 0_u64 {
          set remaining = remaining -wrap 1_u64;
          continue;
        }
        match payload^ {
          First(value: number) => {
            return number^;
          }
          Second(value: number) => {
            return number^;
          }
          Third(value: number) => {
            return number^;
          }
        }
      }
      None() => {
        break;
      }
    }
  }
  return 11_u64;
}

fn handler_outer_run(value: &HandlerMapOuter, count: u64) -> result: u64 reads(value) {
  let remaining = count;
  loop {
    match value^ {
      Left(inner: payload) => {
        if remaining > 0_u64 {
          set remaining = remaining -wrap 1_u64;
          continue;
        }
        return 13_u64;
      }
      Right(inner: payload) => {
        break;
      }
    }
  }
  return 17_u64;
}

fn handler_independent_run(value: &HandlerIndependent, count: u64) -> result: u64 reads(value) {
  let remaining = count;
  loop {
    match value^ {
      First(value: number) => {
        if remaining > 0_u64 {
          set remaining = remaining -wrap 1_u64;
          continue;
        }
        return number^;
      }
      Second(value: number) => {
        return number^;
      }
      Third(value: number) => {
        break;
      }
    }
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store = shared_map_new::<HandlerMapInner>(capacity: 2_u64);
  let absent = 0_u64;
  let fresh = 0_u64;
  let present = 0_u64;
  let key = &handler_map_key[0_u64..1_u64];
  atomic slot = &store[key] {
    set absent = handler_map_run(value: slot, count: 2_u64);
  }
  atomic slot = &store[key] {
    set fresh = handler_map_run(value: slot, count: 2_u64);
    let content = HandlerMapInner::Second(value: 7_u64);
    set slot^ = Some<HandlerMapInner>(value: content);
  }
  atomic slot = &store[key] {
    set present = handler_map_run(value: slot, count: 2_u64);
  }
  let unrelated = HandlerIndependent::First(value: 19_u64);
  let control = handler_independent_run(value: &unrelated, count: 2_u64);
  let content = HandlerMapInner::Third(value: 23_u64);
  let outer = HandlerMapOuter::Left(inner: content);
  let enclosed = handler_outer_run(value: &outer, count: 2_u64);
  if absent == 11_u64 {
    if fresh == 11_u64 {
      if present == 7_u64 {
        if control == 19_u64 {
          if enclosed == 13_u64 {
            return std::process::exit_status(code: 0_u8);
          }
        }
      }
    }
  }
  return std::process::exit_status(code: 1_u8);
}
"#;

#[test]
fn runtime_map_values_keep_ordinary_layout_without_disabling_unrelated_handlers() {
    // Without F2, Option<HandlerMapInner> receives a word: the assertion fails,
    // and absent/fresh entries would load a null handler from runtime zeros.
    let module = emit(RUNTIME_HANDLER_RESULT);
    for base in ["wf_handler_map_run", "wf_handler_outer_run"] {
        assert_split(&module, base, 2);
        assert!(
            module.contains(&format!("@{base}.dispatch.table = ")),
            "{module}"
        );
        assert!(
            !module.contains(&format!("{base}: dispatches through the handler word")),
            "{module}"
        );
    }
    // A blanket shutdown of handler words in a runtime-using program fails
    // this control. Common primitive leaves must not connect the nominals.
    assert_split(&module, "wf_handler_independent_run", 3);
    assert!(
        module.contains("wf_handler_independent_run: dispatches through the handler word"),
        "{module}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// The same provisional-result selection in a dispatch arm must write into
/// the enclosing call's result destination, not into a part-local temporary.
#[test]
fn selection_in_a_split_arm_passes_the_result_destination_to_its_producer() {
    let source = format!(
        "{}{}",
        super::payload_enums::SELECT_STEP,
        r#"
enum Command {
  Again();
  Select();
}

fn dispatch(command: Command, n: u64) -> result: Step pure {
  loop {
    match command {
      Again() => {
        set command = Command::Select();
        continue;
      }
      Select() => {
        let step = prepare(n: n);
        let final_step = step;
        match step {
          Error() => {
            set final_step = unwind(n: n);
          }
          Jump(..) => {
          }
          Done(..) => {
          }
          Stop() => {
          }
          Budget() => {
          }
        }
        return final_step;
      }
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  for (n in 0_u64..5_u64) {
    let select = Command::Select();
    let direct = dispatch(command: select, n: n);
    let first = valid_step(step: direct, n: n);
    if bnot(first) {
      return std::process::exit_status(code: 1_u8);
    }
    let again = Command::Again();
    let repeated = dispatch(command: again, n: n);
    let second = valid_step(step: repeated, n: n);
    if bnot(second) {
      return std::process::exit_status(code: 2_u8);
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#
    );
    let module = super::payload_enums::retain_step_producers(&emit(source.as_bytes()));
    assert_split(&module, "wf_dispatch", 2);
    super::payload_enums::assert_step_destination(definition(&module, "wf_dispatch.arm.1"));
    let optimized = super::host_optimized_module(&module);
    super::payload_enums::assert_step_destination(definition(&optimized, "wf_dispatch.arm.1"));
    // The base retains both Step join parameters within this arm, so its raw
    // producer destination and copy assertions fail even if LLVM hides a copy.
    let output = compile_and_run(&module);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(
        output.stdout.is_empty() && output.stderr.is_empty(),
        "{output:?}"
    );
}

#[test]
fn bounded_scan_results_initialize_handler_words() {
    // ScanStep may acquire a handler word just like a source payload enum.
    // Constructing only an SSA { tag, next, bytes } leaves that word absent.
    let source = br#"fn scan_step_run(value: &ScanStep, count: u64) -> result: u64 reads(value) {
  let remaining = count;
  loop {
    match value^ {
      Next(next: cursor) => {
        if remaining > 0_u64 {
          set remaining = remaining -wrap 1_u64;
          continue;
        }
        return cursor^;
      }
      Needs(bytes: required) => {
        return 99_u64;
      }
    }
  }
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store = shared_map_new::<u8>(capacity: 1_u64);
  let keys = key_set_new(capacity: 0_u64);
  let key = array_filled::<u8, 1>(value: 255_u8);
  let code = 1_u8;
  atomic map = &store {
    let name = &key[0_u64..1_u64];
    set map^[name] = Some<u8>(value: 1_u8);
    let needs = map_scan_within::<u8>(map: map, cursor: 0_u64, count: 1_u64, limit: 0_u64, keys: &keys);
    let refused = scan_step_run(value: &needs, count: 2_u64);
    let required = 0_u64;
    match needs {
      Next(next: cursor) => {
      }
      Needs(bytes: wanted) => {
        set required = wanted;
      }
    }
    if refused == 99_u64 {
      if required > 0_u64 {
        let next = map_scan_within::<u8>(map: map, cursor: 0_u64, count: 1_u64, limit: required, keys: &keys);
        let cursor = scan_step_run(value: &next, count: 2_u64);
        if cursor == 0_u64 {
          if keys.len == 1_u64 {
            set code = 0_u8;
          }
        }
      }
    }
  }
  return std::process::exit_status(code: code);
}
"#;
    let module = emit(source);
    assert_split(&module, "wf_scan_step_run", 2);
    assert!(
        module.contains("wf_scan_step_run: dispatches through the handler word"),
        "{module}"
    );
    for arm in 0..2 {
        assert!(
            module.contains(&format!("store ptr @wf_scan_step_run.arm.{arm},")),
            "{module}"
        );
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// The pointer every call of `callee` in `part` passes first.
fn first_pointer_arguments<'part>(part: &'part str, callee: &str) -> Vec<&'part str> {
    let call = format!("@{callee}(ptr ");
    part.lines()
        .filter_map(|line| line.split_once(call.as_str()))
        .map(|(_, arguments)| {
            arguments
                .split([',', ')'])
                .next()
                .expect("a pointer operand")
        })
        .collect()
}

/// Whether `part` reaches the frame slot `pointer` through the shared frame,
/// deriving it from `%wf.frame`, rather than allocating it itself.
fn reached_through_frame(part: &str, pointer: &str) -> bool {
    let defined = format!("{pointer} = ");
    let definition = part
        .lines()
        .map(str::trim_start)
        .find_map(|line| line.strip_prefix(defined.as_str()))
        .unwrap_or_else(|| panic!("{pointer} is defined in the part: {part}"));
    if definition.starts_with("alloca ") {
        return false;
    }
    assert!(
        definition.starts_with("getelementptr inbounds {")
            && definition.contains(", ptr %wf.frame, i32 0, i32 "),
        "{pointer} is the part's own or the shared frame's: {part}"
    );
    true
}

/// An interpreter whose looping arms fall through to one join after the
/// `match`, the shape of Halo's `run`: the join calls `checked_step`, whose
/// `Result` of a four-word `Cursor` comes back through a destination, and
/// continues from the `Ok` cursor. `Inc 3; Skip; Inc 10; Halt` from 5
/// counts three steps and returns 18 + 3 = 21.
const JOIN_INTERPRETER: &[u8] = br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Inc(k: u64);
  Skip();
  Halt();
}

struct Cursor {
  pc: u64;
  acc: u64;
  steps: u64;
  spare: u64;
}

fn checked_step(next: u64, acc: u64, steps: u64, n: u64) -> result: Result<Cursor, u64> pure {
  if next < n {
    let cursor = Cursor(pc: next, acc: acc, steps: steps, spare: 0_u64);
    return Ok<Cursor, u64>(value: cursor);
  }
  return Err<Cursor, u64>(error: acc);
}

fn run(code: &Box<Slots<Op>>, start: u64, seed: u64) -> r: u64 reads(code) contract {
  requires start < code^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  let acc = seed;
  let steps = 0_u64;
  loop (
    invariant code_bound: pc < n
  ) {
    let next = pc + 1_u64;
    let updated = acc;
    match code^.inner[pc] {
      Inc(k: kv) => {
        set updated = acc +wrap kv^;
      }
      Skip() => {
      }
      Halt() => {
        let tally = acc +wrap steps;
        return tally;
      }
    }
    let counted = steps +wrap 1_u64;
    match checked_step(next: next, acc: updated, steps: counted, n: n) {
      Ok(value: cursor) => {
        let target = cursor.pc;
        if target < n {
          set pc = target;
          set acc = cursor.acc;
          set steps = cursor.steps;
          continue;
        }
        return 1_u64;
      }
      Err(error: last) => {
        return last;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 4_u64);
  let c0 = Op::Inc(k: 3_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Skip();
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Inc(k: 10_u64);
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Halt();
  let p3 = push(code: &code, op: c3);
  if code.inner.len > 0_u64 {
    let r = run(code: &code, start: 0_u64, seed: 5_u64);
    if r == 21_u64 {
      return exit_status(code: 0_u8);
    }
    return exit_status(code: 1_u8);
  }
  return exit_status(code: 2_u8);
}
"#;

#[test]
fn a_join_s_temporaries_are_each_arm_s_own_allocation() {
    // The join's `Result` is written and read within each arm that holds a
    // copy of the join, so no transfer carries it. Counting the parts that
    // use it, both looping arms, kept it in the shared frame, which fails
    // the arms' assertion below.
    let module = emit(JOIN_INTERPRETER);
    let (convention, _) = host_convention();
    let verdict = verdict(&module, "wf_run");
    assert!(
        convention.is_empty() || verdict.starts_with("split"),
        "{verdict}"
    );
    if verdict.starts_with("split") {
        assert_split(&module, "wf_run", 3);
        let mut joins = 0;
        for arm in 0..3 {
            let part = definition(&module, &format!("wf_run.arm.{arm}"));
            for result in first_pointer_arguments(part, "wf_checked_step") {
                joins += 1;
                assert!(
                    !reached_through_frame(part, result),
                    "the join's Result is the arm's own allocation: {part}"
                );
            }
        }
        assert_eq!(joins, 2, "both looping arms hold the join: {module}");
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// A loop whose values cross transfers in both directions a split has: the
/// header builds `snapshot` in the dispatch function and the arms read it
/// after the tail call into them, and `Shift` writes `carried` before its
/// tail call of the dispatch function while `Mix` and `Halt` read it in a
/// later part. With `weigh(make_quad(a, b))` equal to 2a + 3b + 1,
/// `Shift 1; Shift 2; Mix; Halt` from 5 returns 447 + 181 = 628.
const CARRIED_QUADS: &[u8] = br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Shift(k: u64);
  Mix();
  Halt();
}

struct Quad {
  a: u64;
  b: u64;
  c: u64;
  d: u64;
}

fn make_quad(a: u64, b: u64) -> result: Quad pure {
  let c = a +wrap b;
  let d = b +wrap 1_u64;
  return Quad(a: a, b: b, c: c, d: d);
}

fn weigh(quad: Quad) -> result: u64 pure {
  let ab = quad.a +wrap quad.b;
  let cd = quad.c +wrap quad.d;
  return ab +wrap cd;
}

fn run(code: &Box<Slots<Op>>, start: u64, seed: u64) -> r: u64 reads(code) contract {
  requires start < code^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  let acc = seed;
  let carried = make_quad(a: seed, b: 1_u64);
  loop (
    invariant code_bound: pc < n
  ) {
    let next = pc + 1_u64;
    let snapshot = make_quad(a: pc, b: acc);
    match code^.inner[pc] {
      Shift(k: kv) => {
        let weight = weigh(quad: snapshot);
        let total = acc +wrap weight;
        let shift = kv^;
        let fresh = make_quad(a: total, b: shift);
        if next < n {
          set pc = next;
          set acc = total;
          set carried = fresh;
          continue;
        }
        return 0_u64;
      }
      Mix() => {
        let weight = weigh(quad: snapshot);
        let kept = weigh(quad: carried);
        let total = weight +wrap kept;
        if next < n {
          set pc = next;
          set acc = total;
          continue;
        }
        return 0_u64;
      }
      Halt() => {
        let kept = weigh(quad: carried);
        let total = acc +wrap kept;
        return total;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 4_u64);
  let c0 = Op::Shift(k: 1_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Shift(k: 2_u64);
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Mix();
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Halt();
  let p3 = push(code: &code, op: c3);
  if code.inner.len > 0_u64 {
    let r = run(code: &code, start: 0_u64, seed: 5_u64);
    if r == 628_u64 {
      return exit_status(code: 0_u8);
    }
    return exit_status(code: 1_u8);
  }
  return exit_status(code: 2_u8);
}
"#;

#[test]
fn a_slot_read_after_a_transfer_stays_in_the_shared_frame() {
    // `snapshot` is written by the dispatch function and read by the arm it
    // tail-calls, and only the storage plan's analysis keeps its slot
    // shared: made part-local, the slot is an allocation of the dispatch
    // function's own, which fails the assertion on that function below.
    // `carried` is written by one arm and read by a later one, but the
    // enclosing function writes its slot before the loop, which keeps it in
    // the shared frame whatever the analysis decides, so its reads guard
    // only that; `the_storage_plan_names_the_slots_a_split_s_transfers_carry`
    // reads the analysis's answer for a header parameter directly.
    let module = emit(CARRIED_QUADS);
    let (convention, _) = host_convention();
    let verdict = verdict(&module, "wf_run");
    assert!(
        convention.is_empty() || verdict.starts_with("split"),
        "{verdict}"
    );
    if verdict.starts_with("split") {
        assert_split(&module, "wf_run", 3);
        let dispatch = definition(&module, "wf_run.dispatch");
        let built = first_pointer_arguments(dispatch, "wf_make_quad");
        assert_eq!(
            built.len(),
            1,
            "the header builds the snapshot once per dispatch: {dispatch}"
        );
        assert!(
            reached_through_frame(dispatch, built[0]),
            "the snapshot the arms read is in the shared frame: {dispatch}"
        );
        let mut reads = 0;
        for arm in 0..3 {
            let part = definition(&module, &format!("wf_run.arm.{arm}"));
            for read in first_pointer_arguments(part, "wf_weigh") {
                reads += 1;
                assert!(
                    reached_through_frame(part, read),
                    "a value written before a transfer is read through the frame: {part}"
                );
            }
        }
        assert_eq!(reads, 4, "four Quads are weighed: {module}");
    }
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// A loop whose `Quad`s each meet one kind of transfer, or none: `state`, a
/// header parameter only the header reads, is written by each looping arm
/// before its tail call of the dispatch function; `snapshot` is built by the
/// header and read by `Mix` after the tail call into it; `probe` is built
/// and read within `Mix`. With `weigh(make_quad(a, b))` equal to
/// 2a + 3b + 1, `Shift 4; Mix; Halt` from 5 returns 120 + 364 = 484.
const CROSSINGS: &[u8] = br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

enum Op {
  Shift(k: u64);
  Mix();
  Halt();
}

struct Quad {
  a: u64;
  b: u64;
  c: u64;
  d: u64;
}

fn make_quad(a: u64, b: u64) -> result: Quad pure {
  let c = a +wrap b;
  let d = b +wrap 1_u64;
  return Quad(a: a, b: b, c: c, d: d);
}

fn probe_quad(a: u64, b: u64) -> result: Quad pure {
  let c = a +wrap 2_u64;
  return Quad(a: a, b: b, c: c, d: b);
}

fn weigh(quad: Quad) -> result: u64 pure {
  let ab = quad.a +wrap quad.b;
  let cd = quad.c +wrap quad.d;
  return ab +wrap cd;
}

fn run(code: &Box<Slots<Op>>, start: u64, seed: u64) -> r: u64 reads(code) contract {
  requires start < code^.inner.len;
} {
  let n = code^.inner.len;
  let pc = start;
  let acc = seed;
  let state = make_quad(a: seed, b: 1_u64);
  loop (
    invariant code_bound: pc < n
  ) {
    let next = pc + 1_u64;
    let base = weigh(quad: state);
    let snapshot = make_quad(a: pc, b: acc);
    match code^.inner[pc] {
      Shift(k: kv) => {
        let shift = kv^;
        let fresh = make_quad(a: base, b: shift);
        if next < n {
          set pc = next;
          set state = fresh;
          continue;
        }
        return 0_u64;
      }
      Mix() => {
        let weight = weigh(quad: snapshot);
        let probe = probe_quad(a: weight, b: base);
        let mixed = weigh(quad: probe);
        let renewed = make_quad(a: mixed, b: base);
        if next < n {
          set pc = next;
          set acc = mixed;
          set state = renewed;
          continue;
        }
        return 0_u64;
      }
      Halt() => {
        let total = acc +wrap base;
        return total;
      }
    }
  }
}

fn push(code: &Box<Slots<Op>>, op: Op) -> ok: Bool writes(code) {
  if code^.inner.len < code^.inner.cap {
    place_back(window: &code^.inner, value: op);
    return True();
  }
  return False();
}

fn main() -> status: ExitStatus pure {
  let code = box_slots_new::<Op>(capacity: 3_u64);
  let c0 = Op::Shift(k: 4_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Mix();
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Halt();
  let p2 = push(code: &code, op: c2);
  if code.inner.len > 0_u64 {
    let r = run(code: &code, start: 0_u64, seed: 5_u64);
    if r == 484_u64 {
      return exit_status(code: 0_u8);
    }
    return exit_status(code: 1_u8);
  }
  return exit_status(code: 2_u8);
}
"#;

#[test]
fn the_storage_plan_names_the_slots_a_split_s_transfers_carry() {
    // Read from the storage plan itself: in the emitted split the enclosing
    // function's write of `state` before the loop keeps its slot shared
    // whatever the analysis decides, so only this reading fails when the
    // analysis leaves a header parameter out.
    super::system::with_ir(CROSSINGS, |program| {
        let run = program
            .functions()
            .iter()
            .find(|function| function.name() == "run")
            .expect("the fixture's run");
        let header = crate::backend::emitter::dispatch::storage_parts(run)
            .expect("run's storage parts")
            .iter()
            .position(Option::is_none)
            .expect("run's loop is a dispatch loop");
        let plan = crate::backend::storage::FunctionStoragePlan::build(program, run)
            .expect("run's storage plan");
        let across = plan
            .allocations_across(program, run, header, false)
            .expect("the allocations run's transfers carry");
        let allocation = |value: crate::IrValueId| {
            plan.allocation_root(plan.slot(value).expect("a Quad is held in a slot"))
        };
        let calls = |callee: &str| {
            let mut found = Vec::new();
            for (index, block) in run.blocks().iter().enumerate() {
                for instruction in block.instructions() {
                    if let crate::IrInstruction::Define {
                        result,
                        operation: crate::IrOperation::Call { function, .. },
                        ..
                    } = instruction
                        && program
                            .functions()
                            .get(*function as usize)
                            .is_some_and(|called| called.name() == callee)
                    {
                        found.push((index, *result));
                    }
                }
            }
            found
        };
        let held: Vec<crate::IrValueId> = run.blocks()[header]
            .parameters()
            .iter()
            .map(|(value, _)| *value)
            .filter(|value| plan.slot(*value).is_some())
            .collect();
        let [state] = held.as_slice() else {
            panic!("`state` is the header's one parameter held in a slot");
        };
        let snapshot = calls("make_quad")
            .into_iter()
            .find_map(|(block, result)| (block == header).then_some(result))
            .expect("the header builds `snapshot`");
        let probes = calls("probe_quad");
        let [(_, probe)] = probes.as_slice() else {
            panic!("`Mix` builds one `probe`");
        };
        assert!(
            across.contains(&allocation(*state)),
            "a header parameter crosses into the header: {across:?}"
        );
        assert!(
            across.contains(&allocation(snapshot)),
            "a value the header builds crosses into the arm reading it: {across:?}"
        );
        assert!(
            !across.contains(&allocation(*probe)),
            "a value written and read within one arm stays in it: {across:?}"
        );
    });
    let module = emit(CROSSINGS);
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn integer_match_keeps_exact_constants_and_emits_one_width_correct_switch() {
    for (ty, low, high, width) in [
        ("i8", "-128_i8", "127_i8", 8),
        ("u8", "0_u8", "255_u8", 8),
        ("i16", "-32768_i16", "32767_i16", 16),
        ("u16", "0_u16", "65535_u16", 16),
        ("i32", "-2147483648_i32", "2147483647_i32", 32),
        ("u32", "0_u32", "4294967295_u32", 32),
        (
            "i64",
            "-9223372036854775808_i64",
            "9223372036854775807_i64",
            64,
        ),
        ("u64", "0_u64", "18446744073709551615_u64", 64),
    ] {
        let source = format!(
            r#"const high: {ty} = {high};

fn identity(code: {ty}) -> result: {ty} pure {{
  return code;
}}

fn choose(code: {ty}) -> result: u8 pure {{
  let answer = match identity(code: code) {{
    {low} => {{
      give 1_u8;
    }}
    high => {{
      give 2_u8;
    }}
    else => {{
      give 3_u8;
    }}
  }}
  return answer;
}}
"#
        );
        super::system::with_ir(source.as_bytes(), |program| {
            let choose = program
                .functions()
                .iter()
                .find(|function| function.name() == "choose")
                .unwrap();
            let switches: Vec<_> = choose
                .blocks()
                .iter()
                .filter_map(|block| {
                    if let crate::IrTerminator::IntegerMatch {
                        targets, default, ..
                    } = block.terminator()
                    {
                        Some((targets, default))
                    } else {
                        None
                    }
                })
                .collect();
            assert_eq!(switches.len(), 1);
            assert_eq!(switches[0].0.len(), 2);
            assert!(switches[0].1.is_some());
            let expected_low = low.split('_').next().unwrap().parse::<i128>().unwrap();
            let expected_high = high.split('_').next().unwrap().parse::<i128>().unwrap();
            assert_eq!(switches[0].0[0].value(), expected_low);
            assert_eq!(switches[0].0[1].value(), expected_high);
        });
        let module = emit(source.as_bytes());
        let body = emitted_body(&module, "choose");
        assert_eq!(
            body.matches(&format!("switch i{width} ")).count(),
            1,
            "{body}"
        );
        assert_eq!(
            body.matches("@wf_identity(").count(),
            1,
            "scrutinee evaluated once: {body}"
        );
        assert!(
            !body.contains("unreachable"),
            "else is the real default: {body}"
        );
    }
}

#[test]
fn exhaustive_u8_integer_match_has_an_unreachable_default() {
    let mut source = String::from("fn choose(code: u8) -> result: u8 pure {\n  match code {\n");
    for value in 0..=255 {
        source.push_str(&format!(
            "    {value}_u8 => {{\n      return {value}_u8;\n    }}\n"
        ));
    }
    source.push_str("  }\n}\n");
    super::system::with_ir(source.as_bytes(), |program| {
        let choose = program
            .functions()
            .iter()
            .find(|function| function.name() == "choose")
            .unwrap();
        let switch = choose
            .blocks()
            .iter()
            .find_map(|block| {
                if let crate::IrTerminator::IntegerMatch {
                    targets, default, ..
                } = block.terminator()
                {
                    Some((targets, default))
                } else {
                    None
                }
            })
            .unwrap();
        assert_eq!(switch.0.len(), 256);
        assert_eq!(*switch.1, None);
    });
    let module = emit(source.as_bytes());
    let body = emitted_body(&module, "choose");
    assert_eq!(body.matches("switch i8 ").count(), 1, "{body}");
    assert!(body.contains("unreachable"), "{body}");
}

#[test]
fn sparse_integer_dispatch_loop_keeps_ordinary_switch_and_continuation_semantics() {
    let source = br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn run(start: u64) -> result: u8 pure {
  let code = start;
  loop {
    match code {
      1196312912_u64 => {
        set code = 1330135877_u64;
        continue;
      }
      1330135877_u64 => {
        return 7_u8;
      }
      else => {
        return 9_u8;
      }
    }
  }
}

fn main() -> status: ExitStatus pure {
  let selected = run(start: 1196312912_u64);
  let fallback = run(start: 0_u64);
  if selected == 7_u8 {
    if fallback == 9_u8 {
      return exit_status(code: 0_u8);
    }
  }
  return exit_status(code: 1_u8);
}
"#;
    let module = emit(source);
    let body = emitted_body(&module, "run");
    assert!(body.contains("switch i64 "), "{body}");
    assert!(
        !module.contains("@wf_run.dispatch("),
        "integer loop is emitted whole: {module}"
    );
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// The assembly the host's optimizer and assembler produce for one emitted
/// module at the shipped optimization level.
fn host_assembly(module: &str) -> String {
    let directory = super::test_directory();
    let input = directory.join("program.ll");
    std::fs::write(&input, module).expect("write the module");
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let output = std::process::Command::new(crate::clang_executable())
        .arg("-x")
        .arg("ir")
        .arg(&input)
        .args(crate::HOST_OPTIMIZATION_ARGUMENTS)
        .arg("-S")
        .arg("-o")
        .arg("-")
        .output()
        .expect("invoke host clang");
    assert!(
        output.status.success(),
        "clang rejected the module:\n{}\n{module}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::remove_dir_all(&directory).expect("remove the assembly directory");
    String::from_utf8(output.stdout).expect("assembly is UTF-8")
}

/// Each function of the assembly whose label names a dispatch part
/// (`<base>.arm.<n>`, with its cold split) and how many pushes and pops of
/// `%rbp` it holds.
fn part_rbp_saves(assembly: &str) -> Vec<(String, usize)> {
    let mut parts = Vec::new();
    let mut current: Option<(String, usize)> = None;
    for line in assembly.lines() {
        let code = line.split('#').next().unwrap_or("").trim();
        if let Some(label) = code.strip_suffix(':').filter(|label| label.contains(".arm.")) {
            parts.extend(current.take());
            current = Some((label.to_owned(), 0));
        } else if code.starts_with(".Lfunc_end") {
            parts.extend(current.take());
        } else if let Some((_, saves)) = current.as_mut() {
            let mut words = code.split_whitespace();
            if matches!(words.next(), Some("pushq" | "push" | "popq" | "pop"))
                && words.next() == Some("%rbp")
            {
                *saves += 1;
            }
        }
    }
    parts.extend(current);
    parts
}

/// x86-64 System V (psABI 3.2.1): RBP is callee-saved and a part that uses it
/// as a scratch register under the ordinary `preserve_none` convention saves
/// and restores it on every transfer; with the attribute written on every
/// definition and call no part of any of the four loop shapes does. The
/// unattributed module of the first shape that has parts is the control: it
/// shows the check can fail, one program being enough for that. Judged on the
/// host's own assembly, not on the emitted text.
#[test]
fn the_attribute_removes_every_rbp_save_from_the_parts_it_is_written_on() {
    let attribute = host_attribute();
    if attribute.is_empty() {
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            panic!("the pinned LLVM on Linux x86-64 honors the attribute");
        }
        return;
    }
    let mut controlled = 0;
    for (name, source) in [
        ("scalar interpreter", scalar_interpreter()),
        ("enum interpreter", enum_interpreter()),
        ("replacing interpreter", REPLACING.to_owned()),
        ("frame values", thirty_values(false)),
    ] {
        let module = emit(source.as_bytes());
        if !module.contains(".arm.0(") {
            continue;
        }
        assert!(module.contains(attribute), "{name}: {module}");
        let attributed = part_rbp_saves(&host_assembly(&module));
        assert!(!attributed.is_empty(), "{name} has parts in its assembly");
        for (label, saves) in &attributed {
            assert_eq!(*saves, 0, "{name}: {label} saves RBP under the attribute");
        }
        if controlled == 0 {
            let legacy = part_rbp_saves(&host_assembly(&module.replace(attribute, "")));
            assert_eq!(legacy.len(), attributed.len(), "{name}: the same parts");
            controlled += legacy.iter().filter(|(_, saves)| *saves > 0).count();
        }
    }
    assert!(
        controlled > 0,
        "no part of any program uses RBP without the attribute, so the check proves nothing"
    );
}

/// The functions of an assembly listing, each by its label, with its
/// instructions one per line and their whitespace collapsed. A cold split of
/// a function is a function of its own here, as it is in the listing.
fn assembly_functions(assembly: &str) -> Vec<(String, String)> {
    let mut functions: Vec<(String, String)> = Vec::new();
    let mut current: Option<(String, String)> = None;
    for line in assembly.lines() {
        let code = line.split('#').next().unwrap_or("");
        let code = code.split_whitespace().collect::<Vec<_>>().join(" ");
        if code.starts_with(".Lfunc_end") {
            functions.extend(current.take());
        } else if let Some(label) = code
            .strip_suffix(':')
            .filter(|label| !label.starts_with('.') && !label.contains(' '))
        {
            functions.extend(current.take());
            current = Some((label.to_owned(), String::new()));
        } else if let Some((_, body)) = current.as_mut() {
            body.push_str(&code);
            body.push('\n');
        }
    }
    functions.extend(current);
    functions
}

/// The pushes and pops of `%rbp` in one function's instructions.
fn rbp_pushes_and_pops(body: &str) -> (usize, usize) {
    let mut counts = (0, 0);
    for line in body.lines() {
        match line.split(' ').collect::<Vec<_>>().as_slice() {
            ["push" | "pushq", "%rbp"] => counts.0 += 1,
            ["pop" | "popq", "%rbp"] => counts.1 += 1,
            _ => {}
        }
    }
    counts
}

/// Whether one function's instructions hold a call through a register or
/// memory, which is what the header's transfer becomes once the host inlines
/// the header.
fn has_indirect_call(body: &str) -> bool {
    body.lines().any(|line| {
        let mut words = line.split(' ');
        words.next().is_some_and(|word| word.starts_with("call"))
            && words.next().is_some_and(|operand| operand.starts_with('*'))
    })
}

/// The assembly the host produces for an emitted module admitted to
/// AddressSanitizer as `LlvmModule::sanitized` admits it, at the shipped
/// optimization level and with the arguments a sanitized build adds. The
/// instrumentation needs no runtime until link time.
fn sanitized_host_assembly(module: &str) -> String {
    let group = "attributes #0 = {";
    assert!(module.contains(group), "{module}");
    let admitted = module.replacen(
        group,
        &format!("{group} {}", crate::Sanitizer::Address.function_attribute()),
        1,
    );
    let directory = super::test_directory();
    let input = directory.join("program.ll");
    std::fs::write(&input, admitted).expect("write the module");
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let output = std::process::Command::new(crate::clang_executable())
        .arg("-x")
        .arg("ir")
        .arg(&input)
        .args(crate::HOST_OPTIMIZATION_ARGUMENTS)
        .args(crate::Sanitizer::Address.clang_arguments())
        .arg("-S")
        .arg("-o")
        .arg("-")
        .output()
        .expect("invoke host clang");
    assert!(
        output.status.success(),
        "clang rejected the module:\n{}\n{module}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::remove_dir_all(&directory).expect("remove the assembly directory");
    String::from_utf8(output.stdout).expect("assembly is UTF-8")
}

/// Under AddressSanitizer the enclosing function has a padded and realigned
/// frame and a frame pointer. A sanitized program that ran the chain from
/// that function with the call into the chain under the attribute crashed
/// with signal 11 (`programs::heap`, the owned link cursors;
/// research/investigations/match-dispatch/DESIGN.md). The enclosing function
/// calls the entry function and the call into the chain is the entry
/// function's alone: in the sanitized host assembly the entry function holds
/// the one save and one restore of RBP and the only indirect call, and the
/// function that calls it has a frame pointer.
#[test]
fn a_sanitized_frame_pointer_holder_calls_the_chain_only_through_the_entry_function() {
    if host_attribute().is_empty() {
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            panic!("the pinned LLVM on Linux x86-64 honors the attribute");
        }
        return;
    }
    let module = emit(REPLACING.as_bytes());
    let base = if module.contains(" @wf_run.body(") {
        "wf_run.body"
    } else {
        "wf_run"
    };
    assert!(module.contains(&format!("@{base}.arm.0(")), "{module}");
    let functions = assembly_functions(&sanitized_host_assembly(&module));
    let labels = functions.iter().map(|(label, _)| label.as_str()).collect::<Vec<_>>();
    let entry_label = format!("{base}.enter");
    let entry = functions
        .iter()
        .find(|(label, _)| *label == entry_label)
        .unwrap_or_else(|| panic!("the entry function is in the assembly: {labels:?}"));
    assert!(has_indirect_call(&entry.1), "the entry function makes the one call into the chain: {entry:?}");
    assert_eq!(
        rbp_pushes_and_pops(&entry.1),
        (1, 1),
        "the entry function keeps RBP across its call: {entry:?}"
    );
    for (label, body) in &functions {
        assert!(
            *label == entry_label || !has_indirect_call(body),
            "{label} calls the chain itself: {body}"
        );
    }
    let callers = functions
        .iter()
        .filter(|(_, body)| {
            body.lines().any(|line| {
                let mut words = line.split(' ');
                words.next().is_some_and(|word| word.starts_with("call"))
                    && words.next() == Some(entry_label.as_str())
            })
        })
        .collect::<Vec<_>>();
    assert!(!callers.is_empty(), "something calls the entry function: {labels:?}");
    assert!(
        callers.iter().any(|(_, body)| body.lines().any(|line| line == "movq %rsp, %rbp")),
        "the sanitizer gives the caller a frame pointer, which is the case this test is for: {:?}",
        callers.iter().map(|(label, _)| label).collect::<Vec<_>>()
    );
}

/// The header of a split loop is `alwaysinline`, so after the optimizer the
/// only call into the chain is the header's indirect transfer, turned from a
/// `musttail` into an ordinary call in the entry function. Under
/// `preserve_none` RBP is the one register the callee keeps; with the
/// attribute on that call the entry function treats RBP like every other
/// register as clobbered and saves it for its caller, and without it `main`
/// keeps the `code` box it reuses for the second run in RBP, which the parts
/// of the replacing interpreter use as a scratch register and, under the
/// attribute, do not restore: the run crashes. The text of the module cannot
/// show this, because it holds the attribute on the call before the header is
/// inlined and says nothing of what survives the inlining. The expected total
/// is computed here: an iteration adds 3 + 144 (the even extras) on `Add`, 156
/// (the odd extras) on `Dec` and 1 + 100 to the replaced box, 404 in all, and
/// the first run's result is added to the second's after the second returns.
#[test]
fn a_caller_s_callee_saved_values_survive_a_split_loop() {
    let first = 1000_u64 * 404;
    let second = 10_u64 * 404;
    let expected = first + second;
    let extras = (0..24)
        .map(|index| format!("e{index}: {}_u64", index + 1))
        .collect::<Vec<_>>()
        .join(", ");
    let prefix = REPLACING
        .split("fn main()")
        .next()
        .expect("the interpreter precedes main");
    let source = format!(
        r#"{prefix}fn main() -> status: ExitStatus pure {{
  let code = box_slots_new::<Op>(capacity: 4_u64);
  let c0 = Op::Add(k: 3_u64);
  let p0 = push(code: &code, op: c0);
  let c1 = Op::Dec();
  let p1 = push(code: &code, op: c1);
  let c2 = Op::Jnz(t: 0_u64);
  let p2 = push(code: &code, op: c2);
  let c3 = Op::Halt();
  let p3 = push(code: &code, op: c3);
  let regs = box_slots_new::<u64>(capacity: 1_u64);
  place_back(window: &regs.inner, value: 0_u64);
  if code.inner.len > 0_u64 {{
    let r = run(code: &code, regs: &regs, start: 0_u64, seed: 0_u64, steps: 1000_u64, {extras});
    match r {{
      Done(value: v) => {{
        let again = box_slots_new::<u64>(capacity: 1_u64);
        place_back(window: &again.inner, value: 0_u64);
        let s = run(code: &code, regs: &again, start: 0_u64, seed: 0_u64, steps: 10_u64, {extras});
        match s {{
          Done(value: w) => {{
            let total = v +wrap w;
            if total == {expected}_u64 {{
              return exit_status(code: 0_u8);
            }}
            return exit_status(code: 1_u8);
          }}
          Failed() => {{
            return exit_status(code: 3_u8);
          }}
        }}
      }}
      Failed() => {{
        return exit_status(code: 3_u8);
      }}
    }}
  }}
  return exit_status(code: 2_u8);
}}
"#
    );
    let module = emit(source.as_bytes());
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}
