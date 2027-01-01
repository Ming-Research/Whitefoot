//! Shared-map emission and atomic target-group lock-ledger reporting.
//! Deliberately damaged lowering must make the amendment-S witnesses fail.
//! These checks qualify the conformance observations independently of the
//! emitted instruction sequences they damage.

use super::system::{corpus_source, with_mutated_ir_lowering};
use super::{
    BoundedOutput, build_executable, compile, compile_and_run, compile_link_and_run,
    emitted_function, test_directory,
};
use crate::OverlapLowering;
use std::os::unix::process::ExitStatusExt;

/// Linked into a damaged program that faults. A Linux host that pipes core
/// dumps to a collector keeps the faulting process alive until the dump is
/// written, which under load outlasts the test programs' deadline; a zero
/// core limit (`ulimit -c 0`) does not stop a piped dump.
const NO_CORE_DUMP: &str = r#"#ifdef __linux__
#include <sys/prctl.h>
__attribute__((constructor)) static void wf_test_no_core_dump(void) {
    prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
}
#endif
"#;

/// Keep every ledger witness on the ordinary source-to-emission path used by
/// the dispatch ledger. The one object's state holds a map beside its
/// metadata, each with its lock [SHARE-3]; the map's entry is used on every
/// path, and only the body's placement of the metadata read changes between
/// witnesses.
const LOCK_LEDGER_SOURCE: &str = r#"const ledger_names: Array<u8, 1> =[97_u8];

struct Meta {
  count: u64;
}

struct Store {
FIELDS
}

fn lock_run(store: Shared<Store>, kept: Bool) -> result: unit pure waits {
  let key = &ledger_names[0_u64..1_u64];
  atomic s = &storeGUARD {
BODY
    set s^.keys[key] = None<u8>();
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let keys = map_new::<u8>(capacity: 1_u64);
  let meta = Meta(count: 1_u64);
  let initial = Store(VALUES);
  let store = shared_new::<Store>(value: move initial);
  let kept = True();
  lock_run(store: move store, kept: kept);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The fixture whose state holds its map first, or its metadata first. The
/// locks are taken in field order.
fn lock_ledger_source(metadata_first: bool, guard: &str, body: &str) -> String {
    let (fields, values) = if metadata_first {
        (
            "  meta: Meta;\n  keys: ConcurrentHashMap<u8>;",
            "meta: meta, keys: move keys",
        )
    } else {
        (
            "  keys: ConcurrentHashMap<u8>;\n  meta: Meta;",
            "keys: move keys, meta: meta",
        )
    };
    LOCK_LEDGER_SOURCE
        .replace("FIELDS", fields)
        .replace("VALUES", values)
        .replace("GUARD", guard)
        .replace("BODY", body)
}

fn lock_ledger_position(source: &str, needle: &str) -> String {
    let offset = source
        .find(needle)
        .expect("the witness contains the source position");
    let before = &source[..offset];
    let line = before.bytes().filter(|byte| *byte == b'\n').count() + 1;
    let column = before
        .rsplit_once('\n')
        .map_or(before.len(), |(_, tail)| tail.len())
        + 1;
    format!("test.wf:{line}:{column}")
}

fn lock_ledger_lines(module: &str) -> Vec<&str> {
    module
        .lines()
        .filter_map(|line| line.strip_prefix(crate::LOCK_LEDGER_PREFIX))
        .filter(|line| line.starts_with("LOCK lock_run  "))
        .collect()
}

fn metadata_lock_line(source: &str, timing: &str, first_use: &str) -> String {
    format!(
        "LOCK lock_run  {}  targets(s^): Store but its maps, written  {timing}; first use {}",
        lock_ledger_position(source, "atomic s"),
        lock_ledger_position(source, first_use),
    )
}

/// A host display path must remain within one comment, with literal
/// backslashes distinct from escapes for control characters.
#[test]
fn lock_ledger_escapes_control_characters_in_host_display_paths() {
    let source = lock_ledger_source(
        false,
        "",
        "    let observed = s^.meta.count;\n    set s^.meta.count = observed;",
    );
    let inputs = [crate::SourceInput::from_host_path(
        "test.wf",
        "host\nledger_tail\r\t\u{1}\\test.wf",
        source.as_bytes(),
    )];
    let module = crate::native_test_support::timed("whitefoot-compile", || {
        crate::compile(&inputs, crate::CompilerLimits::default())
            .expect("normal compiler pipeline must emit")
            .into_string()
    });
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let expected = metadata_lock_line(&source, "on every path", "let observed")
        .replace("test.wf", r"host\nledger_tail\r\t\u{1}\\test.wf");
    let comment = format!("{}{expected}", crate::LOCK_LEDGER_PREFIX);
    assert_eq!(
        module
            .lines()
            .filter(|line| *line == comment.as_str())
            .count(),
        1,
        "the escaped metadata path stays on one lock comment: {lines:?}"
    );
    assert!(
        !module.lines().any(|line| line.starts_with("ledger_tail")),
        "host text after a newline must not become a module line"
    );
}

/// The lock ledger's comments carry the display path of the program, and the
/// text the host compiler reads, which a cached object is keyed by, must not:
/// one source built from two directories gives one host text and two complete
/// texts. Nothing else checks what text reaches the host compiler.
#[test]
fn the_host_text_of_a_program_does_not_depend_on_the_display_path() {
    let source = lock_ledger_source(
        false,
        "",
        "    let observed = s^.meta.count;\n    set s^.meta.count = observed;",
    );
    let compile_from = |display: &str| {
        let inputs = [crate::SourceInput::from_host_path(
            "test.wf",
            display,
            source.as_bytes(),
        )];
        crate::compile(&inputs, crate::CompilerLimits::default())
            .expect("normal compiler pipeline must emit")
    };
    let first = compile_from("first/test.wf");
    let second = compile_from("second/test.wf");
    for module in [&first, &second] {
        assert!(
            super::assert_host_text_omits_only_ledger_lines(module) >= 2,
            "one line per target group"
        );
    }
    assert_ne!(
        first.as_str(),
        second.as_str(),
        "the ledger names the paths"
    );
    assert!(
        first.host_text() == second.host_text(),
        "the host text names no display path"
    );
}

/// An unconditional first read must not be described as conditional merely
/// because the emitter checks the lazy group's taken word.
#[test]
fn lock_ledger_reports_a_metadata_read_on_every_path() {
    let source = lock_ledger_source(
        false,
        "",
        "    let observed = s^.meta.count;\n    set s^.meta.count = observed;\n    if kept {\n      set s^.keys[key] = Some<u8>(value: 1_u8);\n    }",
    );
    let module = compile(source.as_bytes());
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let expected = metadata_lock_line(&source, "on every path", "let observed");
    assert!(
        lines.contains(&expected.as_str()),
        "an unconditional read takes Meta on every path: {lines:?}"
    );
}

/// The metadata group is reached only through the true successor of `kept`.
/// A report that promotes that use to every path must fail this assertion.
#[test]
fn lock_ledger_reports_a_metadata_read_on_some_paths() {
    let source = lock_ledger_source(
        false,
        "",
        "    if kept {\n      let observed = s^.meta.count;\n      set s^.meta.count = observed;\n    }",
    );
    let module = compile(source.as_bytes());
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let expected = metadata_lock_line(&source, "on some paths", "let observed");
    assert!(
        lines.contains(&expected.as_str()),
        "the false successor never uses Meta: {lines:?}"
    );
}

/// The metadata comes before the map in field order. Its conditional read
/// does not postpone its lock: the unconditional use of the entry takes both,
/// and the ledger names the actual trigger.
#[test]
fn lock_ledger_names_the_entry_that_takes_the_metadata_before_it() {
    let source = lock_ledger_source(
        true,
        "",
        "    set s^.keys[key] = Some<u8>(value: 1_u8);\n    if kept {\n      let observed = s^.meta.count;\n      set s^.meta.count = observed;\n    }",
    );
    let module = compile(source.as_bytes());
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let entry = lock_ledger_position(&source, "set s^.keys");
    let expected = format!(
        "{}; taken with targets(s^.keys) at {entry}",
        metadata_lock_line(&source, "on every path", "set s^.keys"),
    );
    assert!(
        lines.contains(&expected.as_str()),
        "the entry takes the metadata before it and reports why: {lines:?}"
    );
}

/// The guard's read requires the metadata state before the guard, even though
/// the block itself uses it only under a condition.
#[test]
fn lock_ledger_reports_a_guard_read_before_the_guard() {
    let source = lock_ledger_source(
        false,
        " when s^.meta.count != 0_u64",
        "    if kept {\n      let observed = s^.meta.count;\n      set s^.meta.count = observed;\n    }",
    );
    let module = compile(source.as_bytes());
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let expected = metadata_lock_line(&source, "before the guard", "s^.meta.count !=");
    assert!(
        lines.contains(&expected.as_str()),
        "a guard read takes Meta before testing the guard: {lines:?}"
    );
}

/// A guard over a local value reads no target. Its watch fallback takes all
/// groups before the guard; the true guard fact makes a repeated body test
/// redundant under OP-5, so the metadata read runs directly.
#[test]
fn lock_ledger_reports_all_groups_before_a_guard_that_reads_no_target() {
    let source = lock_ledger_source(
        false,
        " when kept",
        "    let observed = s^.meta.count;\n    set s^.meta.count = observed;",
    );
    let module = compile(source.as_bytes());
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let expected = metadata_lock_line(&source, "before the guard", "atomic s");
    assert!(
        lines.contains(&expected.as_str()),
        "a guard that reads no target takes Meta before testing the guard: {lines:?}"
    );
}

/// Both emitted successors acquire Meta. This catches a report that treats
/// all acquisitions within source `if` statements as only some paths.
#[test]
fn lock_ledger_reports_a_metadata_read_in_both_branches_on_every_path() {
    let source = lock_ledger_source(
        false,
        "",
        "    if kept {\n      let observed = s^.meta.count;\n      set s^.meta.count = observed;\n    } else {\n      let other = s^.meta.count;\n      set s^.meta.count = other;\n    }",
    );
    let module = compile(source.as_bytes());
    let lines = lock_ledger_lines(&module);
    assert_eq!(lines.len(), 2, "one line per target group: {lines:?}");
    let metadata = lines
        .iter()
        .find(|line| line.contains("targets(s^): Store but its maps"))
        .expect("the metadata group is reported");
    assert!(
        metadata.contains("  on every path; first use "),
        "{metadata}"
    );
    assert!(
        metadata.contains(&lock_ledger_position(&source, "let observed")),
        "{metadata}"
    );
    assert!(
        metadata.contains(&lock_ledger_position(&source, "let other")),
        "{metadata}"
    );
}

fn witness(name: &str) -> Vec<u8> {
    std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tests/conformance/cases")
            .join(format!("share-pos-map-{name}-one-object.wf")),
    )
    .expect("read the normative witness")
}

/// Compiles a whole-target witness, turns its write selections into read
/// selections, and requires the damaged program to leave its exit code.
/// Each witness is its own test so the harness runs them in parallel.
fn assert_detects_read_selection_in_write_position(name: &str, expected: i32) {
    let llvm = compile(&witness(name));
    let mut changes = 0;
    let damaged = llvm
        .lines()
        .map(|line| {
            if line.contains("call ptr @wf__map_own_entry(") {
                let (selection, _) = line.rsplit_once(", i32 ").expect("the selection's access");
                changes += 1;
                format!(
                    "{}, i32 0)",
                    selection.replace("@wf__map_own_entry(", "@wf__table_held_entry(")
                )
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    let declaration = "declare ptr @wf__table_held_entry(";
    let damaged = if damaged.contains(declaration) {
        damaged
    } else {
        format!("{damaged}\n{declaration}ptr, ptr, i64, i32)\n")
    };
    assert!(
        changes > 0,
        "{name}: the write-selection damage was applied"
    );
    let output = compile_link_and_run(&damaged, Some(NO_CORE_DUMP), &[]);
    assert_ne!(output.status.code(), Some(expected), "{name}");
    // This can fail only on a host that writes core dumps.
    assert!(
        !output.status.core_dumped(),
        "{name}: the damaged program dumped core: {output:?}"
    );
}

#[test]
fn whole_target_entry_detects_read_selection_in_write_position() {
    assert_detects_read_selection_in_write_position("whole-target-entry", 22);
}

#[test]
fn whole_target_alias_detects_read_selection_in_write_position() {
    assert_detects_read_selection_in_write_position("whole-target-alias", 22);
}

#[test]
fn whole_target_count_detects_read_selection_in_write_position() {
    assert_detects_read_selection_in_write_position("whole-target-count-sees-own-writes", 21);
}

#[test]
fn whole_target_callee_detects_read_selection_in_write_position() {
    assert_detects_read_selection_in_write_position("whole-target-passed-to-callee", 1);
}

#[test]
fn whole_target_guard_detects_read_selection_in_write_position() {
    assert_detects_read_selection_in_write_position("whole-target-guard", 1);
}

#[test]
fn entries_witness_detects_selection_of_one_slot_for_every_set_index() {
    let llvm = compile(&witness("whole-target-entries-over-set"));
    let mut changes = 0;
    let damaged = llvm
        .lines()
        .map(|line| {
            if line.contains("call ptr @wf__table_entries_slot(") {
                let (prefix, _) = line.rsplit_once(", i64 ").expect("slot call's index");
                changes += 1;
                format!("{prefix}, i64 0)")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(changes > 0, "the slot-selection damage was applied");
    assert_ne!(compile_and_run(&damaged).status.code(), Some(3));
}

/// Every entries reference carries what it selects, so forming one again at
/// the same place needs no storage of its own: a loop round and a self
/// transfer reuse the frame the entry block reserved.
#[test]
fn entries_references_formed_again_take_no_more_stack() {
    for (name, transfers) in [
        (
            "share2-pos-entries-reference-kept-across-loop-rounds-one-object",
            false,
        ),
        (
            "share2-pos-entries-reference-written-across-loop-rounds-one-object",
            false,
        ),
        (
            "share2-pos-entries-reference-through-musttail-call-one-object",
            true,
        ),
    ] {
        for overlap in [OverlapLowering::Off, OverlapLowering::On] {
            let module = with_mutated_ir_lowering(&corpus_source(name), overlap, |program| {
                crate::emit_llvm(program)
                    .expect("the entries references emit")
                    .into_string()
            });
            let walk = emitted_function(&module, "walk");
            let (_, repeated) = walk.split_once("\nbb1:").expect("walk has a second block");
            assert!(!repeated.contains("alloca "), "{name}: {walk}");
            assert!(
                repeated.contains("insertvalue { ptr, i64, i64, ptr }"),
                "{name} forms a reference after its entry block: {walk}"
            );
            if transfers {
                assert_eq!(walk.matches("@wf_walk(").count(), 1, "{name}: {walk}");
            }
        }
    }
}

/// The count of entries is the reference's own, as it was when the
/// reference was formed, and not a read of the key set.
#[test]
fn an_entries_reference_carries_its_count() {
    let module = compile(
        br#"fn sized(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries.len) {
  return entries^.len;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  let counted = 0_u64;
  atomic t = &store {
    set counted = sized(entries: &t^[keys], keys: &keys);
  }
  let code = cvt.wrap::<u64, u8>(counted);
  return std::process::exit_status(code: code);
}
"#,
    );
    let sized = emitted_function(&module, "sized");
    assert!(
        sized.contains("extractvalue { ptr, i64, i64, ptr }"),
        "{sized}"
    );
    assert!(!sized.contains(" load "), "{sized}");
    assert!(!sized.contains(" call "), "{sized}");
}

/// A program that maps two keys to 3 and 5 and calls a function of
/// `definitions` twice, as `CALL` spells it with `ENTRIES` for its reference
/// to both entries: once with the entries selected as the argument, and once
/// with those a name holds. It exits 0 when both calls give
/// `expected`.
pub(super) fn two_entries_program(definitions: &str, call: &str, expected: u64) -> String {
    let selected = call.replace("ENTRIES", "&t^[keys]");
    let taken = call.replace("ENTRIES", "taken");
    format!(
        r#"const names: Array<u8, 2> =[97_u8, 98_u8];

{definitions}
fn main() -> status: std::process::ExitStatus pure waits {{
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 2_u64);
  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
  key_set_insert(keys: &keys, key: &names[1_u64..2_u64]);
  atomic t = &store {{
    set t^[&names[0_u64..1_u64]] = Some<u8>(value: 3_u8);
    set t^[&names[1_u64..2_u64]] = Some<u8>(value: 5_u8);
  }}
  let first = 0_u64;
  atomic t = &store {{
    set first = {selected};
  }}
  let second = 0_u64;
  atomic t = &store {{
    let taken = &t^[keys];
    set second = {taken};
  }}
  if first != {expected}_u64 {{
    return std::process::exit_status(code: 1_u8);
  }}
  if second != {expected}_u64 {{
    return std::process::exit_status(code: 2_u8);
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

/// Entries a name holds and entries selected as an argument reach one
/// function through one kind of parameter, each once read and once written.
#[test]
fn named_and_selected_entries_share_one_parameter() {
    let source = br#"const names: Array<u8, 2> =[97_u8, 98_u8];

struct Store {
  bytes: ConcurrentHashMap<u8>;
  words: ConcurrentHashMap<u16>;
}

fn carry(bytes: &Entries<u8>, words: &Entries<u16>) -> result: unit reads(bytes), writes(words) {
  if 0_u64 < bytes^.len {
    if 0_u64 < words^.len {
      match bytes^[0_u64] {
        Some(value: byte) => {
          let wide = cvt::<u8, u16>(byte^);
          set words^[0_u64] = Some<u16>(value: wide);
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let bytes = map_new::<u8>(capacity: 2_u64);
  let words = map_new::<u16>(capacity: 2_u64);
  let initial = Store(bytes: move bytes, words: move words);
  let store = shared_new::<Store>(value: move initial);
  let first = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &first, key: &names[0_u64..1_u64]);
  let second = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &second, key: &names[1_u64..2_u64]);
  atomic s = &store {
    set s^.bytes[&names[0_u64..1_u64]] = Some<u8>(value: 3_u8);
    set s^.bytes[&names[1_u64..2_u64]] = Some<u8>(value: 5_u8);
  }
  atomic s = &store {
    let taken = &s^.words[second];
    carry(bytes: &s^.bytes[first], words: taken);
  }
  atomic s = &store {
    let taken = &s^.bytes[second];
    carry(bytes: taken, words: &s^.words[first]);
  }
  let code = 0_u8;
  atomic s = &store {
    match s^.words[&names[1_u64..2_u64]] {
      Some(value: word) => {
        if word^ == 3_u16 {
          set code = 2_u8;
        }
      }
      None() => {
      }
    }
    match s^.words[&names[0_u64..1_u64]] {
      Some(value: word) => {
        if word^ == 5_u16 {
          set code = code +wrap 4_u8;
        }
      }
      None() => {
      }
    }
  }
  return std::process::exit_status(code: code);
}
"#;
    for overlap in [OverlapLowering::Off, OverlapLowering::On] {
        let module = with_mutated_ir_lowering(source, overlap, |program| {
            let mut module = crate::emit_llvm(program)
                .expect("named and selected entries emit")
                .into_string();
            module.push_str(
                &crate::driver::launcher::render(program, "main")
                    .expect("ordinary test launcher")
                    .render(),
            );
            module
        });
        let directory = test_directory();
        let executable = build_executable(&module, &directory);
        let output = std::process::Command::new(&executable)
            .bounded_output()
            .expect("run the entries program");
        assert_eq!(output.status.code(), Some(6), "{overlap:?}: {output:?}");
        std::fs::remove_dir_all(directory).expect("remove the entries program");
    }
}

/// [SHARE-2, REF-1] a match loop that forms an entries reference in every
/// round and reads through the one kept from the round before is split, and
/// each round's reference keeps the entries it was formed with.
#[test]
fn dispatch_parts_carry_the_entries_reference_formed_in_the_round_before() {
    let source = r#"const names: Array<u8, 2> =[97_u8, 98_u8];

enum Step {
  Again(left: u64);
  Done();
}

fn run(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet, left: u64) -> result: u8 reads(m), reads(first), reads(second) {
  let step = Step::Again(left: left);
  let chosen = first;
  let previous = &m^[first^];
  let seen = 0_u8;
  loop @steps {
    match step {
      Again(left: n) => {
        let now = n;
        if now == 0_u64 {
          return seen;
        }
        let fresh = &m^[chosen^];
        if 0_u64 < previous^.len {
          match previous^[0_u64] {
            Some(value: byte) => {
              set seen = byte^;
            }
            None() => {
            }
          }
        }
        set previous = fresh;
        set chosen = second;
        let next = now -wrap 1_u64;
        set step = Step::Again(left: next);
        continue;
      }
      Done() => {
        break @steps;
      }
    }
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
  let other = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &other, key: &names[1_u64..2_u64]);
  let seen = 0_u8;
  atomic t = &store {
    set t^[&names[0_u64..1_u64]] = Some<u8>(value: 7_u8);
    set t^[&names[1_u64..2_u64]] = Some<u8>(value: 9_u8);
    set seen = run(m: t, first: &keys, second: &other, left: 2_u64);
  }
  return std::process::exit_status(code: seen);
}
"#;
    let module = compile(source.as_bytes());
    let output = compile_and_run(&module);
    assert_eq!(output.status.code(), Some(7), "{output:?}");
    assert!(
        module.lines().any(|line| {
            line.strip_prefix(crate::DISPATCH_LEDGER_PREFIX)
                .is_some_and(|line| line.starts_with("wf_run: split"))
        }),
        "the match loop must be split: {module}"
    );
    let again = emitted_function(&module, "run.arm.0");
    assert!(
        again.contains("insertvalue { ptr, i64, i64, ptr }"),
        "the arm forms the reference the next round reads: {again}"
    );
}

#[test]
fn whole_swap_witness_detects_a_missing_swap() {
    let name = "swapped";
    let llvm = compile(&witness(name));
    let mut changes = 0;
    let damaged = llvm
        .lines()
        .map(|line| {
            if line.contains("call void @wf__keyed_table_swap(") {
                changes += 1;
                "  ; deliberately omitted table swap".to_owned()
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(changes > 0, "the swap damage was applied");
    assert_ne!(compile_and_run(&damaged).status.code(), Some(22), "{name}");
}

#[test]
fn map_tag_readers_use_one_byte_without_reading_neighboring_payload() {
    let source = br#"const tag_names: Array<u8, 2> =[97_u8, 98_u8];

struct NeighborBytes {
  first: u8;
  second: u8;
  third: u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<NeighborBytes>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<NeighborBytes>>(value: move store_map);
  let fresh = map_new::<NeighborBytes>(capacity: 2_u64);
  let first = &tag_names[0_u64..1_u64];
  let second = &tag_names[1_u64..2_u64];
  let value = NeighborBytes(first: 129_u8, second: 193_u8, third: 251_u8);
  let initial = 0_u64;
  let remaining = 0_u64;
  let bounded_keys = key_set_new(capacity: 0_u64);
  let bounded_count = 0_u64;
  let bounded_failed = False();
  atomic t = &store {
    set t^[first] = Some<NeighborBytes>(value: value);
    set t^[second] = Some<NeighborBytes>(value: value);
    set initial = map_count::<NeighborBytes>(map: t);
    set t^[first] = None<NeighborBytes>();
    set remaining = map_count::<NeighborBytes>(map: t);
    let bounded = map_scan_within::<NeighborBytes>(map: t, cursor: 0_u64, count: 2_u64, limit: 0_u64, keys: &bounded_keys);
    let required = 0_u64;
    match bounded {
      Next(next: end) => {
        set bounded_failed = True();
      }
      Needs(bytes: wanted) => {
        set required = wanted;
      }
    }
    if required > 0_u64 {
      let admitted = map_scan_within::<NeighborBytes>(map: t, cursor: 0_u64, count: 2_u64, limit: required, keys: &bounded_keys);
      match admitted {
        Next(next: end) => {
          if end != 0_u64 {
            set bounded_failed = True();
          }
        }
        Needs(bytes: wanted) => {
          set bounded_failed = True();
        }
      }
    } else {
      set bounded_failed = True();
    }
    set bounded_count = bounded_keys.len;
  }
  if initial != 2_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if remaining != 1_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if bounded_failed {
    return std::process::exit_status(code: 6_u8);
  }
  if bounded_count != 1_u64 {
    return std::process::exit_status(code: 7_u8);
  }
  atomic t = &store {
    set t^[second] = Some<NeighborBytes>(value: value);
  }
  let keys = key_set_new(capacity: 2_u64);
  let cursor = 0_u64;
  atomic t = &store {
    set cursor = map_scan::<NeighborBytes>(map: t, cursor: 0_u64, count: 2_u64, keys: &keys);
  }
  if keys.len != 1_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  let moved = 0_u64;
  let cleared = 1_u64;
  atomic t = &store {
    swap(first: t, second: &fresh);
    set moved = map_count::<NeighborBytes>(map: &fresh);
    map_clear::<NeighborBytes>(map: &fresh);
    set cleared = map_count::<NeighborBytes>(map: &fresh);
  }
  if moved != 1_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  if cleared != 0_u64 {
    return std::process::exit_status(code: 5_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let llvm = compile(source);
    for (symbol, opcode) in [
        ("wf__keyed_table_count", "call i64"),
        ("wf__keyed_table_scan", "call i64"),
        ("wf__keyed_table_scan_within", "call i64"),
        ("wf__keyed_table_swap", "call void"),
        ("wf__table_hold_release", "call void"),
        ("wf__table_hold_release_written", "call void"),
    ] {
        let calls: Vec<_> = llvm
            .lines()
            .filter(|line| line.contains(&format!("{opcode} @{symbol}(")))
            .collect();
        assert!(!calls.is_empty(), "{symbol} is exercised");
        assert!(
            calls
                .iter()
                .all(|line| line.contains(", i64 0, i32 1, i64 0")),
            "{symbol} receives tag offset 0, byte width 1 and None tag 0: {calls:?}"
        );
    }
    let option = super::nominal_type("Option<NeighborBytes>");
    let payload = super::nominal_type("NeighborBytes");
    assert!(
        llvm.contains(&format!("{option} = type {{ i8, {payload} }}")),
        "{llvm}"
    );
    assert!(
        llvm.contains(&format!("{payload} = type {{ i8, i8, i8 }}")),
        "{llvm}"
    );
    assert!(
        llvm.contains(".tag = load i8, ptr "),
        "the entry unlock reads one byte: {llvm}"
    );
    assert!(
        llvm.contains(".some = icmp ne i8 "),
        "the entry unlock compares one byte: {llvm}"
    );
    assert!(
        llvm.lines()
            .any(|line| line.contains(".present = zext i1 ") && line.ends_with(" to i32"))
            && llvm.lines().any(
                |line| line.contains("call void @wf__table_unlock_entry(ptr ")
                    && line.contains(", i32 ")
            ),
        "the runtime receives its unchanged i32 presence argument: {llvm}"
    );
    // The two WF calls share one monomorphized row body. Count runtime
    // calls, and trace each one's separate needs pointer within that body.
    let mut bounded_runtime_calls = 0;
    for body in llvm.split("\n}\n") {
        for call in body
            .lines()
            .filter(|line| line.contains("call i64 @wf__keyed_table_scan_within("))
        {
            bounded_runtime_calls += 1;
            let (_, arguments) = call.split_once("@wf__keyed_table_scan_within(").unwrap();
            let needs = arguments
                .split(", ")
                .nth(5)
                .and_then(|arg| arg.strip_prefix("ptr "))
                .expect("the runtime's sixth argument is its separate needs pointer");
            assert!(
                body.contains(&format!("{needs} = alloca i32, align 4")),
                "the needs output has its unchanged i32 storage: {body}"
            );
            let loads = body
                .lines()
                .filter_map(|line| {
                    line.trim()
                        .strip_suffix(&format!(" = load i32, ptr {needs}"))
                })
                .collect::<Vec<_>>();
            assert_eq!(
                loads.len(),
                1,
                "each bounded runtime call reads its i32 needs output once: {body}"
            );
            assert!(
                body.contains(&format!(" = icmp eq i32 {}, 0", loads[0])),
                "the bounded runtime call compares its separate i32 needs result: {body}"
            );
        }
    }
    assert!(
        bounded_runtime_calls > 0,
        "the bounded scan runtime is exercised"
    );
    // All four bytes belong to the slot. Dirtying the inactive payload of
    // None is semantically unobservable, but a stale four-byte tag reader
    // mistakes those nonzero neighbors for a present entry.
    let observer = r#"#include <stdint.h>
#include <stdio.h>
extern void *wf__table_held_entry(void *, const unsigned char *, uint64_t, uint32_t);
extern uint64_t wf__keyed_table_count(void *, uint64_t, uint32_t, uint64_t);
uint64_t wf_test_narrow_count(void *map, uint64_t offset, uint32_t width, uint64_t none) {
    static const unsigned char key[] = {97};
    unsigned char *slot = wf__table_held_entry(map, key, 1, 0);
    if (slot != NULL && slot[0] == 0) {
        slot[1] = 129;
        slot[2] = 193;
        slot[3] = 251;
        fputs("D;", stdout);
    }
    return wf__keyed_table_count(map, offset, width, none);
}
"#;
    let observed = llvm.replace(
        "call i64 @wf__keyed_table_count(",
        "call i64 @wf_test_narrow_count(",
    );
    assert_ne!(observed, llvm);
    let observed = format!("{observed}\ndeclare i64 @wf_test_narrow_count(ptr, i64, i32, i64)\n");
    let output = compile_link_and_run(&observed, Some(observer), &[]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(
        output.stdout, b"D;",
        "the inactive neighboring bytes were dirtied: {output:?}"
    );
    // A representative wrong width must reach the intended count mismatch,
    // with no out-of-bounds read: this slot has exactly four initialized bytes.
    // The count reads an entry the block wrote by the width its map was made with.
    let damaged = observed
        .lines()
        .map(|line| {
            if line.contains("call ptr @wf__map_new(") {
                line.replace(", i64 0, i32 1, i64 0)", ", i64 0, i32 4, i64 0)")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(damaged, observed);
    let output = compile_link_and_run(&damaged, Some(observer), &[]);
    assert_eq!(
        output.status.code(),
        Some(2),
        "the widened read sees inactive payload bytes: {output:?}"
    );
    assert_eq!(output.stdout, b"D;", "{output:?}");
    // Isolate the bounded scan's entry-width argument. Its runtime reads the
    // same dirty None before this hold is released; count stays correct.
    let mut scans = 0;
    let damaged = observed
        .lines()
        .map(|line| {
            if line.contains("call i64 @wf__keyed_table_scan_within(") {
                scans += 1;
                let replacement = line.replace(", i64 0, i32 1, i64 0)", ", i64 0, i32 4, i64 0)");
                assert_ne!(
                    replacement, line,
                    "the bounded scan's byte width was damaged"
                );
                replacement
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        scans, bounded_runtime_calls,
        "every bounded scan runtime call, shared by both WF call sites, has its entry width damaged"
    );
    let output = compile_link_and_run(&damaged, Some(observer), &[]);
    assert_eq!(
        output.status.code(),
        Some(7),
        "the widened bounded scan includes the inactive None as a second key: {output:?}"
    );
    assert_eq!(output.stdout, b"D;", "{output:?}");
}
