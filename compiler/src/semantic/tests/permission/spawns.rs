//! Where a bound spawned context is joined, which calls start one, and what a
//! read of a result still pending reports [WAIT-2, WAIT-3].

use super::super::{assert_rule_at, assert_rule_kind, with_semantics};
use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

/// [WAIT-3] where the one bound spawn of `main` is joined: how many
/// statements after it, or `None` for its block's end. The fixture binds
/// `bound`, then runs `body` before `main` returns.
fn bound_await(body: &str) -> Option<u32> {
    let source = format!(
        "fn observe(value: &u64) -> result: u64 reads(value) {{\n  return value^;\n}}\n\n\
         fn weigh(factory: std::io::HandleFactory, directory: std::fs::DirectoryRead, weight: u64) -> result: u64 pure waits {{\n  \
         std::fs::close_directory(factory: &factory, directory: move directory);\n  return weight;\n}}\n\n\
         fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {{\n  \
         let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: handles, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;\n  \
         let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;\n  \
         std::fs::close_directory_write(factory: &handles, directory: move cwd_write);\n  \
         let factory = std::io::factory_share(factory: &handles);\n  \
         let bound = spawn weigh(factory: move factory, directory: move cwd, weight: 7_u64);\n\
         {body}\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("bound await fixture must check: {outcome:?}");
        };
        let main = program
            .data
            .functions
            .iter()
            .find(|function| function.name == "main")
            .expect("main");
        let [planned] = main.waiting.context_awaits.as_slice() else {
            panic!("one bound spawn: {:?}", main.waiting.context_awaits);
        };
        assert!(main.waiting.context_starts.contains(&planned.statement));
        planned.before
    })
}

#[test]
fn a_bound_context_is_joined_before_the_first_statement_that_reads_it() {
    assert_eq!(
        bound_await("  let other = 5_u64;\n  let total = bound +wrap other;"),
        Some(2)
    );
    assert_eq!(bound_await("  let copied = bound;"), Some(1));
}

#[test]
fn a_bound_context_is_joined_before_a_borrow_of_its_binding() {
    assert_eq!(
        bound_await("  let other = 5_u64;\n  let seen = observe(value: &bound);"),
        Some(2)
    );
}

#[test]
fn a_bound_context_is_joined_before_a_write_of_its_binding() {
    assert_eq!(
        bound_await("  let other = 5_u64;\n  set bound = other;"),
        Some(2)
    );
}

#[test]
fn a_bound_context_is_joined_before_a_statement_that_may_leave_its_block() {
    // The trailing `return` is the first statement after an unused binding.
    assert_eq!(bound_await("  let other = 5_u64;"), Some(2));
    // A loop whose body may return leaves the block on that path, so the join
    // precedes the whole loop.
    assert_eq!(
        bound_await(
            "  let other = std::text::args_count(args: &unused_args);\n  loop @spin {\n    if other > 3_u64 {\n      return std::process::exit_status(code: 1_u8);\n    }\n    break @spin;\n  }\n  let total = bound +wrap other;"
        ),
        Some(2)
    );
}

#[test]
fn a_bound_context_runs_on_through_a_compound_statement_that_names_nothing_it_holds() {
    // [SHARE-3] the starter waits only where [WAIT-2] requires the call to
    // have completed: a loop that neither names the binding nor leaves the
    // block, its `break` ending the loop itself, runs alongside the context.
    assert_eq!(
        bound_await(
            "  let other = 5_u64;\n  loop @spin {\n    break @spin;\n  }\n  let total = bound +wrap other;"
        ),
        Some(3)
    );
    // A statement whose footprint is not resolved, a read through a Box
    // here, is no reason to wait when it names nothing the context holds.
    assert_eq!(
        bound_await(
            "  let other = 5_u64;\n  let observed = box_new::<u64>(value: 3_u64);\n  let inner = observed.inner;\n  let total = bound +wrap inner;"
        ),
        Some(4)
    );
    // A loop whose body names the binding is joined before it.
    assert_eq!(
        bound_await(
            "  let other = 5_u64;\n  loop @spin {\n    let copied = bound;\n    break @spin;\n  }"
        ),
        Some(2)
    );
}

/// [WAIT-3] where the one bound spawn of `main` is joined, for a `main` body
/// written whole: `weigh` waits and returns its argument, `guarded` waits on
/// an atomic statement's guard, and `pair` returns two results.
fn started_await(body: &str) -> Option<u32> {
    let source = format!(
        "fn weigh(weight: u64) -> result: u64 pure waits {{\n  return weight;\n}}\n\n\
         fn guarded(cell: Shared<u64>) -> result: u64 pure waits {{\n  let seen = 0_u64;\n  \
         atomic value = &cell when value^ != 0_u64 {{\n    set seen = value^;\n  }}\n  return seen;\n}}\n\n\
         fn pair(value: u64) -> (low: u64, high: u64) pure {{\n  return value, value;\n}}\n\n\
         fn main() -> status: std::process::ExitStatus pure waits {{\n{body}\n  \
         return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("started await fixture must check: {outcome:?}");
        };
        let main = program
            .data
            .functions
            .iter()
            .find(|function| function.name == "main")
            .expect("main");
        let [planned] = main.waiting.context_awaits.as_slice() else {
            panic!("one started let: {:?}", main.waiting.context_awaits);
        };
        assert!(main.waiting.context_starts.contains(&planned.statement));
        planned.before
    })
}

#[test]
fn branch_end_wait_reports_point_to_their_own_closing_braces() {
    let source = br#"fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn choose(flag: Bool) -> out: u8 pure waits {
  if flag {
    let first = spawn worker();
    invariant left: first >= 0_u8;
  } else {
    let second = spawn worker();
    invariant right: second >= 0_u8;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let flag = True();
  let value = choose(flag: flag);
  return std::process::exit_status(code: value);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("both trailing proofs follow their joins: {outcome:?}");
        };
        let choose = program
            .data
            .functions
            .iter()
            .find(|function| function.name == "choose")
            .expect("choose");
        let plans = &choose.waiting.context_awaits;
        assert_eq!(plans.len(), 2);
        for (plan, end) in plans.iter().zip([9, 12]) {
            assert_eq!(plan.before, None);
            let report = program.data.wait_report_sources[&plan.statement].to_string();
            assert!(
                report.starts_with(&format!("waits at test.wf:{end}:3 ")),
                "{report}"
            );
        }
    });
}

#[test]
fn pending_read_diagnostics_point_to_their_own_branch_end() {
    for in_then in [true, false] {
        let read = "    let pending = spawn worker();\n    invariant early: pending >= 0_u8;\n    let other = 1_u8;\n";
        let sibling = "    let unrelated = 2_u8;\n";
        let (left, right) = if in_then {
            (read, sibling)
        } else {
            (sibling, read)
        };
        let source = format!(
            "fn worker() -> out: u8 pure waits {{\n  return 3_u8;\n}}\n\n\
             fn choose(flag: Bool) -> out: u8 pure waits {{\n  if flag {{\n{left}  }} else {{\n{right}  }}\n  return 0_u8;\n}}\n\n\
             fn main() -> status: std::process::ExitStatus pure waits {{\n  let flag = True();\n  let value = choose(flag: flag);\n  return std::process::exit_status(code: value);\n}}\n"
        );
        with_semantics(source.as_bytes(), |outcome| {
            let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
                panic!("expected a premature read: {outcome:?}");
            };
            assert_eq!(issue.rule(), SemanticRule::Rel5);
            let SemanticIssueKind::PendingSpawnResult { binding, join, .. } = issue.kind() else {
                panic!("expected a pending binding: {issue:?}");
            };
            assert_eq!(binding, "pending");
            let end = source.find(&format!("{read}  }}")).expect("branch end") + read.len() + 2;
            assert_eq!(join.coordinate().start().value(), end as u64);
            assert_eq!(join.coordinate().end().value(), end as u64 + 1);
        });
    }
}

const PENDING_REFERENT: &str = r#"fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  invariant ready: pending >= 0_u8 {
    use (pending^.len >= 0_u64);
  }
  let other = 1_u8;
  let seen = pending;
  return std::process::exit_status(code: seen);
}
"#;

#[test]
fn a_pending_referent_in_a_step_cannot_preempt_target_formation() {
    assert_rule_at(PENDING_REFERENT.as_bytes(), SemanticRule::Inv1, "pending");
}

#[test]
fn a_pending_referent_in_a_step_is_checked_after_its_multiplier() {
    let available = PENDING_REFERENT.replace("ready: pending", "ready: 1_u8");
    let multiplied = available.replace("use (", "use 0 times (");
    assert_rule_kind(multiplied.as_bytes(), SemanticRule::Prf1, |kind| {
        matches!(
            kind,
            SemanticIssueKind::InvalidSourceProof {
                reason: "a use multiplier is zero",
                ..
            }
        )
    });
    assert_rule_kind(available.as_bytes(), SemanticRule::Prf1, |kind| {
        matches!(kind, SemanticIssueKind::PendingSpawnResult { .. })
    });
}

#[test]
fn a_bound_context_is_joined_before_a_break_that_leaves_its_block() {
    // A break to the loop around the `let` leaves the block. The inner
    // loop has no local break, so it has no following sibling [FN-1].
    assert_eq!(
        started_await(
            "  loop @outer {\n    let bound = spawn weigh(weight: 7_u64);\n    loop @spin {\n      \
             break @outer;\n    }\n  }"
        ),
        Some(1)
    );
    // A break to the loop it ends does not leave the binding's block.
    assert_eq!(
        started_await(
            "  loop @outer {\n    let bound = spawn weigh(weight: 7_u64);\n    loop @spin {\n      \
             break @spin;\n    }\n    let total = bound +wrap 1_u64;\n    break @outer;\n  }"
        ),
        Some(2)
    );
}

#[test]
fn a_bound_context_is_joined_before_a_give_that_leaves_its_block() {
    // A `give` inside a value construct delivers to that construct.
    assert_eq!(
        started_await(
            "  let bound = spawn weigh(weight: 7_u64);\n  let (low, high) = pair(value: 5_u64);\n  \
             let picked = if low > 3_u64 {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  \
             let total = bound +wrap picked;"
        ),
        Some(3)
    );
    // A `give` of the arm the `let` stands in leaves its block.
    assert_eq!(
        started_await(
            "  let (low, high) = pair(value: 5_u64);\n  let picked = if low > 3_u64 {\n    \
             let bound = spawn weigh(weight: 7_u64);\n    let other = 2_u64;\n    give other;\n  \
             } else {\n    give 2_u64;\n  }\n  let total = picked +wrap 1_u64;"
        ),
        Some(2)
    );
}

#[test]
fn a_bound_context_is_joined_before_an_atomic_statement_or_match_that_names_it() {
    let prefix = "  let cell = shared_new::<u64>(value: 0_u64);\n  \
                  let bound = spawn weigh(weight: 7_u64);\n";
    // The block names the binding.
    assert_eq!(
        started_await(&format!(
            "{prefix}  atomic value = &cell {{\n    set value^ = bound;\n  }}"
        )),
        Some(1)
    );
    // The guard names it.
    assert_eq!(
        started_await(&format!(
            "{prefix}  atomic value = &cell when value^ < bound {{\n    set value^ = 3_u64;\n  }}"
        )),
        Some(1)
    );
    // Neither does: the statement proceeds alongside the context.
    assert_eq!(
        started_await(&format!(
            "{prefix}  atomic value = &cell {{\n    set value^ = 3_u64;\n  }}\n  let total = bound +wrap 1_u64;"
        )),
        Some(2)
    );
    // A match arm's body names it.
    assert_eq!(
        started_await(&format!(
            "{prefix}  let (low, high) = pair(value: 5_u64);\n  if low > 3_u64 {{\n    let copied = bound;\n  }}"
        )),
        Some(2)
    );
    // A match arm's body that does not name it proceeds alongside.
    assert_eq!(
        started_await(&format!(
            "{prefix}  let (low, high) = pair(value: 5_u64);\n  if low > 3_u64 {{\n    let copied = low;\n  }}\n  \
             let total = bound +wrap 1_u64;"
        )),
        Some(3)
    );
}

#[test]
fn a_bound_context_is_joined_before_a_loop_bound_or_scrutinee_that_names_it() {
    let prefix = "  let bound = spawn weigh(weight: 7_u64);\n  let limit = 5_u64;\n";
    // A `for` bound names the binding.
    assert_eq!(
        started_await(&format!(
            "{prefix}  for @count (index in 0_u64..bound) {{\n    let copied = index;\n  }}"
        )),
        Some(2)
    );
    // A `for` whose bounds and body do not name it proceeds alongside.
    assert_eq!(
        started_await(&format!(
            "{prefix}  for @count (index in 0_u64..limit) {{\n    let copied = index;\n  }}\n  \
             let total = bound +wrap 1_u64;"
        )),
        Some(3)
    );
    // A value `if` whose condition names it.
    assert_eq!(
        started_await(&format!(
            "{prefix}  let picked = if bound > 3_u64 {{\n    give 1_u64;\n  }} else {{\n    give 2_u64;\n  }}"
        )),
        Some(2)
    );
}

#[test]
fn a_bound_spawn_that_waits_for_a_guard_is_joined_at_first_use() {
    assert_eq!(
        started_await(
            "  let cell = shared_new::<u64>(value: 0_u64);\n  \
             let other = shared_share::<u64>(shared: &cell);\n  let seen = spawn guarded(cell: move other);\n  \
             atomic value = &cell {\n    set value^ = 3_u64;\n  }\n  let total = seen +wrap 1_u64;"
        ),
        Some(2)
    );
}

#[test]
fn a_bound_spawn_runs_on_through_a_destructuring_let_that_names_nothing() {
    // The permission judgment does not classify a statement that binds a
    // result list, and the plan once joined before one whatever it named.
    assert_eq!(
        started_await(
            "  let bound = spawn weigh(weight: 7_u64);\n  let (low, high) = pair(value: 3_u64);\n  \
             let total = bound +wrap low;"
        ),
        Some(2)
    );
    assert_eq!(
        started_await(
            "  let bound = spawn weigh(weight: 7_u64);\n  let (low, high) = pair(value: bound);\n  \
             let total = low +wrap high;"
        ),
        Some(1)
    );
}

/// [WAIT-2] how many statements of `main` and of `relay` start a context
/// when neither spawns, given the atomic statement `worker` holds.
fn unspawned_starts(atomic: &str) -> usize {
    let source = format!(
        "fn worker(cell: Shared<u8>) -> result: unit pure waits {{\n  let seen = 0_u8;\n  {atomic}\n  return unit;\n}}\n\n\
         fn relay(cell: Shared<u8>) -> result: unit pure waits {{\n  worker(cell: move cell);\n  return unit;\n}}\n\n\
         fn main() -> status: std::process::ExitStatus pure waits {{\n  \
         let cell = shared_new::<u8>(value: 1_u8);\n  \
         let other = shared_share::<u8>(shared: &cell);\n  \
         relay(cell: move other);\n  \
         return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("unspawned fixture must check: {outcome:?}");
        };
        program
            .data
            .functions
            .iter()
            .filter(|function| function.name == "main" || function.name == "relay")
            .map(|function| function.waiting.context_starts.len())
            .sum()
    })
}

#[test]
fn a_call_that_is_not_spawned_starts_no_context_whatever_its_callee_holds() {
    // A call that is not spawned executes in its caller's context [WAIT-2],
    // even when its callee reaches an atomic statement that waits for a
    // guard; an earlier compiler started such a call as a context.
    assert_eq!(
        unspawned_starts("atomic value = &cell when value^ != 0_u8 {\n    set seen = value^;\n  }"),
        0
    );
    assert_eq!(
        unspawned_starts("atomic value = &cell {\n    set seen = value^;\n  }"),
        0
    );
}

#[test]
fn a_bound_context_unused_in_its_block_is_joined_at_the_block_end() {
    let source = br#"fn weigh(factory: std::io::HandleFactory, directory: std::fs::DirectoryRead, weight: u64) -> result: u64 pure waits {
  std::fs::close_directory(factory: &factory, directory: move directory);
  return weight;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: handles, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &handles, directory: move cwd_write);
  let factory = std::io::factory_share(factory: &handles);
  let flag = std::text::args_count(args: &unused_args);
  if flag == 1_u64 {
    let bound = spawn weigh(factory: move factory, directory: move cwd, weight: 7_u64);
    let other = 5_u64;
  } else {
    let unspawned = weigh(factory: move factory, directory: move cwd, weight: 1_u64);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("fixture must check: {outcome:?}");
        };
        let main = program
            .data
            .functions
            .iter()
            .find(|function| function.name == "main")
            .expect("main");
        let [planned] = main.waiting.context_awaits.as_slice() else {
            panic!("one bound spawn: {:?}", main.waiting.context_awaits);
        };
        assert_eq!(planned.before, None);
    });
}
