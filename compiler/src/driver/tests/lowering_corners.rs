//! Accepted programs whose forms the corpus combines rarely or not at all,
//! compiled under every overlap lowering the command line can select.
//!
//! Every program here is accepted, and a compiler limitation is never a
//! source verdict, so each must compile in every mode. A compiler with debug
//! assertions also rewrites each lowered function from its analysis phase
//! and stops where the rewrites disagree with the lowering (#526): these
//! tests show that stop is never reached on an accepted program outside the
//! surveyed corpus and modes.

use crate::{
    CallGrain, CompilerLimits, OverlapLowering, RecursionBudget, SourceInput, compile_with_overlap,
};

/// Each overlap lowering `whitefootc` selects: plain, `--par` with and
/// without the call grain, and the recursion-budget and sequential-refusal
/// controls.
const MODES: [OverlapLowering; 6] = [
    OverlapLowering::Off,
    OverlapLowering::On,
    OverlapLowering::OnWithCallGrain,
    OverlapLowering::OnWithSequentialRefusal {
        call_grain: CallGrain::WorkUnit,
    },
    OverlapLowering::OnWithRecursionBudget {
        budget: RecursionBudget::Off,
        call_grain: CallGrain::Every,
        sequential_refusal: true,
    },
    OverlapLowering::OnWithRecursionBudget {
        budget: RecursionBudget::RuntimeDerived,
        call_grain: CallGrain::WorkUnit,
        sequential_refusal: false,
    },
];

fn compiles_in_every_mode(name: &str, source: &[u8]) {
    let failures: Vec<String> = MODES
        .iter()
        .filter_map(|overlap| {
            compile_with_overlap(
                &[SourceInput::new(name, source)],
                CompilerLimits::default(),
                *overlap,
            )
            .err()
            .map(|failure| format!("{overlap:?}: {failure}"))
        })
        .collect();
    assert!(failures.is_empty(), "{name} does not compile:\n{}", failures.join("\n"));
}

#[test]
fn labeled_exits_from_match_arms_and_loops_that_only_return_compile_in_every_mode() {
    compiles_in_every_mode("loops.wf", include_bytes!("lowering_corners/loops.wf"));
}

#[test]
fn byte_walks_by_reference_with_moving_needles_writes_nesting_and_pending_spawns_compile_in_every_mode() {
    compiles_in_every_mode("byte_walks.wf", include_bytes!("lowering_corners/byte_walks.wf"));
}

#[test]
fn atomic_blocks_left_by_loop_exits_and_returns_compile_in_every_mode() {
    compiles_in_every_mode("atomics.wf", include_bytes!("lowering_corners/atomics.wf"));
}

#[test]
fn spawns_in_branches_loops_and_match_arms_compile_in_every_mode() {
    compiles_in_every_mode("spawns.wf", include_bytes!("lowering_corners/spawns.wf"));
}

#[test]
fn element_writes_and_generic_instances_compile_in_every_mode() {
    compiles_in_every_mode("places.wf", include_bytes!("lowering_corners/places.wf"));
}

#[test]
fn recursion_over_borrowed_subtrees_and_beside_guarded_calls_compiles_in_every_mode() {
    compiles_in_every_mode("recursion.wf", include_bytes!("lowering_corners/recursion.wf"));
}

#[test]
fn reductions_beside_pending_spawns_and_atomic_statements_and_stepped_byte_walks_compile_in_every_mode() {
    compiles_in_every_mode("mixed.wf", include_bytes!("lowering_corners/mixed.wf"));
}

/// The smallest witness of the program above that stopped: one counted loop
/// a `--par` lowering may split, while a bound spawn whose binding is read
/// only after the loop is still pending, so the split captures no binding
/// for it. Beside it, a loop that reads the binding, so the context is
/// awaited before the loop and the binding is captured, and a guarded call
/// and two independent calls while a bound spawn is pending.
#[test]
fn a_counted_reduction_while_a_bound_spawn_is_pending_compiles_in_every_mode() {
    compiles_in_every_mode(
        "pending_spawn_split.wf",
        include_bytes!("lowering_corners/pending_spawn_split.wf"),
    );
}

/// The places a bound spawn's binding enters a split's scope, beyond the
/// witness above: a spawn in an `if` block, a split nested in another
/// counted loop, a binding nothing reads, which is awaited at its block's
/// end, and a spawn whose result owns a `Box`.
#[test]
fn split_loops_beside_bound_spawns_in_blocks_nests_and_owned_results_compile_in_every_mode() {
    compiles_in_every_mode(
        "pending_spawn_scopes.wf",
        include_bytes!("lowering_corners/pending_spawn_scopes.wf"),
    );
}

/// Two bound spawns in sequence, each pending at its own split loop, the
/// second started from the first's result.
#[test]
fn two_split_loops_each_beside_a_pending_spawn_in_sequence_compile_in_every_mode() {
    compiles_in_every_mode(
        "pending_spawn_sequence.wf",
        include_bytes!("lowering_corners/pending_spawn_sequence.wf"),
    );
}

/// A split loop followed by a spawn, with no spawn pending at the loop:
/// the program its synthesized functions are numbered in.
#[test]
fn a_split_loop_followed_by_a_spawn_compiles_in_every_mode() {
    compiles_in_every_mode(
        "split_then_spawn.wf",
        include_bytes!("lowering_corners/split_then_spawn.wf"),
    );
}

/// The other helpers today's lowering synthesizes where it meets their
/// statement, after another statement's helpers: a wake callback of an
/// atomic statement whose guard calls a helper, after a split loop's
/// splitter and chunk, and a context wrapper after a guarded call's guard
/// function.
#[test]
fn a_wake_callback_after_a_split_and_a_wrapper_after_a_guard_function_compile_in_every_mode() {
    compiles_in_every_mode(
        "helpers_in_order.wf",
        include_bytes!("lowering_corners/helpers_in_order.wf"),
    );
}

/// The helper orders the test above leaves out, in functions with no guarded
/// call beside an atomic statement: a wake callback before a split loop, a
/// context wrapper before a guard function, and a wake callback and a context
/// wrapper in either order.
#[test]
fn a_wake_callback_before_a_split_or_a_wrapper_and_a_wrapper_before_a_guard_function_or_a_wake_callback_compile_in_every_mode() {
    compiles_in_every_mode(
        "helpers_reversed.wf",
        include_bytes!("lowering_corners/helpers_reversed.wf"),
    );
}

/// A guarded call beside an atomic statement in one function: first with an
/// atomic statement that has no guard, then a guard function and a wake
/// callback in either order, and all four helper kinds in one function in
/// the reverse of the order the tests above put them in.
#[test]
fn guarded_calls_beside_atomic_statements_compile_in_every_mode() {
    compiles_in_every_mode(
        "guard_beside_atomic.wf",
        include_bytes!("lowering_corners/guard_beside_atomic.wf"),
    );
}

/// A split loop inside the block of an atomic statement whose watch has a
/// wake callback: today's lowering reserves the callback while it lowers the
/// guard and the split's helpers while it lowers the block.
#[test]
fn a_split_loop_inside_an_atomic_block_with_a_wake_callback_compiles_in_every_mode() {
    compiles_in_every_mode(
        "split_in_atomic.wf",
        include_bytes!("lowering_corners/split_in_atomic.wf"),
    );
}

/// A loop whose indexed family lies below an enum payload, whose split
/// today's lowering declines.
#[test]
fn a_split_whose_indexed_family_lies_below_a_payload_compiles_in_every_mode() {
    compiles_in_every_mode(
        "payload_family.wf",
        include_bytes!("lowering_corners/payload_family.wf"),
    );
}

/// A reduction whose accumulator a reference names after the loop, whose
/// split today's lowering declines.
#[test]
fn a_reduction_whose_accumulator_is_borrowed_after_the_loop_compiles_in_every_mode() {
    compiles_in_every_mode(
        "addressed_accumulator.wf",
        include_bytes!("lowering_corners/addressed_accumulator.wf"),
    );
}

/// An atomic statement whose guard compares a field with a tag-only enum
/// value, an operand its wake test evaluates.
#[test]
fn a_guard_that_compares_a_field_with_an_enum_value_compiles_in_every_mode() {
    compiles_in_every_mode("enum_wake.wf", include_bytes!("lowering_corners/enum_wake.wf"));
}

/// Colliding indexed updates through a payload binder, whose run lies
/// below the payload of the storage the binder borrows.
#[test]
fn a_split_whose_indexed_family_a_payload_binder_reaches_compiles_in_every_mode() {
    compiles_in_every_mode(
        "payload_binder_family.wf",
        include_bytes!("lowering_corners/payload_binder_family.wf"),
    );
}

/// A counted loop no iteration of which completes.
#[test]
fn a_counted_loop_whose_body_never_ends_compiles_in_every_mode() {
    compiles_in_every_mode(
        "endless_iterations.wf",
        include_bytes!("lowering_corners/endless_iterations.wf"),
    );
}

/// The entries a key set names, borrowed through a second reference to a
/// held map.
#[test]
fn key_set_entries_borrowed_through_a_second_reference_to_a_held_map_compile_in_every_mode() {
    compiles_in_every_mode("key_set_alias.wf", include_bytes!("lowering_corners/key_set_alias.wf"));
}

/// Programs of the corpus the survey compared plain and with `--par`, here
/// also under the recursion-budget and sequential-refusal controls, which
/// only the parallel program tests select.
#[test]
fn corpus_programs_compile_under_the_budget_and_refusal_controls() {
    for (name, source) in [
        (
            "recursive_tree.wf",
            &include_bytes!("../../../../tests/programs/recursive_tree.wf")[..],
        ),
        (
            "adaptive_quadrature.wf",
            &include_bytes!("../../../../tests/programs/adaptive_quadrature.wf")[..],
        ),
        (
            "bound_context_block_end.wf",
            &include_bytes!("../../../../tests/programs/bound_context_block_end.wf")[..],
        ),
        (
            "helper_guard_false_wakes.wf",
            &include_bytes!("../../../../tests/programs/helper_guard_false_wakes.wf")[..],
        ),
        (
            "unit_set.wf",
            &include_bytes!("../../../../tests/programs/unit_set.wf")[..],
        ),
        (
            "par_layout.wf",
            &include_bytes!("../../../../tests/programs/par_layout.wf")[..],
        ),
    ] {
        compiles_in_every_mode(name, source);
    }
}
