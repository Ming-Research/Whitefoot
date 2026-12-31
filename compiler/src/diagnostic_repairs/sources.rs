//! The words of the repairs the checker's goals carry [DIAG-5]: a refuted goal's changes what
//! reaches the construct; an unproved goal's offers the routes what it reads admits (decision
//! `repair-routes-follow-the-goal`); a goal over a ceiling of the derivation moves the computation
//! that reaches it out (decision `over-ceiling-goal-moves-its-computation-out`). The construct and
//! the goal are spelled by the caller, each value as written or described in words.

/// A refuted goal's repair: what reaches the construct changes.
pub(crate) fn change_what_reaches(construct: &str, goal: &str) -> String {
    format!(
        "change what reaches `{construct}`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `{goal}` holds there, or change the operation or clause that poses it"
    )
}

/// A type invariant of the state an atomic statement holds that its block
/// leaves broken: the block's writes change. `leaves` is the statement that
/// leaves the block, where it is left before its end, and `rebound` says that
/// the binding the goal is written with names another object there.
pub(crate) fn restore_state(leaves: Option<&str>, goal: &str, rebound: bool) -> String {
    let left = leaves.map_or_else(
        || "the block ends".to_owned(),
        |leaves| format!("`{leaves}` leaves the block"),
    );
    let reached = if rebound {
        ", and before the block rebinds that name, since a later write through it does not reach the state"
    } else {
        ""
    };
    format!(
        "change what the block writes to the state it holds, so that `{goal}` holds again before {left}{reached}, or change the invariant"
    )
}

/// A carried invariant of a value with no name to test it by.
pub(crate) fn name_the_value(construct: &str, goal: &str) -> String {
    format!(
        "bind each value that `{construct}` computes in place to a name with a `let` before it, so that an `if` on that name can establish `{goal}` there"
    )
}

/// An unproved goal over the parameters' entry values: a requirement.
pub(crate) fn add_requirement(goal: &str) -> String {
    format!("add `requires {goal};` to the function, so that each caller establishes it")
}

/// An unproved range clause of a callee whose text names a definition too
/// long to write out: the callee's declarations, restated by the function.
pub(crate) fn restate_requirement(callee: &str, declarations: &[String]) -> String {
    let declarations = declarations
        .iter()
        .map(|declaration| format!("`{declaration}`"))
        .collect::<Vec<_>>();
    format!(
        "restate the requirement of `{callee}` in the function's `contract`, so that each caller establishes it: add {}",
        declarations.join(", ")
    )
}

/// An unproved read of a requirement's own ranges: a requirement before it.
pub(crate) fn add_requirement_before_range(goal: &str, clause: &str) -> String {
    format!(
        "add `requires {goal};` before `{clause}`, so that each caller establishes it and the read in the clause's range is defined"
    )
}

/// An unproved bound of a subscript a requirement reads: a requirement
/// before it, since each is judged after the earlier ones alone.
pub(crate) fn add_earlier_requirement(construct: &str, goal: &str) -> String {
    format!(
        "add `requires {goal};` to the contract ahead of the requirement that reads `{construct}`, so that each caller establishes it"
    )
}

/// An unproved read of a type invariant, or of its ranges: an invariant of the
/// type before it, since each is judged after the earlier ones alone.
pub(crate) fn add_earlier_invariant(construct: &str, goal: &str) -> String {
    format!(
        "add an invariant that states `{goal}` to the type ahead of the invariant that contains `{construct}`, so that every value of the type satisfies it"
    )
}

/// The same, stated by the later invariant whose relation is `clause`.
pub(crate) fn move_invariant(clause: &str, construct: &str, goal: &str) -> String {
    format!(
        "move the invariant that states `{clause}` ahead of the invariant that contains `{construct}`: it already gives `{goal}`"
    )
}

/// An unproved bound of a subscript a postcondition reads at the exit `exit`:
/// a test that reaches it, and each other exit that owes the clause.
pub(crate) fn establish_before_exits(goal: &str, exit: &str) -> String {
    format!(
        "establish `{goal}` before `{exit}` and before every other exit that this postcondition covers"
    )
}

/// The same bound where it reads a parameter's value at entry that the body
/// has replaced by that exit, which a test after the change does not read.
pub(crate) fn establish_before_change(goal: &str, exit: &str) -> String {
    format!(
        "establish `{goal}` before the body changes a value it reads, on the way to `{exit}` and to every other exit that this postcondition covers: the postcondition reads the values at function entry, and a test after the change reads the later ones"
    )
}

/// The same bound, stated by the later requirement `clause`.
pub(crate) fn move_requirement(clause: &str, construct: &str, goal: &str) -> String {
    format!(
        "move `requires {clause};`, with any `define` it needs, ahead of the requirement that reads `{construct}`: it already gives `{goal}`"
    )
}

/// An unproved goal inside a loop: a loop invariant.
pub(crate) fn add_loop_invariant(goal: &str) -> String {
    format!(
        "add an invariant that gives `{goal}` to the enclosing loop, so that each iteration establishes it"
    )
}

/// An unproved goal that reads a call's result: the callee's `ensures`.
pub(crate) fn add_callee_ensures(callee: &str, goal: &str) -> String {
    format!("add an `ensures` to `{callee}` that gives what `{goal}` needs of its result")
}

/// An unproved goal: a guard that reaches the construct only where it
/// holds, which `condition` tests.
pub(crate) fn add_guard(construct: &str, condition: &str, goal: &str) -> String {
    format!(
        "guard `{construct}` with `if {condition} {{ ... }}`, so that it is reached only where `{goal}` holds"
    )
}

/// An unproved goal that names an enum's variant, which no `if` tests: the
/// construct moves into the arms of a `match` where the goal holds.
pub(crate) fn add_match(construct: &str, goal: &str) -> String {
    format!(
        "move `{construct}` into the arms of a `match` where `{goal}` holds, so that it is reached only there"
    )
}

/// An unproved range clause, which no condition states [REL-1]: a loop
/// before the construct establishes it.
pub(crate) fn add_range_loop(construct: &str, clause: &str) -> String {
    format!(
        "establish `{clause}` before `{construct}` in a counted loop over its range: write it as an invariant in the loop's header with the loop's binder as the end of the range, and let the body write each element so that it holds, or leave where a test of the element fails; a clause over several ranges takes one loop inside another"
    )
}

/// A goal over a ceiling of the derivation [DER-2]: the computation that
/// reaches the construct moves into a function of its own, whose `ensures`
/// hands over only what the goal reads, so that fewer facts reach it.
pub(crate) fn move_computation_out(construct: &str, goal: &str) -> String {
    format!(
        "move the computation whose values reach `{construct}` into a function of its own whose `ensures` gives only what `{goal}` reads of its result, and call that function in its place, so that fewer facts reach the goal"
    )
}

/// A goal over a ceiling that is itself the equality of values of many parts
/// [REL-1, DER-2]: only the parts relied on are stated and compared, since the
/// equality of the whole values is over the ceiling wherever it is read.
pub(crate) fn state_only_the_parts(goal: &str) -> String {
    format!(
        "in place of `{goal}`, state only the equality of each part that is relied on, such as one field of the two values, or a range clause over the elements of an array, and compare only those parts where it is proved, since the equality of the whole values takes every goal it reaches over the ceiling; where a type parameter's function states `{goal}`, call one written for this type"
    )
}

/// An unproved goal that names an integer or a length a join gives no bound
/// because it comes after the `parts` of the joined value's type that a join
/// bounds [STATE-4]: a binding of its own, whose integer every join bounds.
pub(crate) fn bind_before_join(part: &str, construct: &str, parts: usize) -> String {
    format!(
        "bind `{part}` on its own before the branches join, give that binding its value in each branch and use it in place of `{part}` in `{construct}`, since `{part}` comes after the first {parts} integers and lengths of the value the branches join and the join gives it no bound"
    )
}
