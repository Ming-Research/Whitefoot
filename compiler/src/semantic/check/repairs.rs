//! The words of the repair a goal's rejection carries [DIAG-1, MSR-4].
//!
//! [DIAG-1] fixes what a repair may direct and leaves its words to the
//! toolchain: carried out as it directs, each alternative lets the rejected
//! judgment succeed in a state that is not contradictory, an alternative that
//! needs a condition the checker has not decided states it, and no alternative
//! writes text a rule rejects wherever it stands. For a goal that choice turns
//! on two things the checker knows. A refuted goal is false where it stands
//! [ENT-4], so establishing it there only makes the point contradictory; its
//! repair changes what reaches the construct, or the operation or clause that
//! poses the goal. An unproved goal is established by a fact source its terms
//! admit: a `requires` on the enclosing function when every term is a
//! parameter no event on a path to the goal writes, since that fact then
//! still holds where the goal is asked; a proof whose premises the checker
//! cannot guess otherwise, which is why those routes state the condition they
//! need, the callee's `ensures` among them only when the goal reads a value a
//! call returned; or a guard where skipping the construct is the program's
//! intent. An operand
//! that is no term [ENT-2], such as an element read, admits none of these
//! until a `let` binds it, so that binding is its repair.
//!
//! The words of [TYPE-2]'s refusals of an opaque struct's construction and
//! destructuring live here too. They turn on where the struct comes from,
//! whether the consumed place owns its value and, for a cell, on its content,
//! since those decide which source change can be carried out.
//!
//! Selector admission and invariant-name scope repairs also live here. The
//! resolver calls the scope formatter with the name it has already classified;
//! that formatter performs no semantic checking.
//!
//! The sentences live here, in one place, so that wording can follow evidence
//! from agents without touching the judgments that select them.

use std::collections::{BTreeSet, HashSet};

use super::super::entailment::{SelectedReturnBound, TermRead};
use super::super::goal::{
    EvaluatedValueOccurrence, GoalDatum, GoalExpression, GoalOperation, GoalProjection,
};
use super::super::model::{
    BindingId, CheckedConversionMode, CheckedExpression, CheckedFunction,
    CheckedIntegerOperation, CheckedStatement, FunctionId, expression_children,
};
use super::super::overlap::recognize::visit_read_bindings;
use super::super::kernel::relation::{Conjoined, Oversized};
use super::super::places::{CapturedTerm, CapturedValue};
use crate::NodePath;
use crate::diagnostic_repairs::SeparationForm;

/// [MSR-1] observe the measure that has no declared field to reference.
pub(super) fn derived_measure_borrow(place: &str) -> String {
    format!("read the measure by value with `let n = {place};`")
}

/// [MSR-3] an entry former outside a postcondition cannot select entry state.
pub(super) const fn entry_outside_postcondition_repair() -> &'static str {
    "if this expression should read the current value, replace this `entry(...)` former with the place inside its parentheses; entry-state reads belong only in an ensures clause on a reference parameter whose declared row writes it"
}

/// [REL-5] a written form the draft's rules do not form, by how it fails
/// the rule's condition: each sentence names the source change at the
/// refused form that lets the relation form. Of a relation of too many nodes
/// this is the sentence for a value; [`relation_too_large`] chooses where the
/// relation may combine others or stand in a contract.
pub(super) const fn relation_not_formed(reason: super::super::RelationRefusal) -> &'static str {
    use super::super::RelationRefusal;
    match reason {
        RelationRefusal::TooManyNodes => {
            "where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`"
        }
        RelationRefusal::BareTruth => {
            "name the truth value the relation states: write it followed by `is True`, or by `is False` for its negation"
        }
        RelationRefusal::RelationAsValue => {
            "combine relations with truth rows, each side being a relation such as `flag is True`: write `bnot(bxor(a, b))` for `a == b`, and `bxor(a, b)` for `a != b`"
        }
        RelationRefusal::Product => {
            "multiply only by a constant expression: write one factor as an integer literal, a named integer const or an integer const generic"
        }
        RelationRefusal::NotAValue => {
            "replace it with a value a relation reads: a parameter, a binding or a constant, a field, element or measure of one, or a total operation over such values; a relation calls no function and moves or borrows nothing"
        }
        RelationRefusal::NotAnInteger => {
            "compare and add integers only: read an integer field, element or measure of the value, or compare two values of one equality type with `==` or `!=`"
        }
        RelationRefusal::NotARelation => {
            "state a comparison of the value in its place, such as with `<=` against a bound or with `!=` against zero"
        }
        RelationRefusal::NoSuchStep => {
            "write only the steps the value's type has: a field it declares, a payload field of one of its variants, a subscript of a value with elements, and a measure its type has as the last step"
        }
        RelationRefusal::PendingSpawnResult => PENDING_SPAWN,
        RelationRefusal::UnboundRoot => {
            "read only the roots this place binds: a requirement reads the parameters, named consts, const generics and its block's definitions, a postcondition also the results or its route's field binders, and an invariant the bindings live where it is written"
        }
        RelationRefusal::NoTwoVersions => {
            "write `entry` and `unchanged` only in an `ensures`, over a place below a reference parameter whose effect row writes it"
        }
        RelationRefusal::NotAVariant => {
            "test with `is` a value whose type has variants, naming a variant its type declares"
        }
        RelationRefusal::NotAnEqualityType => {
            "compare with `==` or `!=` only two values of one equality type, whose parts are integers and variant tags, and compare an integer field of other values on its own"
        }
        RelationRefusal::BinderOperand => {
            "apply the operation to an element the range variable selects, such as `v^[k]`, or compare the range variable itself: it has no integer type, so it is no operand of an operation"
        }
        RelationRefusal::BinderUnread => {
            "read the invariant's binder in its relation, such as a field of it, or delete an invariant that states nothing about the type's values"
        }
        RelationRefusal::ManyBinders => {
            "state the fact over at most two bound variables, or split it into facts over fewer"
        }
        RelationRefusal::ConflictingVariants => {
            "read one variant of an element in a conclusion with its guards, and state each other variant in a conclusion of its own"
        }
    }
}

/// [REL-2, REL-5] a relation of too many nodes, by what of it is over the
/// count and the place that states it. Another truth combination than a
/// conjunction has none where no parameter can carry its value.
pub(super) const fn relation_too_large(form: Oversized, place: super::super::RelationPlace) -> Option<&'static str> {
    use super::super::RelationPlace;
    let contract = matches!(place, RelationPlace::Requirement | RelationPlace::Postcondition);
    Some(match form {
        Oversized::Value if contract => {
            "where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`; where it reads only the parameters, take it as a parameter of its own, which the caller computes"
        }
        Oversized::Value => relation_not_formed(super::super::RelationRefusal::TooManyNodes),
        Oversized::Conjunction(Conjoined::Guard) => "write each conjunct as a guard of its own, separated by commas",
        Oversized::Conjunction(Conjoined::Conclusion) => {
            "write each conjunct as a conclusion of its own, separated by commas"
        }
        Oversized::Conjunction(Conjoined::Relation) => match place {
            RelationPlace::Requirement | RelationPlace::Postcondition => "write each conjunct as a clause of its own",
            RelationPlace::TypeInvariant => {
                "where each conjunct reads the invariant's binder, write each as an invariant of its own"
            }
            RelationPlace::LoopHeaderInvariant | RelationPlace::LocalInvariant => {
                "write each conjunct as an invariant of its own"
            }
        },
        Oversized::Truth if contract => {
            "where the truth value over the limit reads only the parameters, take it as a `Bool` parameter, which the caller computes, and write `is True` after its name"
        }
        Oversized::Truth => return None,
    })
}

/// [TYPE-7] an expression uses a run whole.
pub(super) const RUN_READ_WHOLE: &str = "write `let q = r;` to alias the reference, `&r^[i]` to borrow one element, or `&r^[a..b]` to borrow a subrange";

/// [REF-4] a relation's range step over a base that is no run of elements.
pub(super) const RANGE_STEP_OVER_NO_RUN: &str = "delete the range step: a relation reads the value itself, or a field, an element or a measure its type has";

pub(super) mod writer_operations;
pub(super) mod writer_ownership;
pub(super) mod writer_references;

/// The first suggested name whose spelling the caller's inventory leaves free.
pub(in crate::semantic) fn fresh_repair_name(stem: &str, taken: impl Fn(&str) -> bool) -> String {
    std::iter::once(stem.to_owned())
        .chain((1_u32..).map(|suffix| format!("{stem}{suffix}")))
        .find(|name| !taken(name))
        .expect("an unbounded candidate sequence has a free name")
}

/// Whether a declaration of `role`, wherever it stands, keeps its spelling
/// from a name suggested inside a function [TYPE-6].
pub(in crate::semantic) const fn keeps_its_name(role: crate::DeclarationRole) -> bool {
    use crate::DeclarationRole as Role;
    matches!(
        role,
        Role::Function
            | Role::Struct
            | Role::Enum
            | Role::Variant
            | Role::Interface
            | Role::NamedConst
            | Role::GenericType
            | Role::ConstGeneric
            | Role::Invariant
            | Role::RangeFact
            | Role::Alias
    )
}

/// The executable builder's signature route does not reject checked source.
pub(crate) const fn executable_runner_repair() -> &'static str {
    "select a function taking no parameters or one std::process::Inputs and returning std::process::ExitStatus or unit"
}

pub(crate) const fn executable_caller_repair() -> &'static str {
    "satisfy the generated caller refusal reported above"
}

/// [PAR-3] a separation certificate whose two iterations are derived to
/// reach one place at the two accesses named: that is false wherever the
/// loop stands, so the repair changes what reaches it, one of the accesses.
pub(crate) fn apart_overlap_repair(first: &str, second: &str) -> String {
    format!(
        "two iterations reach the same place at {first} and {second}: change one of the two accesses so that each iteration reaches places no other iteration reaches, such as an element at the loop's own index"
    )
}

/// [OP-16] name the first excluded part, without suggesting that copy alone
/// grants equality or that comparing storage bytes implements value equality.
pub(super) fn value_equality_repair(ty: &str, part: &str) -> String {
    format!(
        "{part} has non-equality type `{ty}`; replace this comparison with an explicit comparison of the intended observable values using operations admitted for their types, or, if the data model permits it, change this part to an equality type [OP-16]"
    )
}

/// [FN-6] repair the changed argument under the callee's ordinary kind and
/// bound requirements, or move its construction outside the cycle.
/// [FORM-7] a non-canonical float literal: write its canonical spelling, or,
/// when it denotes no finite value of its type, one that does.
pub(super) fn float_literal_repair(canonical_spelling: Option<&str>) -> String {
    match canonical_spelling {
        Some(spelling) => format!("write the literal as `{spelling}`"),
        None => "replace the literal with a canonical spelling of a finite value representable in its stated type".to_owned(),
    }
}

/// [FORM-7] a `u8` character literal above 0x7F: write the same character as
/// a `u32` literal or, where its value fits a byte, the byte in decimal.
pub(super) fn ascii_byte_character_repair(character: &str, value: u32) -> String {
    if value <= u32::from(u8::MAX) {
        format!(
            "a `u8` character is ASCII, at most 0x7F: write `{character}` for the character, or `{value}_u8` for the byte"
        )
    } else {
        format!("a `u8` character is ASCII, at most 0x7F: write `{character}`")
    }
}

/// [CONST-2] a STRING whose UTF-8 byte length differs from the declared array
/// length: state the byte length in the array's type, or change the text.
pub(super) fn text_length_repair(byte_length: u64, declared_length: u64) -> String {
    format!(
        "this text is {byte_length} bytes in UTF-8: write `Array<u8, {byte_length}>` where this array's type is declared, or change the text to {declared_length} bytes"
    )
}

/// [EFF-2] the row the body's accesses need, in its canonical spelling. A
/// caller may append companion repairs after it.
pub(super) fn effect_row_repair(expected: &str) -> String {
    format!(
        "declare the row as `{expected}`, which covers every access the body makes and no other"
    )
}

/// [EFF-1] a write entry for a measure other than a window's `len`: `instead`
/// is the entry a function that changes the measure writes in its place, and
/// none where the row writes that already. Where that is a paged window's
/// length, `page_count` is the path of its page count, one path with the
/// length though it is not spelled below it. `windows`
/// are those of which `instead` names a part or a page and whose length no
/// entry before this one names.
pub(super) fn written_measure_repair(
    path: &str,
    instead: Option<&str>,
    page_count: Option<&str>,
    windows: &[&str],
) -> String {
    match instead {
        Some(instead) => {
            let count = page_count.map_or_else(String::new, |count| format!(" or for `{count}`"));
            let lengths = if windows.is_empty() {
                String::new()
            } else {
                format!(
                    ", and also name {}, each unless another entry names that length or its window, with `reads` where the function leaves the length as it is and with `writes` where it changes it",
                    lengths_of(windows)
                )
            };
            format!(
                "if the function changes `{path}`, replace this entry with `writes({instead})`, placed among the `writes` entries by the bytes of the paths, and delete each other entry at or below `{instead}`{count}{lengths}; otherwise delete this entry, and write `pure` where no entry is left"
            )
        }
        None => "delete this entry: another `writes` entry of the row covers the change".to_owned(),
    }
}

/// The lengths of `windows`, as a sentence lists them.
fn lengths_of(windows: &[&str]) -> String {
    windows
        .iter()
        .map(|window| format!("`{window}.len`"))
        .collect::<Vec<_>>()
        .join(" and ")
}

/// [EFF-1] a part or a page of a window whose length the row does not name.
/// Whether the length is read or written is not told by the entry: a page
/// written at an index computed in the body only reads it, and a function
/// that reads a page may also append.
pub(super) fn unnamed_length_repair(
    windows: &[&str],
    reading: &str,
    writing: &str,
    entry: &str,
) -> String {
    let lengths = lengths_of(windows);
    let each = if windows.len() > 1 {
        ", choosing `reads` or `writes` for each of these lengths on its own"
    } else {
        ""
    };
    format!(
        "name {lengths}: declare the row as `{reading}` where the function leaves the length as it is, as when it selects a page or replaces an element, or as `{writing}` where it changes the length{each}; or, where the function reaches no such part, delete `{entry}`, and write `pure` where no entry is left"
    )
}

/// [GIVE-1] no arm of a `let` binding's `if` or `match` supplies its value:
/// drop the binding and write the form as a statement.
pub(super) fn empty_delivery_repair(binding: &str, form: &str) -> String {
    format!(
        "no arm supplies a value to `{binding}`: drop `let {binding} =`, write the `{form}` as a statement, and delete the statements after it in this block, which no path reaches"
    )
}

pub(super) const fn instantiation_cycle_repair() -> &'static str {
    "use the caller's parameter at the same position and kind, or a term containing none of the caller's parameters, with the callee's required kind and bounds; otherwise move the changing instantiation off the cycle"
}

/// [FN-12] the condition an edit has to reach, and three edits of one
/// application, each made at as many of them as that condition needs.
pub(super) const fn expansion_limit_repair() -> &'static str {
    "change as many of the listed applications as needed until the argument lists that arrive at this declaration are at most 16 times the open applications left on the way: write an argument that contains none of its writer's parameters, which closes the application; or write the same argument as the writer's other application of that declaration, so that only one type wraps the parameter at that level; or call a function or name a type without generic parameters in its place"
}

/// [FN-9] an unsupported selector cannot state this postcondition. Removing
/// its last clause also removes a now-empty or define-only contract [FN-8].
pub(crate) const fn postcondition_selector_repair() -> &'static str {
    "remove this ensures clause, and remove its contract block if no requires or ensures clauses remain; an unrouted clause can name only result data admitted by [CALL-4]; a routed clause selects `when b is V(f: r):` for an own enum result, where b names that result, V is its variant, f is one declared field whose type supplies admitted data, and r is fresh [FN-9]; omit `b is` only when exactly one declared result has the route's enum type [CALL-4]; use a separate clause for each field"
}

/// [INV-1, ENT-5] the name's scope and the conclusion's survival are separate.
/// An explicit certificate may use a surviving relation, but not its expired
/// header name; a target AUTO already proves needs no proof block [PRF-1].
pub(crate) fn header_invariant_scope_repair(name: &str, rules: crate::RuleSet) -> String {
    let lookup = rules.select("INV-1", "PRF-2");
    let facts = rules.select("ENT-5", "STATE-2");
    format!(
        "header invariant `{name}` can be named only inside its loop body [{lookup}]; its conclusion survives only under the ordinary fact rules [{facts}]: if AUTO proves this target, remove its proof block; otherwise, if an available relation with in-scope terms supplies the same premise as `{name}`, replace `{name}` in this use with `(relation)`, keeping `use` and any `k times` coefficient [PRF-1]"
    )
}

/// Whether the checker derived a goal false or derived neither sign [ENT-4].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Disposition {
    Refuted,
    Unproved,
}

/// What a goal's terms are, which selects the routes that can establish it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GoalTerms {
    /// Every term is a constant or a parameter of the enclosing function that
    /// no event on a path to the goal writes, at least one of them a
    /// parameter: a `requires` naming the goal holds at entry and still holds
    /// where the goal is asked.
    Parameters,
    /// The goal reads the value one argument has inside the call itself,
    /// which no fact can name [FN-8].
    CallArgument(u32),
    /// The goal reads a value only its own occurrence identifies, or an
    /// element of a range formed where it is used: no condition has it as
    /// its goal origin and no fact names it until a `let` binds it [ENT-2,
    /// ENT-3].
    Unnamed,
    /// The goal reads the `len` of a range an argument formed at the call,
    /// which is the difference of that range's endpoints [REF-4]: the
    /// requirement bounds that difference.
    RangeLength,
    /// The goal reads a computed or local value, or an element, which a
    /// condition naming the same admitted expression establishes [ENT-3].
    Computed,
}

/// What a goal reads, as its repair needs it.
#[derive(Clone, Copy, Debug)]
pub(super) struct GoalReads {
    pub(super) terms: GoalTerms,
    /// Some read goes through a reference parameter [EFF-2].
    pub(super) referenced: bool,
    /// Some read is of a value a user call returned, which that callee's
    /// `ensures` can bound [FN-9].
    pub(super) called: bool,
}

impl GoalTerms {
    /// Classifies a concrete goal over the enclosing function's bindings,
    /// `written` being every binding some event on a path to the goal writes
    /// or consumes, sorted.
    pub(super) fn of_goal(
        goal: &GoalExpression,
        function: &CheckedFunction,
        written: &[BindingId],
        editable: &HashSet<FunctionId>,
    ) -> GoalReads {
        let mut reads = Reads::new(function, written, editable);
        reads.goal(goal);
        reads.finish()
    }

    /// Classifies the terms one obligation's normalized relations read.
    pub(super) fn of_terms(
        terms: &[TermRead],
        function: &CheckedFunction,
        written: &[BindingId],
        editable: &HashSet<FunctionId>,
    ) -> GoalReads {
        let mut reads = Reads::new(function, written, editable);
        for term in terms {
            match term {
                TermRead::Constant => {}
                TermRead::Binding(binding) => reads.binding(*binding),
                TermRead::Unnamed => reads.unnamed = true,
                TermRead::Computed => reads.computed = true,
            }
        }
        reads.finish()
    }
}

struct Reads<'a> {
    function: &'a CheckedFunction,
    written: &'a [BindingId],
    editable: &'a HashSet<FunctionId>,
    parameter: bool,
    computed: bool,
    unnamed: bool,
    /// Some measure read is the `len` of a range formed at the call.
    range_length: bool,
    argument: Option<u32>,
    /// Some read goes through a reference parameter, which executable code
    /// that repeats it must declare in the row [EFF-2].
    referenced: bool,
    /// Every binding a read is rooted at.
    bindings: Vec<BindingId>,
}

impl<'a> Reads<'a> {
    const fn new(
        function: &'a CheckedFunction,
        written: &'a [BindingId],
        editable: &'a HashSet<FunctionId>,
    ) -> Self {
        Self {
            function,
            written,
            editable,
            parameter: false,
            computed: false,
            unnamed: false,
            range_length: false,
            argument: None,
            referenced: false,
            bindings: Vec::new(),
        }
    }

    fn binding(&mut self, binding: BindingId) {
        self.bindings.push(binding);
        let parameter = self
            .function
            .parameters
            .iter()
            .find(|parameter| parameter.binding == binding);
        self.referenced |= parameter.is_some_and(|parameter| parameter.mode.is_reference());
        if parameter.is_some() && self.written.binary_search(&binding).is_err() {
            self.parameter = true;
        } else {
            self.computed = true;
        }
    }

    fn goal(&mut self, goal: &GoalExpression) {
        match goal {
            // An admitted element read is part of the goal's identity, which
            // a guard establishes; no clause names it as a parameter does.
            GoalExpression::Operation {
                row:
                    GoalOperation::ArrayIndex { .. }
                    | GoalOperation::BufferIndex { .. }
                    | GoalOperation::RunIndex { .. },
                arguments,
                ..
            } => {
                self.computed = true;
                for argument in arguments {
                    self.goal(argument);
                }
            }
            // A measure is a term of the place it measures [MSR-1], which a
            // clause spells when every step of that place is spelled.
            GoalExpression::Operation {
                row:
                    GoalOperation::ContainerMeasure { .. }
                    | GoalOperation::ArrayMeasure { .. }
                    | GoalOperation::BufferMeasure { .. },
                arguments,
                ..
            } => {
                for argument in arguments {
                    self.measured(argument);
                }
            }
            GoalExpression::Operation { arguments, .. } => {
                for argument in arguments {
                    self.goal(argument);
                }
            }
            GoalExpression::Datum(datum) => self.datum(datum),
        }
    }

    fn datum(&mut self, datum: &GoalDatum) {
        match datum {
            GoalDatum::Literal(_) => {}
            GoalDatum::NamedConst { projections, .. } if spelled(projections) => {}
            GoalDatum::Place {
                root, projections, ..
            } if spelled(projections) => self.binding(*root),
            GoalDatum::EvaluatedValue {
                occurrence: EvaluatedValueOccurrence::CallArgument { argument, .. },
                ..
            } => {
                self.argument.get_or_insert(*argument);
            }
            // A value only its occurrence identifies has no goal origin
            // [ENT-3], and a range formed at its use is no measure place
            // [ENT-2].
            GoalDatum::EvaluatedValue { .. } => self.unnamed = true,
            GoalDatum::NamedConst { projections, .. } | GoalDatum::Place { projections, .. }
                if ranged(projections) =>
            {
                self.unnamed = true;
            }
            _ => self.computed = true,
        }
    }

    /// The place a measure reads. A measure of an element is a term
    /// [MSR-1], but its offset is captured where the place is formed and no
    /// clause can name that capture, so it counts as computed.
    fn measured(&mut self, place: &GoalExpression) {
        match place {
            GoalExpression::Datum(GoalDatum::NamedConst { projections, .. })
                if spelled(projections) => {}
            GoalExpression::Datum(GoalDatum::Place {
                root, projections, ..
            }) if spelled(projections) => self.binding(*root),
            GoalExpression::Datum(
                datum @ GoalDatum::EvaluatedValue {
                    occurrence: EvaluatedValueOccurrence::CallArgument { .. },
                    ..
                },
            ) => self.datum(datum),
            // [REF-4] the `len` of a range formed at its use is the
            // difference of its endpoints, which the repair names.
            GoalExpression::Datum(GoalDatum::Place { projections, .. }) if ranged(projections) => {
                self.range_length = true;
            }
            _ => self.computed = true,
        }
    }

    fn finish(self) -> GoalReads {
        let terms = match self {
            Self {
                argument: Some(argument),
                ..
            } => GoalTerms::CallArgument(argument),
            Self { unnamed: true, .. } => GoalTerms::Unnamed,
            Self {
                range_length: true, ..
            } => GoalTerms::RangeLength,
            Self {
                parameter: true,
                computed: false,
                ..
            } => GoalTerms::Parameters,
            _ => GoalTerms::Computed,
        };
        let results = call_results(self.function, self.editable, self.written);
        GoalReads {
            terms,
            referenced: self.referenced,
            called: self
                .bindings
                .iter()
                .any(|binding| results.contains(binding)),
        }
    }
}

/// The bindings of `function` whose value a call to one of the `editable`
/// functions returned, directly or through local computation from such a
/// value: the values a callee's `ensures` the writer can add can bound
/// [FN-9]. A prelude function's contract is not the writer's to change. A
/// binding written on a path to the failed goal no longer identifies the
/// returned value, so it cannot seed or propagate this diagnostic trace.
/// This conservatively also omits a copy made before such a write: the kill
/// roots record paths, not the relative order of the copy and the write.
fn call_results(
    function: &CheckedFunction,
    editable: &HashSet<FunctionId>,
    written: &[BindingId],
) -> BTreeSet<BindingId> {
    let mut definitions = Vec::new();
    if let Some(body) = &function.body {
        collect_definitions(body, None, editable, &mut definitions);
    }
    definitions.retain(|definition| written.binary_search(&definition.binding).is_err());
    let mut results: BTreeSet<BindingId> = definitions
        .iter()
        .filter(|definition| definition.call)
        .map(|definition| definition.binding)
        .collect();
    loop {
        let before = results.len();
        for definition in &definitions {
            if definition.reads.iter().any(|read| results.contains(read)) {
                results.insert(definition.binding);
            }
        }
        if results.len() == before {
            return results;
        }
    }
}

/// One value a statement gives a binding: the bindings it reads, and whether
/// a user call computes it.
struct Definition {
    binding: BindingId,
    reads: Vec<BindingId>,
    call: bool,
}

impl Definition {
    fn of(
        binding: BindingId,
        values: &[&CheckedExpression],
        editable: &HashSet<FunctionId>,
    ) -> Self {
        let mut reads = Vec::new();
        for value in values {
            visit_read_bindings(value, &mut |read| reads.push(read));
        }
        Self {
            binding,
            reads,
            call: values.iter().any(|value| calls(value, editable)),
        }
    }
}

/// Whether an expression tree contains a call to one of the `editable`
/// functions.
fn calls(expression: &CheckedExpression, editable: &HashSet<FunctionId>) -> bool {
    matches!(expression, CheckedExpression::UserCall { function, .. } if editable.contains(function))
        || expression_children(expression)
            .into_iter()
            .any(|child| calls(child, editable))
}

/// Every value the statements give a binding, `give` naming the binding a
/// value initializer's `give` delivers to.
fn collect_definitions(
    statements: &[CheckedStatement],
    give: Option<BindingId>,
    editable: &HashSet<FunctionId>,
    definitions: &mut Vec<Definition>,
) {
    for statement in statements {
        match statement {
            CheckedStatement::Let { binding, value, .. }
            | CheckedStatement::PropagateLet {
                binding,
                scrutinee: value,
                ..
            } => definitions.push(Definition::of(*binding, &[value], editable)),
            CheckedStatement::DestructuringLet {
                bindings, value, ..
            } => {
                for (binding, _, _) in bindings {
                    definitions.push(Definition::of(*binding, &[value], editable));
                }
            }
            CheckedStatement::Set { target, value, .. } => {
                definitions.push(Definition::of(target.binding(), &[value], editable));
            }
            CheckedStatement::Give { value, .. } => {
                if let Some(binding) = give {
                    definitions.push(Definition::of(binding, &[value], editable));
                }
            }
            CheckedStatement::Match {
                scrutinee, arms, ..
            } => {
                for arm in arms {
                    for binder in &arm.binders {
                        definitions.push(Definition::of(binder.binding, &[scrutinee], editable));
                    }
                    collect_definitions(&arm.body, give, editable, definitions);
                }
            }
            CheckedStatement::ValueMatchLet {
                binding,
                scrutinee,
                arms,
                ..
            } => {
                for arm in arms {
                    for binder in &arm.binders {
                        definitions.push(Definition::of(binder.binding, &[scrutinee], editable));
                    }
                    collect_definitions(&arm.body, Some(*binding), editable, definitions);
                }
            }
            CheckedStatement::Loop { body, .. } => {
                collect_definitions(body, give, editable, definitions);
            }
            CheckedStatement::CountedRange {
                binder,
                lower,
                upper,
                body,
                ..
            } => {
                definitions.push(Definition::of(*binder, &[lower, upper], editable));
                collect_definitions(body, give, editable, definitions);
            }
            CheckedStatement::Atomic { targets, body, .. } => {
                // The key is read when the statement begins and defines
                // nothing the binder holds.
                for target in targets {
                    definitions.push(Definition::of(target.binding, &[&target.handle], editable));
                }
                collect_definitions(body, give, editable, definitions);
            }
            CheckedStatement::Evaluate { .. }
            | CheckedStatement::DropExpression { .. }
            | CheckedStatement::Proof(_)
            | CheckedStatement::Return { .. }
            | CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. } => {}
        }
    }
}

/// Whether the value the `return` at `statement` delivers is, or reads, a
/// value a call to one of the `editable` functions returned, which the
/// callee's `ensures` can bound [FN-9].
pub(super) fn returns_call_result(
    function: &CheckedFunction,
    statement: &NodePath,
    editable: &HashSet<FunctionId>,
) -> bool {
    let results = call_results(function, editable, &[]);
    function
        .body
        .as_deref()
        .and_then(|body| returned_value(body, statement))
        .is_some_and(|value| {
            let mut read = false;
            visit_read_bindings(value, &mut |binding| read |= results.contains(&binding));
            read || calls(value, editable)
        })
}

/// The value of the `return` at `path`, wherever it is nested.
fn returned_value<'a>(
    statements: &'a [CheckedStatement],
    path: &NodePath,
) -> Option<&'a CheckedExpression> {
    statements.iter().find_map(|statement| match statement {
        CheckedStatement::Return {
            node_path, value, ..
        } => (node_path == path).then_some(value),
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            arms.iter().find_map(|arm| returned_value(&arm.body, path))
        }
        CheckedStatement::Loop { body, .. }
        | CheckedStatement::CountedRange { body, .. }
        | CheckedStatement::Atomic { body, .. } => returned_value(body, path),
        _ => None,
    })
}

/// Field and Box-content selections are steps a clause can spell as written.
fn spelled(projections: &[GoalProjection]) -> bool {
    projections
        .iter()
        .all(|projection| matches!(projection, GoalProjection::Deref | GoalProjection::Field(_)))
}

/// A range step, which a goal carries only for a range formed at its use.
fn ranged(projections: &[GoalProjection]) -> bool {
    projections
        .iter()
        .any(|projection| matches!(projection, GoalProjection::Range(_)))
}

/// Whether a goal is one relation over atoms, so that its rendering is the
/// source text of a condition or a `requires` clause [GRAM-9].
pub(super) fn is_source_relation(goal: &GoalExpression) -> bool {
    let GoalExpression::Operation { row, arguments, .. } = goal else {
        return false;
    };
    let relation = match row {
        GoalOperation::Integer { operation, .. } => matches!(
            operation,
            CheckedIntegerOperation::Equal
                | CheckedIntegerOperation::NotEqual
                | CheckedIntegerOperation::Less
                | CheckedIntegerOperation::LessEqual
                | CheckedIntegerOperation::Greater
                | CheckedIntegerOperation::GreaterEqual
                | CheckedIntegerOperation::AddDefined
                | CheckedIntegerOperation::SubtractDefined
                | CheckedIntegerOperation::MultiplyDefined
                | CheckedIntegerOperation::DivideDefined
                | CheckedIntegerOperation::RemainderDefined
                | CheckedIntegerOperation::NegateDefined
                | CheckedIntegerOperation::AbsoluteDefined
                | CheckedIntegerOperation::ShiftLeftDefined
                | CheckedIntegerOperation::ShiftRightDefined
        ),
        GoalOperation::NumericConversion { mode, .. } => *mode == CheckedConversionMode::Defined,
        _ => false,
    };
    relation && arguments.iter().all(is_source_atom)
}

/// The shape of a goal over the `len` of ranges formed at the call: one
/// comparison whose operands are source atoms or such lengths, so that, with
/// each length written as its endpoint difference, it is the text of a
/// condition, or any other goal.
pub(super) fn range_goal_shape(goal: &GoalExpression) -> RangeGoalShape {
    let GoalExpression::Operation {
        row: GoalOperation::Integer { operation, .. },
        arguments,
        ..
    } = goal
    else {
        return RangeGoalShape::Other;
    };
    let operands = arguments.iter().all(|argument| {
        is_source_atom(argument)
            || matches!(
                argument,
                GoalExpression::Operation {
                    row: GoalOperation::ContainerMeasure { .. }
                        | GoalOperation::ArrayMeasure { .. }
                        | GoalOperation::BufferMeasure { .. },
                    arguments,
                    ..
                } if matches!(
                    arguments.as_slice(),
                    [GoalExpression::Datum(GoalDatum::Place { projections, .. })]
                        if ranged(projections)
                )
            )
    });
    match operation {
        _ if !operands => RangeGoalShape::Other,
        CheckedIntegerOperation::Equal | CheckedIntegerOperation::NotEqual => {
            RangeGoalShape::Equality
        }
        CheckedIntegerOperation::Less
        | CheckedIntegerOperation::LessEqual
        | CheckedIntegerOperation::Greater
        | CheckedIntegerOperation::GreaterEqual => RangeGoalShape::Comparison,
        _ => RangeGoalShape::Other,
    }
}

fn is_source_atom(expression: &GoalExpression) -> bool {
    match expression {
        GoalExpression::Datum(GoalDatum::Literal(_)) => true,
        GoalExpression::Datum(
            GoalDatum::NamedConst { projections, .. } | GoalDatum::Place { projections, .. },
        ) => spelled(projections),
        // A measure, and an admitted element read, render as the place a
        // source atom writes.
        GoalExpression::Operation {
            row:
                GoalOperation::ContainerMeasure { .. }
                | GoalOperation::ArrayMeasure { .. }
                | GoalOperation::BufferMeasure { .. }
                | GoalOperation::ArrayIndex { .. }
                | GoalOperation::BufferIndex { .. }
                | GoalOperation::RunIndex { .. },
            arguments,
            ..
        } => arguments.iter().all(is_source_atom),
        _ => false,
    }
}

/// The total spellings [OP-2]'s mode table gives an exact operation whose
/// canonical goal is this `.defined` query.
pub(super) fn total_forms(goal: &GoalExpression) -> Option<&'static str> {
    let GoalExpression::Operation {
        row: GoalOperation::Integer { operation, .. },
        ..
    } = goal
    else {
        return None;
    };
    Some(match operation {
        CheckedIntegerOperation::AddDefined => "`+wrap`, `+checked` or `+sat`",
        CheckedIntegerOperation::SubtractDefined => "`-wrap`, `-checked` or `-sat`",
        CheckedIntegerOperation::MultiplyDefined => "`*wrap`, `*checked` or `*sat`",
        CheckedIntegerOperation::DivideDefined => "`/checked`",
        CheckedIntegerOperation::RemainderDefined => "`%checked`",
        CheckedIntegerOperation::NegateDefined => "`ineg.wrap` or `ineg.checked`",
        CheckedIntegerOperation::AbsoluteDefined => "`iabs.wrap` or `iabs.checked`",
        CheckedIntegerOperation::ShiftLeftDefined => "`ishl.wrap`",
        CheckedIntegerOperation::ShiftRightDefined => "`ishr.wrap`",
        _ => return None,
    })
}

/// One rejected goal: its disposition, what its terms are, its source text
/// when that text is a condition, and the enclosing function a `requires`
/// would be added to.
pub(super) struct GoalCase<'a> {
    pub(super) disposition: Disposition,
    pub(super) terms: GoalTerms,
    /// The goal reads through a reference parameter [EFF-2].
    pub(super) referenced: bool,
    /// The goal reads a value a user call returned [FN-9].
    pub(super) called: bool,
    /// The goal as the payload renders it.
    pub(super) text: &'a str,
    /// Whether `text` is the source of one condition over atoms.
    pub(super) condition: bool,
    pub(super) function: &'a str,
}

impl GoalCase<'_> {
    /// `requires` on the enclosing function, and the guard; the two routes
    /// every unproved goal over unwritten parameters has.
    fn parameter_routes(&self, construct: &str, intent: &str) -> String {
        let guard = self.guard(construct, intent);
        if self.condition {
            format!(
                "add `requires {};` to the `contract` of `{}`, which each caller then establishes; or {guard}",
                self.text, self.function,
            )
        } else {
            format!(
                "state the relation over the parameters of `{}` as a `requires` in its `contract`, which each caller then establishes; or {guard}",
                self.function,
            )
        }
    }

    /// The guard alternative, for a program whose intent is to skip the
    /// construct when the goal fails. Unlike a clause or an invariant, a
    /// condition is executable code, so a read it makes through a reference
    /// parameter is one the row must declare [EFF-2].
    fn guard(&self, construct: &str, intent: &str) -> String {
        let condition = if self.condition {
            format!("`if {}`", self.text)
        } else {
            String::from("an `if` whose condition establishes it")
        };
        self.guard_with(construct, &condition, intent)
    }

    /// The guard alternative with its condition spelled by the caller.
    fn guard_with(&self, construct: &str, condition: &str, intent: &str) -> String {
        let row = if self.referenced {
            ", adding to the effect row any read that condition makes which the row does not yet declare"
        } else {
            ""
        };
        format!("guard the {construct} with {condition} {intent}{row}")
    }

    /// The route of an unproved goal that reads a value no fact names: once
    /// a `let` binds that value the goal is over a term, and the
    /// rejection that follows names the routes for it.
    fn unnamed_route(&self, construct: &str) -> String {
        format!(
            "`{}` reads a value no fact can name until a `let` binds it: bind that value with one preceding `let`, use the binding in the {construct}, and establish the relation over the binding",
            self.text
        )
    }

    /// The proof routes of an unproved goal over computed values. Each
    /// states the condition it needs, which the checker cannot decide: a
    /// written certificate or a callee relation the program does not have yet.
    fn computed_routes(&self, construct: &str, intent: &str) -> String {
        let guard = self.guard(construct, intent);
        // A callee's `ensures` bounds only a value that callee returned.
        let callee = if self.called {
            "; when the callee whose result it reads can prove the bound, state it in that callee's `ensures`"
        } else {
            ""
        };
        format!(
            "when facts that reach the {construct} imply it, prove it with an `invariant` whose `use` steps name them (a loop's header `invariant` for a value the loop computes){callee}; or {guard}"
        )
    }
}

const SKIP: &str = "where skipping it is the intended behavior";

/// [REF-4] one range an argument formed at the call whose `len` an unproved
/// requirement reads, as its repair spells it.
pub(super) struct RangeLength {
    /// The range as the instantiated goal spells it.
    pub(super) range: String,
    /// Each endpoint's source spelling, and whether it is a literal, const
    /// or binding, which a relation can name.
    pub(super) start: (String, bool),
    pub(super) end: (String, bool),
    /// The goal with each such `len` written as its endpoint difference.
    pub(super) difference_goal: Option<String>,
}

impl RangeLength {
    /// The range's length in source terms: its end when it starts at zero,
    /// otherwise the exact difference of its endpoints [REF-4].
    fn difference(&self) -> String {
        if self.start.0 == "0_u64" {
            self.end.0.clone()
        } else {
            format!("{} - {}", self.end.0, self.start.0)
        }
    }
}

/// The shape of an unproved goal over range lengths, which selects the
/// route its repair can carry out.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RangeGoalShape {
    /// One ordering or equality whose operands are atoms or such lengths:
    /// written with each length as its difference, it is a condition.
    Comparison,
    /// One `==` or `!=` of that shape. With a length that is the difference
    /// of two distinct endpoints it has no difference-bound form [ENT-4].
    Equality,
    /// Any other goal.
    Other,
}

/// [FN-8, REF-4] an unproved requirement over the `len` of ranges formed at
/// the call. Each length is the difference of its endpoints, so the
/// requirement bounds that difference; the routes name it, and ask for it
/// computed with the exact subtraction, because a `-wrap` difference is a
/// fresh value no relation ties to the endpoints [ENT-3].
fn range_length_routes(
    case: &GoalCase<'_>,
    ranges: &[RangeLength],
    shape: RangeGoalShape,
) -> String {
    let bind = "or bind the range with one preceding `let`, use the binding in the call, and establish the relation over the binding";
    let wrap = "a `-wrap` difference carries no relation to the range's length";
    // An endpoint no relation names: a field or element read, say. Its
    // range's length is a difference of values no fact names until a `let`
    // binds each of them.
    if let Some(range) = ranges.iter().find(|range| !range.start.1 || !range.end.1) {
        let unnamed = [&range.start, &range.end]
            .into_iter()
            .filter(|endpoint| !endpoint.1)
            .map(|endpoint| format!("`{}`", endpoint.0))
            .collect::<Vec<_>>();
        let (subject, pronoun) = if unnamed.len() == 1 {
            (
                format!("endpoint {} is not a binding", unnamed.join("")),
                "it",
            )
        } else {
            (
                format!("endpoints {} are not bindings", unnamed.join(" and ")),
                "each",
            )
        };
        return format!(
            "`{}.len` is the difference of its endpoints [REF-4], and its {subject}, so no fact names that difference: copy {pronoun} into a `let` binding before the call and form the range from the bindings, then, where the start is at most the end, bind the difference of the bindings with the exact `-` ({wrap}) and establish the requirement over it",
            range.range,
        );
    }
    let lengths = ranges
        .iter()
        .map(|range| format!("`{}.len` is `{}`", range.range, range.difference()))
        .collect::<Vec<_>>()
        .join(" and ");
    let goal = ranges
        .first()
        .and_then(|range| range.difference_goal.as_deref())
        .unwrap_or(case.text);
    let subtracted = ranges
        .iter()
        .filter(|range| range.start.0 != "0_u64")
        .collect::<Vec<_>>();
    match (shape, subtracted.as_slice()) {
        (RangeGoalShape::Comparison | RangeGoalShape::Equality, []) => format!(
            "{lengths} [REF-4], so this call needs `{goal}`: guard the call with `if {goal}` {SKIP}; {bind}"
        ),
        (RangeGoalShape::Equality, [range, ..]) => format!(
            "{lengths} [REF-4], so this call needs `{goal}`, and an equality over the difference of two distinct endpoints has no difference-bound form [ENT-4]: where the start is at most the end, bind each such difference with the exact `-`, as `let width = {};` ({wrap}), bind its range with one preceding `let`, as `let part = &{};`, and pass `&part^[0_u64..width]` in its place, whose length is `width` itself; then establish the requirement over those bindings",
            range.difference(),
            range.range,
        ),
        (RangeGoalShape::Comparison, [range]) => {
            let difference = range.difference();
            let guarded = goal.replacen(&difference, "width", 1);
            format!(
                "{lengths} [REF-4], so this call needs `{goal}`: where `{} <= {}` holds, bind the difference with the exact `-`, `let width = {difference};` ({wrap}), and guard the call with `if {guarded}` {SKIP}; {bind}",
                range.start.0, range.end.0,
            )
        }
        _ => format!(
            "{lengths} [REF-4], so this call needs `{goal}`: where each start is at most its end, bind each difference with the exact `-` ({wrap}) and establish the requirement over those bindings before the call; {bind}"
        ),
    }
}

/// Existing capture provenance selects only diagnostic wording. A computed
/// opaque index has no such repair: only a written binding's old value
/// explains this loss of a source spelling.
pub(super) fn unnameable_element_index(goal: &GoalExpression) -> Option<CapturedValue> {
    match goal {
        GoalExpression::Operation { arguments, .. } => {
            arguments.iter().find_map(unnameable_element_index)
        }
        GoalExpression::Datum(datum) => {
            let projections = match datum {
                GoalDatum::Parameter { projections, .. }
                | GoalDatum::NamedConst { projections, .. }
                | GoalDatum::Place { projections, .. }
                | GoalDatum::EvaluatedValue { projections, .. } => projections,
                GoalDatum::Literal(_) => return None,
            };
            projections.iter().find_map(|projection| match projection {
                GoalProjection::Subscript(index) | GoalProjection::Page(index)
                    if matches!(index.term, CapturedTerm::Superseded(_)) =>
                {
                    Some(*index)
                }
                _ => None,
            })
        }
    }
}

pub(super) fn requirement_after_index_write(goal: &str, index: &str) -> String {
    format!(
        "`{goal}` reads an element selected by the old value of `{index}`, which was rewritten after the reference was formed; before forming that reference, save the index in a fresh binding (for example `let {index}0 = {index};`), form the reference through the saved binding, establish the requirement through that reference before the write, and keep the saved binding unchanged so those facts survive the write"
    )
}

/// [FN-8] an ordinary call's requirement. `ranges` are the ranges formed at
/// the call whose `len` the goal reads, and `shape` is the goal's shape
/// over them.
pub(super) fn call_requirement(
    case: &GoalCase<'_>,
    ranges: &[RangeLength],
    shape: RangeGoalShape,
) -> String {
    match (case.disposition, case.terms) {
        (Disposition::Unproved, GoalTerms::RangeLength) if !ranges.is_empty() => {
            range_length_routes(case, ranges, shape)
        }
        (Disposition::Refuted, _) => format!(
            "`{}` is false for the values that reach this call, so no fact can establish it here: pass arguments that satisfy it, or change the statements or requirements that fix those values",
            case.text
        ),
        (Disposition::Unproved, GoalTerms::CallArgument(argument)) => format!(
            "argument #{argument} is evaluated inside the call, where no fact names its value: bind it with one preceding `let`, establish the requirement over that binding, and pass the binding, borrowing it when the parameter is a reference"
        ),
        (Disposition::Unproved, GoalTerms::Unnamed | GoalTerms::RangeLength) => {
            case.unnamed_route("call")
        }
        (Disposition::Unproved, GoalTerms::Parameters) => case.parameter_routes("call", SKIP),
        (Disposition::Unproved, GoalTerms::Computed) => format!(
            "`{}` is not proved before this call: {}",
            case.text,
            case.computed_routes("call", SKIP)
        ),
    }
}

/// [TYPE-11] a construction's type invariant over its field operands.
pub(super) fn construction_invariant(case: &GoalCase<'_>) -> String {
    match case.disposition {
        Disposition::Refuted => format!(
            "`{}` is false for the operands this construction receives: construct the value from operands that satisfy it, or change the statements that fix those operands",
            case.text
        ),
        Disposition::Unproved => format!(
            "`{}` is not proved before this construction: establish it over the operands first, with a `requires`, an `if` or an `invariant` over the locals they are read from, and then construct the value",
            case.text
        ),
    }
}

/// [TYPE-11] a type invariant a `const` initializer's construction owes,
/// which its written field values decide exactly.
pub(super) fn constant_construction_invariant(text: &str) -> String {
    format!(
        "`{text}` is false for the field values this constant writes: write values that satisfy it, or declare the constant with a struct that states no such invariant"
    )
}

/// [REL-3, REL-6] a type invariant a `const` initializer's construction owes
/// that what the declaration gives does not decide. A const item holds no
/// step, guard or requirement, so only its values or its type can change.
pub(super) fn unproved_constant_invariant(text: &str) -> String {
    format!(
        "`{text}` is not proved for the field values this constant writes: write values it follows from, or declare the constant with a struct that states no such invariant"
    )
}

/// [TYPE-11] a type invariant of an object's state at an edge that leaves
/// an atomic block.
pub(super) fn atomic_exit_invariant(case: &GoalCase<'_>) -> String {
    match case.disposition {
        Disposition::Refuted => format!(
            "`{}` is false where the block leaves the object's state: restore it before this edge, or leave the block where it holds",
            case.text
        ),
        Disposition::Unproved => format!(
            "`{}` is not proved where the block leaves the object's state: restore it before this edge, writing the fields it relates so the block shows it holds, or prove it with an `invariant` whose `use` steps name the facts it follows from",
            case.text
        ),
    }
}

/// [TYPE-11] under the draft's rules, a type invariant of an object's state
/// at an edge that leaves an atomic block whose `set` on `line` rebinds the
/// binding: after it no place names the state [ENT-2], so no write and no
/// `invariant` proves it there.
pub(super) fn atomic_exit_rebound_invariant(
    case: &GoalCase<'_>,
    binding: &str,
    line: u64,
) -> String {
    format!(
        "`{}` is not proved where the block leaves the object's state, because the `set` on line {line} rebinds `{binding}` and no place names the state after it: keep `{binding}` bound to the state, and name the other value through a reference variable of its own",
        case.text
    )
}

/// [FN-9] a normal-result relation at one selected return; `called` says
/// whether the returned value reads a value a user call returned.
pub(super) fn postcondition(disposition: Disposition, called: bool) -> &'static str {
    match (disposition, called) {
        (Disposition::Refuted, _) => {
            "the value this `return` delivers makes the postcondition false: return a value that satisfies it, state a postcondition this return satisfies, or change the requirements that fix the returned value"
        }
        (Disposition::Unproved, true) => {
            "the postcondition is not proved where this `return` delivers its value: add a `requires` over the parameters the value is computed from, prove the bound before the return with an `invariant` whose `use` steps name the facts it follows from, state it in the `ensures` of the callee whose result the value reads when that callee can prove it, or state a postcondition the body proves"
        }
        (Disposition::Unproved, false) => {
            "the postcondition is not proved where this `return` delivers its value: add a `requires` over the parameters the value is computed from, prove the bound before the return with an `invariant` whose `use` steps name the facts it follows from, or state a postcondition the body proves"
        }
    }
}

/// A private counterfactual proved which withheld declaration this proof needs.
pub(super) fn unavailable_summary(
    instance: &str,
    summary: &str,
    call_site: &str,
    rule: &str,
    failed: &str,
    declared_site: Option<&str>,
    failed_site: &str,
) -> String {
    let declaration = declared_site
        .map(|site| format!(" declared at {site}"))
        .unwrap_or_default();
    format!(
        "the call to `{instance}` at {call_site} cannot supply its summary `{summary}` because that callee's [{rule}] obligation `{failed}`{declaration} fails at {failed_site}; repair that obligation in `{instance}` so it proves the summary needed by this proof; for a loop-computed bound, carry the needed bound in a loop-header `invariant`"
    )
}

/// The indexed row captures the parameter before its body's assignment.
pub(super) fn rewritten_effect_index(
    row: &str,
    parameter: &str,
    write: &str,
    line: u64,
    access: &str,
    call: Option<&str>,
    move_before_write: bool,
) -> String {
    let operation = match call {
        Some(call) => format!("the call `{call}`"),
        None => format!("the access `{access}`"),
    };
    let route = if move_before_write {
        format!("either by moving {operation} before that write, or by leaving")
    } else {
        "by leaving".to_owned()
    };
    format!(
        "the row `{row}` uses `{parameter}`'s value at the call, but `{write}` at line {line} rewrites it before {operation}; where this access is the row mismatch to repair, keep the row {route} `{parameter}` unchanged, binding the new value in a fresh local, and using that local for the work that needs the new value"
    )
}

/// [FN-9, ERR-3] a relation at a propagated error exit, which returns the
/// propagated outcome with the state the body has reached there.
pub(super) fn propagated_postcondition(disposition: Disposition) -> &'static str {
    match disposition {
        Disposition::Refuted => {
            "the state this `propagate` leaves the function with makes the postcondition false: restore the places it relates before the `propagate`, or state a postcondition every exit satisfies"
        }
        Disposition::Unproved => {
            "the postcondition is not proved where this `propagate` leaves the function: when its related places admit these writes, establish it before the `propagate` by writing values that satisfy it into those places; or, for a bound on a writable integer place without a subscript, when available facts prove a suitable value's bound, bind that value with an ordinary `let`, prove the bound over that binding with an `invariant` (adding `use` steps only when AUTO does not already prove its target), and assign the binding to the place before the `propagate`, keeping every place the relation reads unchanged through the early return; or state a postcondition every exit satisfies"
        }
    }
}

/// [OWN-1] a use of a binding a consuming use ended.
pub(super) const REBIND_BEFORE_REUSE: &str = "introduce a new `let` binding before reuse";

/// [FN-9] a clause whose route no normal return selects.
pub(super) const NO_SELECTED_EXIT: &str = "no `return` of this function delivers a value this clause's route selects: return such a value on some path, or delete the clause";

/// [RANGE-3] a range postcondition no exit the range walk reaches selects.
pub(super) const NO_SELECTED_RANGE_EXIT: &str = "no `return` the range judgment reaches delivers a value this clause's route selects: return such a value on a path the walk reaches, or delete the clause";

/// [RANGE-5] a certificate that lacks an invariant the body states, because
/// one iteration by itself does not prove it.
pub(super) const APART_UNPROVED_INVARIANT: &str = "state each invariant one iteration by itself does not prove so that it does, from the iteration's own values, or remove `apart` to leave the loop sequential";

/// [RANGE-5] a certificate that lacks what an operation yields or a call
/// ensures, because one iteration by itself does not prove what it requires.
pub(super) const APART_UNPROVED_REQUIREMENT: &str = "give each operation and call whose requirements one iteration by itself does not prove operands for which it proves them, and state each invariant so that it proves it, from the iteration's own values, or remove `apart` to leave the loop sequential";

/// [RANGE-5] an invariant or a step's requirement whose proof in one iteration
/// by itself reached a structural ceiling [RANGE-3].
pub(super) const APART_BODY_CAPACITY: &str = "remove `apart` to leave the loop sequential, or move the invariant or statement whose proof reached the ceiling ahead of the reads that proof does not need";

/// [OP-2] an exact integer operation's `.defined` domain.
pub(super) fn integer_domain(case: &GoalCase<'_>, forms: Option<&str>) -> String {
    let total = forms.map_or_else(String::new, |forms| format!("; or write the {forms} form"));
    match (case.disposition, case.terms) {
        (Disposition::Refuted, _) => {
            let total = forms.map_or_else(String::new, |forms| {
                format!(", or write the {forms} form for the result the program intends")
            });
            format!(
                "the operands that reach this operation make `{}` false, so the exact operation cannot execute here: change the operands or their type{total}",
                case.text
            )
        }
        (Disposition::Unproved, GoalTerms::Parameters) => {
            format!("{}{total}", case.parameter_routes("operation", SKIP))
        }
        (
            Disposition::Unproved,
            GoalTerms::Unnamed | GoalTerms::RangeLength | GoalTerms::CallArgument(_),
        ) => {
            format!("{}{total}", case.unnamed_route("operation"))
        }
        (Disposition::Unproved, GoalTerms::Computed) => format!(
            "`{}` is not proved here: {}{total}",
            case.text,
            case.computed_routes("operation", SKIP)
        ),
    }
}

/// [OP-6] a bare conversion's domain. `checked` spells the total form and
/// `integer_source` whether an affine invariant can bound the operand.
pub(super) fn conversion_domain(
    case: &GoalCase<'_>,
    checked: &str,
    destination: &str,
    integer_source: bool,
) -> String {
    let fallible = format!("use `{checked}` and handle its `Err`");
    match (case.disposition, case.terms) {
        (Disposition::Refuted, _) => format!(
            "the value that reaches this conversion is outside `{destination}`: convert a value `{destination}` holds, choose a destination type that holds this one, or {fallible}"
        ),
        (Disposition::Unproved, GoalTerms::Parameters) => {
            format!(
                "{}; or {fallible}",
                case.parameter_routes("conversion", SKIP)
            )
        }
        (
            Disposition::Unproved,
            GoalTerms::Unnamed | GoalTerms::RangeLength | GoalTerms::CallArgument(_),
        ) => {
            format!("{}; or {fallible}", case.unnamed_route("conversion"))
        }
        (Disposition::Unproved, _) if integer_source => format!(
            "`{}` is not proved here: {}; or {fallible}",
            case.text,
            case.computed_routes("conversion", SKIP)
        ),
        (Disposition::Unproved, _) => format!(
            "`{}` is not proved here, and no fact bounds a float operand: {}, or {fallible}",
            case.text,
            case.guard("conversion", SKIP)
        ),
    }
}

/// [OP-4] a subscript's bound.
pub(super) fn bounds(case: &GoalCase<'_>, constant_offset: bool) -> String {
    match (case.disposition, case.terms) {
        (Disposition::Refuted, _) => format!(
            "`{}` is false where this access executes: {}",
            case.text,
            refuted_index(constant_offset, false)
        ),
        (Disposition::Unproved, GoalTerms::Parameters) => case.parameter_routes("access", SKIP),
        (
            Disposition::Unproved,
            GoalTerms::Unnamed | GoalTerms::RangeLength | GoalTerms::CallArgument(_),
        ) => case.unnamed_route("access"),
        (Disposition::Unproved, GoalTerms::Computed) => format!(
            "`{}` is not proved here: {}",
            case.text,
            case.computed_routes("access", SKIP)
        ),
    }
}

/// One call on a path to a failed subscript whose row reached its measure
/// and removed the facts that, put back, prove the bound [ENT-5].
pub(super) struct KillingCall {
    pub(super) callee: String,
    pub(super) line: u64,
    pub(super) written: String,
    /// The row the callee's body exhibits, as a writer declares it [EFF-2],
    /// where that row would leave the measure alone; `None` where it would
    /// not, so that no narrowing is offered.
    pub(super) exhibited_row: Option<String>,
}

/// [OP-4] a subscript's bound that the facts some calls' rows removed would
/// prove: the calls are named, and where each leaves the length unchanged, a
/// postcondition stating so keeps those facts, and so does declaring the row
/// its body exhibits where that row no longer reaches the length; the guard
/// stays the alternative where the length may change [DIAG-1].
pub(super) fn bounds_after_kill(
    case: &GoalCase<'_>,
    measure: &str,
    calls: &[KillingCall],
) -> String {
    let sites = calls
        .iter()
        .map(|call| format!("to `{}` at line {}", call.callee, call.line))
        .collect::<Vec<_>>()
        .join(" and ");
    let mut written: Vec<String> = Vec::new();
    for call in calls {
        let place = format!("`{}`", call.written);
        if !written.contains(&place) {
            written.push(place);
        }
    }
    let written = written.join(" and ");
    // Each callee once, with its exhibited row, in first-call order.
    let mut callees: Vec<(&str, Option<&str>)> = Vec::new();
    for call in calls {
        if !callees.iter().any(|(callee, _)| *callee == call.callee) {
            callees.push((&call.callee, call.exhibited_row.as_deref()));
        }
    }
    let who = callees
        .iter()
        .map(|(callee, _)| format!("`{callee}`"))
        .collect::<Vec<_>>()
        .join(" and ");
    let (call, rows) = if calls.len() == 1 {
        ("call", "its row, which writes")
    } else {
        ("calls", "their rows, which write")
    };
    let rows_exhibited: Option<Vec<(&str, &str)>> = calls
        .iter()
        .all(|call| call.exhibited_row.is_some())
        .then(|| {
            callees
                .iter()
                .filter_map(|(callee, row)| row.map(|row| (*callee, row)))
                .collect()
        });
    let (leaves, narrowing, its) = match (callees.len(), rows_exhibited) {
        (1, Some(rows)) => (
            "leaves",
            format!(
                "declare its row as `{}`, the paths its body accesses, or ",
                rows.first().map_or("", |(_, row)| row)
            ),
            "its",
        ),
        (1, None) => ("leaves", String::new(), "its"),
        (_, Some(rows)) => (
            "leave",
            format!(
                "declare each one's row as the paths its body accesses ({}), or ",
                rows.iter()
                    .map(|(callee, row)| format!("`{callee}`: `{row}`"))
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
            "each one's",
        ),
        (_, None) => ("leave", String::new(), "each one's"),
    };
    format!(
        "`{}` is not proved here, but facts about `{measure}` that held before the {call} {sites} would prove it, and {rows} {written}, removed them: where {who} {leaves} `{measure}` unchanged, {narrowing}state equality of the entry and exit values of `{measure}` in {its} `ensures`; or {}",
        case.text,
        case.guard("access", SKIP)
    )
}

/// [DIAG-1] an optional header transport which the ordinary join withheld.
pub(super) fn lost_header_relation(
    note: &crate::semantic::explanations::LostHeaderRelationNote,
    line: u64,
    calls: &[KillingCall],
    clauses: &[Option<String>],
) -> String {
    let path = if calls.is_empty() {
        format!("the incoming path at line {line}")
    } else {
        calls
            .iter()
            .map(|call| format!("the path through `{}` at line {}", call.callee, call.line))
            .collect::<Vec<_>>()
            .join(" and ")
    };
    let preservation = calls
        .iter()
        .zip(clauses)
        .map(|(call, clause)| match clause {
            Some(clause) => format!("where `{}` preserves that measure, state `{clause}` in its contract", call.callee),
            None => format!("where `{}` preserves the measures in this relation, state their equality to their entry values in its `ensures`", call.callee),
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!(
        "header invariant `{}` (`{}`) was not kept at the join: {path} did not prove `{}`; make that path preserve the relation{}",
        note.name,
        note.relation,
        note.conjunct,
        if preservation.is_empty() {
            String::new()
        } else {
            format!(": {preservation}")
        },
    )
}

/// [OP-4] a subscript of a place a contract clause forms [ENT-2, FN-8]. The
/// place is formed at body entry in the state the requirements written before
/// it build, so an earlier requirement establishes the bound; a clause
/// evaluates nothing, so no guard can skip it.
pub(super) fn clause_bounds(
    case: &GoalCase<'_>,
    constant_offset: bool,
    existing: Option<&str>,
) -> String {
    match case.disposition {
        Disposition::Refuted => format!(
            "`{}` is false where this place is formed: {}",
            case.text,
            refuted_index(constant_offset, true)
        ),
        Disposition::Unproved => match existing {
            Some(clause) => format!(
                "move the existing `{}` and any `define` declarations it needs ahead of the requirement that forms this place, keeping those definitions before their uses; it already states `{}`",
                clause.trim(), case.text
            ),
            None => format!(
                "add `requires {};` to the `contract` of `{}` ahead of the requirement that forms this place, which each caller then establishes",
                case.text, case.function
            ),
        },
    }
}

/// [OP-4] a subscript of a place a postcondition forms [ENT-2, FN-9]. The
/// place is formed at every return that selects the clause, in the state that
/// return leaves with, so a requirement or the facts before each such return
/// establish the bound.
pub(super) fn postcondition_bounds(
    case: &GoalCase<'_>,
    constant_offset: bool,
    return_line: u64,
    bound: &SelectedReturnBound,
    held: bool,
) -> String {
    // [FN-9, MSR-3] a place reads its formal offsets, and the bases it
    // denotes at entry, at function entry. Once the body rebinds an offset,
    // the clause is unavailable at the return whatever bounds it, so the
    // value the body computes needs its own name; `held` says the contract
    // already requires the bound, which then needs nothing more. A base
    // length the body changes is established only by facts about its entry
    // value.
    if let Some((rebound, values, them)) = entry_values(&bound.rebound) {
        let alternative = match (case.disposition, held) {
            (Disposition::Refuted, _) => {
                format!(", and {}", refuted_index(constant_offset, false))
            }
            // The contract already requires the bound; only the rebinding
            // keeps it from the place.
            (Disposition::Unproved, true) => String::new(),
            (Disposition::Unproved, false) => format!(
                ", and add `requires {};` to the `contract` of `{}`, which each caller then establishes",
                bound.requirement, case.function
            ),
        };
        return format!(
            "`{}` reads {rebound} at {values}, and a clause reading {them} is unavailable at the `return` on line {return_line}, where the body has rebound {them}: give the new value its own name instead of rebinding {rebound}{alternative}",
            case.text
        );
    }
    match (case.disposition, entry_values(&bound.entry_lengths)) {
        (Disposition::Refuted, None) => format!(
            "`{}` is false at the `return` on line {return_line}, which selects this postcondition: {}",
            case.text,
            refuted_index(constant_offset, false)
        ),
        (Disposition::Refuted, Some((lengths, values, _))) => format!(
            "`{}` is false at the `return` on line {return_line}, which selects this postcondition, with {lengths} at {values}: {}",
            case.text,
            refuted_index(constant_offset, false)
        ),
        (Disposition::Unproved, None) => format!(
            "add `requires {};` to the `contract` of `{}`, which each caller then establishes, or establish it before the `return` on line {return_line} and every other `return` that selects this postcondition",
            bound.requirement, case.function
        ),
        (Disposition::Unproved, Some((lengths, values, them))) => format!(
            "add `requires {};` to the `contract` of `{}`, which each caller then establishes, or establish it with {lengths} at {values} before the `return` on line {return_line} and every other `return` that selects this postcondition, which a test made after the body changes {them} does not",
            bound.requirement, case.function
        ),
    }
}

/// A list of code spans read at function entry, joined for a sentence, with
/// the noun and pronoun that agree with it.
fn entry_values(spans: &[String]) -> Option<(String, &'static str, &'static str)> {
    match spans {
        [] => None,
        [one] => Some((one.clone(), "its function-entry value", "it")),
        [rest @ .., last] => Some((
            format!(
                "{} and {last}",
                rest.iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            "their function-entry values",
            "them",
        )),
    }
}

/// The alternatives of a refuted subscript. A longer storage holds only an
/// index that does not grow with it: an offset such as `r.len` stays out of
/// range at every length, so a constant offset is given that route and any
/// other offset the facts that fix it, which in a clause are the requirements
/// written before it [FN-8].
fn refuted_index(constant_offset: bool, clause: bool) -> &'static str {
    match (constant_offset, clause) {
        (true, _) => "index within the storage, or give the storage a length that holds this index",
        (false, false) => {
            "index within the storage, or change the statements or requirements that fix the index"
        }
        (false, true) => {
            "index within the storage, or change the requirements before this one that fix the index"
        }
    }
}

/// [REF-4] one range-formation conjunct.
pub(super) fn range_formation(case: &GoalCase<'_>) -> String {
    match (case.disposition, case.terms) {
        (Disposition::Refuted, _) => format!(
            "`{}` is false where this range is formed: choose endpoints that satisfy it",
            case.text
        ),
        (Disposition::Unproved, GoalTerms::Parameters) => case.parameter_routes("range", SKIP),
        (
            Disposition::Unproved,
            GoalTerms::Unnamed | GoalTerms::RangeLength | GoalTerms::CallArgument(_),
        ) => case.unnamed_route("range"),
        (Disposition::Unproved, GoalTerms::Computed) => format!(
            "`{}` is not proved here: {}",
            case.text,
            case.computed_routes("range", SKIP)
        ),
    }
}

/// [OP-14] `free_empty`'s requirement that the window is empty. Skipping the
/// consume does not discharge a linear window: it must be emptied and
/// consumed, not abandoned at scope exit [PROV-6].
pub(super) fn empty_run_release(case: &GoalCase<'_>) -> String {
    const EMPTY: &str = "take every element out and consume it before this call, so that its zero length is established here";
    match (case.disposition, case.terms) {
        (Disposition::Refuted, _) => String::from(
            "the window still holds elements here: take every element out and consume it before `free_empty`",
        ),
        (Disposition::Unproved, GoalTerms::Parameters) if case.condition => format!(
            "add `requires {};` to the `contract` of `{}`, which each caller then establishes, or {EMPTY}",
            case.text, case.function
        ),
        (Disposition::Unproved, GoalTerms::Parameters) => format!(
            "state the window's zero length over the parameters of `{}` as a `requires` in its `contract`, which each caller then establishes, or {EMPTY}",
            case.function
        ),
        (Disposition::Unproved, _) => format!("`{}` is not proved here: {EMPTY}", case.text),
    }
}

/// [INV-1] a blockless local invariant's target.
pub(super) fn local_invariant(disposition: Disposition, name: &str) -> String {
    match disposition {
        Disposition::Refuted => format!(
            "`{name}` is false where it is stated: correct the relation, or state one that the facts reaching it imply"
        ),
        Disposition::Unproved => format!(
            "`{name}` is not proved from the facts that reach it: establish them before it, add `use` steps naming the facts it follows from, or weaken it"
        ),
    }
}

/// [OP-4, INV-1] a loop invariant's subscript whose bound an incoming header
/// instance does not prove.
pub(super) fn loop_invariant_formation(name: &str) -> String {
    format!("prove this subscript bound on every incoming instance of invariant `{name}`")
}

/// [OP-4, INV-1, RANGE-1] a counted loop's header invariant subscripted at
/// its binder, whose element need not exist at an incoming header: the empty
/// run's entry and the last iteration's backedge have none. The per-element
/// fact is stated instead over the elements the body has processed, when the
/// body establishes it, or over every element of the run, when the input
/// guarantees it. `extent` is the run's length, where a requirement can name
/// it: the length of a run the binder itself selects has no name there.
pub(super) fn counted_element_invariant(
    name: &str,
    element: &crate::semantic::explanations::CountedElementRelation,
    extent: Option<&str>,
) -> String {
    let crate::semantic::explanations::CountedElementRelation {
        binder_name,
        lower,
        variable,
        relation,
        requirement,
        ..
    } = element;
    let mut repair = format!(
        "`{name}` reads the element at `{binder_name}`, which need not exist at every loop header: when the body establishes it for each element it processes, state it over the processed elements, `invariant forall {name}({variable} in {lower}..{binder_name}): {relation}`"
    );
    if let Some(extent) = extent.filter(|_| element.requirement_in_scope) {
        repair.push_str(&format!("; when the input guarantees it, require it of every element, `requires forall {requirement}({variable} in 0_u64..{extent}): {relation};`"));
    }
    repair
}

/// [INV-1] a loop invariant's base judgment on entry to the loop.
pub(super) fn loop_invariant_base(disposition: Disposition, name: &str) -> String {
    match disposition {
        Disposition::Refuted => format!(
            "`{name}` is false on entry to the loop: correct it, or change the values the loop starts from"
        ),
        Disposition::Unproved => format!(
            "`{name}` is not proved on entry to the loop: establish before the loop the facts it follows from, or weaken or correct it"
        ),
    }
}

/// [INV-1] a loop invariant's backedge judgment at the next header.
pub(super) fn loop_invariant_backedge(disposition: Disposition, name: &str) -> String {
    match disposition {
        Disposition::Refuted => format!(
            "an iteration makes `{name}` false at the next loop header: correct it, or change the body so that every iteration preserves it"
        ),
        Disposition::Unproved => format!(
            "`{name}` is not proved preserved at the next loop header: strengthen the invariant prefix, weaken or correct it, or establish in the body the facts from which every reachable fallthrough preserves it"
        ),
    }
}

/// [EFF-5] a call whose two substituted entries no admitted family separated,
/// by what is not proved of them and by whether one argument
/// supplies both entries. The facts may already refute the separation, so
/// proving it is offered only where it can hold; changing what the call
/// passes works either way [DIAG-1]. A position beside a window's `next` or
/// `free` is separated by a bound on the window's length [WIN-2], an index
/// beside a range by lying outside it and two ranges by one ending before the
/// other starts [OWN-7], not by differing. When one argument
/// supplies both entries, the callee's row can instead name their common path
/// once.
pub(super) fn call_separation(
    form: SeparationForm,
    one_argument: bool,
) -> &'static str {
    match (form, one_argument) {
        (SeparationForm::INDEX_AND_WINDOW, false) => {
            "when the index can be below the window's length here, prove that before this call; otherwise pass an index this call proves below it"
        }
        (SeparationForm::INDEX_AND_WINDOW, true) => {
            "when the index can be below the window's length here, prove that before this call; otherwise pass an index this call proves below it, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
        }
        (SeparationForm::INDEX_OUTSIDE_RANGE, false) => {
            "when the index can lie outside the range here, prove before this call that it is below the range's start or at or after its end; otherwise pass positions this call proves apart"
        }
        (SeparationForm::INDEX_OUTSIDE_RANGE, true) => {
            "when the index can lie outside the range here, prove before this call that it is below the range's start or at or after its end; otherwise pass positions this call proves apart, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
        }
        (SeparationForm::RANGE_WITHIN_LENGTH, false) => {
            "when the range can end at or below the window's length here, prove that before this call; otherwise pass a range this call proves ends there"
        }
        (SeparationForm::RANGE_WITHIN_LENGTH, true) => {
            "when the range can end at or below the window's length here, prove that before this call; otherwise pass a range this call proves ends there, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
        }
        (SeparationForm::RANGES, false) => {
            "when the two ranges can lie apart here, prove before this call that one ends at or before the other starts, or that one is empty; otherwise pass ranges this call proves apart"
        }
        (SeparationForm::RANGES, true) => {
            "when the two ranges can lie apart here, prove before this call that one ends at or before the other starts, or that one is empty; otherwise pass ranges this call proves apart, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
        }
        (SeparationForm::PLACES_APART, false) => "pass places this call proves do not overlap",
        (SeparationForm::PLACES_APART, true) => {
            "pass places this call proves do not overlap, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
        }
        (_, false) => {
            "when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap"
        }
        (_, true) => {
            "when the two positions can differ here, prove them distinct before this call; otherwise pass positions this call proves distinct, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
        }
    }
}

/// [OP-11] an exchange whose two places are not proved to be apart, or to be
/// two of one length.
pub(super) const EXCHANGE_SEPARATION: &str = "prove before the `swap` that the two positions are distinct, or exchange places that are equal or disjoint without an ancestor relation";

/// Where an opaque struct that a constructor `call` or a destructuring `let`
/// names comes from, which selects the repair of its refusal [TYPE-2].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OpaqueStruct {
    /// Prelude handles and collections are formed by prelude functions;
    /// their declarations are not editable program declarations [PRE-1].
    Frozen,
    Shared,
    SharedRead,
    DecisionCell,
    ConcurrentHashMap,
    /// A host handle: a standard library module declares it with no fields,
    /// and only a host function forms one [PRE-2]. `linear` when its
    /// declaration writes `nodrop`, so that it leaves a scope only by moving
    /// out [PROV-6].
    HostHandle {
        linear: bool,
    },
    /// A host module's opaque struct with fields, `Instant`: only a host
    /// function forms one, and its fields are private to a module no program
    /// writes in [PRE-2, MOD-6].
    HostValue,
    /// An opaque struct the program declares, which never has a value.
    Program,
}

/// A program's own opaque struct has a value once its declaration drops the
/// modifier [TYPE-2]. Outside the declaring module, the construct then meets
/// [MOD-5]'s judgment of the fields it gives or binds, whose own repair names
/// them.
const PROGRAM_OPAQUE_STRUCT: &str = "no value of an opaque struct the program declares is ever formed [TYPE-2]: remove `opaque` from its declaration";

/// [TYPE-2] a constructor `call` naming an opaque struct a module declares.
/// Every host handle comes from a host function of its module, or from the
/// program's entry in `std::process::Inputs` [PRE-2], so the one alternative
/// names both sources.
///
/// Under the draft's rules a map is an ordinary value `map_new` makes, so its
/// repair names that function [`crate::RuleSet::Draft`].
pub(super) fn opaque_struct_constructed(
    opaque: OpaqueStruct,
    rule_set: crate::RuleSet,
) -> &'static str {
    match opaque {
        OpaqueStruct::DecisionCell => "replace this construction with `decision_cell_new()` [PRE-1]",
        OpaqueStruct::Frozen => {
            "replace this construction with `frozen_new::<T>(value: v)`, passing a copy value bare or an affine value with `move` [SHARE-1]"
        }
        OpaqueStruct::Shared => {
            "replace this construction with `shared_new::<T>(value: v)`, passing a copy value bare or an affine value with `move` [SHARE-1]"
        }
        OpaqueStruct::SharedRead => {
            "replace this construction with `shared_read::<T>(shared: &h)` for an existing Shared<T> handle [SHARE-1]"
        }
        OpaqueStruct::ConcurrentHashMap if rule_set == crate::RuleSet::Draft => {
            "replace this construction with `map_new::<V>(capacity: n)` [SHARE-1]"
        }
        OpaqueStruct::ConcurrentHashMap => {
            "replace this construction with `shared_map_new::<V>(capacity: n)` and reach the map through an atomic target in a function marked `waits` [SHARE-1, SHARE-2]"
        }
        OpaqueStruct::HostHandle { .. } => {
            "a host handle is formed only by a host function [PRE-2]: replace this construction with a handle that a function of its module returns or that the program's entry receives"
        }
        OpaqueStruct::HostValue => {
            "a host module's opaque value is formed only by a host function [PRE-2]: replace this construction with a value that a function of its module returns"
        }
        OpaqueStruct::Program => PROGRAM_OPAQUE_STRUCT,
    }
}

/// [TYPE-2] a destructuring `let` naming an opaque struct a module declares,
/// consuming a place that `owned` says names owned storage directly. A host
/// handle has nothing to take apart, so the statement goes; a `nodrop` one
/// this function owns is then still owed its closing call [PROV-6], which
/// nothing makes through a reference or an element [OWN-1, WIN-3].
///
/// Under the draft's rules a map's entries are reached through its subscripts
/// wherever the map is [`crate::RuleSet::Draft`].
pub(super) fn opaque_struct_taken_apart(
    opaque: OpaqueStruct,
    owned: bool,
    rule_set: crate::RuleSet,
) -> &'static str {
    match opaque {
        OpaqueStruct::DecisionCell => "keep the decision cell handle intact and read its verdict with `decision_cell_read(cell: &h)` [PRE-1]",
        OpaqueStruct::Frozen => {
            "keep the handle formed by `frozen_new` intact; replace this destructuring with reads of copy-typed parts through `h.inner` or borrows into `&h.inner`, adapting uses of the destructured bindings to those reads or references [SHARE-1]"
        }
        OpaqueStruct::Shared => {
            "keep the handle formed by `shared_new` intact; replace this destructuring with an atomic target to read the state, adapting uses of the destructured bindings to those reads and marking the enclosing function `waits` [SHARE-1, SHARE-2]"
        }
        OpaqueStruct::SharedRead => {
            "keep the readonly handle formed by `shared_read` intact; replace this destructuring with a readonly atomic target to read the state, adapting uses of the destructured bindings to those reads and marking the enclosing function `waits` [SHARE-1, SHARE-2]"
        }
        OpaqueStruct::ConcurrentHashMap if rule_set == crate::RuleSet::Draft => {
            "a map has no fields to take apart: remove this destructuring statement and reach the map's entries through its subscripts `t[k]` [SHARE-1, OP-4]"
        }
        OpaqueStruct::ConcurrentHashMap => {
            "remove this destructuring statement and reach the map through an atomic target over a handle formed by `shared_map_new` [SHARE-1, SHARE-2]"
        }
        OpaqueStruct::HostHandle { linear: true } if owned => {
            "a host handle has no fields to take apart [PRE-2], and a `nodrop` one leaves its scope only by moving out [PROV-6]: replace this statement with a call to the function of its module that closes the handle, which also takes a `HandleFactory` reference"
        }
        OpaqueStruct::HostHandle { .. } => {
            "a host handle has no fields to take apart [PRE-2]: remove this statement"
        }
        OpaqueStruct::HostValue => {
            "a host module's opaque value keeps its fields private to its module [PRE-2, MOD-6]: read it through the functions of its module instead of taking it apart"
        }
        OpaqueStruct::Program => PROGRAM_OPAQUE_STRUCT,
    }
}

/// What a cell's content is, which selects how a statement that takes the
/// cell apart reaches the content instead [TYPE-9].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CellContent {
    /// A copy value, which is read in place and never moved [OWN-1].
    Copy,
    /// A value without copy other than a runtime-capacity shape, which moves
    /// out and frees the cell [WIN-3].
    Owned,
    /// A linear content must be consumed after moving it out.
    Linear,
    /// The written Box name does not select a cell, but the operand is linear.
    LinearOperand,
    /// A runtime-capacity shape, which never leaves its cell [TYPE-9].
    RuntimeCapacity,
    /// A runtime Array or segmented run is outside free_empty's shape set.
    FixedRuntimeCapacity,
    /// A content not read as a copy, in a cell a reference or an element
    /// reaches, which nothing moves out of [OWN-1, WIN-3], so it is used in
    /// place.
    InPlace,
}

/// [TYPE-2, TYPE-9] a destructuring `let` naming `Box`. `cell` is the
/// consumed place as a read of it is written and `binder` the name the
/// statement binds, when it binds one. `content` is `None` when the place
/// selects no cell the checker can type. `fresh_binder` supplies a free name
/// only for linear content when the statement binds none.
pub(super) fn cell_taken_apart(
    content: Option<CellContent>,
    cell: &str,
    binder: Option<&str>,
    fresh_binder: &str,
) -> String {
    const INNER: &str = "a cell's content is its member `inner` [TYPE-9]";
    match (content, binder) {
        (Some(CellContent::Linear), name) => {
            let name = name.unwrap_or(fresh_binder);
            format!("{INNER}: replace this statement with `let {name} = move {cell}.inner;`, which frees the cell [WIN-3], then move `{name}` into a function that consumes it or return it")
        }
        (Some(CellContent::LinearOperand), _) => format!(
            "the operand is a linear value, not a cell whose content this statement can select: replace this statement by moving `{cell}` whole into a function that consumes it or returning it"
        ),
        (Some(CellContent::RuntimeCapacity), None) => format!(
            "{INNER}, and a runtime-capacity content never leaves it: replace this statement by taking every element out and consuming it, establish `{cell}.inner.len == 0_u64`, and call `free_empty(window: move {cell})` [OP-14]"
        ),
        (Some(CellContent::FixedRuntimeCapacity), None) => format!(
            "{INNER}, and this runtime-capacity content never leaves it: replace this statement by moving `{cell}` whole into a function that consumes it or returning it"
        ),
        (Some(CellContent::Copy), Some(name)) => {
            format!("{INNER}: replace this statement with `let {name} = {cell}.inner;`")
        }
        (Some(CellContent::Owned), Some(name)) => format!(
            "{INNER}: replace this statement with `let {name} = move {cell}.inner;`, which frees the cell [WIN-3]"
        ),
        (Some(CellContent::RuntimeCapacity | CellContent::FixedRuntimeCapacity), Some(name)) => format!(
            "{INNER}, and a runtime-capacity content never leaves it: remove this statement, and write `{cell}.inner` where `{name}` is used and `move {cell}` where `{name}` is moved [OP-14]"
        ),
        (Some(CellContent::InPlace), Some(name)) => format!(
            "{INNER}, and nothing moves out of a cell a reference or an element reaches [OWN-1, WIN-3]: when `{name}` is never moved, remove this statement and write `{cell}.inner` where `{name}` is used"
        ),
        (None, _) | (_, None) => format!("{INNER}: remove this statement"),
    }
}

/// [TYPE-2, TYPE-9, TYPE-11] wording shared by the checking sites.
pub(super) const CONTAINER_CONSTRUCTION: &str = "build it with a construction function [OP-13]";
pub(super) const INLINE_RUNTIME_STORAGE: &str = "wrap it in a Box, or write the constant-capacity form";
pub(super) const INLINE_SEGMENTS_OR_PAGED: &str = "wrap it in a Box and pass a reference to its content";
pub(super) const INVARIANT_FIELD_READONLY: &str = "write the field `public readonly`, so that code outside the declaring module reads it and only that module writes it, or make it private";

/// The consumption forms the type and its module visibility admit.
pub(super) enum LinearValueKind {
    Whole,
    Host,
    Enum,
    Struct,
    Window,
}

/// [PROV-6] A projected move would end an enclosing nodrop value.
pub(super) fn nodrop_projection_repair(kind: LinearValueKind) -> &'static str {
    match kind {
        LinearValueKind::Struct => "destructure the nodrop struct whole with let N(f: a, ...) = move v; bind the wanted field and consume every linear field",
        LinearValueKind::Enum => "match the nodrop enum whole with match move v and bind the wanted field in its arm, consuming every linear payload in each arm",
        _ => "when its module provides a consuming function, move the nodrop value whole into it",
    }
}

/// [PROV-6] a scope exit names the binding that must leave by consumption.
pub(super) fn linear_scope_exit_repair(kind: LinearValueKind, name: &str) -> String {
    let whole = format!("move `{name}` whole into a function that consumes it, or return it");
    match kind {
        LinearValueKind::Whole => whole,
        LinearValueKind::Host => format!(
            "when its module provides a consuming close or finish function, move `{name}` whole into it; for a `ReadFile`, call `std::fs::close_read` with `file: move {name}` and a `HandleFactory` reference as `factory`, declaring that reference's write effect and marking the function `waits`; otherwise {whole}"
        ),
        LinearValueKind::Enum => format!(
            "{whole}; or take it apart with `match move {name}` and consume every linear payload in each arm"
        ),
        LinearValueKind::Struct => format!(
            "{whole}; or destructure the whole struct with `let N(f: a, ...) = move {name};`, replacing `N` and `f` with its declared struct and field names and consuming every linear field"
        ),
        LinearValueKind::Window => format!(
            "{whole}; or take every element out and consume it, prove its length is zero, and call `free_empty(window: move {name})`"
        ),
    }
}

/// [FN-4] a supplied function's contract reads a place its formal does not
/// name.
pub(super) const UNNAMED_SUPPLIED_READ: &str = "state the clause that reads this place in the formal's contract, or remove it from the supplied function's contract";

/// [REL-6] a supplied function requires what the formal's requirements do not
/// give. `written` is its clause, quoted; `instance` is it over the formal's
/// parameters.
pub(super) fn unmet_supplied_requirement(instance: Option<&str>, formal: &str, supplied: &str, written: &str) -> String {
    let added = instance.map_or_else(
        || format!("a requirement that gives {written}"),
        |instance| format!("`requires {instance};`"),
    );
    format!(
        "add {added} to the contract of the formal `{formal}`, which each call through it then establishes; or weaken or remove {written} in the contract of the supplied `{supplied}`"
    )
}

/// [REL-6] a formal promises what the supplied function's contract and row do
/// not give.
pub(super) fn unmet_formal_promise(formal: &str, supplied: &str, written: &str) -> String {
    format!(
        "state in the contract of the supplied `{supplied}` a postcondition from which {written} follows, and make its body establish it; or weaken or remove {written} in the contract of the formal `{formal}`"
    )
}

/// [REL-4, REL-6] a formal's postcondition reads an element that need not be
/// there once the supplied function has returned.
pub(super) fn unbounded_bound_read(bound: &str, formal: &str, supplied: &str, written: &str) -> String {
    let established = |bound: &str| {
        format!(
            "state in the contract of the supplied `{supplied}` a postcondition that gives {bound}, and make its body establish it"
        )
    };
    if bound.contains(crate::diagnostic_repairs::DESCRIBED_OPEN) {
        return format!(
            "{}; or remove the read from {written} in the contract of the formal `{formal}`",
            established(bound)
        );
    }
    format!(
        "add `requires {bound};` to the contract of the formal `{formal}`, where the supplied function leaves both sides as they were; or {}",
        established(&format!("`{bound}`"))
    )
}

/// [REL-4, REL-6] the same of a read in a range clause's ranges, under a
/// variable an earlier range binds: no clause outside can name the variable.
pub(super) fn unbounded_range_read(bound: &str, formal: &str, supplied: &str, written: &str) -> String {
    format!(
        "add to the contract of the formal `{formal}` a requirement on the ends of the variable's range from which `{bound}` follows, where the supplied function leaves what it reads as it was; or state such a relation as a postcondition of the supplied `{supplied}`, and make its body establish it; or remove the read from the ranges of {written}"
    )
}

/// [EFF-5] a call reads, in a contract, a place below one reference parameter
/// of the enclosing function that this function does not name, beside a write
/// through another.
pub(super) const UNPASSED_CONTRACT_READ: &str = "state the callee's clause that reads the unnamed place in the enclosing function's contract, so that each of its callers compares the two places";

/// [EFF-5] a call writes or consumes a key set that selects the entries one
/// of its reference arguments names [SHARE-2].
pub(super) const KEY_SET_OVERLAP: &str = "pass entries selected by a key set this call neither writes nor consumes, or make the write before forming the entries reference";

/// [REF-2, OP-12] a later argument of an in-place update uses a reference
/// into the target the update took first.
pub(super) const USE_AFTER_UPDATE_TAKE: &str = "bind the value this argument reads with `let` before the update and pass that binding, or use a reference to storage the update does not take";

/// [EFF-5] one argument's joined places have no separating position.
pub(super) const fn joined_argument_overlap(unnamed_positions: bool) -> &'static str {
    if unnamed_positions {
        "these two entries of the callee's row may reach overlapping places through one argument, and no fact names the positions this call passes for them: replace the callee's row entries at or below their common path with one `writes` entry of that path"
    } else {
        "these two entries of the callee's row may reach overlapping places through one argument, and no position this call passes separates them: replace the callee's row entries at or below their common path with one `writes` entry of that path"
    }
}

/// [TYPE-9] runtime-capacity content stays in its Box. Only windows have
/// the empty-storage consume [OP-14], and only content with drop can be
/// released at scope exit [PROV-6]. The caller supplies the typed Box path.
pub(super) fn runtime_content_move(cell: &str, window: bool, droppable: bool) -> String {
    let mut repair = format!(
        "replace `move {cell}.inner` with `move {cell}` and keep the receiving value boxed, accessing its content through `.inner`"
    );
    if droppable {
        repair.push_str(&format!(
            "; if the move was intended only to release the content, remove it and let `{cell}` release at scope exit"
        ));
    }
    if window {
        repair.push_str(&format!(
            "; to release the window explicitly instead, take every element out and consume it, establish `{cell}.inner.len == 0_u64`, and call `free_empty(window: move {cell})` [OP-14]"
        ));
    }
    repair
}

/// [TYPE-2, TYPE-9] a destructuring statement naming a storage shape reads
/// its readonly fields instead. Each pair retains the written field and its
/// binder; a rest marker introduces no binding and no read. `None` means
/// the actual operand does not establish all the written measure fields.
pub(super) fn storage_taken_apart(storage: &str, fields: Option<&[(String, String)]>) -> String {
    const FIELDS: &str = "storage shapes expose their measures as readonly fields [TYPE-9]";
    let Some(fields) = fields else {
        return format!(
            "{FIELDS}: remove this statement, keep using `{storage}` directly, and replace uses of its bindings with the values the program needs"
        );
    };
    if fields.is_empty() {
        return format!("{FIELDS}: remove this statement and keep using `{storage}` directly");
    }
    let reads = fields
        .iter()
        .map(|(field, binder)| format!("let {binder} = {storage}.{field};"))
        .collect::<Vec<_>>()
        .join(" ");
    format!(
        "{FIELDS}: when `{storage}` is a valid readable place, replace this statement with `{reads}` and extend the enclosing effect row to cover any reads through reference parameters [EFF-2]; otherwise remove this statement and replace uses of its bindings with the values the program needs"
    )
}

/// The words of one alternative of a certificate's repair [PRF-1, PRF-2,
/// REL-6]. A refuted step is replaced or deleted, never established; an
/// unproved one is established before the invariant [DIAG-1].
pub(in crate::semantic) fn certificate_repair(
    alternative: &super::super::kernel::certificate::rejection::Alternative,
) -> String {
    use super::super::kernel::certificate::rejection::Alternative;
    match alternative {
        Alternative::MoveToJoin => PENDING_SPAWN.to_owned(),
        Alternative::FormStep { step, reason } => format!(
            "in the step `{step}`, {}",
            relation_not_formed(*reason)
        ),
        Alternative::DeleteStep { step } => format!("delete the step `{step}`"),
        Alternative::BindUnsigned { multiplicity } => format!(
            "in place of `{multiplicity}`, name a live binding or a named const of an unsigned integer type, binding the value with a `let` of that type before the invariant where it is proved nonnegative"
        ),
        Alternative::NameFound { name } => format!(
            "in place of `{name}`, name a range requirement of the function, a range invariant of a loop whose body encloses the step, or an invariant the first value's type declares"
        ),
        Alternative::NameOneFact { name } => format!(
            "rename the range fact or the type invariant named `{name}`, so that one lookup finds the name"
        ),
        Alternative::WriteValues { name, takes } => format!(
            "write {takes} values after `{name}`, the value whose type declares the invariant first where it is a type's, then one for each bound variable"
        ),
        Alternative::DeleteSteps => {
            "delete the certificate's steps, and a local invariant's braces with them, ending the invariant with `;`: the entering state decides the target without them".to_owned()
        }
        Alternative::SplitTarget => {
            "split the target into several local invariants, each with a certificate of at most 4096 steps".to_owned()
        }
        Alternative::ProveStepFirst { step } => format!(
            "establish `{step}` before the invariant, by an earlier local invariant or a `requires` clause, so that the entering state derives it"
        ),
        Alternative::ReplaceOrDeleteStep { step } => format!(
            "the step `{step}` is false where the invariant stands: replace it with a comparison that holds there, or delete it"
        ),
        Alternative::SplitStepProblem { step } => format!(
            "split `{step}` into smaller steps or earlier local invariants, each over fewer values"
        ),
        Alternative::BindProduct {
            multiplicity,
            term,
            step,
        } => format!(
            "compute the product of `{multiplicity}` with the value of term {term} of `{step}` in a `let` before the invariant, on every path to it, where both operands are bounded so that the product is proved within its type"
        ),
        Alternative::BindBodyProduct { multiplicity } => format!(
            "compute the product of `{multiplicity}` with the loop's binder in a `let` of the loop's body, with both bounded before the loop or in its header so that the product is proved within its type where the body begins"
        ),
        Alternative::AddStep { clause } => format!(
            "add a step that, with the entering state, derives `{clause}`, or establish what it reads by an earlier invariant or a `requires` clause"
        ),
    }
}

pub(super) const PENDING_SPAWN: &str = "a proof does not join a spawned call. Use its result in the proof only where executable code has joined it, moving a local invariant immediately before that statement if its other operands are available there";

/// [INV-1, PRF-1, ENT-2] a measure factor whose subscript is itself read
/// below a subscript.
pub(super) const NESTED_MEASURE_OFFSET: &str = "bind the subscript's value with one `let` before the invariant, and before the loop when the invariant is in a loop header, and write that local as the subscript";
