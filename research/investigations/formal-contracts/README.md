# Can the new checker judge function parameters, and three rare forms (item 1955)

The question: whether the new checker, reading the contract and row a function
parameter states, decides every function that calls one, and what the three
forms that stop at a compiler limit need. Main at c9f4f7f1c, judged under
`RuleSet::Draft`. The trial's commits are named by run; the sections on
bindings and subscripts give what the change that followed does.

## Calls through a function parameter

Before (run 51514165313): 40 functions of the standard library, and
`prepare_inner` in Halo and in Firn, kept the active verdict. 38 of the 40 did
so for this reason alone. `grow_vector_truncate` and
`priority_queue_sift_sink_indexed` also had a `use` step the draft's grammar
drops: a decimal multiple, and in the first a bare name.

The trial gave each bound call's instantiated formal contract a key of its own
in the contract table, and had the walk and the state read that contract and
the formal's row in place of the actual's (commit c07db5bdb, run 51516095747).

| Program | Before | With the trial |
| --- | --- | --- |
| standard library | 96 decided, 40 kept | 134 decided and accepted, the two above kept |
| Halo | 964 decided, 1 kept | 965 decided, none kept |
| Firn | 959 decided, 1 kept | 960 decided, none kept |

`hash_map_rebuild` and `priority_queue_heapify_indexed`, the copy and fill
loops, are among the 134. In Halo and Firn one decided function,
`move_results` (`package/halo/vm/calls.wf:55`), is rejected at OP-17 for
`dest + i`, before the trial as with it; it calls no function parameter.

The row for Firn does not cover Firn's own code. The draft refuses, at SHARE-2,
the modules `scripting`, `commands`, `connection_events`, `persistence` and
`server`, and `store` at OP-1, before their functions are judged, so the 960
are almost all Halo's. Two functions of Firn's `scripting/entry.wf` rest on a
function parameter's contract as well: `answer_call` (`meta^.log.inner.len`
is no shorter than at entry) and `answer_call_entries` (`slots^.len` is as at
entry). The study of `driver::tests::shortcut_study`, which judges the fact
sources under the active rules, reaches them and proves neither postcondition
(`../downstream-gaps/README.md`, runs 51538659372 and 51557240617);
`../downstream-gaps/probes/18-formal-ensures.wf` is the smallest program. The
trial was not run on them; the change was, below.

The draft derives the two invariants of the kept pair without their steps.
With the steps deleted from the two sources all 136 functions are decided and
accepted (commit caaa75b82, run 51518898435). With a comparison written in
place of the decimal multiple, the step in `sift_sink` is rejected as
redundant (run 51517858320). The active rules need the steps, so the sources
change only at the switch.

Small programs of the same runs: an unproved requirement of the parameter is
rejected at REL-6 at the call; a postcondition it does not state gives
nothing; a place outside its row keeps its facts; a place its row writes loses
them although the actual writes nothing; one actual bound under two values of
a const generic keeps the two contracts apart; the actual's own body gets no
fact from the parameter's requirement.

## Long and symbolic value equalities

`a == b` over `Array<u8, N>`, active rules against the draft's:

| Program | Active | Draft on main | An atom over the two values |
| --- | --- | --- | --- |
| N = 3000, later `i + 2_u64` where the values differ | accepted | OP-17, over the atoms' ceiling | not changed by the trial |
| N = 4097 or a const generic, the same program | accepted | kept | accepted |
| N = 4097 or a const generic, `if a == b` then a call that requires `a == b` | accepted | kept | accepted |
| a const generic, that call unguarded, or where `a != b` | rejected | kept | REL-6 |
| a const generic, that call with one value twice | rejected | kept | REL-6, for want of reflexivity |
| N = 4097, an element equality from `a == b` | rejected | kept | REL-6 |

The last column is commit caaa75b82, run 51518898435: where the parts are not
listed, the equality is a domain-like atom of the two whole values.

## The other two forms

`requires n * x <= 100_u64` with a const generic `n` is formed by the active
rules but the exact product `n * x` in the body is then rejected at OP-2; the
draft stops at the product's formation. `forall ...: a^[k] != b` over
`Option<u32>` is refused by the active rules at RANGE-1, as is `a^ unchanged`
in an interface member's postcondition.

The product, as built: at a symbolic instance a
product by a constant expression over const generics [REL-2] is a term, one
for every order and grouping of its factors. A body's exact product by a const
generic, or by a const expression over such as the `len` of an `Array<u8, n * m>`
is, gets `r == n * x` over that term, beside the hull of its operands'
intervals that OP-17 gives now. Its domain is derived where either way
proves it: the relation over the term, or the four products of the interval
endpoints. Taking the relation alone, as OP-17 does for a literal, would lose a
proof the draft has today: `c * x` is linear in `x`, while `n * x` is one term
that `n <= 100` and `x <= 100` do not bound.

Two ways were left out:

- the same for a product of two run-time values: STATE-3 and OP-17 make such
  a result a value of its own with the hull of its operands' intervals, and
  nothing asked for more;
- distributing where both factors are sums: the terms double at each factor of
  `(n + 1) * (m + 1) * ...`.

## A binding judged as one call

What the change does: `judge_supplied` (`check/behavior/supplied.rs`) judges a
body with the formal's signature, requirements and postconditions that calls
the actual once with its own parameters. It owes the actual's requirements at
the call and the formal's postconditions, with their reads, at the exit. Range
clauses enter as in any call, and what a promise's ranges read is owed before
what it concludes. A failure is REL-6 at the binding's entry, the interface
member or the argument.

The counts are of run 51942155289, on ddd131ebc with a temporary workflow and
probe. Halo and Firn gave the same counts on 7bbcf6afc (run 51902610785) and on
c5a89e319 (run 51932308742).

- The draft's ledger: 4713 entries judged, 0 failed, 0 unsupported. Before the
  change, a binding with a range clause in either contract was unsupported.
- Halo at the pinned commit 555dac4f9, with the effect rows of 5 files put in
  the draft's order: 881 function instances are decided, 880 accepted,
  `prepare_inner` among them. The one rejected is `move_results`, as before
  the change, and no binding is.
- Firn at the pinned commit, by the study under the active rules: both
  checkers answer 19019 records and the new checker leaves none
  unanswered. The postconditions of `answer_call` and `answer_call_entries`,
  the two that rested on a function parameter, are proved. What it does not
  prove is listed in `../downstream-gaps/README.md` and calls no function
  parameter.
- The draft refuses Firn's `scripting` and `commands` before their functions
  are judged, so its bindings `FirnCommands` and `ScriptCommands` are not
  judged in place. The compiler test
  `function_parameters::a_function_that_writes_many_places_keeps_the_lengths_it_promises`
  copies the two members' contracts and rows and is accepted.

Two forms of range clause still stop a binding as unsupported: one that states
a domain query, such as `forall room(k in 0_u64..2_u64): a^[k] +defined
1_u64`, and one that applies an operation other than a product to an element,
such as `forall low(k in 0_u64..2_u64): imin(a^[k], 9_u64) <= 9_u64`. The
derivation has no form for either in any range clause, so they are no gap of
bindings, and item 2126 is to add them. A program that binds a member or a
function with such a clause in either contract stops and is never accepted. A
comparison or a disjunction there is judged
(`function_parameters::a_binding_over_a_conclusion_the_derivation_lacks_is_not_accepted`).

`grow_vector_truncate` and `priority_queue_sift_sink_indexed` are accepted as
`lib/std` writes them since item 2101, with no `use` step in either.

## Against the draft's fourth condition of FN-4

Item 1841 added to FN-4 that each place an actual's contract reads through a
reference parameter lies at or below a path the formal's row or contract
names. Read against main at 93a8c69c5, not run:

- The thirteen `fn4-neg-*` cases whose actual fails or was held to fail the
  formal's contract break none of the four conditions: no actual among them
  reads a place in its contract. Their verdict is REL-6's alone.
- The condition is judged first and gives what judging a binding as one call
  needs: every place the actual's contract speaks of is one that each call
  through the formal compares, so two reference parameters stay roots of their
  own [STATE-6] in that judgment.
- That judgment must not compare the actual's effects in pairs [EFF-5]. A row
  that reads `v[i]` and writes `v[j]` needs the two apart at each call, which
  the call through the formal asks with the formal's wider row.

## Where the reads of a parameter's own contract are judged

Read against `spec/next/` and ef6e99985, not run. A requirement's reads are
proved in the entry state after the earlier requirements [REL-3], which a
parameter's signature has, so they are judged where it is declared. A
postcondition's are proved in the selected exit's state, which a signature
does not have. The exit that owes them is that of the body that judges a
binding: REL-6 owes the definedness of a relation's reads wherever it owes the
relation. So `ensures r <= source^[i]` with nothing that bounds `i` is
rejected at each binding and is nowhere judged before one.

The body that calls the parameter takes the postcondition as a fact before any
binding is judged. FN-5 allows that: a template may assume the contract. It is
no gap, because no instance runs without a binding, each binding owes the
postcondition with its reads, and one parameter supplied for another is a
binding as well. The fact does not bound `i`, so a subscript the body itself
writes still owes its bound.

In the compiler an exit already judges the reads before the relation
(`sources.rs::exit`, `contracts.rs::unrecorded_exits`), but a read with no
record beside a relation with one is filed as `DraftKind::PostconditionReads`,
which decides no verdict (`draft_acceptance.rs::clause_kind`).

## A contract read inside a subscript, passed on

`requires a^[rows^[i].len].len <= 3_u64` stopped as `CompositeValues` where the
caller passed places below its own reference parameters on (item 1841, the
program "two literal rows, the outer rows passed on" of
`contract_subscript_corners.rs`; standard library and downstream programs held
none, run 51531124033). The contract-read footprint stated a position only
where it is a constant, a value parameter or an integer that no subscript or
measure selects.

It now also states a position that is one read, of an integer or a measure, at
positions stated in the same way (`computed_position` in
`check/contract_reads.rs`), in the form a range clause's positions already
have. The pair judgment of a call, the caller's own contract [EFF-5, clause 1]
and the formal's [FN-4] compare it by its whole path. The program is accepted,
and with the caller's contract naming another row it is EFF-5 (run
51902610785).

A position that is a sum of reads, holds a payload or lies below a page still
stops there as unsupported: two sums of the same values may be written in
different orders, and the comparison is by form.
