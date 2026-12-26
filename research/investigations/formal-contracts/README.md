# Can the new checker judge function parameters, and three rare forms (item 1955)

The question: whether the new checker, reading the contract and row a function
parameter states, decides every function that calls one, and what the three
forms that stop at a compiler limit need. Main at c9f4f7f1c, judged under
`RuleSet::Draft`. The trial code is not on main; its commits are named by run.

## Calls through a function parameter

Before (run 51514165313): 40 functions of the standard library, and
`prepare_inner` in Halo and in Firn, kept the active verdict. 38 of the 40 did
so for this reason alone. `grow_vector_truncate` and
`priority_queue_sift_sink_indexed` also have a `use` step the draft's grammar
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
trial was not run on them, nor on Firn's binding `FirnCommands`, whose module
is one of the refused.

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

The plan for the product, by reading the draft: at a symbolic instance a
product by a constant expression over const generics [REL-2] is a term, one
for every order and grouping of its factors. A body's exact product by a const
generic gets `r == n * x` over that term, beside the hull of its operands'
intervals that OP-17 gives now. Its domain is to be derived where either way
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

## Not tried

The implication between a parameter's contract and the actual's [REL-6], range
clauses in either contract, the product as a term, and a payload disequality
in a range clause.

Item 1855's branch, which item 1946's holds, already judges a contract through
one body that calls its own declaration (`analysis_form/self_call.rs`) and
keeps an interface member's contract in a table of its own
(`ContractTable::take_declaration`), both read at ef6e99985. It asks only
whether the clauses contradict each other: it poses neither the call's
requirements nor the postconditions at the exit, which a binding needs. A range
clause in a parameter's or member's contract is still refused at RANGE-1 there
(`check/behavior/contracts.rs:330-385`).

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

`requires a^[rows^[i].len].len <= 3_u64` stops as `CompositeValues` where the
caller passes places below its own reference parameters on (item 1841, the
program "two literal rows, the outer rows passed on" of
`contract_subscript_corners.rs`; standard library and downstream programs hold
none, run 51531124033). From reading the code: the contract-read footprint
states a position only where it is a constant, a value parameter or an integer
that no subscript or measure selects (`stated_position` in
`check/contract_reads.rs`). At any other position the path ends with the
clause's stop, and the question whether the caller names the place [EFF-5,
clause 1], or the formal does [FN-4], returns that stop.
