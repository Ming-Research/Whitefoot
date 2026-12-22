# Rechecking old reports of over-strict rejection (#1697)

Question: which of the 27 reports of #1697 still hold under the active checker,
and which under the draft specification's rules (`RuleSet::Draft`)?

`probes/NN-<what>-pos` is a program that item NN of #1697 wants accepted;
`-neg` is one it wants refused. The suffix is the report's wish, not a verdict
of either specification. For items 02 and 08 every program is accepted and the
wish concerns the parallel permission. A directory holds a module program,
where a field can be `public readonly`.

## Runs

A temporary test printed, for each probe, both verdicts, the draft's decision,
the new checker's answer to each record and both permission reports.

| Run | Commit | What it judged |
| --- | --- | --- |
| 51156444130 | fa78df0c7 | the compiler of main at 02eb7cb0a |
| 51158254795 | d7cbdf731 | the same with the two trial changes below, and 156 kernel, analysis-form and effect tests, which passed |
| 51160781930 | 40a9d3a0e | the first compiler again, with the four `17-product-callee-fact` probes and the rewrites of items 1a and 9 added |
| 51162749251 | 66da39711 | the first compiler, with the rewrites of items 10, 23 and 27 added |
| 51162749881 | c09e29717 | the same with one rule of `kernel/derive/problem.rs` taken out, for item 11 |
| 51164015093 | 2b592cf0d | the first compiler, with the three `16-rebind` probes added |

Nine probes were repaired between the two runs; the answers for items 3, 25
(recorded subscript, written allocation count) and 26 (module form) are from
the second.

## Verdicts

"New proves" means that the new checker proves the obligation in question and
that the function keeps the active verdict for another reason.

| Item | Active | Draft | State |
| --- | --- | --- | --- |
| 1a swapped references | rejects | rejects, EFF-5 | the draft's own rule: REF-1 checks every member of the set |
| 1b `x != 4` after a join | rejects | accepts; the control rejects | reached |
| 2 loop reading through an alias | denies the alias form | new permission grants it, and also grants both controls | defect 1 below |
| 3 nested subscript, readonly fields | rejects | new proves | the subscript of the requirement is unanswered (#1669) |
| 3, 20, 26 writable fields | refuse the clause | refuse the clause | the front end's formation; the draft admits the read (REL-2) |
| 4 element through a range | rejects | rejects | #1664, change 4 |
| 5 function argument of a nominal | accepts equal, rejects different (TYPE-5) | same | reached; no unsound acceptance |
| 6 `+wrap`, `-wrap`, `*wrap`, `ishl` | rejects | rejects, REL-6 | the draft's own rule: OP-17 publishes no equality |
| 7 per-element bound at a call | accepts, with and without the invariant | new proves | reached |
| 8 Paged loops | permits five forms, denies the neighbour | same | the five minimal forms are reached; the 415 Snowghost loops of the report were not rechecked |
| 9 page beside an element | rejects | rejects, EFF-5 | the draft's own rule: OWN-7 |
| 10 page count from the length | rejects | rejects | the new checker takes no fact from the page count; TYPE-12 defines it, OP-13 gives B no acceptance fact |
| 11 inner join in an outer arm | rejects | accepts; the control rejects | reached since #1655, which removed the reported cause: see below |
| 12 rebound parameter | rejects | accepts | reached |
| 13 Box payload, no fact | rejects | rejects | reached |
| 13 `jump_to^` in a header invariant | refuses the clause | refuses the clause | the front end's formation |
| 14, 25 a measure or payload written directly as a subscript | unsupported (CompositeValues) | same | front-end gap, `references.rs` and `places.rs` |
| 15 page length in `ensures` | unsupported | same; the new checker has no value for it | front-end gap and a missing value |
| 17 `bor(x < 2, x > 2)` | rejects | new proves; the control stays open | #1664 |
| 17 product of two elements | rejects | rejects, OP-17, decided by the new checker | the draft's own rule: see below |
| 18 rebound cursor | rejects | not decided | #1664 |
| 19 sibling field in one range | unsupported | not decided | #1664 |
| 19 origin through a join | accepts | new proves | reached |
| 19 subscript of a function parameter's row | rejects, FN-4 | same | defect 2 below |
| 20 sum of element fields, readonly | rejects | new proves | #1669 |
| 20 in `ensures` or a local invariant | refuse the clause | refuse the clause | the front end's formation |
| 21 result in a field; a sum | rejects | accepts; the control rejects | reached |
| 22 `values^[at].Held.value` in its arm | rejects, REF-1 | same | the structural check; REF-1 with STATE-2 admits it |
| 23 `clear` with a broken element | accepts | keeps the active verdict | #1103; by reading, INV-2 with REL-3 rejects it, a rule of the draft's own; repairing the element first is accepted by the active checker, and the new one does not decide it either |
| 23 broken element at an exit | accepts | keeps the active verdict | #1103; by reading, INV-2 with REL-3 rejects it |
| 23 reference binder, then a subscript | rejects | no value | accepts once defect 1 is repaired; the control rejects |
| 23 field invariant for a range goal | rejects | not decided | #1664, #1103 |
| 24 length of a nested segment | rejects | new proves; the control stays open | #1669 |
| 25 other positions | accept direct and `let` forms, reject after a write | same | reached |
| 26 readonly field | accepts | new proves | reached |
| 27 prefix after `take_back` or `remove_at` | rejects | rejects, REF-2 | the draft's own rule: OP-10 |

## The product of two elements (item 17)

A function that states a range requirement keeps the active verdict, so
`17-product-goal-pos` shows only the new checker's answer: not proved. In
`17-product-callee-fact-pos` the fact "every element equals 2" comes from a
callee's `ensures`, and the new checker decides the function: it rejects
`x * y` by OP-17. The same fact proves `x == 2` and `y == 2` at a call
(`17-product-callee-fact-reaches-pos`), so it does reach the point; by
reading, OP-18's interval takes no instance of it. Stating
each factor with an `invariant` first is accepted
(`17-product-callee-fact-invariant-pos`), and with `>=` in place of `==` the
product stays rejected (`17-product-callee-fact-invariant-neg`).

## An inner join in an outer arm (item 11)

The report named the cause: `bypasses` concluded that an inner join was
bypassed where the outer join took an arm that had not passed it, but not that
it was passed where the outer join took an arm that had. Commit ec5a47db9
(#1655) added the second rule after the report. With only that rule taken out,
`11-inner-join-in-arm-pos` is rejected again and `11-inner-join-before-pos`
stays accepted (run 51162749881).

## Rewrites that both checkers accept

- Item 1a: call in each branch (`01-joined-references-call-in-branch-pos`).
- Item 6: the exact `+` where the bound is known (`06-exact-add-pos`).
- Item 9: name both through their pages (`09-paged-both-pages-pos`).
- Item 10: a guard on `pages.len` (`10-paged-second-page-guarded-pos`).
- Item 27: form the reference again after the window operation
  (`27-prefix-formed-again-after-take-back-pos`, and the same for
  `remove_at`).
- Item 17, product: an `invariant` for each factor
  (`17-product-callee-fact-invariant-pos`).

## Defects the probes found

1. A `match` on a reference records no read. The analysis form lowers the
   scrutinee to a `Borrow`, which is no access, while GRAM-13's row for `match`
   says that the dispatch reads the storage that holds the tag. The new
   checker then permits iterations to overlap although one reads the tag
   another writes (`02-loop-alias-next-neg`, `02-loop-alias-fixed-neg`). Its
   permission is printed only in tests, so no built program is affected.
   Reading the referent in place instead denies both and keeps both
   positives (run 51158254795).
2. FN-4 compares an actual's row with the formal's after renaming parameters,
   but `check/behavior.rs` renames only a path's root. A row such as
   `writes(xs[at])` therefore never matches itself. Renaming the subscripts
   too accepts `19-function-formal-index-pos` and keeps its control rejected
   (run 51158254795).

## One definition of accesses (item 16)

`kernel/state/accesses.rs` defines an instruction's accesses; loop write sets
and the permission both read it. The list of roots in `analysis_form/roots.rs`
only adds an unresolved access where no resolved place covers a root.
Defect 1 was in what the instructions say, which both readers share.

A reference variable is recorded one-sidedly there: a rebinding is a write of
the variable, but a use through it is no read of it. The new checker therefore
lets `set p = &b^;` overlap with the `set p^ = 1_u64;` after it, whose target
depends on the rebinding (`16-rebind-then-write-through-neg`,
`16-rebind-then-read-through-neg`; run 51164015093). A loop that rebinds an
outer reference variable is refused, since its writes of the variable meet
(`16-rebind-in-loop-neg`).
