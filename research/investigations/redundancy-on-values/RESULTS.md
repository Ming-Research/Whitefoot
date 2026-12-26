# Results: redundancy judged on values

Measurements of 2026-12-07 and 2026-12-08, on the work branch of item #475,
by temporary failing tests that printed the judgments and were removed
afterwards. The question and the rejection criterion are in
[README.md](README.md).

| What | Commit | Run |
| --- | --- | --- |
| each target's judgments, and every case where the new checker's redundancy verdict differs from the active checker's | `12ae5cfb8` | fast run 47943727889 |
| the pairs: each case of the last section carried out as its repairs direct until nothing redundant is left, then judged by both checkers | `efbf9f001` | fast run 47945686925 |
| the facts that decide each judgment of the last section | `bb18eae09` | fast run 47947473440 |
| the conditions that move when the contradiction is asked before the edges [OP-5] | `47ffe85b9` | fast run 47978323064 |
| the judgments that move when a certificate's redundancy is read from the certificate check, after the merge of main at `95d111a64` | `de7426493` | fast run 48032451154 |
| every redundant judgment of the corpus, with the compiler of `b0f755ab9` and after the merge of main's revision of the join [STATE-4] at `07a60c36d` | `cdf187617`, `ef3206095` | fast runs 48047602495, 48046990491 |
| each ready line's case carried out as its repairs direct until nothing redundant is left, beside its pair as written, and each pair judged by both checkers | `c436ec28b` | fast run 48048714355 |

The first three runs asked for a condition's edges before asking whether its
state is contradictory, so a condition with no edge relation in a
contradictory state was counted not posed. The draft asks for the
contradiction first [OP-5], and the fourth run, with that order, judged every
condition of the corpus both ways: 1 of 3382 moved, the condition of `choose`
in `op5-pos-redundant-uninhabited`, from not posed to admitted. The table
below counts it as admitted.

The first four runs judged a certificate redundant where the basis decided
its target in its entering state. Main's certificate check (#473, merged
with main at `95d111a64`) judges a certificate in PRF-1's order: each step's
formation and multiplicity, then its redundancy by the same basis, and so
on. Since that merge the redundancy module reads a certificate's redundancy
from that check's verdict and judges it no second time. The fifth run
judged the corpus both ways over one check. 32 cases moved, and every
judgment that moved is a certificate's: 14 redundant and 23 admitted
certificates are no longer posed. 34 of them write a step spelled as the
draft retires, a decimal multiplicity or a bare name (`use 3 times
sum_bound;`, `use pair_bound;`), which the certificate check does not pose,
and the check stops on 3 as unsupported. No condition's judgment moved. The
table below counts the judgments after the merge.

The sixth run listed every redundant judgment of the corpus, case by case,
with the compiler of `b0f755ab9` and with the compiler after the merge of
main's revision of the join [STATE-4] at `07a60c36d`. The two listings are
the same: 46 redundant and 2577 admitted judgments, and 786 not posed for no
edge relation, 123 for a concrete instance, 34 for a retired step and 3 as
unsupported, with none stopped. The revision moves no judgment.

The listing differs from the first run's in two cases outside the targets:
`own1-pos-structural-copy-aggregates` has a third decided test, and the new
checker decides a test of `ref1-pos-index-captured-at-formation`. What moved
them between the first run (`12ae5cfb8`) and `b0f755ab9` was not measured.
Both are in the ready lines below. The seventh run carried out each ready
line's case again and judged each pair.

The corpus test `the_redundancy_judgments_repeat_over_the_corpus` judged
every case twice, and the second judgment equalled the first (fast run
47943727889).

A judgment is posed when the new checker asks the basis [DER-3] about it.
*Redundant* means that the basis decides it. *Admitted* means that it was
posed and the basis decides neither truth or target. *Not posed* means that the
stand-in gives no edge relation for the condition, that the body is a
concrete instance of a generic declaration, or that the certificate check
gives no verdict on a certificate's redundancy: a step spelled as the draft
retires, a rejection PRF-1 orders before redundancy, or a stop as
unsupported.

## Against the targets handed to the redundancy block

| Targets | Cases | Redundant | Admitted | Not posed | Met |
| --- | --- | --- | --- | --- | --- |
| T5's ready line `op5-pos-redundant-explicit-use-needed` (reject OP-5) | 1 | 0 | 1 | 0 | 0 |
| T3's 7 `now-redundant` lines that reject at PRF-1, and t3's `prf1-neg-box-content-field-factor` | 8 | 8 | 0 | 0 | 7 |
| T3's 8 removed `now-redundant` sources (retired spellings) | 8 | 0 | 2 | 9 | 0 |
| their 8 replacements (`*-without-certificate` and the two `*-scaled-invariant-*`), target accept | 8 | 0 | 2 | 0 | 8 |
| T1's five originals of the `*-certificate-deleted` ready lines | 5 | 4 | 13 | 7 | 4 |
| T2's 42 cases with a condition and 3 with a `use` (43 distinct) | 43 | 0 | 99 | 10 | 43 |
| t5's `op5` lines | 20 | 5 | 10 | 11 | 14 |

The counts are judgments, not cases. One case can hold several.

### Each disagreement with its cause

Missing fact sources. The stand-in has no result facts for the `*`, `cvt` or
`iand` rows, and no loop-header invariant facts:

- `op5-pos-redundant-explicit-use-needed` (T5's ready line) and
  `op5-neg-redundant-explicit-use-published` (t5, reject OP-5): `abc <=
  capabc` needs `aa == a * 2` and its siblings from the `*` rows. The stand-in
  also leaves the invariants over `cvt` results unposed. The condition is
  admitted. The second case's certificate writes `use 2 times ap;`, a
  spelling the draft retires, and is not posed.
- `op5-neg-redundant-origin-transport` (t5, reject OP-5): needs the hull of
  `iand` at constant operands [OP-17, OP-18] and the range reference's constant
  length. The condition is admitted.

Not posed:

- `msr4-pos-shift-quotient-digit-stored-as-byte` (T1): its certificate writes
  `use 10 times remainder_bound;`, a spelling the draft retires. Before the
  merge of main it was admitted, because `scaled == 10 * remainder` is a `*`
  row result fact [OP-17] the stand-in does not state.
- `prf1-pos-active-scaled-header-reference` and
  `prf1-pos-scaled-certificate-after-exhaustion` (T3's removed sources), and
  `inv1-neg-proof-names-redundant-after-l0-header` (t5, reject PRF-1): each
  certificate writes a decimal multiplicity (`use 3 times sum_bound;`), a
  spelling the draft retires. Before the merge of main they were admitted,
  because their targets rest on a loop header's invariant.
- The six other removed T3 sources: each certificate writes a step the draft
  retires. Before the merge of main the new checker found each redundant,
  as T3's target says. T3 removes these sources for their spellings, and
  their replacements, the next row, carry the targets and are met.
- `range4-pos-use-in-local-invariant` (T2): the certificate check stops on
  its certificate as unsupported. Before the merge of main it was admitted.

- `op5-neg-redundant-boolean-origin`, `op5-neg-redundant-literal` and
  `op5-neg-redundant-refuted-domain-guard` (t5, reject OP-5): the stand-in
  gives no edge relation for a boolean-valued origin, a literal condition or a
  domain query. #471's edge relations pose them.
- `prf1-neg-box-content-field-factor` (t3, reject PRF-1, now with redundancy
  as its reason): no judgment at all. The active checker rejects the use step
  `limits.inner.len` while type checking. The schedule builds analysis forms
  after that (`semantic/check/schedule.rs`, `check_form`), so no form of
  `combine` is kept. Any checker running beside the active one meets this for
  each function the active checker rejects before forming.

Not a redundancy target: `op5-neg-unused-formal-formation-3` (t5, reject
OP-5) is OP-5's formation judgment of an unused formal, and it poses no
condition.

Met: every other target. The 5 t5 lines whose target rejects a decided
condition are met (else-if, generic-redundant, proved, refuted and value-if).
The remaining t5 lines target accept, and none of them gets a redundant
rejection. Of the T3 lines that reject at PRF-1, 7 are met and the eighth is
`prf1-neg-box-content-field-factor` above. T1's 4 `ent5` certificates are
met. No T2 case gets a redundant rejection, as T2 read. No replacement of a
T3 source does either.

Against the criterion: every posed judgment that disagrees with one of these
targets does so because of a missing fact source. The criterion does not
reject the module.

## The rest of #485's operation targets

The owner's background asks for a check against every target of #485 (`OP` and
`SET`), and the plan listed only t5's `op5` lines. t5 has 229 lines. None
changes a redundancy verdict from the manifest's. Its other lines that the new
checker disagrees with:

- `op4-pos-paged-page-place` (t5 target run, exit 0): **a wrong decision when
  measured, since fixed.**
  - The new checker decided `storage.inner.pages[0_u64].len != 2_u64` true
    after the second `place_back`, from the fact `1_u64 == ‹a computed value›`.
  - The program's run exits 0, so the test is false there, and deleting it as
    decided would make the program exit 3.
  - Cause, confirmed for #1941: the state read `captured^.len` at the storage
    the reference names, so the edge fact `captured^.len == 1` became a fact
    about the page after the call. The draft keeps a page reference's captured
    extent [REF-4].
  - #891 fixed it: the length is the reference's own value. With that read
    turned back to the storage, the wrong decision returns (fast run
    51510398901); without that change the decisions agree with the program's
    run (fast run 51510898091).
  - On main at `96b61c460` the case still had wrong decisions, from another
    fault: a page count took the value of the length written beside it, which
    #1800 corrects. With that correction every decision of the case agrees
    with its run (fast run 51509322029).
  - The case has no ready line and no pair.
- `op4-pos-segment-place-measure-and-element` (t5 target run, exit 0): **a
  right decision.**
  - The new checker decides `slot < borrowed^.len` true in `edit_segment`,
    which this record first gave as `slot + 1_u64 <= ‹a computed value›`.
  - The program's run agrees, with #891's change and without it (fast runs
    51510898091 and 51510398901), so it has no part in the fault above.
  - T5-TARGETS.md (section 4) says the draft's [REF-4] states no fact that
    gives a borrow's length the segment's, and leaves the case waiting for
    T6's [REF-4] reading.
- `op4-pos-nested-run-places` and `set2-pos-a-run-element-is-a-replace-target`
  (t5 target run): decided, and both decisions agree with the program's run.
  They are ready lines below.

Neither `op4` case is a ready line. The first disagreed with its target through
a wrong fact of the new checker's state, which the active checker does not
share; the redundancy module only asks the basis what the state's facts give.
`compiler/src/driver/tests/decided_conditions.rs` holds what the new checker
decides of both kinds of length against a program's run.

## Outside the targets

### Ready lines of class `now-redundant`

There were 31 lines, which #1956 moved into
`tests/conformance/next/ledger/` when the draft's rules came to judge every
condition:

- 15 cases that the active checker accepts and the new checker rejects at a
  decided test [OP-5, DER-3], each with its pair
  `tests/conformance/next/cases/<case>-test-deleted.wf`;
- the pending line of T5-TARGETS.md section 4,
  `op5-pos-redundant-comparison-transport`, settled by the draft's OP-5 basis
  (one value per row at equal operands [OP-17]). Its pair is the existing
  `op5-pos-redundant-same-value-test-deleted`, a t5 line.

The fact sources decide one more test in the pairs of
`const2-pos-whole-array-copy-patch` and `const2-pos-whole-struct-copy`, so the
ledger pairs these two with `<case>-test-undecided`, which passes each tested
value through a function that promises nothing of it.

Each pair is the case with its decided tests deleted as the repair directs,
with the dead branches and the statements left unreachable deleted too. One
round was enough for each, and both checkers accept every pair (fast run
47945686925). After the merge of main at `07a60c36d`, the seventh run
carried out each case's repairs again. For each of the 15 cases, one round
gave its pair byte for byte. The pending line's pair is another program, as
said above. Both checkers accept every pair, and the new checker finds
nothing redundant in any (fast run 48048714355). The kernel leaves one
invariant of the `type5-pos-measure-named-source-fields` pair unproved,
`array_length`, for lack of a fact source.

The pairs were not run. A pair keeps its case's run verdict because each
deleted test is decided the way the case's run takes it, and no deleted test
leads to the exit code. This was read case by case against each program's
exit code, and against the facts that decide each test (fast run
47947473440). The two cases the sixth run added were read the same way:
`seed[0_u64]` holds the `1_u8` written to it, so the run does not take the
branch that exits 7, and `ref1-pos-index-captured-at-formation`'s verdict is
accept, which its pair keeps.

| Case | Decided | Facts that decide it |
| --- | --- | --- |
| `const2-pos-whole-array-copy-patch` | `text[1_u64] != 'Z'_u8` false | the written value |
| `const2-pos-whole-struct-copy` | `duplicate.bytes[1_u64] != 'Z'_u8` false | the written value |
| `ent2-pos-array-length-survives-root-replace` | `restored == 1_u32` true | `before == 1_u32`, carried through the swap |
| `op4-pos-nested-run-places` | `selected^ != 13_u64` false | the written value |
| `own1-pos-explicit-consumers` | `kept == accepted` true | one value |
| `own1-pos-structural-copy-aggregates` | three tests false | the written values, one carried to the copy |
| `prov6-pos-copy-destructuring-nested-array` | two tests false | `original.values[0_u64] == 11_u64`, carried to the copy; a written value |
| `ref1-pos-index-captured-at-formation` | `seen == 7_u64` true | the written value, through a reference formed before the index changes |
| `ref2-pos-content-write-keeps-validity` | `seen == 8_u64` true | the written value |
| `ref4-pos-range-reference-and-reslice` | `bound^[1_u64] != 23_u64` false | the written value, through two references to one element |
| `set1-pos-a-run-element-is-a-set-target` | `first == 9_u8` true | the written value |
| `set2-pos-a-run-element-is-a-replace-target` | `got == 9_u8` true | the replaced value |
| `set2-pos-affine-field-replace` | two tests true | the replaced values |
| `type5-pos-measure-named-source-fields` | `changed != 8_u32` false | the written value |
| `view2-pos-a-view-over-a-run` | `agreed == first` true | one value, through two views |

Most of these decisions come from the values a write or a copy hands on,
which the state keeps as values [STATE-3]. The active checker's origins lose
them. This is the source of new redundancy that the plan expected.

T4's record, merged after this comparison, says that no case of its family is
`now-redundant` (`research/investigations/spec-redesign/T4-TARGETS.md`,
section 3). Four of the cases above are T4's:
`const2-pos-whole-array-copy-patch`, `const2-pos-whole-struct-copy`,
`prov6-pos-copy-destructuring-nested-array` and
`type5-pos-measure-named-source-fields`. t4 keeps them as `renumbered` run
targets. The new checker decides a test in each from the values a write or a
copy hands on, which a reading of the draft's text did not count.

T4 also hands `inv1-neg-expired-operation-proof-name` to this block (section
4), asking whether `use 3 times cvt;` still parses. That is a question of the
draft front end's grammar [GRAM-4], which this work does not change. The new
checker gives no redundant judgment in that case.

What the pairs lose, for the families that own these cases:

- `ent2-pos-array-length-survives-root-replace`: the deleted test read
  `restored`. Its `let` is left with no read, and the deletion request lists
  it.
- `op4-pos-nested-run-places`, `ref1-pos-index-captured-at-formation`,
  `ref2-pos-content-write-keeps-validity`,
  `ref4-pos-range-reference-and-reslice`, `set1-pos-a-run-element-is-a-set-target`,
  `set2-pos-*` and `view2-pos-a-view-over-a-run`: each deleted test was the
  observation the case was written to check (a read after a write, through a
  reference or a view). The pair still runs the write but no longer observes
  it, so a family that wants the observation needs a test the basis does not
  decide.

### Other differences between the two checkers

- `prf1-neg-duplicate-use`, `-duplicate-scaled-use`,
  `-duplicate-named-and-relation`, `-mismatched-coefficient-vector` and
  `-certified-image-after-replacement`: the active checker rejects each at
  PRF-1 for its steps. Before the merge of main the new checker found the
  certificate redundant; it now poses none of them, each writing a step the
  draft retires. t3 removes each source and replaces it with a case whose
  target the basis does not decide.
- `prf1-neg-certificate-redundant-after-l0-exhaustion` and
  `-after-l0-header`: the active checker finds the certificate redundant. The
  new checker poses neither, each writing a step the draft retires. Before
  the merge of main it admitted both, for lack of loop-header facts.
- The fifth run's other moved cases are outside the targets:
  `prf1-neg-redundant-mixed-bound`, which both checkers found redundant
  before the merge, and `fn8-neg-grow-vector-free-after-push`,
  `inv1-pos-scaled-operation-and-mode-proof-names`,
  `mod10-pos-library-module-with-bodies`, `mod6-pos-grow-vector-boundary`,
  the four `msr4-neg-*shift-quotient*` cases,
  `op5-pos-redundant-comparison-not-l0` and `prf1-pos-binder-multiplicity`,
  whose certificates were admitted. Each certificate writes a step the draft
  retires and is not posed. The certificate check stops on
  `inv1-neg-false-target-with-range-fact`'s as unsupported, which was
  admitted.
- `fn8-neg-guard-through-rebound-parameter` and
  `fn8-neg-value-through-holder-of-rebound-parameter` (t3 target reject
  REL-6): the new checker also decides a condition in `probe`. The draft then
  has two rejections in one program, and which one the case cites is a
  question of chapter 13's order, for t3's owner.
- `share2-pos-binding-named-only-in-use-step` and
  `share2-pos-binding-named-only-in-inactive-range-use`:
  - The new checker finds the certificate in the first case's `certify`
    redundant. It found the second's redundant too before the merge of
    main; the certificate check now stops on it as unsupported, so it is not
    posed.
  - Deleting the certificate leaves the atomic binding unused, and the
    active checker then rejects at SHARE-2 (`AtomicBindingUnused`), so these
    cases have no accepting pair.
  - t7 replaces both with one-object forms, which keep a binding named only
    in a `use` step. If their certificates are redundant too, they have the
    same conflict between PRF-1 and SHARE-2, for t7's owner.

## Decided tests no deletion alone repairs

OP-5 gives a condition its basis decides one of two dispositions. It is
`redundant` where deleting the test and the dead branch leaves an admitted form
that does what the program did, and `decided` otherwise. The deletion request
[DIAG-3] carries out the first and lists the second, which a person rewrites
by the rejection's repair. It never writes source. Seven kinds are listed;
in each but the last, `requires x < 8_u64` lets the basis decide `x < 9_u64` true. The
tests are in `compiler/src/driver/tests/redundant_deletion.rs`, and
`the_decided_condition_repairs_are_pinned` checks the repair's words against
the rewritten program.

| The kept branch | Test | Repair |
| --- | --- | --- |
| delivers inside an `if` with no `else` before its last `give`, so the `let` would need an added `else` | `a_kept_branch_that_delivers_before_its_give_is_listed_and_left` | end the branch in one statement that delivers on every path |
| delivers two levels down, in a loop or in an atomic block, before its last `give`, so no form the `let` can take is left | `a_kept_branch_with_no_value_form_is_listed_and_left`, `a_kept_branch_that_delivers_in_a_loop_before_its_give_is_listed_and_left` | the same |
| declares a binding whose release at the branch's end does work, such as a box or a shared handle | `a_kept_branch_whose_block_releases_a_cell_is_listed_and_left` | move the statements out and call `release` where the branch ended |
| starts a call with a binding that no later statement of the branch names, so that the branch's end, or the delivery of a value `if`, joins it | `a_kept_branch_whose_block_joins_a_started_strand_is_listed_and_left`, `a_strand_joined_only_because_the_kept_branch_delivers_is_listed_and_left` | move the statements out and name the binding where the branch ended |
| declares, in its own block, a name that a later statement of the enclosing block declares at any depth, or that the `let` taking its value declares, so that the name would be declared twice where it is visible [TYPE-6] | `a_kept_branch_whose_name_competes_is_listed_and_left`, `of_two_tests_whose_names_compete_one_is_deleted` | rename it throughout the branch |
| (any kept branch) the statement that holds the test joins a call started before it, and with the test deleted no longer does, or does after the kept branch's first statement: only the test or a dead branch names the call's binding or returns, or the kept branch does so in a later statement | `a_test_whose_branches_join_an_earlier_strand_is_listed_and_left`, `a_kept_branch_that_joins_an_earlier_strand_later_is_listed_and_left`, `a_test_inside_the_joining_statement_is_judged_by_what_stays_in_it` | name the binding in front of that statement |
| (any kept branch) the condition calls a function, whose writes, waits and postconditions the deletion would remove; no source of today reaches this, since a postcondition over a `Bool` result is refused at FN-9 before any checker judges it | `a_decided_condition_that_calls_a_function_is_listed_and_left` | bind the call's result in front of the test |

The kinds that delay a release or a join, or lose a call, change what a program does, not only when memory is freed.
In the conformance case `stor3-run-a-handle-is-released-where-its-block-ends`,
`shared_close` receives the object's value when the other handle was held by an
inner block that has ended, and `None` when the enclosing block still holds it.
The strand of `wait3-run-a-bound-spawn-is-joined-where-its-block-ends` holds
such a handle until its join, and `shared_close` in a statement of its own
follows the block. With the block's statements moved out, the join would come
after that statement, at the `match` whose arms return. In
`wait3-run-an-if-that-may-return-joins-an-earlier-strand` the strand starts
before the `if`, whose `return` joins it there, and the same `match` would join
it with the `if` deleted. A join also publishes the callee's postconditions, so
moving it later could take a fact away from the statements between.

A test stays deletable where every started call is joined before the same
statements without it (`a_test_that_moves_no_join_is_deleted`,
`a_join_no_statement_comes_before_is_not_moved`), and the kept branch delivers
nothing before its last statement, and its bindings are released with no work, or are moved
away or released in the branch. It also stays deletable where the branch
returns, and where it is a later link of a chain, whose branch remains a block
(`a_kept_branch_that_delays_no_working_release_loses_its_test`), unless the
chain joins an earlier call only through what the deletion takes away.

Two tests may each join a call while the other stands. Each alone is then
redundant, and deleting one makes the other decided, so a round of the request
deletes one test of the unit's functions that start a call under a binding
(`of_two_tests_that_each_keep_a_join_one_is_deleted`).

Two tests whose branches declare one name are never both deleted in a round:
the first one's name already meets the declaration in the second one's branch,
so the first is decided until that declaration is gone.

A deletion can leave statements unreachable [FN-11]: those after a kept branch
that never completes, and those after an enclosing statement that only the dead
branch let complete, such as a loop its `break` alone left. The test stays
redundant, the request lists the statements and deletes none of them, and the
form is judged admitted with them deleted too
(`every_statement_a_deletion_leaves_unreachable_is_listed`).

A test can be decided for several of these reasons at once. The repair then has
a step for each, in an order that keeps the calls, releases and joins in the
order the program had them
(`the_repair_of_a_test_decided_for_several_reasons_makes_up_for_each`). A call
bound in front of the test can itself move an earlier call's join past it, so
that join is then named first.

## Rerun

#1956 replaced the stand-in by the fact sources and judged the conditions
again: [FORMAL-SOURCES.md](FORMAL-SOURCES.md). The missing-fact disagreements
and the not-posed counts above are those of the stand-in.
