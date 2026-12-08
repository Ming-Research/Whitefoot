# Results: redundancy judged on values

Measurements of 2026-12-07, on the work branch of item #475, by temporary
failing tests that printed the judgments and were removed afterwards. The
question and the rejection criterion are in [README.md](README.md).

| What | Commit | Run |
| --- | --- | --- |
| each target's judgments, and every case where the new checker's redundancy verdict differs from the active checker's | `12ae5cfb8` | fast run 47943727889 |
| the pairs: each case of the last section carried out as its repairs direct until nothing redundant is left, then judged by both checkers | `efbf9f001` | fast run 47945686925 |
| the facts that decide each judgment of the last section | `bb18eae09` | fast run 47947473440 |
| the conditions that move when the contradiction is asked before the edges [OP-5] | `47ffe85b9` | fast run 47978323064 |

The first three runs asked for a condition's edges before asking whether its
state is contradictory, so a condition with no edge relation in a
contradictory state was counted not posed. The draft asks for the
contradiction first [OP-5], and the fourth run, with that order, judged every
condition of the corpus both ways: 1 of 3382 moved, the condition of `choose`
in `op5-pos-redundant-uninhabited`, from not posed to admitted. The table
below counts it as admitted.

The corpus test `the_redundancy_judgments_repeat_over_the_corpus` judged
every case twice, and the second judgment equalled the first (fast run
47943727889).

A judgment is posed when the new checker asks the basis [DER-3] about it.
*Redundant* means that the basis decides it. *Admitted* means that it was
posed and the basis decides neither truth or target. *Not posed* means that the
stand-in gives no edge relation for the condition, or that the body is a
concrete instance of a generic declaration.

## Against the targets handed to the redundancy block

| Targets | Cases | Redundant | Admitted | Not posed | Met |
| --- | --- | --- | --- | --- | --- |
| T5's ready line `op5-pos-redundant-explicit-use-needed` (reject OP-5) | 1 | 0 | 1 | 0 | 0 |
| T3's 7 `now-redundant` lines that reject at PRF-1, and t3's `prf1-neg-box-content-field-factor` | 8 | 8 | 0 | 0 | 7 |
| T3's 8 removed `now-redundant` sources (retired spellings) | 8 | 7 | 4 | 0 | 6 |
| their 8 replacements (`*-without-certificate` and the two `*-scaled-invariant-*`), target accept | 8 | 0 | 2 | 0 | 8 |
| T1's five originals of the `*-certificate-deleted` ready lines | 5 | 4 | 14 | 6 | 4 |
| T2's 42 cases with a condition and 3 with a `use` (43 distinct) | 43 | 0 | 100 | 9 | 43 |
| t5's `op5` lines | 20 | 5 | 11 | 10 | 14 |

The counts are judgments, not cases. One case can hold several.

### Each disagreement with its cause

Missing fact sources. The stand-in has no result facts for the `*`, `cvt` or
`iand` rows, and no loop-header invariant facts:

- `op5-pos-redundant-explicit-use-needed` (T5's ready line) and
  `op5-neg-redundant-explicit-use-published` (t5, reject OP-5): `abc <=
  capabc` needs `aa == a * 2` and its siblings from the `*` rows. The stand-in
  also leaves the invariants over `cvt` results unposed. The condition is
  admitted.
- `msr4-pos-shift-quotient-digit-stored-as-byte` (T1): `scaled == 10 *
  remainder` is a `*` row result fact [OP-17]. The certificate is admitted.
- `op5-neg-redundant-origin-transport` (t5, reject OP-5): needs the hull of
  `iand` at constant operands [OP-17, OP-18] and the range reference's constant
  length. The condition is admitted.
- `prf1-pos-active-scaled-header-reference` and
  `prf1-pos-scaled-certificate-after-exhaustion` (T3's removed sources), and
  `inv1-neg-proof-names-redundant-after-l0-header` (t5, reject PRF-1): their
  targets rest on a loop header's invariant. The certificates are admitted.

Not posed:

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

- `op4-pos-paged-page-place` (t5 target run, exit 0): **a wrong decision.**
  - The new checker decides `storage.inner.pages[0_u64].len != 2_u64` true
    after the second `place_back`, from the fact `1_u64 == ‹a computed value›`.
  - The program's run exits 0, so the test is false there, and deleting it as
    decided would make the program exit 3.
  - Cause, a guess the run does not confirm: the state reads `captured^.len`
    as the page's current length. The draft keeps a page reference's captured
    extent [REF-4, the draft's place comparison]. So the edge fact
    `captured^.len == 1` becomes a fact about the page after the call.
  - This is not a missing fact source. It is a fact the state has and the
    program contradicts.
  - The case has no ready line and no pair.
- `op4-pos-segment-place-measure-and-element` (t5 target run, exit 0):
  - The new checker decides `slot + 1_u64 <= ‹a computed value›` true in
    `edit_segment`.
  - T5-TARGETS.md (section 4) says the draft's [REF-4] states no fact that
    gives a borrow's length the segment's, and leaves the case waiting for
    T6's [REF-4] reading.
  - Same cause as above, probably: the state's length of a reference.
- `op4-pos-nested-run-places` and `set2-pos-a-run-element-is-a-replace-target`
  (t5 target run): decided, and both decisions agree with the program's run.
  They are ready lines below.

Both `op4` cases disagree with a #485 target for a reason other than a missing
fact source. The redundancy module asks the basis what the state's facts give.
The wrong fact is the state's value for a reference's length. So this is a
defect of the new checker's state, which the active checker does not share,
and it is reported to the state's owner. It is not a ready line.

## Outside the targets

### Ready lines of class `now-redundant`

[READY-LINES.jsonl](READY-LINES.jsonl) has 29 lines:

- 14 cases that the active checker accepts and the new checker rejects at a
  decided test [OP-5, DER-3], each with its pair
  `tests/conformance/next/cases/<case>-test-deleted.wf`;
- the pending line of T5-TARGETS.md section 4,
  `op5-pos-redundant-comparison-transport`, settled by the draft's OP-5 basis
  (one value per row at equal operands [OP-17]). Its pair is the existing
  `op5-pos-redundant-same-value-test-deleted`, a t5 line.

Each pair is the case with its decided tests deleted as the repair directs,
with the dead branches and the statements left unreachable deleted too. One
round was enough for each, and both checkers accept every pair (fast run
47945686925). The kernel leaves one invariant of the
`type5-pos-measure-named-source-fields` pair unproved, for lack of a fact
source. The pairs were not run. A pair keeps its case's run verdict because
each deleted test is decided the way the case's run takes it, and no deleted
test leads to the exit code. This was read case by case against each
program's exit code, and against the facts that decide each test (fast run
47947473440).

| Case | Decided | Facts that decide it |
| --- | --- | --- |
| `const2-pos-whole-array-copy-patch` | `text[1_u64] != 'Z'_u8` false | the written value |
| `const2-pos-whole-struct-copy` | `duplicate.bytes[1_u64] != 'Z'_u8` false | the written value |
| `ent2-pos-array-length-survives-root-replace` | `restored == 1_u32` true | `before == 1_u32`, carried through the swap |
| `op4-pos-nested-run-places` | `selected^ != 13_u64` false | the written value |
| `own1-pos-explicit-consumers` | `kept == accepted` true | one value |
| `own1-pos-structural-copy-aggregates` | two tests false | `1_u8 ==` the copied element; a written value |
| `prov6-pos-copy-destructuring-nested-array` | two tests false | `original.values[0_u64] == 11_u64`, carried to the copy; a written value |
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
- `op4-pos-nested-run-places`, `ref2-pos-content-write-keeps-validity`,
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
  PRF-1 for its steps, and the new checker finds the certificate redundant.
  t3 removes each source and replaces it with a case whose target the basis
  does not decide, so these agree.
- `prf1-neg-certificate-redundant-after-l0-exhaustion` and
  `-after-l0-header`: the active checker finds the certificate redundant. The
  new checker admits it, for lack of loop-header facts.
- `fn8-neg-guard-through-rebound-parameter` and
  `fn8-neg-value-through-holder-of-rebound-parameter` (t3 target reject
  REL-6): the new checker also decides a condition in `probe`. The draft then
  has two rejections in one program, and which one the case cites is a
  question of chapter 13's order, for t3's owner.
- `share2-pos-binding-named-only-in-use-step` and
  `share2-pos-binding-named-only-in-inactive-range-use`:
  - The new checker finds the certificate in `certify` redundant.
  - Deleting it leaves the atomic binding unused, and the active checker then
    rejects at SHARE-2 (`AtomicBindingUnused`), so these cases have no
    accepting pair.
  - t7 replaces both with one-object forms, which keep a binding named only
    in a `use` step. If their certificates are redundant too, they have the
    same conflict between PRF-1 and SHARE-2, for t7's owner.

## Value `if`s the draft's deletion does not settle

The deletion request met two shapes of a decided value `if` that the draft's
OP-5 repair and DIAG-3 do not settle. In both, `requires x < 8_u64` lets the
basis decide `x < 9_u64` true.

No deletion leaves a value form (test
`a_kept_branch_with_no_value_form_is_listed_and_left`):

```
let selected = if x < 9_u64 {
  if y < 4_u64 {
    if y < 2_u64 {
      give 1_u64;
    }
  }
  give 2_u64;
} else {
  give 3_u64;
}
```

- The kept branch delivers on every path [GIVE-1]. A binding's initializer
  is a value `if` or a value `match` [GRAM-7], and a value `if` has an `else`
  [GRAM-4]. The kept statements start with an `if` with no `else` whose
  branch can continue, so deleting the test and the dead branch leaves no
  value form. A form that keeps the delivery, as OP-5's repair requires,
  needs source the input does not hold: an `else` with a delivery of its own.
- A delivery through a `loop` or an `atomic` block has the same problem.
- The request leaves the test in place and lists it. It ends when only such
  tests are left, so the OP-5 rejection remains. DIAG-3 says the request
  repeats until no redundant rejection remains.
- None of the forms the repair's words name fits this branch, so the
  rejection does not lead the writer to an accepted form.

A deletion that adds source (test
`a_kept_branch_whose_if_delivers_before_its_give_takes_it_as_its_else`):

```
let selected = if x < 9_u64 {
  if y < 4_u64 {
    give 1_u64;
  }
  give 2_u64;
} else {
  give 3_u64;
}
```

- The request writes `let selected = if y < 4_u64 { give 1_u64; } else {
  give 2_u64; }`. That adds `else` and its braces. DIAG-3 says each round
  deletes source and adds none.
- The request still ends: each round that changes a source deletes a test, a
  certificate or a row entry and adds none of these.

Both are the request's provisional reading, in library code only the tests
reach, and neither is settled language behaviour. The draft has to say which
decided value `if`s a deletion alone repairs, what the rejection and its
repair are for the others, and how DIAG-3's stop rule and "adds none" read
for them.

## Rerun

#471's fact sources replace the stand-in. Until they do, the missing-fact
disagreements above stand, and so do the not-posed counts. The rerun is the
same corpus test with `WHITEFOOT_REDUNDANCY_RECORD` set. It should include
both `op4` cases of the previous section once the state reads a reference's
length as [REF-4] states.
