# Branch conditions judged on the formal fact sources

Item #1956. The rerun [RESULTS.md](RESULTS.md) asks for: every branch
condition [OP-5] judged by the basis [DER-3] on the facts of
`kernel/sources`, at the end of the condition's block and before its edges'
facts, beside the active checker's answer. The trial judged after the walk,
in the compiler's tests, and changed no verdict. Its code is in commit
0b521ff3a and was then removed.

Method: the condition's value gives the relation of its true edge [STATE-2];
the condition is decided true where the basis finds that relation's negation
contradictory with the facts, else false where it finds the relation itself
contradictory, and admitted where the basis finds the facts contradictory.
A concrete instance of a generic body is not judged [FN-2].

## Counts

Run 51518430451, commit 0b521ff3a. "Unanswered" is a condition for which the
recording paired no answer of the active checker with the function; the
recording pairs them by function name alone, which is a guess at the cause.

| Set | Both admit | Both decide | Only the new decides | Only the active decides | Active unanswered: new admits / decides |
| --- | --- | --- | --- | --- | --- |
| `tests/conformance/cases` | 3645 | 17 | 140 | 1 | 61 / 0 |
| `tests/conformance/next/cases` | 1413 | 1 | 9 | 0 | 11 / 0 |
| `tests/programs` | 2929 | 0 | 8 | 0 | 88 / 0 |
| Firn | 8108 | 0 | 2 | 0 | 1214 / 0 |
| Halo | 4746 | 0 | 0 | 0 | 489 / 0 |
| Snowghost | 9399 | 0 | 4 | 0 | 457 / 5 |

The downstream programs are at the commits `.github/measure-programs.pin`
names. [FORMAL-SOURCES.tsv](FORMAL-SOURCES.tsv) lists each condition on
which the two differ, and those of a contradictory state.

## Why they differ

- Only the new checker decides: the state keeps the value a write, a copy, a
  constant's element, a window operation or an arithmetic row gives, and the
  basis reads it. The active checker keeps no such fact.
- Only the active one decides, `op10-neg-place-back-full-window`: the test
  follows a call whose requirement is refuted. The state is contradictory
  there, and OP-5 admits the test. The case rejects at the call either way.

## Three faults the trial showed

1. **The page count was taken for the length.** After a `place_back` on a
   `Paged` window the state gave `pages.len` the value `len + 1`. The draft's
   check accepted a false requirement `2 <= p^.pages.len` (run 51516755448,
   commit f685b1a72) and rejected it once the count got a value of its own
   (run 51516761001, commit 1b03a6a88). It also decided the test of
   `pages.len` in `op4-pos-paged-page-place` wrongly and made the rest of
   that function contradictory. It is another wrong decision than the one
   RESULTS.md records of that case, on `pages[0_u64].len`, which the trial
   no longer showed. Item #1800 corrects this fault, with the facts the draft
   gives of a page count; the trial's own change is not kept.
2. **A domain query over constants had no value in the basis.** OP-17 gives
   it one; `op5-neg-redundant-refuted-domain-guard` was admitted and is now
   decided false.
3. **The basis split cases.** It wrote a relation's negation as every way it
   can hold and asked each. DER-3 allows no case split. Two runs on Firn
   ended when the runner's memory was exhausted (51515338919 and
   51516758077, 15.9 of 16 GB used in the second); with one set of literals
   and no split Firn finished (51518430451). 23 conditions of the corpus were
   decided only by such a split; the active checker admits all 23.
   They are in four cases: `op16-pos-struct-enum-array-run`,
   `const2-pos-whole-value-operands`, `x-nominal-bool-ops-run` and
   `ent3-neg-bool-origin-band-member-written`. Halo and Snowghost have none
   (runs 51515338919 and 51516758077, which split); Firn did not finish with
   the split, so it has no count.

With the three changes, the trial's own for the first, the 1114 tests of the new checker and the draft's
rules pass, and all 3017 entries of the verdict ledger reach their targets
(run 51518430451).

## What this changes in the ledger

The ledger's conditions are still answered by the active checker. Once the
new judgment answers them, 44 entries whose target is accept or run hold a
condition the basis decides; 11 of these have a ready line in
[READY-LINES.jsonl](READY-LINES.jsonl).

## A combination whose parts are all known

With no split, the basis admits a combination that the active checker
rejects as decided. Run 51523717048, commit 5de823bc0, judged six programs
under both:

| Condition | What is known | Active checker | New basis |
| --- | --- | --- | --- |
| `band(p, q)` | `p` and `q` true | decided true | admits |
| `band(a, b)`, `a` and `b` comparisons | requirements that give both | decided true | admits |
| `bor(p, q)` | `p` and `q` false | decided false | admits |
| `band(p, q)` | inside `if band(p, q)` | decided true | admits |
| `both`, bound to `band(p, q)` | inside `if both` | decided true | admits |
| `band(p, q)` | `p` false | decided false | decided false |

None of the first five forms showed among the conditions the comparison
above paired, where the active checker decides one condition the new one
admits, and that one for a contradictory state.
