# Overlapped members judged alone: where the two checkers' permissions differ

Question (#1945): when the new checker judges each overlapped statement and
iteration in a state with the function's facts and without what the members
before it establish, which permissions differ from the active checker's, why,
and how much work does the judgment take?

The code is `compiler/src/semantic/kernel/permission/`; its module comments say
how a member is judged, and decision `members-are-derived-again-alone` why.
Compiled code still uses the active checker's permissions (#480 switches).

[`differences.tsv`](differences.tsv) has one row for each pair of adjacent
statements, run of them and counted loop on which the checkers differ: the
program (a corpus case, or `firn`, `halo`, `snowghost` at the commits
`.github/measure-programs.pin` names), its file where it has several, the
function, the difference, the line of each statement (of a run, its first) and
the cause. Rows equal in all of these are other instances or other places on one
line. The counts below are of CI runs 51530611400 (corpus) and 51530611394 (the
three programs) with main at `7070feb7b`; the rows leave out a corpus judgment
repeated for another instance, so the corpus counts are a little larger.

| | Both grant | Only the active | Only the new |
|---|---:|---:|---:|
| Corpus, pairs | 3,617 | 45 | 385 |
| Corpus, loops | 187 | 8 | 34 |
| Firn, pairs | 6,399 | 11 | 711 |
| Firn, loops | 43 | 0 | 24 |
| Halo, pairs | 3,077 | 0 | 296 |
| Halo, loops | 19 | 0 | 10 |
| Snowghost, pairs | 12,036 | 87 | 1,210 |
| Snowghost, loops | 218 | 5 | 30 |

A run is counted where it is not inside one run of the other checker:

| | Active's runs inside | Active's not inside | New's inside | New's not inside |
|---|---:|---:|---:|---:|
| Corpus | 2,500 | 73 | 2,472 | 348 |
| Firn | 3,924 | 44 | 3,827 | 592 |
| Halo | 1,805 | 10 | 1,752 | 262 |
| Snowghost | 6,879 | 133 | 6,686 | 1,020 |

## Permissions only the active checker gives

No row is a permission the new checker refutes or excludes without a pair in the
verdict ledger; the corpus test
`no_permission_the_old_checker_grants_is_refused_by_the_new` keeps that.

| Cause | Pairs and loops | Belongs to |
|---|---:|---|
| `later-local-invariant`: the second statement is a local `invariant` whose proof needs what the first gives | 133 pairs | the draft's [PAR-1], see below |
| `needs-the-local-invariant-before`: the second needs the relation the first, a local `invariant`, states | 4 pairs | right to refuse: it is the second's obligation |
| `outer-certificate`: the outer loop's separation rests on the first statement, so the outer loop is overlapped and the pair is not | 1 pair | right to refuse (`nested-layers-share-no-earlier-fact`) |
| `key-set`: references into a map's entries across rounds, and Firn's `run_rename` and `run_copy` | 4 pairs | #1839 |
| `formal-contract`: the fact is a formal contract's, which the new checker's sources do not form | 1 pair | #480 |
| `accumulated-through-a-length-read`: the called function also reads the length of what it accumulates into | 5 loops, Snowghost | #1800, checked in #1845 |
| `accumulated-through-a-call-that-reads`, `two-operations`: [PAR-4] of the draft refuses it | 6 loops, corpus | paired in the ledger |
| `two-accumulating-paths`: `overlapping_maps` adds to `cells[i]` and to `cells[i + 1]`; the new checker takes each path as a cell of its own | 1 loop, corpus | no item yet |
| `runtime-multiples`: rows `i * width` apart, `width` a parameter; no step of the derivation multiplies two unknowns, and `apart` takes no multiplied step yet | 1 loop, corpus | #1839 |

The active checker judges a pair with the proofs erased, so a local `invariant`
has nothing to refuse. The draft's [PAR-1] counts what each member owes, and an
`invariant` owes its proof. Such a statement runs no instruction. In

```
let end = start + width;
invariant bounded: end <= cells {
  use width times (i + 1_u64 <= 3_u64);
}
let row = &values.inner[start..end];
```

both pairs are refused, and the run is cut in two. The new checker follows the
draft; whether the draft should pass over a statement that has no execution is
for #480, before the switch.

Causes of runs only the active checker gives: `later-local-invariant`,
`key-set` and `formal-contract` as above for a pair inside the run;
`rests-on-a-statement-further-back`, each adjacent pair is granted and a later
statement needs a fact of one before those; `other-run-begins-earlier`, runs are
formed greedily, and the new checker's begins earlier and ends elsewhere.

## Permissions only the new checker gives

The cause is the active checker's own denial, after `active:`.

| Denial | What the new checker has instead |
|---|---|
| `UnclassifiedForm`, `BodyForm` | it judges a statement of any form by its instructions |
| `Footprint`, `UnresolvedFootprint` | it compares the places accessed and not the declared footprints |
| `RestsOnFirst`, `RestsOnAnotherIteration` | it derives the member again without the fact the active proof used, and finds another proof |
| `SeparatesOuterIterations` | another inner layer than the active checker's gives way to the outer loop |
| `IndexedReduction`, `NotAReduction`, `SharedWrite`, `AccumulatorRead`, `ManyAccumulators` | an iteration's branch conditions, and accumulation as [PAR-4] reads it |

`active-rejects-the-program` marks loops of cases the active checker rejects, so
it has no permission to compare (135 rows).
`active-rests-on-a-statement-further-back` is the reverse of the cause above.

## Work

The derivation's calls of the theory and the literals it is given, over the
judgment of the whole corpus:

| | Theory calls | Literals |
|---|---:|---:|
| Before (run 51517958919) | 422,826 | 10,187,887 |
| After (run 51525304727) | 572,422 | 15,110,869 |
| Ratio | 1.35 | 1.48 |

Both were counted before a statement or iteration that holds an unguarded `atomic`
was excluded, as [SHARE-2] asks; that only takes work away.

What doubling a program's size does (run 51530611400). Each test of
`kernel_permission/alone.rs` that ends in `_double` or `_doubles` allows
five-fold for every column:

| Shape | Size | Instructions walked | Values copied | Theory calls | Literals |
|---|---:|---:|---:|---:|---:|
| Adjacent statements | 4 | 224 | 4 | 302 | 2,290 |
| | 8 | 440 | 4 | 674 | 7,398 |
| | 16 | 872 | 4 | 1,514 | 26,158 |
| Loops with header invariants side by side | 4 | 630 | 276 | 296 | 3,700 |
| | 8 | 1,254 | 1,004 | 592 | 10,760 |
| | 16 | 2,502 | 3,804 | 1,184 | 34,960 |
| The same, tried one by one | 4 | 1,310 | 926 | 598 | 10,678 |
| | 8 | 3,078 | 2,966 | 1,382 | 26,678 |
| | 16 | 8,342 | 10,502 | 3,718 | 77,110 |
| Pairs, by nesting depth | 4 | 548 | 158 | 172 | 2,796 |
| | 8 | 1,890 | 778 | 248 | 2,732 |
| | 16 | 6,114 | 3,458 | 760 | 9,852 |
| Loops, by nesting depth | 2 | 342 | 136 | 134 | 1,584 |
| | 4 | 1,220 | 536 | 396 | 5,646 |
| | 8 | 3,764 | 2,056 | 1,188 | 25,054 |
| Nested, tried one by one | 2 | 1,032 | 604 | 362 | 6,698 |
| | 4 | 2,248 | 1,868 | 746 | 17,794 |
| | 8 | 6,208 | 7,980 | 830 | 8,374 |

A doubled depth multiplies the work by at most 4.9 (values copied for pairs, from
depth 4 to 8; 4.4 from 8 to 16), the checks between inner and outer members
included, so it grows about as the square of the depth and not by a factor for
each level. From some depth on the walk asks once for the whole
function whether the facts are contradictory, which is why literals fall there.

## Reproduce

The corpus rows are printed by
`driver::tests::kernel_corpus::no_permission_the_old_checker_grants_is_refused_by_the_new`
with `--nocapture`, the others by the job `loops` of
`.github/workflows/downstream-compare.yml`. A row's cause is what the printed line
says, except the loops', which were read from the programs, and #1800's, which
`../downstream-gaps/README.md` measured.
