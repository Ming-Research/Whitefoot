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
line. The counts below are of CI runs 51569850179 (corpus) and 51569850013 (the
three programs) with main at `434aab346`; the rows leave out a corpus judgment
repeated for another instance, so the corpus counts are a little larger.

| | Both grant | Only the active | Only the new |
|---|---:|---:|---:|
| Corpus, pairs | 3,617 | 45 | 396 |
| Corpus, loops | 192 | 3 | 38 |
| Firn, pairs | 6,399 | 11 | 711 |
| Firn, loops | 43 | 0 | 24 |
| Halo, pairs | 3,077 | 0 | 296 |
| Halo, loops | 19 | 0 | 10 |
| Snowghost, pairs | 12,036 | 87 | 1,210 |
| Snowghost, loops | 223 | 0 | 32 |

A run is counted where it is not inside one run of the other checker:

| | Active's runs inside | Active's not inside | New's inside | New's not inside |
|---|---:|---:|---:|---:|
| Corpus | 2,495 | 78 | 2,468 | 359 |
| Firn | 3,924 | 44 | 3,827 | 592 |
| Halo | 1,805 | 10 | 1,752 | 262 |
| Snowghost | 6,879 | 133 | 6,686 | 1,020 |

## Permissions only the active checker gives

No row is a permission the new checker refutes or excludes without a pair in the
verdict ledger; the corpus test
`no_permission_the_old_checker_grants_is_refused_by_the_new` keeps that.

| Cause | Pairs and loops | Belongs to |
|---|---:|---|
| `later-local-invariant`: the second statement is a local `invariant` whose proof needs what the first gives | 133 pairs | #1972, see below |
| `needs-the-local-invariant-before`: the second needs the relation the first, a local `invariant`, states | 4 pairs | right to refuse: it is the second's obligation |
| `outer-certificate`: the outer loop's separation rests on the first statement, so the outer loop is overlapped and the pair is not | 1 pair | right to refuse (`nested-layers-share-no-earlier-fact`) |
| `key-set`: references into a map's entries across rounds, and Firn's `run_rename` and `run_copy` | 4 pairs | #1839 |
| `formal-contract`: the fact is a formal contract's, which the new checker's sources do not form | 1 pair | #480 |
| `two-operations`: [PAR-4] of the draft refuses it | 2 loops, corpus | paired in the ledger |
| `two-accumulating-paths`: `overlapping_maps` adds to `cells[i]` and to `cells[i + 1]`; the new checker takes each path as a cell of its own | 1 loop, corpus | #1972 |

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
for #1972, before the switch.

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
it has no permission to compare (136 rows).
`active-rests-on-a-statement-further-back` is the reverse of the cause above.

## Work

The derivation's calls of the theory and the literals it is given over the
judgment of the whole corpus, 11,329 functions. Before is main 434aab346 with the
former permission, after is this permission with that main merged, both over one
corpus (runs 51563757788 and 51571184672):

| | Calls before | Calls after | Literals before | Literals after |
|---|---:|---:|---:|---:|
| The kernel's judgment of the functions, permission left out | 418,758 | 418,758 | 9,947,727 | 9,947,727 |
| The permission | 5,193 | 94,006 | 176,696 | 3,670,459 |
| Together | 423,951 | 512,764 | 10,124,423 | 13,618,186 |
| Ratio of the two together | | 1.21 | | 1.35 |
| Asked again by the tests | 27,811 | 143,832 | 750,720 | 5,082,197 |
| Ratio with those | | 1.45 | | 1.72 |

The permission step alone asks 18 times as often as the former one, which ran no
fact source, and hands over 21 times the literals. What is asked again is the second judgment of each function's
permission, which only the tests make, to compare the two, and the questions a
debug build asks again after a shortcut answered them.

What doubling a program's size does (run 51569850179; depth 16 of nested
loops with a crossing pair in each, run 51555655935). Each test of `kernel_permission/alone.rs` that
ends in `_double` or `_doubles` allows five-fold for every column, but for the
literals of that shape, which it allows eight-fold:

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
| Nested, tried one by one | 2 | 1,112 | 644 | 400 | 7,426 |
| | 4 | 2,364 | 1,928 | 796 | 18,938 |
| | 8 | 6,396 | 8,080 | 864 | 8,966 |
| Loops nested in a crossing pair, by depth | 2 | 748 | 200 | 318 | 3,768 |
| | 4 | 1,740 | 432 | 632 | 8,490 |
| | 8 | 4,344 | 1,136 | 1,708 | 32,122 |
| Nested loops with a crossing pair in each, by depth | 2 | 1,506 | 724 | 312 | 4,296 |
| | 4 | 4,554 | 2,648 | 960 | 21,596 |
| | 8 | 15,210 | 9,808 | 3,264 | 126,884 |
| | 16 | 54,762 | 37,376 | 11,904 | 844,212 |
| The same, the innermost pair refused | 1 | 6,078 | 3,318 | 4,954 | 190,560 |
| | 2 | 11,744 | 6,568 | 8,566 | 378,396 |
| | 4 | 25,212 | 14,886 | 15,964 | 888,762 |
| Crossing pairs with no loop between, by depth | 4 | 1,308 | 810 | 434 | 8,294 |
| | 8 | 3,992 | 2,942 | 588 | 10,676 |
| | 16 | 12,616 | 10,950 | 1,708 | 40,852 |
| The same, the innermost pair refused | 4 | 2,460 | 1,496 | 828 | 13,950 |
| | 8 | 9,544 | 7,070 | 1,252 | 15,410 |
| | 16 | 37,558 | 31,540 | 4,542 | 60,694 |

A crossing pair is two statements that are apart but join no run, for the second
conflicts with one before the first.

The instructions, values and calls grow at most 4.9-fold per doubled depth (values
copied for pairs, from depth 4 to 8; 4.4 from 8 to 16), the checks between inner
and outer members included, so they grow about as the square of the depth and not
by a factor for each level. From some depth on the walk asks once for the whole
function whether the facts are contradictory, which is why some literals fall
there.

With a crossing pair in each nested loop the literals grow 5.0, 5.9 and 6.7-fold,
towards eight, the cube of the depth. Each layer is walked with all that is inside
it, and most literals are of questions that read every fact in scope: the bounds
of an operand [OP-18] and whether a loop's header is contradictory (calls counted
by caller, run 51556749893). A single walk of that function in order already
hands over 3.5 times the literals from depth 4 to 8; walking each layer again
multiplies that by about two.

Of the three programs' functions the slowest in this step alone are Firn's and
Halo's `next` (13 to 20 s) and Snowghost's `stack_flow` (6.3 s); Snowghost's
`finish_lines` takes 3.6 s and `lay_out_table` 1.2 s (run 51550840260, a release
build on a hosted machine).

## Reproduce

The corpus rows are printed by
`driver::tests::kernel_corpus::no_permission_the_old_checker_grants_is_refused_by_the_new`
with `--nocapture`, the others by the job `loops` of
`.github/workflows/downstream-compare.yml`. A row's cause is what the printed line
says, except the loops', which were read from the programs.
