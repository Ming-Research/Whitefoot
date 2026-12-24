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
line. The counts below are of CI runs 51589615590 (corpus) and 51589615683 (the
three programs) with main at `36f5d16e3`; the rows leave out a corpus judgment
repeated for another instance, so the corpus counts are a little larger.

| | Both grant | Only the active | Only the new |
|---|---:|---:|---:|
| Corpus, pairs | 3,629 | 45 | 396 |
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
| Corpus | 2,500 | 78 | 2,473 | 359 |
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
draft; what passing over a proof would give is under "Proofs that run nothing"
below.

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
judgment of the whole corpus, 11,366 functions. Before is main 36f5d16e3 with the
former permission, after is this permission with that main merged, both over one
corpus (runs 51589614703 and 51589615413):

| | Calls before | Calls after | Literals before | Literals after |
|---|---:|---:|---:|---:|
| The kernel's judgment of the functions, permission left out | 414,162 | 414,162 | 9,071,850 | 9,071,850 |
| The permission | 5,123 | 91,364 | 171,550 | 3,261,277 |
| Together | 419,285 | 505,526 | 9,243,400 | 12,333,127 |
| Ratio of the two together | | 1.21 | | 1.33 |
| Asked again by the tests | 27,849 | 141,258 | 745,740 | 4,670,091 |
| Ratio with those | | 1.45 | | 1.70 |

The permission step alone asks 18 times as often as the former one, which ran no
fact source, and hands over 19 times the literals. What is asked again is the second judgment of each function's
permission, which only the tests make, to compare the two, and the questions a
debug build asks again after a shortcut answered them.

What doubling a program's size does (run 51589615590; depth 16 of nested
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
| Loops, by nesting depth | 2 | 342 | 128 | 134 | 1,584 |
| | 4 | 1,220 | 482 | 396 | 5,646 |
| | 8 | 3,764 | 1,790 | 1,188 | 25,054 |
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

## Proofs that run nothing, two additions to one array, and certificates

Question (#1972): what does each way of treating a proof in an overlapped
member give and withhold; is `overlapping_maps` within [PAR-4]; and what do the
draft's rules say of each `apart` certificate? A prototype on main at
`5141c8370` answered, switched by an environment variable; it is not in the
tree. Commits `f157b8fc1`, `d9181be3a` and `0e87c1a01` hold it.

An adjacency is two neighbouring statements that both execute, taken in one run:
what an overlap can use. The options:

- **now**: every proof in a member is an obligation of the member.
- **local**: a local `invariant`, at any depth of the member, is none. Its
  relation is a fact of the member only where it is derived with no fact a member
  before establishes.
- **local, kept**: the same, and a later member may use a relation derived so.
- **all**: also the header invariants and certificates of the loops inside.

| | Corpus | Firn | Halo | Snowghost |
|---|---:|---:|---:|---:|
| Pairs only the active checker grants: now | 45 | 11 | 0 | 87 |
| local | 5 | 2 | 0 | 3 |
| local, kept | 5 | 2 | 0 | 1 |
| all | 5 | 2 | 0 | 3 |
| Adjacencies: the active checker | 3,312 | 6,092 | 2,936 | 10,845 |
| now | 4,249 | 6,737 | 3,214 | 11,905 |
| local | 4,255 | 6,739 | 3,214 | 11,913 |
| local, kept | 4,255 | 6,739 | 3,214 | 11,913 |
| all | 4,262 | 6,739 | 3,214 | 11,915 |
| Loops granted, under every option | 291 | 67 | 29 | 255 |

Runs 51650556899 (now, local, kept) and 51653637678 (now, all). Almost every pair
"local" adds is a statement and the proof after it, which gives an
implementation nothing to overlap.

Small programs (run 51656391506; `below` ensures `x < 10_u64` and may never
return) under "local":

| After `let one = below(value: x);` | now | local |
|---|---|---|
| `invariant small: x < 10_u64;` | refused | granted |
| a branch with that invariant and a write that does not need it | refused | granted |
| a branch with that invariant and `set cells^[x]`, whose bound needs it | refused | refused, for the subscript |
| the same, `x < 10_u64` also required by the function | granted | granted |
| a loop whose `apart` certificate needs the invariant | refused | refused, for the certificate |
| a loop without a certificate, apart only by the invariant | pair refused, loop granted | pair granted, loop not |

In the last row the two permissions cannot be taken together, and the choice
between them changes; no loop of the corpus or the three programs is affected.

`overlapping_maps` is within [PAR-4]: a cell is a place, so where the two
subscripts are equal the value of the first addition reaches the second only as
its old value, by the same row, and where they differ it does not reach it. The
checker took each path as a cell of its own and refused the read. Reading back
through the other path's write where the row is one grants this loop and changes
nothing else in the corpus or the programs (run 51650556899). `+wrap` at both
subscripts is granted; another row at one, an addend that reads the other cell and
a plain write at one stay refused (run 51656391506).

The draft's verdict on certificates, where it is not the one the draft front end
gives while a function with a certificate keeps the active verdict (run
51653637678; no ordinary obligation of these functions fails):

| Program | Now | Judged by the draft |
|---|---|---|
| `par3-pos-certificate-over-ordered-runs`, `par3-pos-an-inner-invariant-separates-outer-iterations`, `share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object`, `range5-neg-nested-access-outer-element`, `range5-neg-order-changed-old-inverse` | rejected | accepted |
| `par3-neg-each-iteration-rebinds-an-outer-reference` | accepted | rejected, [PAR-3] |
| `share2-pos-binding-named-only-in-inactive-apart-use-one-object` | accepted | rejected, [PRF-1], redundant |
| `08-scatter-slices` of `downstream-gaps` | unsupported | rejected, [PAR-3] |

Each is the target a ready line of `../spec-redesign/T2-TARGETS.md` or
`T7-TARGETS.md` records, but the last. That program separates `g^[r][c]` by row
and column together, which [OWN-7] does not do
(`../shared-reference-targets/README.md`). The same loop holds its certificate
with a condition on the row alone or on the column alone, and over one array at
`8_u64 * r + c`. Snowghost has three functions with a certificate,
`cascade_level`, `inherit_level` and `inherit_pseudos`, and all hold; Firn and
Halo have none (run 51650556899).

## Reproduce

The corpus rows are printed by
`driver::tests::kernel_corpus::no_permission_the_old_checker_grants_is_refused_by_the_new`
with `--nocapture`, the others by the job `loops` of
`.github/workflows/downstream-compare.yml`. A row's cause is what the printed line
says, except the loops', which were read from the programs.
