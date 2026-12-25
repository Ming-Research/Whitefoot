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
line. The counts below have the rules of #1972 (last section): the corpus's are of
CI run 51770267986 with main at `f7ebb7c35`, the programs' of run 51759360236 with
main at `8d1aee757`. The rows leave out a corpus judgment repeated for another
instance, so the corpus counts are a little larger.

| | Both grant | Only the active | Only the new |
|---|---:|---:|---:|
| Corpus, pairs | 3,684 | 5 | 393 |
| Corpus, loops | 195 | 2 | 38 |
| Firn, pairs | 6,408 | 2 | 716 |
| Firn, loops | 43 | 0 | 25 |
| Halo, pairs | 3,077 | 0 | 296 |
| Halo, loops | 19 | 0 | 10 |
| Snowghost, pairs | 12,120 | 3 | 1,213 |
| Snowghost, loops | 223 | 0 | 33 |

A run is counted where it is not inside one run of the other checker:

| | Active's runs inside | Active's not inside | New's inside | New's not inside |
|---|---:|---:|---:|---:|
| Corpus | 2,552 | 39 | 2,505 | 341 |
| Firn | 3,935 | 33 | 3,831 | 589 |
| Halo | 1,805 | 10 | 1,752 | 262 |
| Snowghost | 6,960 | 52 | 6,756 | 952 |

## Permissions only the active checker gives

No row is a permission the new checker refutes or excludes without a pair in the
verdict ledger; the corpus test
`no_permission_the_old_checker_grants_is_refused_by_the_new` keeps that.

| Cause | Pairs and loops | Belongs to |
|---|---:|---|
| `needs-the-local-invariant-before`: the second needs the relation the first, a local `invariant`, states | 4 pairs | right to refuse: it is the second's obligation |
| `outer-certificate`: the outer loop's separation rests on the first statement, so the outer loop is overlapped and the pair is not | 1 pair | right to refuse (`nested-layers-share-no-earlier-fact`) |
| `key-set`: references into a map's entries across rounds, and Firn's `run_rename` and `run_copy` | 4 pairs | #1839 |
| `formal-contract`: the fact is a formal contract's, which the new checker's sources do not form | 1 pair | #480 |
| `two-operations`: [PAR-4] of the draft refuses it | 2 loops, corpus | paired in the ledger |

Causes of runs only the active checker gives: `key-set` and `formal-contract` as
above for a pair inside the run;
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
literals of that shape, which it allows eight-fold, and for places accumulated in
one iteration, where the instructions may grow three-fold and the values copied
eight-fold (a read's value names every write before it):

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
| Places accumulated in one iteration (run 51741955630) | 4 | 2,182 | 320 | 450 | 10,992 |
| | 8 | 4,342 | 1,640 | 890 | 37,328 |
| | 16 | 8,662 | 9,208 | 1,770 | 136,080 |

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
nothing else in the corpus or the programs (run 51650556899).

That reading was by value: a use counted where its value was computed from the
value read. It granted loops whose value left through a copy that a call reads by
reference or an inner loop changes, on main for one place too, and refused
`x`, `y`, `x` again and an update under a branch. The checker now follows the read
from use to use instead: into the row that takes it as its old value, that row's
result, the write of the result, and the copies in bindings that end with the
member, each of whose reads is followed. The binding a statement declares itself
outlives it, so in `let seen = match o { Only() => { ... give s; } }` a value `s`
read of a counter leaves the statement, and the statement is not overlapped with
one beside it that updates the counter too; main refuses these as well (run
51723182002). What a later read of the cell gives back is judged at that read. This also grants a counter that one iteration updates twice, or under
a branch: Firn's `item_size` (line 644) and Snowghost's `match_with` (line 663),
and four pairs of Firn where two statements in a row update one counter (run
51718241035). A copy's reads are followed with no regard to order, so an iteration
that reuses one binding for a copy of each of two places is refused; no loop main
grants in the corpus or the programs is lost by it.

`+wrap` at both
subscripts is granted; another row at one, an addend that reads the other cell and
a plain write at one stay refused (run 51656391506).

The draft's verdict on certificates, where it is not the one the draft front end
gave while a function with a certificate kept the active verdict (run
51653637678; no ordinary obligation of these functions fails):

| Program | Before #1972 | Judged by the draft |
|---|---|---|
| `par3-pos-certificate-over-ordered-runs`, `par3-pos-an-inner-invariant-separates-outer-iterations`, `share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object`, `range5-neg-nested-access-outer-element`, `range5-neg-order-changed-old-inverse` | rejected | accepted |
| `par3-neg-each-iteration-rebinds-an-outer-reference` | accepted | rejected, [PAR-3] |
| `share2-pos-binding-named-only-in-inactive-apart-use-one-object` | accepted | rejected, [PRF-1], redundant |
| `08-scatter-slices` of `downstream-gaps` | unsupported | rejected, [PAR-3] |

Each but the last is the target `../spec-redesign/T2-TARGETS.md` or
`T7-TARGETS.md` recorded, and the verdict ledger now holds it. The last separates `g^[r][c]` by row
and column together, which [OWN-7] does not do
(`../shared-reference-targets/README.md`). The same loop holds its certificate
with a condition on the row alone or on the column alone, and over one array at
`8_u64 * r + c`. A certificate also holds for two accesses no two iterations both
make, as `if k == 1_u64 { set out^[0_u64] = k; }` or a range of one value: the
facts of the two are contradictory, and [DER-1] calls the obligation proved. The
same loop without a certificate is still refused, as before #1972: which places
surely meet is found first, in a state no fact source has added to. Asking there too
whether the two are ever both made took the study of Firn, Halo and Snowghost 17
to 21 in a hundred longer than main's on the same machine (run 51716274692). It
granted the loop over a range of one value and still refused the one with the
branch (run 51724213148). Snowghost has three functions with a certificate,
`cascade_level`, `inherit_level` and `inherit_pseudos`, and all hold; Firn and
Halo have none (run 51650556899).

### What was settled, for #757

The owner chose "local" on 2026-12-24. The draft, the new checker and the Lean
model follow it, and the new checker judges every certificate. The rules a writer
of `--par` code needs, all of the draft and none in force before the switch
(#480):

1. A local `invariant` in a statement or an iteration never keeps it from
   overlapping, whatever its proof needs. What it states helps to prove a later
   step safe only where it is proved with nothing an overlapped member before
   gives. So `invariant small: x < 10_u64;` after the call that ensures it costs
   nothing, and `set cells^[x]` that needs it waits for the call.
2. Everything the statement executes must be proved safe without the members
   before it, as before; so must the header invariants of the loops inside it and
   their `apart` certificates.
3. Where only a local `invariant` separates the iterations of an inner loop and
   its proof needs the statement before that loop, the two statements overlap and
   the inner loop's iterations do not.
4. One iteration may add to two places of one array that may be the same cell, by
   one operation, in any order, more than once and under branches. The operations
   must be the same, no addend may read a place so updated, no write may be a plain
   one, and a value read for an update may be used for nothing else, a copy of it
   included.
5. A certificate that does not hold rejects the program. Two accesses are apart
   only where one subscript of their paths alone is proved distinct: "row and
   column are never both equal" proves nothing for `g^[r][c]`. One array at
   `8_u64 * r + c` states the same table with one subscript.
6. A certificate whose steps are not needed is rejected; delete the steps.

Against main at `9b3946593` (run 51718241035) the new checker grants 51 more
pairs and one more loop of the corpus, 14 more pairs and one more loop of Firn, 87
pairs and one loop of Snowghost and none of Halo. The loops are
`overlapping_maps`, `item_size` and `match_with`; four of Firn's pairs update one
counter in a row, and every other pair has a local `invariant` as a member or
inside one. No pair or loop it granted there is lost. The changes are the
same against main at `d044fed1f`, whose derivation tries cases two deep (run
51741955630), at `8d1aee757` (run 51759360236) and, for the corpus, at `f7ebb7c35`
(run 51770267986). Main refuses since `8d1aee757` 15 more
pairs of the corpus, all inside atomic statements with several targets: two
targets may name one object [SHARE-2], so a write through one may reach the other's
state. Two updates by one row through two targets stay granted, for they
accumulate one cell if the objects are one. Neighbouring statements that both
execute are the row "local" of the table above, with four more in Firn and, at
`f7ebb7c35`, 4,244 in the corpus where the active checker has 3,327.

## Reproduce

The corpus rows are printed by
`driver::tests::kernel_corpus::no_permission_the_old_checker_grants_is_refused_by_the_new`
with `--nocapture`, the others by the job `loops` of
`.github/workflows/downstream-compare.yml`. A row's cause is what the printed line
says, except the loops', which were read from the programs.
