# Shared reference targets

After a join a reference may name several places. Listing each full path gives
2^n paths for n levels of a two-way choice. The question: which
judgments can walk one shared graph of places instead, with the same answers,
and what still grows when they do?

Rejection criterion for the graph: one difference from the lists on any
judgment, or a walk whose work is not polynomial in the graph.

The new checker's permission, its access lists and the writes it finds in a
loop now walk such a graph (`compiler/src/semantic/place_graph.rs`), one
position at a time. The structural checker walks
the same graph since #1765: reference validity, effect rows, call overlap,
exchange, window bounds, the regions of atomic statements and the key sets a
reference to map entries follows.

## What grew with the lists (counts)

Counters in a scratch build of the compiler, on a descent of n two-way
choices through nested structs. Runs 51121283921 (commit `86910d3e2`) and
51159223426 (commit `f697657cd`); the counters are not on main.

| Part | n=3 | n=4 | n=5 | n=6 | n=7 | per level |
| --- | --- | --- | --- | --- | --- | --- |
| Structural checker, path pairs compared at joins | 108 | 410 | 1608 | 6390 | 25508 | 4 times |
| New permission, path pairs of two subscripted statements left to the derivation under conditions at several positions | 64 | 352 | 1664 | 7296 | 30720 | 4.2 to 5.5 times |

The probe judged the permission twice, so its row holds twice one judgment's
pairs. One reference written and read back also makes the new checker's state
visit about 2 * 4^n nodes while it folds the write over the read's places
(32,895 at n=7).

## The graph gives the lists' answers (model)

`model.py` keeps places as shared nodes, a root, one step below a node, or a
union, and walks pairs of nodes, each pair once. It takes about 3 s.

- 40,000 random pairs, four judgments (overlap; surely one place; one a proper
  prefix of the other [REF-2]; an exchange that is not safe [OP-11]): 0
  differences from the lists.
- The comparison can fail: a walk without a join's last arm differs in 6,875
  pairs, one without path depths in 9,186.
- 32 levels: 97 nodes and 4,229 pairs walked for fields, 193 and 8,321 for
  subscripts. The lists would hold 4^32 pairs.

The walk judges each position on its own. That is how [OWN-7] of the draft,
`stepJudge` in `proof/Whitefoot/Places.lean` and the structural checker judge.
The new permission did not when this was measured: it put the conditions of
every position of two paths into one problem. Over the corpus (9,270 functions of the conformance cases,
the standard library and the programs) no pair of paths was separated only by
several positions together.

A natural program is, though. The pairs (row, column) are distinct as pairs,
and a certificate step says so (run 51165293863, commit `9d0f33905`):

```wf
fn scatter_cells(row: &[u64], col: &[u64], g: &Array<Array<u64, 8>, 8>) -> result: unit reads(row), reads(col), writes(g) contract {
  requires col^.len == row^.len;
  requires forall rows(k in 0_u64..row^.len): row^[k] < 8_u64;
  requires forall cols(k in 0_u64..col^.len): col^[k] < 8_u64;
  requires forall distinct(p in 0_u64..row^.len, q in 0_u64..row^.len) when row^[p] == row^[q], col^[p] == col^[q]: p == q;
} {
  let count = row^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
      use distinct(i, j);
    }
  ) {
    let r = row^[k];
    let c = col^[k];
    set g^[r][c] = k;
  }
  return unit;
}
```

| Condition of `distinct` | Active checker | New checker, positions together (`9d0f33905`) | New checker, position by position [OWN-7] |
| --- | --- | --- | --- |
| both equal, as above | rejects | holds | rejects |
| the rows equal | accepts | holds | holds |
| the columns equal | rejects | holds | holds |

The last column is what the test
`a_certificate_separates_by_one_position_and_not_by_two_together` holds the
new checker to. Judging the positions together
is sound for one pair of paths, so a later draft could admit the first program;
over the shared graph it asks about whole paths, which is what the graph avoids
listing.

For a loop without a holding `apart` and for adjacent statements, the
permission compares accesses in a state that holds neither a function's
`requires` nor a branch's condition: two writes inside `if a != c`
to `g^[a][b]` and `g^[c][d]` stay open (run 51163404739).

## Values read through such a reference

Before the new checker read back what was written, time from the parsed
function to the answer for one goal, run 51159223426, in ms. "Same arm" is a
prototype: the write is decided by the arm the read has already taken.

| Goal | n=3 | n=4 | n=5 | n=8 | n=9 | n=10 |
| --- | --- | --- | --- | --- | --- | --- |
| read, then a fact the read does not give (open) | 23 | 27 | 32 | 386 | 1485 | 6466 |
| write 5 and read back 5 (proved) | 127 | 1751 | 30885 | - | - | - |
| the same, same arm (proved) | 36 | 38 | 41 | 98 | 221 | 710 |
| write through one, read through another (open) | 121 | 1315 | 17311 | - | - | - |
| the same, same arm (open) | 138 | 1456 | 19605 | - | - | - |

`-`: not reached in the job's 420 s, build included.

- A read has one old value per place, so 2^n values (2,102 at n=10). The
  draft's derivation opens every definition [DER-1] and holds at most 4,096
  atoms [DER-2], so from about n=11 such a goal is over that ceiling, in the
  draft and in the new checker alike. The graph cannot change that.
- Reading through the reference just written needs none of those old values:
  the written value is the answer at every place.
- The new checker now does that, and asks a write only for the arms that may
  meet the place read. Its counted work (parts of places resolved, values
  formed and pairs compared) no longer multiplies with the levels: now
  in run 51220680257, before in run 51204683742 on main at 87badabee6; `-`: the
  test stopped at the size before.

  | Work of | n=4 | n=6 | n=8 |
  | --- | --- | --- | --- |
  | write and read back, before | 1461 | 21279 | - |
  | write and read back, now | 43 | 59 | 75 |
  | write, then one fixed place, before | 110 | 362 | - |
  | write, then one fixed place, now | 132 | 226 | 344 |

- Where each choice is made in a branch that also writes the same root, what
  was written is found arm by arm, one part for each place the reference may
  name. The parts are counted as they are found and the work stops at the same
  ceiling. With it lowered to 8, such a read took 317, 385 and 453 at n=4, 6
  and 8 (run 51273213654), and 318, 1282 and 5462 before the parts were
  counted (run 51273213814).
- Any other read still takes one value per place, and stops once it names more
  than the 4,096 atoms of a problem. With the ceiling lowered to 32, writing
  through one descent and reading through another took 134 and 174 at n=6 and
  n=8 with fields, and 146 and 190 with subscripts (run
  51220680257).
- Below the ceiling, the open goals' time is the derivation's own. The one
  that reads through another reference grows about 13 times per level in the
  search over cases, which the bounded case analysis (#1749) replaces.

## Where the active checker's time went

`whitefootc --check` in seconds, run 51187935386, commit `29f0e10eb`. "Hash" is
a probe that keeps the paths of a join and the published origins apart by a
hash set instead of comparing pairs. The shapes, each a descent of n two-way
choices from a reference parameter: *fields* takes one of two fields per level
and writes; *write* takes one of two subscripts; *call* passes two such
references to a function that writes both; *keep* calls a function that writes a
row beside the reference, then writes through it.

| Shape | n=8 | n=9 | n=10 | n=11 | n=11 with hash |
| --- | --- | --- | --- | --- | --- |
| fields | 0.028 | 0.069 | 0.252 | 1.338 | 1.332 |
| write | 0.233 | 0.956 | 4.201 | 18.372 | 18.216 |
| call | 2.080 | 9.375 | 43.924 | over 60 | over 60 |
| keep | 0.272 | 1.109 | 4.863 | 21.156 | 21.289 |

The comparison at joins is therefore not what makes the time grow, although
its count grows 4-fold too. A profile of the same run (share of samples,
callees included) shows what does:

| Part | fields n=11 | write n=10 | call n=7 | keep n=9 |
| --- | --- | --- | --- | --- |
| Invalidation after a write (`invalidate_references_with_separation`), nearly all of it `supersede_reference_offsets`, once per written path | 36% | 65% | 26% | 57% |
| The effect set (`EffectSet::add_path`), compared and sorted at each path | 48% | under 4% | under 4% | under 4% |
| Comparing a call's effects (`check_call_pairwise_disjointness`) | - | - | 24% | under 4% |
| The function analysis of the active proof engine, which the switch to the new checker deletes | under 4% | 29% | 38% | 33% |

The last row lists the paths for itself, so while it decides verdicts the
whole check of *write*, *call* and *keep* keeps growing 4-fold per level from
that part alone.

## After the structural checker walks the graph

`whitefootc --check` in seconds, both compilers in one job, one run each, run
51226520105: "before" is main at `478f502e5`, "after" is
`1b4b242b4`.

| Shape | | n=8 | n=9 | n=10 | n=11 |
| --- | --- | --- | --- | --- | --- |
| fields | before | 0.040 | 0.098 | 0.338 | 1.291 |
| | after | 0.027 | 0.037 | 0.046 | 0.073 |
| write | before | 0.323 | 1.333 | 5.976 | 25.522 |
| | after | 0.117 | 0.383 | 1.541 | 6.304 |
| call | before | 3.045 | 13.127 | 58.794 | over 60 |
| | after | 2.656 | 11.042 | 48.167 | over 60 |
| keep | before | 0.380 | 1.636 | 6.796 | 29.673 |
| | after | 0.177 | 0.572 | 2.250 | 9.390 |

*fields* now grows 1.3 to 1.6 times per level, against 2.5 to 3.8 times. The
subscript shapes still grow about 4 times per level. *call* takes 82% to 87% of
the time before, the least gain: at 8 levels it
leaves 131,072 questions to the active flow in the two passes of a check, one
for each pair of paths.

Where paths are still listed:

- Under the active rules, the structural checker lists them for a loop header's
  description of a rebound reference; under the draft's rules it lists one for
  each root. It also lists them for the effect row a rejection suggests, at most
  64 paths of joined references. A rejection that names one place finds it by a
  walk of the graph.
- `check/separations.rs` lists the open pairs of paths, one question each, for
  the active flow, and goes with it.
- The active flow takes the paths each function writes and the places of each
  reference holder as lists, and lowering lists the places of a chunked loop.

The tests in `compiler/src/semantic/tests/shared_references.rs` hold the rest
to the levels: pairs of nodes compared, at 4, 6 and 8 levels, are 161, 265 and
401 for *fields*, 581, 1,077 and 1,733 for *write*, 1,327, 2,407 and 3,807 for
*call*, and 861, 1,525 and 2,381 for *keep*. A refused write through a joined
reference takes 185, 345 and 553 steps of a walk to find its place, where the
checker listed 32 paths at 4 levels (runs 51232761109 and 51232759015).

## What still grows with the paths

Measured for #1775 before its change, on the compiler of `19b7abfbe`, with generated programs of a
growing number of levels or definitions, one run each on hosted runners (runs
51317467003, 51318578760 and 51320950501; the programs are in
`.github/tmp-growth.py` of commits `8554491e8` and `fc7fc4373`).

| Place | Size | Measured |
|---|---|---|
| Value formed after structs are copied by value in branches, new checker | 4, 6, 8, 10, 12, 14, 16 levels | 103, 475, 1,999, 8,131, 32,695, 130,987, 524,191 units of work |
| Text of an EFF-2 rejection of a row `pure` | 4, 6, 8, 10, 11 levels | 1,545, 5,721, 24,729, 109,978, 231,834 bytes; the check takes 0.8 s at 10 and 3.25 s at 11 |
| Comparison of an interface function with its definition, `define d1 = m^[d0][d0];` and so on | 10, 15, 18, 20 definitions | 0.024, 0.175, 1.24, 4.8 s; 20, 144, 999, 3,900 MB |
| Check of an accepted contract, `define d1 = d0 +wrap d0;` and so on | 12, 16, 18, 20 definitions | 0.06, 0.49, 1.87, 7.6 s; 32, 127, 441, 1,694 MB |
| Paths lowering lists for a split loop that writes through a joined reference | 1, 2, 4, 5, 6 levels | 2, 4, 16, 32, 64 |

- The copied value's work does not grow so where the copied parts are equal
  constants: 40, 60 and 80 units at 4, 6 and 8 levels.
- At 14 and 16 levels a trial that counted the distinct values a joined value
  names gave the goal over it the outcome over the ceiling of 4096 atoms. The
  trial did not stop the work early, and its other change, taking a part one
  step at a time below a join, broke six comparison tests and saved nothing.
- For the split loop, 96% of the whole time at 6 levels was in the active
  flow. The loop's written paths come from the active loop permission.
- The program of `padded` in `read_values.rs` still takes about five times as
  long per level: 0.088, 0.314, 1.60 and 8.57 s at 4 to 7 levels, about 96% of
  it in the active flow and about 3% in the structural checker.

Three of the five places were changed. The same programs afterwards (run
51334461792, one run each; the copied value's counts from runs 51383130412 and
51388562073), and the counts of the tests that hold them there
(`correspondence.rs`, `kernel_derive/joined_values.rs` and
`suggested_rows.rs`; before from runs 51331443874 and 51333110426):

| Place | Size | Before | After |
|---|---|---|---|
| Copied value, units of work | 4, 6, 8, 10, 12 levels | 103, 475, 1,999, 8,131, 32,695 | the same |
| | 14, 16, 20 levels | 130,987, 524,191, not run | 98,236, 163,792, 294,928 |
| The same with a ceiling of 64 atoms | 8, 10, 12, 14 levels | 1,999, 8,131, 32,695, 130,987 | 1,504, 2,548, 3,600, 4,660 |
| Text of an EFF-2 rejection of a read | 4, 6, 8, 10, 11 levels | 1,545, 5,721, 24,729, 109,978, 231,834 bytes | 1,540, 5,716, 451, 452, 452 bytes |
| Paths listed for a suggested row | 7, 9, 11 levels | 128 at 7 | 1, 1, 1 |
| The same for a recursion that passes its root on | 7, 9, 11 levels | 258 at 7 | 5, 5, 5 |
| Interface comparison, tokens | 6, 10, 14, 20, 25 definitions | 9,510, 153,366, not run | 374, 454, 534, 654, 754 |
| Interface comparison, whole check | 20 definitions | 4.8 s, 3,900 MB | 0.03 s, 18 MB |

- A joined value stops once its inputs name more values than the ceiling of
  4096 atoms, so its work grows with the levels only from there.
- A suggested row lists the paths while joined references add at most 64, and
  past that names each access by the common beginning of its paths. The check
  takes 0.03 s at 11 levels. The file name in the text is 5 characters shorter
  in the runs afterwards.
- A recursion that passes on only the joined reference took 97 s and 6.2 GB to
  reject at 7 levels, and takes 0.10 s and 100 MB. The rest of its check still
  takes about four times the memory per level: 1.4 GB at 9 levels, both for the
  rejection and for the same program with the suggested row declared, and more
  than 9 GB at 11. At 7 levels the accepted program takes 98 MB before and
  after the change (runs 51342050355 and 51343327611). At 9 levels 91% of the
  accepted program's time is in the active flow, 86% in collecting what the
  recursive call's writes end (`collect_expression_kills`, run 51345607733), so
  the switch deletes this too.
- The split loop was left. Its written paths come from the active loop
  permission, which the switch to the new checker deletes, and the new
  permission keeps none, so what replaces the list is decided there.
- The program of `padded` was left. About 96% of its time is in the active
  flow, which the switch deletes.
- The check of an accepted contract with compound definitions was left. Its
  growth is in expanding a clause, a fault of its own: 0.06, 0.50, 1.80 and
  8.0 s at 12, 16, 18 and 20 definitions afterwards.

## Limits

- One shape of program, a descent through nested structs with fields or
  subscripts. No downstream program was counted; #1751 counts those.
- A loop header that gathers the paths of a rebound reference still lists
  them under the active rules. The draft's rule keeps one description for each
  root there (`research/investigations/loop-header-paths/README.md`).
- The times and shares of the active checker above are of one run on a hosted
  runner, on four shapes of generated program.
