# Shared reference targets

After a join a reference may name several places. Listing each full path gives
2^n paths for n levels of a two-way choice. The question: which
judgments can walk one shared graph of places instead, with the same answers,
and what still grows when they do?

Rejection criterion for the graph: one difference from the lists on any
judgment, or a walk whose work is not polynomial in the graph.

The new checker's permission, its access lists and the writes it finds in a
loop now walk such a graph (`compiler/src/semantic/place_graph.rs`), one
position at a time. The active checker's structural comparison still lists
paths.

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

Outside certificates with steps the permission's state holds neither a
function's `requires` nor a branch's condition: two writes inside `if a != c`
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

## Limits

- One shape of program, a descent through nested structs with fields or
  subscripts. No downstream program was counted; #1751 counts those.
- A loop header that gathers the paths of a rebound reference still lists
  them; #1750 bounds that.
- That the 4-fold growth of the comparison at joins is what makes the active
  checker's time grow 4-fold per level (0.409, 1.700 and 7.488 s at 10, 11 and
  12 levels, #1714) is inferred from the two rates, not tested by removing it.
