# Shared reference targets

After a join a reference may name several places. The compiler lists each full
path, and n levels of a two-way choice give 2^n paths. The question: which
judgments can walk one shared graph of places instead, with the same answers,
and what still grows when they do?

Rejection criterion for the graph: one difference from the lists on any
judgment, or a walk whose work is not polynomial in the graph.

## What grows today (counts)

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
The new permission instead puts the conditions of every position of two paths
into one problem. Over the corpus (9,270 functions of the conformance cases,
the standard library and the programs) no pair of paths was separated only by
several positions together. The counter for such a pair has not been shown to
fire: the seven hand-written programs made for it do not separate that way
either, because the permission's state does not hold a function's `requires`.

## Values read through such a reference

Time from the parsed function to the answer for one goal, run 51159223426,
in ms. "Same arm" is a prototype: the write is decided by the arm the read has
already taken.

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
