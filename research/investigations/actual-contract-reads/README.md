# Contract reads that no caller compares

Question: a call through a function parameter compares only the places that the
formal's row and contract name [EFF-5]. A supplied function may name more in its
own requirements and postconditions. Does [SAFE-2] hold for it, and can a fact
that is false in such a run admit an operation (#1841)?

Measured on 2026-12-23 at main 7c803c1f1 plus temporary probes. The programs,
the counter, the test and the Lean fixture named below are in the history of
this branch at the commits given.

## The fact is recorded, and it is false

`act.wf` is accepted, runs, and leaves 1 in `w.right`, although `act` proves
`p^.right == entry(p)^.right`. Passing the same arguments to `act` by name, or
stating the postcondition in the formal, is rejected at [EFF-5].

- New checker: at `act`'s return the state gives `p^.right` its entry value
  (test at commit 4f5acec85, run 51398484032).
- Lean model: with the two places one, the state after both writes still
  satisfies the postcondition, which is false of the store, and the state does
  not cover that arrival. Without the postcondition it does. A requirement on
  the same place, `p^.right <= 18446744073709551615_u64`, makes the state fail to
  cover the arrival too, though the fact it states stays true (fixture
  `proof/Fixtures/ActualPostcondition.lean`, commit ba246902b, run 51415651521).

## Attempts to use it

Active compiler, commit 9109e9db1, run 51393806100. No attempt admitted an
operation that the run could make wrong.

| Attempt | Result |
| --- | --- |
| index an array by `p^.right` in `act` | rejected at [EFF-2]: the read must be in the row, and then every call compares it |
| index by the field in the generic caller, which required a bound before the call | rejected at [OP-4]: the call ends the caller's fact about a written place |
| meet another function's requirement `p^.right <= 100_u64` in `act` | rejected at [FN-8]: nothing bounds the entry value |
| the same with that requirement on `act` | rejected at [FN-4]: the formal does not give it |
| meet a requirement that every value meets | accepted, and true |
| state it in an `invariant` | rejected at [MSR-3]: `entry` belongs to postconditions |
| hand it from an inner function's postcondition to `act`'s | accepted; it again reaches only a postcondition |

`noalias` stands on both parameters of `act`. Its body touches `p^.left` and
`q^` only, so no storage is reached through both. `--par` and AddressSanitizer
runs end with 0.

That no program can use the fact is an argument from these rules, not a proof.

## How many programs name such a place

Counted with the active compiler's own footprint of the formal and of the
supplied function, requirements and postconditions together (commit ba246902b,
run 51415656193). A place counts when no path of the formal's row or footprint
is it or a prefix of it.

| Source | Supplied functions bound | with a contract that reads a reference | naming an uncompared place |
| --- | --- | --- | --- |
| test programs and conformance cases, one file each (1845 accepted) | 267 | 19 | 0 |
| standard library | 12 | 0 | 0 |
| Firn | 80 | 5 | 0 |
| Halo | 4 | 4 | 0 |
| Snowghost | 0 | 0 | 0 |

Another 1890 files were not accepted when compiled alone, rejecting cases and
files of module programs among them, and are not counted.
The conformance case `fn4-neg-supplied-requires-reads-an-unnamed-place`, written for this work, names one.

## A direct call passes the same gap up

A function that calls `act` by name can hide the place from its own callers.
`outer(p, q)` has `act`'s row, no contract, and the one call `act(p: p, q: q)`
(`outer.wf`). [EFF-5] separates the contract read `p^.right` from the write of
`q` by their two roots, and contracts add nothing to `outer`'s row [EFF-2], so
no caller of `outer` learns of the read.

Measured on 2026-12-23 at main 96b61c460 plus temporary probes: the programs
and the counter at commit 419aaf636 (run 51505707489), the corrected probes and
the Lean change at commit 47fb4bb3d (runs 51507532357 and 51507533311).

| Program | Active compiler |
| --- | --- |
| `outer(p: &w, q: &w.right)` by name | accepted; `w.right` becomes 1, so `act`'s postcondition is false |
| `outer` through a function parameter (`outer.wf`) | the same |
| `outer` with `ensures p^.right == entry(p)^.right`, separate places | accepted |
| the same `outer`, overlapping places | rejected at [EFF-5] in `main` |
| `outer` with `requires p^.right <= 18446744073709551615_u64`, overlapping places | rejected at [EFF-5] in `main` |

A rejection of the supplied function alone therefore does not close the gap:
`outer` has no contract read to reject.

The Lean model already rejects the call in `outer` without a contract, since
`rowApart` separates two reference parameters only below paths that the
enclosing row or its requirements name. It accepts `outer` with the
requirement. With postconditions added to `selfFootprint` it accepts `outer`
with the postcondition too; no proof module failed, and one fixture's expected
answer changed (`Fixtures/CallsTesting.lean`, line 234).

Calls whose contract read is compared with a write through another reference
parameter of the enclosing function, each counted once for its function, callee
and text, and those whose read no path of the enclosing row or contract names:

| Source | Calls | such a comparison | read not named |
| --- | --- | --- | --- |
| test programs and conformance cases, one file each (1886 accepted) | 8330 | 122 | 0 |
| module programs under `tests/` (73 accepted) | 183 | 1 | 0 |
| standard library | 336 | 6 | 0 |
| Firn | 11550 | 579 | 0 |
| Halo | 5353 | 275 | 0 |
| Snowghost | 13404 | 223 | 0 |

The counter takes any two index positions as equal, so it can miss a read below
another index than the one the enclosing function names. Another 1955 files and
107 module programs were not accepted when compiled this way, rejecting cases
among them, and are not counted.
