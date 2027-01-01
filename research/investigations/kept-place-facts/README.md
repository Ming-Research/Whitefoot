# Facts about places a write does not name

Question (#2445): which facts does the compiler lose that the specification
keeps, and why. Verdicts are from the compiler of main at `101c94f2da`, built
and run in CI; the programs named here are in [programs](programs/).

## Results

| Program | Compiler | Specification |
| --- | --- | --- |
| Nested slices, `v[0] is Held` after a write of element 0 of `v[0..3][1..2]` or `v[0..3][2..3]` (`1a`) | REL-6 | rejects |
| Same, the slices formed from `v` itself (`1c`) | accepted | accepts |
| One slice, no join: `set all^[1]`, then `v[0]` (`1e`) | REL-6 | rejects |
| Payload written, then the payload selected again from the enum (`3d`) | REF-1 | rejects |
| Two conditional calls, then every element at most 5 (`4a`, `4e`) | REL-6 | leaves it open, so rejects |
| Same, the conditional call in a function whose `ensures` states the bounds (`4n`) | accepted | accepts |
| Write through a reference a loop rebound to an unknown depth, then an enum's variant or a number beside it (`2a`, `2d`, `2j`) | REL-6 | STATE-3 does not say |
| The same write inside another loop (`2i`) | accepted | accepts (STATE-5) |
| Binding whose first unmet instance is a type invariant (`5u`) | unsupported | REL-6 |

Runs: [53047046627](https://github.com/Ming-Research/Whitefoot/actions/runs/53047046627),
[53047608762](https://github.com/Ming-Research/Whitefoot/actions/runs/53047608762)
and, for `2j` (on the prototype only),
[53048013582](https://github.com/Ming-Research/Whitefoot/actions/runs/53048013582).

## Reasons

**Slices.** OWN-7 compares paths position by position. Index 0 is not apart from
the range `0..3`, and steps below a range are relative to it, so the two places
overlap whatever index follows. The join has no part in it: `1e` has none.

**Payload.** REF-1 ends a payload step's availability at any write to the enum.
The case `ref1-neg-body-payload-field-written` holds this for a write below the
payload. `b.side is Held` itself stays derivable, by STATE-3.

**Two conditions.** The last read has to be followed through two joins. DER-1
probes a join's choice and never tries it, so each join keeps both inputs. On a
branch's edge STATE-2 gives the relation `a < 10`, not the computed truth value,
so no item of the problem fixes an input. Inside `if bxor(one, other)`, whose
four cases fix both inputs at once, the bound 5 at the call is no longer refused
(`4q`, refused later, at the type invariant after the `if`), while the bound 4 is.
#2137's record derives the question by trying the two comparisons. The Lean
translation makes an item of every computed truth value its versions reach
(`truthTr` in `proof/Whitefoot/ObligationProblem/Translate.lean`); DER-1 opens
only one that a literal, an instance or an opened definition names.

**Unknown depth.** The loop's header describes the reference as `b.**` [REF-1].
At a header, STATE-5 lets the unknown tail stand for any of its paths, and the
compiler compares by the type the tail ends at. After the loop the write is
compared by OWN-7's cover alone, which overlaps everything below `b`. So one
write keeps a fact inside a loop and loses it outside one. The change in
[prototype.patch](prototype.patch) uses the header's comparison for every write.
On it the `2` programs above are accepted, their false neighbours (the field
written in a possible target, and an enum the tail may end at) stay rejected,
and 15 related conformance cases keep their verdicts
([53048015817](https://github.com/Ming-Research/Whitefoot/actions/runs/53048015817)).

**Binding.** `binding_verdict` names no rejection for a carried invariant. An
instance fails here when its problem is over the atoms' ceiling: 9 arrays of 500
numbers on each side of an invariant. The 13 prelude functions tried with an
ordinary invariant are accepted.

## Limits

The whole conformance corpus did not run on the prototype.
