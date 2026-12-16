import Fixtures.OwnershipAtomicRealizesWalk

/-! Probe for item #1224, removed after it runs: the kernel's check of the
walk of the largest subtree at depth 16, with the full test, timed twice with
the lowering's table of states on entry and twice with no table (its rows and
the test read the analysis), alternating. -/

namespace OwnFixture

open Kernel

/-- `firstAtomic` with no table: its rows and the test read the analysis. -/
def firstAtomicNoTable : Lowered := { firstAtomic with ins := [] }

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let mut out : Array String := #[]
  for _ in [0:2] do
    for (label, l) in [("table", ← `(term| firstAtomic)), ("analysis", ← `(term| firstAtomicNoTable))] do
      let s0 ← IO.monoMsNow
      elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
        example : walkAt $l ({} : Env).unordered (realizedTest $l) raceFreeEnd 18 (Machine.start $l)
          [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] = true := by decide +kernel))
      let s1 ← IO.monoMsNow
      out := out.push s!"{label} {s1 - s0} ms"
  logError m!"probe #1224 table: {out}"

end OwnFixture
