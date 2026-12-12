import Whitefoot.SyntaxProof.TablesCert

/-!
# The kernel's check that the literal `FIRST_2` table is closed

A module of its own, so that its time is read from the build and a change to
the statements does not pay it again
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

namespace Kernel.TablesProof

set_option maxHeartbeats 4000000 in
/-- The literal `FIRST_2` table is closed under every lowered rule, and the
rules' symbols and the table's strings are in range. -/
theorem firstChecked : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by
  decide +kernel

end Kernel.TablesProof

set_option Elab.async false

open Lean Elab Command

elab "#ms " tag:ident " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  let stop ← IO.monoMsNow
  logError m!"{tag.getId} took {stop - start} ms"

run_cmd do
  let cpu ← IO.FS.readFile "/proc/cpuinfo"
  logError m!"{(cpu.splitOn "\n").find? (·.startsWith "model name")}"

namespace Kernel.TablesProof

def denseK {α : Type} (w : Nat) : List Nat → (List PSet → α) → α
  | e :: o :: t :: rest, k => denseK w rest fun ps => forceP (mkPSet w e o t) fun p => k (p :: ps)
  | _, k => k []

def denseFirst (w nNt : Nat) (rulesL firstL : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => denseK w firstL fun first =>
      firstL.length == 3 * nNt && rulesRanged w nNt rules &&
        first.all (ranged w) && firstRulesK w first rules

set_option maxHeartbeats 4000000

#ms dense in
theorem timedDense : denseFirst nLaLit namesLit.length rulesNats firstNats = true := by decide +kernel

#ms auxFirst in
theorem timedFirstAux : verifyAux nLaLit firstNats firstAux firstSupport = true := by decide +kernel

#ms first in
theorem timedFirst : checkFirst nLaLit namesLit.length rulesNats firstNats firstAux = true := by decide +kernel

#ms auxFollow in
theorem timedFollowAux : verifyAux nLaLit followNats followAux followSupport = true := by decide +kernel

#ms follow in
theorem timedFollow :
    checkFollow nLaLit namesLit.length rulesNats firstNats followNats startsLit firstAux followAux = true := by
  decide +kernel

#ms arms in
theorem timedArms :
    checkArms nLaLit rulesNats firstNats followNats overlapLit extraNats firstAux followAux = true := by
  decide +kernel

end Kernel.TablesProof
