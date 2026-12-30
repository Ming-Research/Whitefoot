import Whitefoot.FirstCaseProbe

/-!
# A measurement for item #1175's research, not a check

This file has the kernel evaluate executions of the first concurrent case
and reports the clock between its theorems as error messages, so that one
run of the proof check returns the kernel's cost. It is removed once the
numbers are in the research record
(`research/investigations/places-and-progress/FIRST-CASE-PROOF.md`).
-/

namespace FirstCaseWalkKernel

open Kernel

/-- Fail with the clock, so that the check's summary shows it. -/
def stamp (tag : String) : IO Unit := do
  throw (IO.userError s!"{tag} at {← IO.monoMsNow} ms")

/-- Whether every interleaving from `m` has been followed for `fuel` steps:
true whatever the machines are, so its evaluation costs the steps alone. -/
def walk (c : SourceCodeK) (env : Env) : Nat → Machine SourcePt → Bool
  | 0, _ => true
  | fuel + 1, m =>
    m.strands.all fun st =>
      match stepBy c env m st.id with
      | some m' => walk c env fuel m'
      | none => true

set_option Elab.async false

#eval stamp "K0 start"

theorem path10 : (firstCaseAfter 10 (Machine.start firstCaseCode)).ended.isSome = false := by
  decide +kernel

#eval stamp "K1 after 10 picked steps"

theorem path100 : (firstCaseAfter 100 (Machine.start firstCaseCode)).ended.isSome = true := by
  decide +kernel

#eval stamp "K2 after the whole picked execution"

theorem races100 : races (firstCaseAfter 100 (Machine.start firstCaseCode)).trace = false := by
  decide +kernel

#eval stamp "K3 after races of the picked execution"

theorem walk08 : walk firstCaseCode firstCaseEnv 8 (Machine.start firstCaseCode) = true := by
  decide +kernel

#eval stamp "K4 after walk 8"

theorem walk12 : walk firstCaseCode firstCaseEnv 12 (Machine.start firstCaseCode) = true := by
  decide +kernel

#eval stamp "K5 after walk 12"

theorem walk16 : walk firstCaseCode firstCaseEnv 16 (Machine.start firstCaseCode) = true := by
  decide +kernel

#eval stamp "K6 after walk 16"

end FirstCaseWalkKernel
