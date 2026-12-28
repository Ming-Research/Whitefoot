import Lean.Elab.Tactic.Basic

/-!
# `kernel_rfl`

A closed equality over a whole program's scope takes the elaborator seconds to
unfold and the kernel a fraction of one.
-/

open Lean Meta Elab Tactic in
/-- Prove `a = b` by `Eq.refl a`. Only the kernel compares the two sides, so a false equality is
an error of the declaration, not of the tactic. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun goal => do
  let type ← instantiateMVars (← goal.getType)
  let some (_, a, _) := type.eq? | throwTacticEx `kernel_rfl goal "the goal is not an equality"
  if type.hasExprMVar then throwTacticEx `kernel_rfl goal "the equality is not fully known"
  goal.assign (← mkEqRefl a)
  return []

example : 2 + 2 = 4 := by kernel_rfl

/--
error: (kernel) declaration type mismatch, '_example' has type
  2 + 2 = 2 + 2
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs in
example : 2 + 2 = 5 := by kernel_rfl
