import Whitefoot.TypeProof.ArgumentStream
import Whitefoot.TypeProof.BindingApplications

/-! # Elaboration of an item followed by other tokens

The const parameter walk visits a type with the rest of its enclosing
declaration still attached. Replay the prefix in the stable table, then
obtain the same result from the checker's memo. -/

namespace Kernel.L3.BindingProjection

open Modules (Site TyW)

theorem Parsed.elaborates {sc : NameScope} {pt : Point} {s : Site} {inside : Bool}
    {n : Nat} {w tail : TyW} {args : List TArg} (h : Parsed sc pt s inside n w args tail) :
    elabArgs sc pt s inside n w = .ok (args, tail) := by
  have run := h.run (w.length + 1) (Nat.lt_succ_self _) []
  obtain ⟨_, ok, _⟩ := items (complete (FullArguments.bound sc.p) sc) sc pt s inside _ _ _
    (empty sc) run
  unfold elabArgs
  rw [ok]
  rfl

end Kernel.L3.BindingProjection

namespace Kernel.L3.ArgumentExpansion.Prefix

open Modules (Site TyW)

theorem type {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {t : Ty}
    (ok : elabTy sc pt s w = .ok t) (suffix : TyW) :
    elabArgs sc pt s false 1 (w ++ suffix) = .ok ([.ty t], suffix) := by
  have arg := Scope.oneType ok
  unfold elabArgs at arg
  let read := fun r b => bindingItems (FullArguments.bound sc.p) sc r b
  cases step : (elabItems read sc pt s false (w.length + 1) 1 w).run [] with
  | error => rw [step] at arg; cases arg
  | ok pair =>
    obtain ⟨value, memo⟩ := pair
    rw [step] at arg
    change Except.ok value = (Except.ok ([TArg.ty t], []) : Except (Option Modules.Rejection) _) at arg
    cases arg
    obtain ⟨_, done, _⟩ := BindingProjection.items
      (BindingProjection.sound (FullArguments.bound sc.p) sc) sc pt s false _ _ _
      (r := []) (BindingProjection.empty sc) step
    exact ((BindingProjection.continues done).replay suffix).elaborates

end Kernel.L3.ArgumentExpansion.Prefix
