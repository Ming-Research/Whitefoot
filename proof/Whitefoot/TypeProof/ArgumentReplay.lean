module

public import Whitefoot.TypeProof.BindingApplications

/-! # Elaboration of an item followed by other tokens

The const parameter walk visits a type with the rest of its enclosing
declaration still attached. Replay the prefix in the stable table, then
obtain the same result from the checker's memo. -/

@[expose] public section


namespace Kernel.L3.BindingProjection

open Modules (Site TyW)

theorem Parsed.elaborates {sc : NameScope} {pt : Point} {s : Site} {inside : Bool}
    {n : Nat} {w tail : TyW} {args : List TArg} (h : Parsed sc pt s inside n w args tail) :
    shapeArgs sc pt s inside n w = .ok (args, tail) := by
  have run := h.run (w.length + 1) (Nat.lt_succ_self _) []
  obtain ⟨_, ok, _⟩ := items (complete (FullArguments.bound sc.p) sc) sc pt s inside _ _ _
    (empty sc) run
  let op := bindingShapes (FullArguments.bound sc.p) sc
  change ((shapeItems op sc pt s inside (w.length + 1) n w).run []).map Prod.fst = _
  rw [ok]
  rfl

end Kernel.L3.BindingProjection

namespace Kernel.L3.ArgumentExpansion.Prefix

open Modules (Site TyW)

theorem type {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {t : Ty}
    (ok : shapeTy sc pt s w = .ok t) (suffix : TyW) :
    shapeArgs sc pt s false 1 (w ++ suffix) = .ok ([.ty t], suffix) := by
  obtain ⟨_, done⟩ := BindingProjection.scan_root ok
  exact ((BindingProjection.continues done).replay suffix).elaborates

end Kernel.L3.ArgumentExpansion.Prefix
