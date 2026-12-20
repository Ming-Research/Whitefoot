import Whitefoot.Declarations

/-! # Executable argument lists with a shared binding memo -/

namespace Kernel.L3.Scope

open Modules (Site TyW)
variable {sc : NameScope} {pt : Point} {s : Site}

/-- The binding memo is shared by siblings. Keep its initial value explicit
when splitting an expansion, and use the empty memo at a written root. -/
def fromMemo (sc : NameScope) (pt : Point) (s : Site) (m : BindingMemo)
    (ws : List TyW) : Option (List XArg) :=
  ((expandArgsAt (declCount sc.p + 1) sc pt s ws).run m).1.1

theorem fromNil (m : BindingMemo) : fromMemo sc pt s m [] = some [] := by
  simp only [fromMemo, expandArgsAt, List.mapM_nil]
  all_goals rfl

theorem fromCons {m m' : BindingMemo} {w : TyW}
    {v : Except (Option Modules.Rejection) (List XArg)}
    (step : (expandItemAt (declCount sc.p + 1) sc pt s w).run m = (v, m')) (ws : List TyW) :
    fromMemo sc pt s m (w :: ws) =
      v.toOption.bind (fun xs => (fromMemo sc pt s m' ws).map (xs ++ ·)) := by
  let f := expandItemAt (declCount sc.p + 1) sc pt s
  change (f w).run m = (v, m') at step
  have first : (((w :: ws).mapM f).run m).1 = v :: ((ws.mapM f).run m').1 := by
    rw [List.mapM_cons]
    change ((f w).run m).1 :: ((ws.mapM f).run ((f w).run m).2).1 = _
    rw [step]
  simp only [fromMemo, expandArgsAt]
  change ((((w :: ws).mapM f).run m).1.mapM Except.toOption).map List.flatten =
    v.toOption.bind (fun xs =>
      ((((ws.mapM f).run m').1.mapM Except.toOption).map List.flatten).map (xs ++ ·))
  rw [first, List.mapM_cons]
  cases v <;> cases ((ws.mapM f).run m').1.mapM Except.toOption <;> rfl

theorem splitExpansion {m : BindingMemo} {w : TyW} {ws : List TyW} {xs : List XArg}
    (read : fromMemo sc pt s m (w :: ws) = some xs) :
    ∃ ys m' zs, (expandItemAt (declCount sc.p + 1) sc pt s w).run m = (.ok ys, m') ∧
      fromMemo sc pt s m' ws = some zs ∧ xs = ys ++ zs := by
  cases step : (expandItemAt (declCount sc.p + 1) sc pt s w).run m with
  | mk v next =>
    rw [fromCons step] at read
    cases v with
    | error => cases read
    | ok ys =>
      change (fromMemo sc pt s next ws).map (ys ++ ·) = some xs at read
      obtain ⟨zs, tail, rfl⟩ := Option.map_eq_some_iff.mp read
      refine ⟨ys, next, zs, ?_, tail, rfl⟩
      first | exact step | rfl

end Kernel.L3.Scope
