import Whitefoot.TypeProof.ArgumentExpansion

/-! # Elaboration of an item followed by other tokens

The const parameter walk visits a type with the rest of its enclosing
declaration still attached. The returned suffix grows by exactly those
tokens, and the final binding memo stays the same. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (DeclRef DeclView Site TyW)

namespace Prefix

private def Carries {α : Type} (f : α → α) (a b : ItemElab α) : Prop :=
  ∀ m x next, a.run m = .ok (x, next) → b.run m = .ok (f x, next)

private theorem unchanged {α : Type} (a : ItemElab α) : Carries id a a :=
  fun _ _ _ ok => ok

private theorem failed {α : Type} {f : α → α} {b : ItemElab α} {e : Option Modules.Rejection} :
    Carries f (throw e) b := by
  intro _ _ _ ok
  cases ok

private theorem returned {α : Type} (f : α → α) (x : α) :
    Carries f (pure x) (pure (f x)) := by
  intro _ _ _ ok
  cases ok
  rfl

private theorem follow {α β : Type} {f : α → α} {g : β → β}
    {a b : ItemElab α} {u v : α → ItemElab β}
    (first : Carries f a b) (later : ∀ x, Carries g (u x) (v (f x))) :
    Carries g (a >>= u) (b >>= v) := by
  intro m y final ok
  rw [StateT.run_bind] at ok ⊢
  cases step : a.run m with
  | error => rw [step] at ok; cases ok
  | ok pair =>
    obtain ⟨x, next⟩ := pair
    rw [step] at ok
    rw [first m x next step]
    exact later x next y final ok

private def longer (suffix : TyW) (result : List TArg × TyW) :=
  (result.1, result.2 ++ suffix)

private theorem items (read : DeclRef → DeclView → ItemElab (List TArg))
    (sc : NameScope) (pt : Point) (s : Site) (inside : Bool)
    (fuel n : Nat) (w : TyW) (extra : Nat) (suffix : TyW) :
    Carries (longer suffix) (elabItems read sc pt s inside fuel n w)
      (elabItems read sc pt s inside (extra + fuel) n (w ++ suffix)) := by
  induction fuel generalizing inside n w with
  | zero =>
    cases n with
    | zero => rw [elabItems, elabItems]; exact returned _ _
    | succ => exact failed
  | succ fuel ih =>
    cases n with
    | zero => rw [elabItems, elabItems]; exact returned _ _
    | succ n =>
      cases w with
      | nil => exact failed
      | cons tok rest =>
        rw [List.cons_append, ← Nat.add_assoc extra fuel 1, elabItems.eq_def read sc pt s inside (fuel + 1),
          elabItems.eq_def read sc pt s inside (extra + fuel + 1)]
        cases tok with
        | const c =>
          dsimp only
          cases elabConst sc pt s c with
          | error => intro _ _ _ ok; cases ok
          | ok a =>
            simp only [pure_bind]
            apply follow (ih _ _ _)
            rintro ⟨ys, tail⟩
            exact returned _ _
        | prim kw =>
          dsimp only
          cases primTy kw
          · exact failed
          · apply follow (ih _ _ _)
            rintro ⟨ys, tail⟩
            exact returned _ _
        | run =>
          dsimp only
          apply follow (ih _ _ _)
          rintro ⟨es, mid⟩
          apply follow (ih _ _ _)
          rintro ⟨ys, tail⟩
          dsimp only [longer]
          split
          · exact returned _ _
          · exact failed
        | fnArg q k a =>
          dsimp only
          cases cut : takeItems (fuel + 1) (a + k) rest with
          | none => exact failed
          | some pair =>
            obtain ⟨xs, mid⟩ := pair
            have extended := extend cut extra suffix
            rw [← Nat.add_assoc extra fuel 1] at extended
            rw [extended]
            dsimp only
            split
            · exact ih _ _ _
            · exact failed
        | name q k =>
          dsimp only
          split
          · split
            · intro _ _ _ ok; cases ok
            · apply follow (unchanged _)
              intro xs
              apply follow (ih _ _ _)
              rintro ⟨ys, tail⟩
              exact returned _ _
          · cases cut : takeItems (fuel + 1) k rest with
            | none => exact failed
            | some pair =>
              obtain ⟨xs, mid⟩ := pair
              have extended := extend cut extra suffix
              rw [← Nat.add_assoc extra fuel 1] at extended
              rw [extended]
              dsimp only
              split
              · exact failed
              · apply follow (ih _ _ _)
                rintro ⟨ys, tail⟩
                exact returned _ _
          · split
            · exact failed
            · apply follow (ih _ _ _)
              rintro ⟨xs, mid⟩
              apply follow (ih _ _ _)
              rintro ⟨ys, tail⟩
              exact returned _ _

theorem type {sc : NameScope} {pt : Point} {s : Site} {w : TyW} {t : Ty}
    (ok : elabTy sc pt s w = .ok t) (suffix : TyW) :
    elabArgs sc pt s false 1 (w ++ suffix) = .ok ([.ty t], suffix) := by
  have arg : elabArgs sc pt s false 1 w = .ok ([.ty t], []) := by
    unfold elabTy at ok
    split at ok <;> cases ok
    assumption
  simp only [elabArgs] at arg ⊢
  let read := fun r b => bindingItems (declCount sc.p) sc r b
  cases step : (elabItems read sc pt s false (w.length + 1) 1 w).run [] with
  | error => rw [step] at arg; cases arg
  | ok pair =>
    obtain ⟨value, memo⟩ := pair
    rw [step] at arg
    change Except.ok value = (Except.ok ([TArg.ty t], []) : Except (Option Modules.Rejection) _) at arg
    cases arg
    have next := items read sc pt s false (w.length + 1) 1 w suffix.length suffix [] _ _ step
    rw [List.length_append, Nat.add_comm w.length, Nat.add_assoc, next]
    rfl

end Prefix
end Kernel.L3.ArgumentExpansion
