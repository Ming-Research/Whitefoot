import Whitefoot.TypeProof.TypingState

/-! # Successful operands in a longer typing context

A failed lookup can succeed when a later record supplies a binder. Only
successful owned operands have to be found again by the operation row.
-/

namespace Kernel.L3.Scope

open Modules (PlaceW AtomW CallW)
open TypingState (Returns returnsAfter returnsPure)

abbrev Locals := List ((String × Point × ScopeKey) × LocalTy)

def Extends (cx last : TCtx) : Prop :=
  ∃ more, last = { cx with locals := cx.locals ++ more }

variable {cx last : TCtx} {pt : Point}

theorem Extends.refl (cx : TCtx) : Extends cx cx := ⟨[], by simp⟩

theorem Extends.context (h : Extends cx last) : last.sc = cx.sc ∧ last.inv = cx.inv := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem Extends.before {ls : Locals}
    (h : Extends { cx with locals := cx.locals ++ ls } last) : Extends cx last := by
  obtain ⟨more, rfl⟩ := h
  exact ⟨ls ++ more, by simp only [List.append_assoc]⟩

private theorem lookup_append {ls more : Locals} {k v}
    (found : ls.lookup k = some v) : (ls ++ more).lookup k = some v := by
  induction ls with
  | nil => cases found
  | cons x xs ih =>
    obtain ⟨key, lt⟩ := x
    cases same : k == key <;>
      simp only [List.cons_append, List.lookup, same] at found ⊢
    · exact ih found
    · exact found

set_option maxHeartbeats 1200000 in
/-- Only the initial local lookup reads the table. Once the base is
known even the effects of the subsequent place steps agree. -/
private theorem place_append (more : Locals) (p : PlaceW) (pt : Point) (w : Bool) :
    placeTy { cx with locals := cx.locals ++ more } pt p w = placeTy cx pt p w ∨
    placeTy cx pt p w = pure none := by
  unfold placeTy
  dsimp only
  split
  · exact .inl rfl
  rename_i found _
  cases found with
  | target t cls =>
    cases t with
    | decl r _ => cases r <;> cases cls <;> exact .inl rfl
    | _ => exact .inl rfl
  | «local» l =>
    by_cases generic : (l.cls == .constGeneric) = true
    · left
      simp only [generic, ↓reduceIte]
    simp only [generic, TCtx.localTy]
    cases get : cx.locals.lookup (l.name, l.point, l.scope) with
    | none => exact .inr rfl
    | some lt =>
      rw [lookup_append (more := more) get]
      exact .inl rfl

private theorem borrow {p : PlaceW} :
    Returns (atomTy cx pt (.borrow p)) (fun r => r.bind MT.ownedTy? = none) := by
  rw [atomTy]
  repeat' first
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | rfl
    | dsimp only
    | split

theorem Extends.atom (h : Extends cx last) {a : AtomW} {t : Ty}
    (get : ((atomTy cx pt a).run {}).1 = some (.owned t)) :
    ((atomTy last pt a).run {}).1 = some (.owned t) := by
  obtain ⟨more, rfl⟩ := h
  cases a with
  | lit => exact get
  | borrow p =>
    have empty := (borrow (cx := cx) (pt := pt) (p := p)).run {}
    rw [get] at empty
    cases empty
  | read p | move p =>
    rw [atomTy] at get ⊢
    rcases place_append (cx := cx) more p pt false with same | empty
    · rw [same]
      exact get
    · rw [empty, pure_bind] at get
      cases get

private theorem mapM_mono {α β : Type} {f g : α → Option β}
    (step : ∀ x y, f x = some y → g x = some y) {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok ⊢
    obtain ⟨y, hy, zs, hz, rfl⟩ := ok
    exact ⟨y, step x y hy, zs, ih hz, rfl⟩

theorem Extends.operands (h : Extends cx last) {c : CallW} {ts : List Ty}
    (get : operandTypes cx pt c = some ts) : operandTypes last pt c = some ts := by
  unfold operandTypes at get ⊢
  refine mapM_mono ?_ get
  intro x y found
  obtain ⟨m, hm, own⟩ := Option.bind_eq_some_iff.mp found
  cases m with
  | ref | unread => cases own
  | owned t =>
    exact Option.bind_eq_some_iff.mpr ⟨.owned t, h.atom hm, own⟩

end Kernel.L3.Scope
