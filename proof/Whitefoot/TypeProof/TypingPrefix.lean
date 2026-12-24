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

private theorem base_append (more : Locals) {found : Found} {start : PlaceTy}
    (get : baseTy cx found = some start) :
    baseTy { cx with locals := cx.locals ++ more } found = some start := by
  cases found with
  | target t c =>
    cases t with
    | decl r d => cases r <;> cases c <;> exact get
    | _ => cases c <;> exact get
  | «local» l =>
    by_cases generic : (l.cls == .constGeneric) = true
    · simp only [baseTy, generic, ↓reduceIte] at get ⊢
      exact get
    simp only [baseTy, generic, Bool.false_eq_true, ↓reduceIte, TCtx.localTy] at get ⊢
    cases typed : cx.locals.lookup (l.name, l.point, l.scope) with
    | none =>
      rw [typed] at get
      cases get
    | some lt =>
      rw [typed] at get
      rw [lookup_append (more := more) typed]
      exact get

private theorem index_append (more : Locals) {i : Modules.IndexW} {m : MT}
    (get : indexMT cx pt i = some m) :
    indexMT { cx with locals := cx.locals ++ more } pt i = some m := by
  cases i with
  | lit => exact get
  | name x site =>
    simp only [indexMT] at get ⊢
    cases base : lookup cx.sc (placeBaseUse { base := x, site } pt) with
    | error =>
      rw [base] at get
      cases get
    | ok found =>
      simp only [base] at get ⊢
      cases typed : baseTy cx found with
      | none =>
        rw [typed] at get
        cases get
      | some start =>
        rw [typed] at get
        rw [base_append more typed]
        exact get

/-- The offsets of a place keep their types in a longer context, or one of
them has none in the shorter. -/
private theorem steps_append (more : Locals) (p : PlaceW) (pt : Point) :
    typedSteps { cx with locals := cx.locals ++ more } pt p = typedSteps cx pt p ∨
    (typedSteps cx pt p).all (fun x => x.2.all (·.isSome)) = false := by
  cases typed : (typedSteps cx pt p).all (fun x => x.2.all (·.isSome)) with
  | false => exact .inr rfl
  | true =>
    left
    unfold typedSteps at typed ⊢
    refine List.map_congr_left fun st mem => ?_
    refine congrArg (Prod.mk st) (List.map_congr_left fun i hi => ?_)
    have known := List.all_eq_true.mp
      (List.all_eq_true.mp typed _ (List.mem_map.mpr ⟨st, mem, rfl⟩)) _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    obtain ⟨m, get⟩ := Option.isSome_iff_exists.mp known
    rw [get]
    exact index_append more get

set_option maxHeartbeats 1200000 in
/-- Only the lookups of the base and of the offsets read the table. Once each
is known even the effects of the place's steps agree. -/
private theorem place_append (more : Locals) (p : PlaceW) (pt : Point) (w : Bool) :
    placeTy { cx with locals := cx.locals ++ more } pt p w = placeTy cx pt p w ∨
    Returns (placeTy cx pt p w) (· = none) := by
  rcases steps_append (cx := cx) more p pt with same | missing
  · unfold placeTy
    dsimp only
    rw [same]
    cases get : lookup cx.sc (placeBaseUse p pt) with
    | error => exact .inl rfl
    | ok found =>
      dsimp only
      cases typed : baseTy cx found with
      | none => exact .inr (returnsAfter fun _ => returnsPure rfl)
      | some start =>
        left
        simp only [base_append more typed]
  · right
    unfold placeTy
    dsimp only
    refine returnsAfter fun _ => ?_
    split
    · repeat' first
        | with_reducible refine returnsAfter (fun _ => ?_)
        | with_reducible refine returnsPure ?_
        | rfl
        | split
    split
    · exact returnsPure rfl
    refine returnsAfter fun acc => ?_
    obtain ⟨cur, ok, k⟩ := acc
    simp only [missing, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact returnsPure rfl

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
    · have gone : ∀ f : Option PlaceTy → TM (Option MT), f none = pure none →
          ((placeTy cx pt p false >>= f).run {}).1 = none := by
        intro f start
        change ((f ((placeTy cx pt p false).run {}).1).run ((placeTy cx pt p false).run {}).2).1 = none
        rw [empty.run {}, start]
        rfl
      have bad := (gone _ (by rfl)).symm.trans get
      cases bad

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
