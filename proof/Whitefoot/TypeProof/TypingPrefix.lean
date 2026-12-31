module

public import Whitefoot.TypeProof.TypingState

/-! # Successful operands in a longer typing context

A failed lookup can succeed when a later record supplies a binder. Only
successful owned operands have to be found again by the operation row.
-/

@[expose] public section


namespace Kernel.L3.Scope

open Modules (PlaceW AtomW CallW)
open TypingState (Returns returnsAfter returnsBind returnsPure)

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
    (get : foundTy cx found = some start) :
    foundTy { cx with locals := cx.locals ++ more } found = some start := by
  cases found with
  | target t c =>
    cases t with
    | decl r d => cases r <;> cases c <;> exact get
    | _ => cases c <;> exact get
  | «local» l =>
    by_cases generic : (l.cls == .constGeneric) = true
    · simp only [foundTy, generic, ↓reduceIte] at get ⊢
      exact get
    simp only [foundTy, generic, Bool.false_eq_true, ↓reduceIte, TCtx.localTy] at get ⊢
    cases typed : cx.locals.lookup (l.name, l.point, l.scope) with
    | none =>
      rw [typed] at get
      cases get
    | some lt =>
      rw [typed] at get
      rw [lookup_append (more := more) typed]
      exact get

/-- The base of a place has a type wherever its name is found. -/
def Based (cx : TCtx) (pt : Point) (p : PlaceW) : Prop :=
  ∀ found, lookup cx.sc (placeBaseUse p pt) = .ok found → foundTy cx found ≠ none

set_option maxHeartbeats 1200000 in
/-- Only the lookup of the base reads the table, so once it is known even the
effects of the place's steps agree. -/
private theorem walk_append (more : Locals) {p : PlaceW} (based : Based cx pt p) (w : PlaceUse)
    (offs : List (List (Option MT))) :
    walkTy { cx with locals := cx.locals ++ more } pt p w offs = walkTy cx pt p w offs := by
  unfold walkTy
  dsimp only
  cases get : lookup cx.sc (placeBaseUse p pt) with
  | error => rfl
  | ok found =>
    dsimp only
    cases typed : foundTy cx found with
    | none => exact (based found get typed).elim
    | some start => simp only [base_append more typed]

private theorem walk_unbased {p : PlaceW} (none_ : ¬ Based cx pt p) (w : PlaceUse)
    (offs : List (List (Option MT))) : Returns (walkTy cx pt p w offs) (· = none) := by
  unfold walkTy
  dsimp only
  cases get : lookup cx.sc (placeBaseUse p pt) with
  | error => exact (none_ fun found ok => by rw [get] at ok; cases ok).elim
  | ok found =>
    dsimp only
    cases typed : foundTy cx found with
    | none => exact returnsPure rfl
    | some start =>
      refine (none_ fun found' ok => ?_).elim
      rw [get] at ok
      cases ok
      rw [typed]
      exact nofun

/-- Whether each offset has a type. -/
def AllTyped (offs : List (List (Option MT))) : Bool := offs.all (·.all (·.isSome))

set_option maxHeartbeats 1200000 in
private theorem walk_missing {p : PlaceW} (w : PlaceUse) {offs : List (List (Option MT))}
    (missing : AllTyped offs = false) : Returns (walkTy cx pt p w offs) (· = none) := by
  unfold AllTyped at missing
  unfold walkTy
  dsimp only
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

private theorem read_none {p : PlaceW} {offs : List (List (Option MT))}
    (empty : ∀ w, Returns (walkTy cx pt p w offs) (· = none)) : Returns (placeReadTy cx pt p offs) (· = none) := by
  unfold placeReadTy
  refine returnsBind (empty _) fun a h => ?_
  subst h
  exact returnsPure rfl

private theorem borrow_none {p : PlaceW} {offs : List (List (Option MT))}
    (empty : ∀ w, Returns (walkTy cx pt p w offs) (· = none)) : Returns (borrowTy cx pt p offs) (· = none) := by
  unfold borrowTy
  repeat' first
    | (with_reducible refine returnsBind (empty _) (fun a h => ?_)); subst h; exact returnsPure rfl
    | with_reducible refine returnsAfter (fun _ => ?_)
    | with_reducible refine returnsPure ?_
    | dsimp only
    | split

private theorem read_append (more : Locals) {p : PlaceW} (based : Based cx pt p)
    (offs : List (List (Option MT))) :
    placeReadTy { cx with locals := cx.locals ++ more } pt p offs = placeReadTy cx pt p offs := by
  simp only [placeReadTy, walk_append more based]

private theorem borrow_append (more : Locals) {p : PlaceW} (based : Based cx pt p)
    (offs : List (List (Option MT))) :
    borrowTy { cx with locals := cx.locals ++ more } pt p offs = borrowTy cx pt p offs := by
  have before : ∀ steps, Based cx pt { base := p.base, steps := steps, site := p.site } := fun _ => based
  simp only [borrowTy, walk_append more based, walk_append more (before _)]

mutual
/-- An atom written as an offset keeps its type and its effects in a longer
context, or has none in the shorter. -/
private theorem offset_append (more : Locals) : (a : AtomW) →
    offsetTy { cx with locals := cx.locals ++ more } pt a = offsetTy cx pt a ∨
    Returns (offsetTy cx pt a) (· = none)
  | .lit .. => .inl (by simp only [offsetTy])
  | .read p => by
    simp only [offsetTy]
    by_cases based : Based cx pt p
    · rcases offsets_append more p with same | missing
      · exact .inl (by simp only [same, read_append more based])
      · exact .inr (returnsBind missing fun _ h => read_none fun w => walk_missing w h)
    · exact .inr (returnsAfter fun _ => read_none fun w => walk_unbased based w _)
  | .move p => by
    simp only [offsetTy]
    by_cases based : Based cx pt p
    · rcases offsets_append more p with same | missing
      · exact .inl (by simp only [same, read_append more based])
      · exact .inr (returnsBind missing fun _ h => read_none fun w => walk_missing w h)
    · exact .inr (returnsAfter fun _ => read_none fun w => walk_unbased based w _)
  | .borrow p => by
    simp only [offsetTy]
    by_cases based : Based cx pt p
    · rcases offsets_append more p with same | missing
      · exact .inl (by simp only [same, borrow_append more based])
      · exact .inr (returnsBind missing fun _ h => borrow_none fun w => walk_missing w h)
    · exact .inr (returnsAfter fun _ => borrow_none fun w => walk_unbased based w _)

private theorem offsets_append (more : Locals) : (p : PlaceW) →
    placeOffsets { cx with locals := cx.locals ++ more } pt p = placeOffsets cx pt p ∨
    Returns (placeOffsets cx pt p) (AllTyped · = false)
  | ⟨_, steps, _⟩ => by
    simp only [placeOffsets]
    exact steps_append more steps

private theorem steps_append (more : Locals) : (steps : List Modules.PStep) →
    stepsOffsets { cx with locals := cx.locals ++ more } pt steps = stepsOffsets cx pt steps ∨
    Returns (stepsOffsets cx pt steps) (AllTyped · = false)
  | [] => .inl (by simp only [stepsOffsets])
  | st :: rest => by
    simp only [stepsOffsets]
    rcases step_append more st with first | missing
    · rcases steps_append more rest with same | missing
      · exact .inl (by simp only [first, same])
      · exact .inr (returnsAfter fun _ => returnsBind missing fun _ h => returnsPure (by
          unfold AllTyped at h ⊢
          rw [List.all_cons, h, Bool.and_false]))
    · exact .inr (returnsBind missing fun _ h => returnsAfter fun _ => returnsPure (by
        unfold AllTyped
        rw [List.all_cons, h, Bool.false_and]))

private theorem step_append (more : Locals) : (st : Modules.PStep) →
    stepOffsets { cx with locals := cx.locals ++ more } pt st = stepOffsets cx pt st ∨
    Returns (stepOffsets cx pt st) (fun offs => offs.all (·.isSome) = false)
  | .index i => by
    simp only [stepOffsets]
    rcases offset_append more i with same | missing
    · exact .inl (by simp only [same])
    · exact .inr (returnsBind missing fun _ h => returnsPure (by subst h; rfl))
  | .range lo hi => by
    simp only [stepOffsets]
    rcases offset_append more lo with lower | missing
    · rcases offset_append more hi with upper | missing
      · exact .inl (by simp only [lower, upper])
      · exact .inr (returnsAfter fun _ => returnsBind missing fun _ h => returnsPure (by
          subst h
          simp))
    · exact .inr (returnsBind missing fun _ h => returnsAfter fun _ => returnsPure (by
        subst h
        rfl))
  | .field _ => .inl (by simp only [stepOffsets])
  | .payload _ _ => .inl (by simp only [stepOffsets])
  | .referent => .inl (by simp only [stepOffsets])
end

theorem Extends.atom (h : Extends cx last) {a : AtomW} {t : Ty}
    (get : ((atomTy cx pt a).run {}).1 = some (.owned t)) :
    ((atomTy last pt a).run {}).1 = some (.owned t) := by
  obtain ⟨more, rfl⟩ := h
  cases a with
  | lit => exact get
  | read p | move p | borrow p =>
    rw [atomTy] at get ⊢
    rcases offset_append (cx := cx) (pt := pt) more _ with same | empty
    · rw [same]
      exact get
    · have gone := empty.run {}
      rw [get] at gone
      cases gone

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
