import Whitefoot.TypeProof.Interface

/-!
# Part L3, piece 11, part 1 (#1059): assignment, the typed view and its parts

The proofs of `AssignStoresOnce` and `TypingFillsView`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file; that `ValueType`, which the shared
statements read, holds of exactly the types `valueTypes` lists, which typing
writes into the view (`L3.valueType_iff`); and that `TypedViewSources` follows
from the five statements of `TypeProof/Sources.lean` the later parts of
piece 11 prove (`typedViewSources_of_parts`). None of them takes another
piece's statement as a premise.
-/

namespace Kernel

open Modules (indexed)

/-! ## SET-1: an assignment's steps -/

private theorem getLast?_snoc {α : Type} (a : α) (l : List α) : (l ++ [a]).getLast? = some a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons c l =>
      rw [List.cons_append, List.cons_append, List.getLast?_cons_cons, ← List.cons_append]
      exact ih

/-- An assignment's right side and base, then steps none of which is the
store, then the store: one store, first the right side, last the store. -/
private theorem assignShape (mid : List AssignStep) (h : AssignStep.store ∉ mid) :
    ([AssignStep.rhs, AssignStep.base] ++ mid ++ [AssignStep.store]).count AssignStep.store = 1 ∧
    ([AssignStep.rhs, AssignStep.base] ++ mid ++ [AssignStep.store]).head? = some AssignStep.rhs ∧
    ([AssignStep.rhs, AssignStep.base] ++ mid ++ [AssignStep.store]).getLast? = some AssignStep.store := by
  refine ⟨?_, rfl, getLast?_snoc _ _⟩
  rw [List.count_append, List.count_append, List.count_eq_zero_of_not_mem h]
  simp

theorem assignStoresOnce : AssignStoresOnce := by
  intro t
  unfold assignSteps
  refine assignShape _ ?_
  intro hm
  obtain ⟨⟨k, st⟩, -, hk⟩ := List.mem_flatMap.mp hm
  cases st <;> simp at hk

/-! ## What typing fills into the view -/

/-- Typing gives a function's view the calls its statements write, each with
its callee as part L13 holds it, whether or not the body has a statement. -/
theorem typingFillsView : TypingFillsView := by
  intro pr l3 inv p m f d hk
  simp only [typedDecl]
  split
  · rfl
  · contradiction

/-! ## The value types of a declaration -/

theorem mem_ownedTypeOf {m : Option MT} {t : Ty} : t ∈ ownedTypeOf m ↔ m = some (.owned t) := by
  match m with
  | some (.owned u) =>
    simp only [ownedTypeOf, List.mem_singleton, Option.some.injEq, MT.owned.injEq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | some (.ref _) | some (.unread _) => simp [ownedTypeOf]
  | none => simp [ownedTypeOf]

theorem mem_ownedResultTypes {rs : Option (List MT)} {t : Ty} :
    t ∈ ownedResultTypes rs ↔ ∃ ms, rs = some ms ∧ MT.owned t ∈ ms := by
  cases rs with
  | none => simp [ownedResultTypes]
  | some ms =>
    simp only [ownedResultTypes, Option.getD_some, List.mem_filterMap, Option.some.injEq]
    constructor
    · rintro ⟨x, hx, he⟩
      cases x with
      | owned u =>
        simp only [MT.ownedTy?, Option.some.injEq] at he
        subst he
        exact ⟨ms, rfl, hx⟩
      | ref _ => simp [MT.ownedTy?] at he
      | unread _ => simp [MT.ownedTy?] at he
    · rintro ⟨ms', rfl, hm⟩
      exact ⟨.owned t, hm, rfl⟩

/-- A statement's value types are those `ValueType` reads of it. -/
theorem mem_stmtValueTypes {cx : TCtx} {i : Nat} {stmt : Modules.StmtW} {t : Ty} :
    t ∈ stmtValueTypes cx i stmt ↔
      ((∃ e ∈ stmt.exprs,
        (Id.run ((exprTy cx (some i) e).run {})).1 = some (.owned t) ∨
        ∃ a ∈ e.atoms, (Id.run ((atomTy cx (some i) a).run {})).1 = some (.owned t)) ∨
      ∃ c ∈ stmt.calls, ∃ rs, (Id.run ((callTy cx (some i) c).run {})).1.1 = some rs ∧ .owned t ∈ rs) := by
  simp only [stmtValueTypes, List.mem_append, List.mem_flatMap, mem_ownedTypeOf, mem_ownedResultTypes, iff_self]

/-- `ValueType`, which the shared statements read, holds of exactly the types
the typed view's types are formed from. -/
theorem L3.valueType_iff (cx : TCtx) (t : Ty) : L3.ValueType cx t ↔ t ∈ valueTypes cx := by
  unfold L3.ValueType valueTypes
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  apply or_congr
  · constructor
    · rintro ⟨place, h⟩
      exact ⟨(t, place), h, rfl⟩
    · rintro ⟨⟨u, place⟩, h, rfl⟩
      exact ⟨place, h⟩
  · constructor
    · rintro ⟨i, stmt, hs, h⟩
      refine ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1, ?_⟩
      rw [hs]
      exact mem_stmtValueTypes.mpr h
    · rintro ⟨i, -, h⟩
      cases hs : cx.sc.d.stmts[i]? with
      | none =>
        rw [hs] at h
        exact absurd h (by simp)
      | some stmt =>
        rw [hs] at h
        exact ⟨i, stmt, hs, mem_stmtValueTypes.mp h⟩

/-! ## `TypedViewSources` from its parts -/

/-- The statement `TypedViewSources` asks, from the five statements the
later parts of piece 11 prove, the encoder of `ViewSources` given to
`SuccessfulRootsHold`. -/
theorem typedViewSources_of_parts (entries : TypedViewsEntryFree) (verdicts : ModuleVerdictSources)
    (scopes : ScopeTypeSources) (views : ViewSources) (roots : SuccessfulRootsHold) : TypedViewSources := by
  obtain ⟨enc, faithful, view⟩ := views
  unfold TypedViewSources
  refine ⟨entries, ?_, enc, faithful, ?_⟩
  · intro pr l3 sel p u hp
    obtain ⟨formed, fn6, regular, selected⟩ := verdicts pr l3 sel p u hp
    exact ⟨formed, fn6, regular, selected, scopes pr l3 sel p u hp⟩
  · intro pr l3 sel p u hp inputs
    have hv := view pr l3 sel p u hp inputs
    exact ⟨hv, roots enc faithful pr l3 sel p u hp inputs hv⟩

end Kernel
