module

public import Whitefoot.TypingStatements
public import Whitefoot.ChapterSettingProof.Parts
public import Whitefoot.OwnProofs.FitEdit

/-! # Representation facts used by typed rows -/

@[expose] public section


namespace Kernel
namespace RowTypeTables

variable {T : Type} {tc : TypeCells T} {x : SourceTypes T} {prm : RowParams} {src : Source}

theorem handle [DecidableEq T] (law : RowTypeTables x tc prm src) {t : T} {v : Owned}
    (flag : tc.handle t = true) (fit : fitsTy tc t v = true) : ∃ o, v = .handle o := by
  rcases fits_cases fit with ⟨p, _⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h, _⟩
  · exact absurd flag (by rw [(law.primitive t p).1]; decide)
  · exact h
  · rw [flag] at h; cases h

private theorem build {ts : List T} {vs : List Owned} (fit : allFit tc ts vs = true)
    (n i : Nat) (large : (Parts.ofList (vs.map some)).size ≤ n) :
    partsFitF (fitsF tc n) [] i ts (Parts.ofList (vs.map some)) = true := by
  induction ts generalizing vs i with
  | nil => cases vs <;> first | rfl | cases fit
  | cons t ts ih =>
    cases vs with
    | nil => cases fit
    | cons v vs =>
      simp only [allFit, Bool.and_eq_true] at fit
      simp only [List.map_cons, Parts.ofList, Parts.size] at large
      simp only [List.map_cons, Parts.ofList, partsFitF, pathsUnder, List.filterMap_nil,
        Bool.and_eq_true]
      have one := FitEdit.fits_fuel (tc := tc) (t := t) (v := v) ⟨_, fit.1⟩ (k := n) (by omega)
      simp [one, ih fit.2 (i + 1) (by omega)]

/-- A construction needs the node flags in addition to field agreement. -/
theorem construct {t : T} {tag : Nat} {ts : List T} (fields : fieldTypes tc t tag = some ts)
    (flags : flagsFit tc t false tag = true) :
    (tc.variants t = [] → tag = 0) ∧
    ∀ vs, allFit tc ts vs = true → fitsTy tc t (.agg false tag (Parts.ofList (vs.map some))) = true := by
  constructor
  · intro nil
    simp [flagsFit, nil] at flags
    exact flags.2
  intro vs ok
  unfold fieldTypes at fields
  split at fields
  · cases fields
  rename_i tests
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at tests
  obtain ⟨⟨⟨np, nh⟩, nv⟩, ne⟩ := tests
  have none : tc.elem t = Option.none := by simpa using ne
  have parts := build ok (Parts.ofList (vs.map some)).size 0 (by exact Nat.le_refl _)
  apply FitEdit.fits_fuel (k := (Owned.agg false tag (Parts.ofList (vs.map some))).size + 1)
    _ (Nat.lt_succ_self _)
  refine ⟨(Parts.ofList (vs.map some)).size + 1, ?_⟩
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
    np, nh, nv, none, nodeFits, flags, Option.isNone_none, Bool.true_or, Bool.not_false, Bool.true_and]
  cases hv : tc.variants t with
  | nil =>
    simp only [hv] at fields
    split at fields
    · cases fields
    · rename_i no
      cases fields
      simpa only [no, Bool.false_eq_true, ↓reduceIte] using parts
  | cons a l =>
    simp only [hv] at fields
    simp only [fields]
    exact parts

theorem keyRow (inv : Inventory) (t : Ty)
    (h : (rowOf inv t).measures.contains .bytesBounded = true) :
    (rowOf inv t).parts = .noStep ∧ ((rowOf inv t).release == .handle) = false := by
  have all := rowOf_all (P := fun r => !r.measures.contains .bytesBounded ||
    (r.parts == .noStep && !(r.release == .handle))) (by decide +kernel) inv t
  simp only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true] at all
  exact ⟨eq_of_beq all.1,by simpa using all.2⟩

theorem actualKeys (order : EntryOrder) (inv : Inventory) (lengths : Owned → Option (List Nat)) (t : Ty) (v : Owned)
    (key : (L3.actualCells inv lengths).keySet t = true)
    (fit : fitsTy { L3.actualCells inv lengths with entryOrder := order } t v = true) :
    (Prelude.KeySet.ofOwned v).isSome = true := by
  obtain ⟨shape, nh⟩ := keyRow inv t key
  let tc := { L3.actualCells inv lengths with entryOrder := order }
  have el : tc.elem t = none := by simp [tc, L3.actualCells, L3.slotType, elementType, shape]
  have fs : tc.fields t = [] := by simp [tc, L3.actualCells, L3.fieldTypes, shape]
  have vs : tc.variants t = [] := by simp [tc, L3.actualCells, L3.payloadTypes, shape]
  have np : tc.primitive t = false := by
    cases h : tc.primitive t with
    | false => rfl
    | true => exact absurd key (by rw [(actualCells_lawful inv lengths).primitive_not_keySet t h]; decide)
  obtain ⟨hp, tag, ps, rfl⟩ := FitEdit.agg_of_fit (tc := tc) np nh (m := v.size + 1) fit
  change fitsTy tc t _ = true at fit
  change tc.keySet t = true at key
  simp only [fitsTy, fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true,
    ↓reduceIte, el, fs, vs, key, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true] at fit
  exact fit.2.2.1

local instance : DecidableEq Ty := Ty.decEq

/-- Chapter 7 checks the flags of an aggregate source before it checks
the leaves. This is enough together with the actual property table. -/
theorem actual (inv : Inventory) (lengths : Owned → Option (List Nat)) (types : SourceTypes Ty)
    (params : RowParams) (source : Source)
    (read : ∀ ck tag fields t ts,
      resolveCall params source (.node "call" ck) = .construction tag fields →
      types.construction (.node "call" ck) = some t →
      fieldTypes (L3.actualCells inv lengths) t tag = some ts →
      ∃ b parts, srcTyped (L3.actualCells inv lengths) b t (.agg false tag parts) = true) :
    RowTypeTables types (L3.actualCells inv lengths) params source where
  primitive := (actualCells_lawful inv lengths).2.2.2.2.2.1
  keys := actualKeys {} inv lengths
  construction := by
    intro ck tag fields t ts resolves found shape
    obtain ⟨b, parts, typed⟩ := read ck tag fields t ts resolves found shape
    simp only [srcTyped, Bool.and_eq_true] at typed
    exact construct shape typed.1.2.2

end RowTypeTables
end Kernel
