module

import all Init.Data.String.Defs
public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.StateReadingProof
public import Whitefoot.ChapterSettingProof.Rows
public import Whitefoot.RowReasons.Defs
public import Whitefoot.CallProof.NodeEnds

/-! # Scalar laws of the program reader

The chapter and the rows use the same operation table. No completeness
condition on the body reading is needed for these projections. -/

@[expose] public section


namespace Kernel.ReadProgram.Laws
variable (b : Built) (o : Outer) (sel : Selected)
local notation "prm" => rowInputs b o sel
local notation "src" => b.source
variable (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "σ" => I.chapterSetting

theorem StateReading.table (row : String) (targs : List String) (ws : List Owned) (op : Op)
    (_ : OpFamily.ofSpelling? row = some (.op op)) :
    (prm).operation row targs ws = tableOperation row targs ws := rfl

theorem StateReading.operation (r : String) (ws : List Owned) :
    (σ).apply r ws = ((prm).operation (rowKeyParts r).1 (rowKeyParts r).2 ws).toOption := rfl

theorem StateReading.references (t u : MT) (h : (sp).refOf t = some u) : (σ).referent u = some t := by
  change referenceTo t = some u at h
  cases t with
  | owned t => cases h; cases t <;> rfl
  | _ => cases h

theorem StateReading.states (t u : MT) (h : (sp).stateOf t = some u) (w : Owned)
    (hw : (σ).typed w t = true) : ∃ id, w = .handle id := by
  change sharedState t = some u at h
  unfold sharedState at h
  split at h
  · cases w with
    | handle id => exact ⟨id, rfl⟩
    | _ => exact (Bool.false_ne_true hw).elim
  · cases h

theorem StateReading.integers (bits : Nat) (signed : Bool) (z : Int) (ty : MT)
    (h : (σ).typed (.int bits signed z) ty = true) : ty = (σ).int bits signed :=
  ChapterInput.int_type (I := I) h

theorem StateReading.unmeasured (bits : Nat) (signed : Bool) (m : String) (w : Owned) :
    (σ).measure ((σ).int bits signed) m w = none := by
  have h : measuresOf I.inv (.int bits signed) = [] := by
    unfold measuresOf rowOf
    split <;> first | contradiction | rfl
  change (I.measureNat (.owned (.int bits signed)) m w).map Int.ofNat = none
  simp [ChapterInput.measureNat, ChapterInput.measureCell, h]

theorem StateReading.counts (z : Int) (h : inRange 64 false z = true) :
    (σ).typed (.int 64 false z) ((σ).int 64 false) = true := h

private theorem wordFit {z : Int} (h : I.typed (.int 64 false z) wordMT = true) :
    inRange 64 false z = true := h

theorem StateReading.lengths (n : Nat) (z : Int) (ty : MT)
    (h : (σ).typed (.int 64 false z) ty = true) (hn : (n : Int) ≤ z) :
    typedHeld σ (.owned (.int 64 false n)) ((σ).int 64 false) = true := by
  cases StateReading.integers I _ _ _ _ h
  have hz := wordFit I h
  have fit : inRange 64 false n = true := by
    simp [inRange] at hz ⊢
    omega
  refine Bool.and_eq_true_iff.mpr ⟨?_, StateReading.counts I _ fit⟩
  change (decide ((0 : Int) ≤ n) && decide ((n : Int) ≤ (2 : Int) ^ 64 - 1)) = true
  simp [inRange] at fit ⊢
  omega

theorem TypesRead.unit (ty : MT) (h : (sp).litTy .unit = some ty) : (σ).typed .unit ty = true := by
  cases h
  rfl

theorem TypesRead.one (ty : MT) (h : (sp).litTy (.int 64 false 1) = some ty) :
    (σ).typed (.int 64 false 1) ty = true := by
  cases h
  exact StateReading.counts I _ (by decide)

theorem TypesRead.next (ty : MT) (w z : Owned) (h : (sp).litTy (.int 64 false 1) = some ty)
    (hw : (σ).typed w ty = true)
    (app : (σ).apply (rowKeyOf "+" []) [w, .int 64 false 1] = some z) : (σ).typed z ty = true := by
  cases h
  obtain ⟨x, rfl⟩ := ChapterInput.typed_integer (I := I) (b := 64) (s := false) hw
  have got := wordRow_typed rows_add Values.exact2_typed.1 (by rfl)
    (mtTyped_u64 (wordFit I hw)) word_one (table_applies spelled_add app)
  obtain ⟨y, rfl⟩ := mtTyped_int got
  exact StateReading.counts I _ (mtTyped_inRange got)

theorem queries : QueriesRead (σ).toRelSetting MT.ownedTy? where
  ints _ _ := rfl
  named := by
    intro n T t h ht
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp (show (numTyNamed? n).map MT.owned = some T from h)
    cases ht
    exact hu
  value h := rowValue_back h

theorem enriched {st : State σ} {r : String} {args : List String} {inv : Inventory}
    {bounds : List Bound} {occ : Occurrence}
    (h : (sp).rowReading st r args = some (.occurrence inv bounds occ)) :
    ∃ raw, readOccurrence MT.ownedTy? st r args = some raw ∧ occ = withIntervals st args raw := by
  change (readOccurrence MT.ownedTy? st r args).map
    (fun raw => RowReading.occurrence I.inv [] (withIntervals st args raw)) = _ at h
  obtain ⟨raw, read, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact ⟨raw, read, rfl⟩

theorem StateReading.occurrence : ∃ ownTy : (σ).Ty → Option Ty,
    (∀ (t : (σ).Ty) (bits : Nat) (signed : Bool) (w : Owned), ownTy t = some (.int bits signed) →
      (σ).typed w t = true → ∃ z, w = .int bits signed z) ∧
    QueriesRead (σ).toRelSetting ownTy ∧
    ∀ (st : State σ) (r : String) (args : List String) (inv : Inventory) (bounds : List Bound) (occ : Occurrence),
      (sp).rowReading st r args = some (.occurrence inv bounds occ) →
      ∃ raw, readOccurrence ownTy st r args = some raw ∧ (occ = raw ∨ occ = withIntervals st args raw) := by
  refine ⟨MT.ownedTy?, ?_, queries I, ?_⟩
  · intro t bits signed w ht hw
    cases ownedTy_some ht
    exact ChapterInput.typed_integer (I := I) hw
  · intro st r args inv bounds occ h
    obtain ⟨raw, read, eq⟩ := enriched b o p I h
    exact ⟨raw, read, .inr eq⟩

theorem StateReading.always (st : State σ) (r : String) (args : List String)
    (h : (sp).rowReading st r args = some .always) :
    ∀ ws : List Owned, ws.length = args.length →
      (∀ x w, (x, w) ∈ args.zip ws → ∃ t, st.tyOf (st.canon x) = some t ∧ (σ).typed w t = true) →
      ((σ).apply r ws).isSome = true := by
  change (readOccurrence MT.ownedTy? st r args).map
    (fun raw => RowReading.occurrence I.inv [] (withIntervals st args raw)) = some .always at h
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq

theorem ReaderTexts.outcome (v : Owned) (why : String) (h : (prm).outcome src v = .error why) :
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts := by
  rw [CallProof.outcome_error (okTag := Prelude.okTag) (errTag := Prelude.errTag) (v := v) h]
  decide +kernel

private theorem suffixText (a x : String)
    (entry : ∃ y ∈ stopTable, ReasonText.around "" a ∈ y.2)
    (apart : ∀ t ∈ contextTexts, (ReasonText.around "" a).matches t = false) :
    stuckOwner (x ++ a) ≠ none ∧ stuckOwner (x ++ a) ≠ some .contexts := by
  simpa using other_of_around entry apart (matches_around "" x a)

theorem ReaderTexts.operation (row : String) (ts : List String) (ws : List Owned) (why : String)
    (h : (prm).operation row ts ws = .error why) :
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts := by
  change tableOperation row ts ws = .error why at h
  unfold tableOperation at h
  split at h
  · split at h
    · cases h
      exact other_of_around (b := "a type argument of ") (a := " that is no numeric type")
        (by decide +kernel) (by decide +kernel) (matches_around _ row _)
    · split at h
      · cases h
      · cases h
        exact other_of_around (b := "the domain of ") (a := "'s row does not hold at its operands")
          (by decide +kernel) (by decide +kernel) (matches_around _ row _)
      · cases h
        exact other_of_around (b := "no row of ") (a := " takes these operands")
          (by decide +kernel) (by decide +kernel) (matches_around _ row _)
  · cases h
    exact suffixText " is called through its record" row (by decide +kernel) (by decide +kernel)
  · cases h
    exact suffixText " names no row of the operation table" row (by decide +kernel) (by decide +kernel)

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws

private theorem scopeReason (name : String) :
    stuckOwner ("the name " ++ name ++ " is not in scope") ≠ none ∧
    stuckOwner ("the name " ++ name ++ " is not in scope") ≠ some .contexts :=
  other_of_around (b := "the name ") (a := " is not in scope")
    (by decide +kernel) (by decide +kernel) (matches_around _ name _)

private theorem unresolved (hosts : List String) (src : Source) (path : List String) (why : String)
    (h : calleeAt hosts src path = .unresolved why) :
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts := by
  unfold calleeAt at h
  repeat' first | contradiction | split at h
  all_goals cases h
  all_goals first | exact scopeReason _ | exact scopeReason (String.intercalate "::" path)

theorem ReaderTexts.callee (b : Built) (o : Outer) (sel : Selected) (path : List String) (why : String)
    (h : (rowInputs b o sel).callee b.source path = .unresolved why) :
    stuckOwner why ≠ none ∧ stuckOwner why ≠ some .contexts :=
  unresolved ((b.callables.filter (fun c : Callable => !c.bodied)).map Callable.name) b.source path why h

end Kernel.ReadProgram.Laws
