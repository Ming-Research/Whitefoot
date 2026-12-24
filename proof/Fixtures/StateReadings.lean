import Fixtures.SafetyControls
import Whitefoot.StateReadingProof

/-!
# Readings that are not true of their program

Each reading here is one the library proves true (`StateReadingProof.lean`)
or the zero division's, with one field changed, and `StateReading` refuses it.
-/

namespace Kernel.StateReadingControls

/-- The reading under which the unsafe program is accepted
(`SafetyControls.misreading_not_neverStuck`) is not true of the operation
table: its `/` has no result at operands outside the row's Domain. -/
theorem undomained_not_reading (bound : List (String × Owned)) :
    ¬ StateReading SafetyControls.zeroDivisionCode.source firstCaseParams SafetyControls.undomained bound := by
  intro reading
  have h := reading.always {} "/" [] rfl [] rfl (fun _ _ h => absurd h List.not_mem_nil)
  revert h
  decide +kernel

/-- The first case's reading with every expression's type left out. -/
def untyped : SourceStateParams firstCaseStateSetting :=
  { stateParamsOf firstCaseParams firstCaseSource with exprTy := fun _ _ _ => none }

/-- An expression's type is what the declarations fix, so a reading without
types is not true of the first case. -/
theorem untyped_not_reading (bound : List (String × Owned)) :
    ¬ StateReading firstCaseSource firstCaseParams untyped bound := by
  intro reading
  have all : (firstCaseSource.fns.all fun f =>
      (expressionsOf f).all (typeRead firstCaseParams untyped firstCaseSource f)) = true := by
    refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
    unfold typeRead
    cases h : writtenType firstCaseParams untyped firstCaseSource f x.1 x.2 with
    | none => rfl
    | some ty => simp only [Option.all_some, decide_eq_true_eq]; exact reading.types f hf x hx ty h
  revert all
  decide +kernel

/-- The second case's reading with a reference parameter entered as a
value. -/
def byValue : SourceStateParams secondCaseStateSetting :=
  let sp := secondCaseStateParams secondCaseSource
  { sp with entry := fun f => (sp.entry f).map fun sig => { sig with params := sig.params.map fun p => (p.1, p.2.1, false) } }

/-- A reading that enters a function with a parameter of another mode is not
true of the second case. -/
theorem byValue_not_reading (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams byValue bound := by
  intro reading
  have all : (secondCaseSource.fns.all (entryRead byValue)) = true := by
    refine List.all_eq_true.mpr fun f hf => ?_
    obtain ⟨sig, he, hn, hp, hr⟩ := reading.entry f hf
    unfold entryRead
    rw [he]
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨hn, hp⟩, hr⟩
  revert all
  decide +kernel

end Kernel.StateReadingControls
