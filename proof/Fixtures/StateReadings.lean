import Fixtures.SafetyControls
import Whitefoot.StateReadingProof

/-!
# Readings that are not true of their program

Each reading here is one the library proves true (`StateReadingProof.lean`)
or the zero division's, with one field changed, or the rows with one changed,
and `StateReading` refuses it.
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

/-! ## The operation table -/

/-- The first case's rows, with a `/` that has a result at no operands. -/
def undividing : RowParams :=
  { firstCaseParams with
    operation := fun row targs ws =>
      if row == "/" then .error "no quotient" else firstCaseParams.operation row targs ws }

/-- No reading is true whose rows do not run the operation table at its value
rows, whatever its setting: the table gives `6 / 3`. Acceptance derives the
table's Domain, which says nothing of another `/`. -/
theorem undividing_not_reading {σ : StateSetting} (src : Source) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : ¬ StateReading src undividing sp bound := by
  intro reading
  have h := congrArg (fun r => r.toOption.isSome)
    (reading.table "/" [] [.int 64 false 6, .int 64 false 3] .div (by decide +kernel))
  revert h
  decide +kernel

/-! ## The types -/

/-- A reading that is true gives each value that is passed on the type of
where it goes. -/
theorem passed_of_reading {σ : StateSetting} [DecidableEq σ.Ty] {src : Source} {prm : RowParams}
    {sp : SourceStateParams σ} {bound : List (String × Owned)} (reading : StateReading src prm sp bound) :
    (src.fns.all fun f => fixesB (passedEquations prm sp src f)) = true :=
  List.all_eq_true.mpr fun f hf => fixesB_iff.mpr (reading.types.passed f hf)

/-- The first case's reading with every expression's type left out. -/
def untyped : SourceStateParams firstCaseStateSetting :=
  { stateParamsOf firstCaseParams firstCaseSource with exprTy := fun _ _ _ => none }

/-- A reading without types is not true of the first case: what a function
returns has the declared type. -/
theorem untyped_not_reading (bound : List (String × Owned)) :
    ¬ StateReading firstCaseSource firstCaseParams untyped bound := by
  intro reading
  have all := passed_of_reading reading
  revert all
  decide +kernel

/-- The second case's reading with `Bool` as the result type of `total`,
which declares `u64`. Its context's result has the same wrong type, so the
reading agrees with itself. -/
def misreturning : SourceStateParams secondCaseStateSetting :=
  let sp := secondCaseStateParams secondCaseSource
  { sp with
    declared := fun name =>
      if name == "total" then
        (sp.declared name).map fun d =>
          { d with resultTy := MT.owned Ty.bool,
                   ctx := { d.ctx with results := d.ctx.results.map fun r => (r.1, MT.owned Ty.bool) } }
      else sp.declared name }

/-- A reading that gives a function another result type than its declaration
is not true of the second case. -/
theorem misreturning_not_reading (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams misreturning bound := by
  intro reading
  have all := passed_of_reading reading
  revert all
  decide +kernel

/-- The second case's reading with `u64` as the type of each expression that
is an array, the call `array_filled::<u64, 4>(..)` among them. -/
def misfilled : SourceStateParams secondCaseStateSetting :=
  let sp := secondCaseStateParams secondCaseSource
  { sp with exprTy := fun f pos e => (sp.exprTy f pos e).map fun t => if (arrayOf? t).isSome then wordMT else t }

/-- `u64` as a type of the second case's setting. -/
def wordTy : secondCaseStateSetting.Ty := wordMT

/-- A reading that gives a call no declaration names a type its value is not
of is not true of the second case: `array_filled` of a `u64` is no `u64`. -/
theorem misfilled_not_reading (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams misfilled bound := by
  intro reading
  have found : (secondCaseSource.fns.any fun f => (typedExprs f).any fun x =>
      match rowApplied secondCaseParams secondCaseSource x.2, misfilled.exprTy f x.1 x.2 with
      | some (r, [a]), some ty => r == "array_filled u64 4" && decide (ty = wordTy) &&
          decide (operandTy misfilled f x.1 a = some wordTy)
      | _, _ => false) = true := by
    decide +kernel
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp found
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i r a ty hr he
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hty⟩, ha⟩ := h
    have typed := reading.types.rows f hf x hx _ _ ty [wordTy] [.int 64 false 0] _ hr he
      (by simp [ha]) ⟨rfl, fun p hp => by
        cases List.mem_singleton.mp hp
        show mtTyped (.int 64 false 0) wordMT = true
        exact mtTyped_word.mpr (by decide +kernel)⟩ (secondCase_fills 0)
    rw [hty] at typed
    revert typed
    decide +kernel
  · exact absurd h (by simp)

/-! ## The entries -/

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
