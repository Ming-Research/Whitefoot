import Fixtures.SafetyControls
import Whitefoot.StateReadingProof

/-!
# Readings that are not true of their program

Each reading here is one the library proves true (`StateReadingProof.lean`)
or the zero division's, with one field changed, or the rows with one changed,
and `StateReading` refuses it. One is a small program's of its own, whose
borrow no other condition reads, and one changes the setting, which `TypesRead`
refuses.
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

/-! ## Borrows and places -/

/-- The lines of a program that borrows a binding and does not use the
reference. -/
def unusedBorrowLines : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let x = 1_u64;",
  "  let r = &x;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The items of its derivation tree, as a literal. -/
def unusedBorrowItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes unusedBorrowLines))

/-- Its source. -/
def unusedBorrow : Source := readSource (.node "program" (CTree.toTreeList unusedBorrowItems))

/-- The borrow program's reading with `u8` as the type of each borrow and no
type of a reference to any. -/
def misborrowed : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf firstCaseParams unusedBorrow
  { sp with
    refOf := fun _ => none
    exprTy := fun f pos e => if (borrowedOutright e).isSome then some (MT.owned (.int 8 false)) else sp.exprTy f pos e }

/-- Each borrow of a true reading has the type of a reference to its place. -/
theorem borrows_of_types {σ : StateSetting} [DecidableEq σ.Ty] {src : Source} {prm : RowParams}
    {sp : SourceStateParams σ} (types : TypesRead src prm sp) :
    (src.fns.all fun f => (typedExprs f).all (borrowRead sp f)) = true := by
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
  unfold borrowRead
  split
  · rename_i p ty hp he
    obtain ⟨t, ht, h⟩ := types.borrows f hf x hx p ty hp he
    simp [ht, h]
  · rfl

/-- The borrow program's own reading passes the check of its borrows, so what
follows is of the changed type. -/
theorem unusedBorrow_borrows : (unusedBorrow.fns.all fun f =>
    (typedExprs f).any (fun x => (borrowedOutright x.2).isSome) &&
      (typedExprs f).all (borrowRead (stateParamsOf firstCaseParams unusedBorrow) f)) = true := by
  decide +kernel

/-- A value of the misread type is passed on nowhere, so no other condition
on where values go sees it. -/
theorem misborrowed_passed :
    (unusedBorrow.fns.all fun f => fixesB (passedEquations firstCaseParams misborrowed unusedBorrow f)) = true := by
  decide +kernel

/-- A reading that gives a borrow a type that refers to nothing is not true,
though it gives no type of a reference to compare it with. -/
theorem misborrowed_not_reading (bound : List (String × Owned)) :
    ¬ StateReading unusedBorrow firstCaseParams misborrowed bound := by
  intro reading
  have all := borrows_of_types reading.types
  revert all
  decide +kernel

/-- The second case's setting, not knowing the element of an array. -/
def elementless : StateSetting := { secondCaseStateSetting with element := fun _ => none }

/-- The second case's reading over that setting, each type as it was. -/
def misselected : SourceStateParams elementless :=
  let sp := secondCaseStateParams secondCaseSource
  { entry := fun f => (sp.entry f).map fun sig => { fn := sig.fn, params := sig.params, contract := sig.contract, ctx := {} }
    declared := fun name => (sp.declared name).map fun d =>
      { params := d.params, contract := d.contract, resultTy := d.resultTy,
        ctx := { params := d.ctx.params, results := d.ctx.results } }
    litTy := sp.litTy
    exprTy := sp.exprTy
    refOf := sp.refOf
    stateOf := sp.stateOf
    headerInvariants := fun _ _ => []
    localInvariant := fun _ _ => none
    rowReading := fun _ _ _ => none }

/-- Whether an expression reads an element of the parameter `values`. -/
def readsElement (f : SourceFn) (x : SPos × Tree) : Bool :=
  match x.2 with
  | .node "expr" [.node "atom" [.node "place" ks]] =>
    decide (placeParts f x.1 (.node "place" ks) = some ("values", true, [.index "*"]))
  | _ => false

/-- Types under which the setting knows no element of an array are not true of
the second case: `values^[i]` then reaches none. -/
theorem misselected_not_types : ¬ TypesRead secondCaseSource secondCaseParams misselected := by
  intro types
  have found : (secondCaseSource.fns.any fun f => (misselected.entry f).any (fun sig =>
      sig.params.any (·.1 == "values")) && (typedExprs f).any (readsElement f)) = true := by
    decide +kernel
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp found
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  cases he : misselected.entry f with
  | none => rw [he] at h₁; exact absurd h₁ (by simp)
  | some sig =>
    rw [he, Option.any_some] at h₁
    obtain ⟨⟨b, ty, byRef⟩, hb, hn⟩ := List.any_eq_true.mp h₁
    have hn' : b = "values" := eq_of_beq hn
    subst hn'
    obtain ⟨⟨pos, e⟩, hx, hr⟩ := List.any_eq_true.mp h₂
    unfold readsElement at hr
    split at hr
    · rename_i ks heq
      have heq' : e = placeExpr (.node "place" ks) := heq
      subst heq'
      obtain ⟨t, reached, _⟩ := types.parameter_place hf he hb hx (of_decide_eq_true hr)
      have none_reached : reachedTy (σ := elementless) (some ty) true [.index "*"] = none := by
        show (elementless.referent ty).bind _ = none
        cases elementless.referent ty <;> rfl
      rw [none_reached] at reached
      exact absurd reached (by simp)
    · exact absurd hr (by simp)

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
