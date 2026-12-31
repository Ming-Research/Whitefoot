import Fixtures.SafetyControls
import Whitefoot.StateReadingProof

/-!
# Readings that are not true of their program

Each reading here is one the library proves true (`StateReadingProof.lean`)
or the zero division's, with one field changed, or the rows with one changed,
and `StateReading` refuses it. One is a small program's of its own, whose
borrow no other condition reads, one returns a borrow, and three change the setting: `StateReading`
refuses a `u64` past its range, `TypesRead` an unknown element and `PlacesRead`
another slot. The last two sections read
the results of a host function in the order of its fields, and in the other, and
the parts that a statement moves.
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

/-- The first case's setting, whose integer types have each integer of their
width and signedness, in range or not. -/
def unbounded : StateSetting :=
  { firstCaseStateSetting with
    typed := fun v t => match v with
      | .int bits signed _ => firstCaseStateSetting.typed (.int bits signed 0) t
      | v => firstCaseStateSetting.typed v t }

/-- No reading into it is true: a `u64` is below 2^64 [TYPE-1]. -/
theorem unbounded_not_reading (src : Source) (prm : RowParams) (sp : SourceStateParams unbounded)
    (bound : List (String × Owned)) : ¬ StateReading src prm sp bound := by
  intro reading
  exact absurd (reading.words (2 ^ 64) (by decide +kernel)) (by decide +kernel)

/-- A reading that types no literal is refused: a loop's update adds the `u64`
literal 1 [GRAM-13]. -/
theorem unstepped_not_reading {σ : StateSetting} (src : Source) (prm : RowParams) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : ¬ StateReading src prm { sp with litTy := fun _ => none } bound := by
  intro reading
  cases reading.step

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

/-! ## Conditions -/

/-- The items of a program whose condition is a `u64`, as a literal. Nothing is
passed on in it but the condition and the returned value. -/
def numberedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let x = 1_u64;",
  "  if x {",
  "    let y = 2_u64;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]))

/-- Its source. -/
def numbered : Source := readSource (.node "program" (CTree.toTreeList numberedItems))

/-- Each other value the program passes on has the type of where it goes, by
its own reading. -/
theorem numbered_rest : (numbered.fns.all fun f =>
    fixesB ((passedEquations firstCaseParams (stateParamsOf firstCaseParams numbered) numbered f).filter
      fun x => decide (x.1 ≠ some firstCaseStateSetting.truth))) = true := by
  decide +kernel

/-- A reading whose condition is no `Bool` is not true. The machine tests the
form of the value alone, so another enum of two variants without payloads
would enter a block over an edge whose act takes a `Bool`. -/
theorem numbered_not_reading (bound : List (String × Owned)) :
    ¬ StateReading numbered firstCaseParams (stateParamsOf firstCaseParams numbered) bound := by
  intro reading
  have all := passed_of_reading reading
  revert all
  decide +kernel

/-! ## Returned borrows -/

/-- A function of two results that returns `first`, and a division that has no
quotient after it. -/
def returnedLines (first : String) : List String := [
  "fn pair(x: u64) -> (first: u64, second: u64) pure {",
  s!"  return {first}, x / 0_u64;",
  "}"
]

/-- The items of its derivation tree where `first` borrows the parameter, as a
literal. -/
def returnedBorrowItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes (returnedLines "&x")))

/-- The items where `first` is the parameter's value. -/
def returnedValueItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes (returnedLines "x")))

/-- The source that returns a borrow. -/
def returnedBorrow : Source := readSource (.node "program" (CTree.toTreeList returnedBorrowItems))

/-- The source that returns the value. -/
def returnedValue : Source := readSource (.node "program" (CTree.toTreeList returnedValueItems))

/-- The source that returns the value meets the condition. -/
theorem returnedValue_owned :
    returnedValue.fns.length = 1 ∧ returnedValue.fns.all returnsOwned = true := by
  decide +kernel

/-- No reading is true of a source that returns a borrow [REF-3], whatever its
setting. The borrow is the first of two expressions, and the second one's row may
stop before anything is returned. -/
theorem returnedBorrow_not_reading {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (bound : List (String × Owned)) : ¬ StateReading returnedBorrow prm sp bound := by
  intro reading
  have all : returnedBorrow.fns.all returnsOwned = true := by
    refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
    by_cases kind : x.2.stmt.prod = "return_stmt"
    · rw [kind, bne_self_eq_false, Bool.false_or, List.all_eq_true]
      exact fun e he => Option.isNone_iff_eq_none.2 (reading.returned f hf x hx kind e he)
    · rw [bne_iff_ne.2 kind, Bool.true_or]
  revert all
  decide +kernel

/-! ## Arguments -/

/-- The items of a program whose call passes one argument more than the function
has parameters. -/
def surplusItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn first(a: u64) -> r: u64 pure {",
  "  return a;",
  "}",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let x = first(a: 1_u64, b: 2_u64);",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]))

/-- Its source. -/
def surplus : Source := readSource (.node "program" (CTree.toTreeList surplusItems))

/-- How many arguments an expression writes to a function of the source, and how
many of them its row evaluates. -/
def passedArguments (src : Source) (e : Tree) : Option (Nat × Nat) :=
  match e.kids with
  | [.node "call" ck] => (callOf firstCaseParams src e).map fun (_, as) => ((callArgs ck).length, as.length)
  | _ => none

/-- The row leaves the second argument out. An owned part moved into it would
stay in the binding that holds it over the call, though the edge ends the
binding. -/
theorem surplus_dropped :
    (surplus.fns.any fun f => (statementsOf f).any fun x =>
      (rowExprs x.2.stmt).any fun e => passedArguments surplus e == some (2, 1)) = true := by
  decide +kernel

/-- No condition on what is passed on sees the argument. -/
theorem surplus_passed : (surplus.fns.all fun f =>
    fixesB (passedEquations firstCaseParams (stateParamsOf firstCaseParams surplus) surplus f)) = true := by
  decide +kernel

/-- Each call of a true reading writes one argument for each parameter. -/
theorem arguments_of_reading {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} (reading : StateReading src prm sp bound) :
    (src.fns.all fun f => (statementsOf f).all fun x => (rowExprs x.2.stmt).all (argumentsRead prm src)) = true := by
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun e he => ?_
  unfold argumentsRead
  split
  · rename_i ck kids
    split
    · rename_i name target
      refine (Option.all_eq_true _ _).mpr fun g found => ?_
      exact beq_iff_eq.mpr (reading.arguments f hf x hx e he ck kids name g target found)
    · rfl
  · rfl

/-- A reading of the program with the argument left over is not true. -/
theorem surplus_not_reading (bound : List (String × Owned)) :
    ¬ StateReading surplus firstCaseParams (stateParamsOf firstCaseParams surplus) bound := by
  intro reading
  have all := arguments_of_reading reading
  revert all
  decide +kernel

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
    (src.fns.all fun f => (typedExprs f).all (borrowRead prm src sp f)) = true := by
  refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
  unfold borrowRead
  split
  · rename_i p ty hp he
    obtain ⟨t, ht, h⟩ := types.borrows f hf x hx p ty hp he
    refine (Option.any_eq_true _ _).mpr ⟨t, ht, ?_⟩
    unfold BorrowTarget at h
    cases e : descriptorBorrow? (prm.storage src) p with
    | none => simp only [e, decide_eq_true_eq] at h ⊢; exact h
    | some d =>
      cases sel : d.selector <;>
        simp only [e, sel, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h ⊢ <;> exact h
  · rfl

/-- The borrow program's own reading passes the check of its borrows, so what
follows is of the changed type. -/
theorem unusedBorrow_borrows : (unusedBorrow.fns.all fun f =>
    (typedExprs f).any (fun x => (borrowedOutright x.2).isSome) &&
      (typedExprs f).all (borrowRead firstCaseParams unusedBorrow (stateParamsOf firstCaseParams unusedBorrow) f)) = true := by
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

/-- The second case's setting with another element type and slot of each
type. -/
abbrev changed (element : MT → Option MT) (slot : MT → Owned → Int → Option Nat) : StateSetting :=
  { secondCaseStateSetting with listedLayout := fun _ => none, element := element, slot := slot }

/-- The second case's reading over such a setting, each type as it was. -/
def changedReading (element : MT → Option MT) (slot : MT → Owned → Int → Option Nat) :
    SourceStateParams (changed element slot) :=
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
    separation := fun _ _ => none
    rowReading := fun _ _ _ => none }

/-- The second case's setting, not knowing the element of an array. -/
abbrev elementless : StateSetting := changed (fun _ => none) secondCaseRelSetting.slot

/-- The second case's reading over that setting. -/
def misselected : SourceStateParams elementless := changedReading (fun _ => none) secondCaseRelSetting.slot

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
      have unmeasured : measured? secondCaseParams secondCaseSource (.node "place" ks) = none := by
        unfold measured?
        cases namedLast? (.node "place" ks) <;> rfl
      obtain ⟨pageTy, _, t, reached, _⟩ := types.parameter_place hf he hb hx unmeasured
        (entriesBorrow?_unkeyed (fun _ => rfl) _) (of_decide_eq_true hr)
      have none_reached : reachedTy (σ := elementless) pageTy (some ty) true [.index "*"] = none := by
        show (elementless.referent ty).bind _ = none
        cases elementless.referent ty <;> rfl
      rw [none_reached] at reached
      exact absurd reached (by simp)
    · exact absurd hr (by simp)

/-! ## The places the rows and the setting select -/

/-- The slot of an array's offset counted from the array's end. -/
def endSlot (t : MT) (w : Owned) (z : Int) : Option Nat :=
  match arrayOf? t with
  | some (_, n) => secondCaseRelSetting.slot t w ((n : Int) - 1 - z)
  | none => none

/-- The second case's setting, finding each element of an array at the slot
of the opposite one. Each type is as it was, and an offset outside the array
still selects no slot. -/
abbrev reversed : StateSetting := changed secondCaseRelSetting.element endSlot

/-- The type of the array `values` refers to. -/
def valuesTy : MT := .owned (arrayTy (.int 64 false) 4)

/-- The type of `values`, a reference to it. -/
def valuesRef : MT := .ref (.one (arrayTy (.int 64 false) 4))

/-- Whether a type is that one. -/
def isValuesRef (t : MT) : Bool := decide (t = valuesRef)

theorem isValuesRef_eq {t : MT} (h : isValuesRef t = true) : t = valuesRef := of_decide_eq_true h

/-- The one step below its base of a place that selects an element of the
parameter `values`, if an expression is one. -/
def elementStep? (f : SourceFn) (x : SPos × Tree) : Option Tree :=
  match x.2.kids with
  | [a] =>
    match a.kids with
    | [p] =>
      match placeBase? f x.1 p with
      | some ("values", true, [s]) => if x.2.prod == "expr" && a.prod == "atom" then some s else none
      | _ => none
    | _ => none
  | _ => none

/-- Whether a step is a subscript by one atom. -/
def oneSubscript (s : Tree) : Bool :=
  match s.kids with
  | [.leaf _, .node _ _, .leaf _] => !hasNode s.kids "range_tail"
  | _ => false

/-- A reading whose setting finds an element at another slot than the rows is
not true of the second case: `values^[0]` reads the array's first slot, and
the setting would give the content of its last. -/
theorem reversed_not_reading (bound : List (String × Owned)) :
    ¬ StateReading secondCaseSource secondCaseParams (changedReading secondCaseRelSetting.element endSlot) bound := by
  intro reading
  have found : (secondCaseSource.fns.any fun f =>
      ((changedReading secondCaseRelSetting.element endSlot).entry f).any (fun sig => sig.params.any fun p =>
        p.1 == "values" && isValuesRef p.2.1) &&
      (typedExprs f).any fun x => (elementStep? f x).any oneSubscript) = true := by
    decide +kernel
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp found
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  cases he : (changedReading secondCaseRelSetting.element endSlot).entry f with
  | none => rw [he] at h₁; exact absurd h₁ (by simp)
  | some sig =>
    rw [he, Option.any_some] at h₁
    obtain ⟨⟨b, ty, byRef⟩, hb, hn⟩ := List.any_eq_true.mp h₁
    obtain ⟨hn, ht⟩ := Bool.and_eq_true_iff.mp hn
    have hn' : b = "values" := eq_of_beq hn
    have ht' : @Eq MT ty valuesRef := isValuesRef_eq ht
    subst hn'
    subst ht'
    obtain ⟨⟨pos, e⟩, hx, hr⟩ := List.any_eq_true.mp h₂
    obtain ⟨rootTy, _, _, given, places⟩ := reading.places.places f hf
    have root := given.parameter he hb
    unfold elementStep? at hr
    split at hr
    · rename_i a ha
      split at hr
      · rename_i p hp
        split at hr
        · rename_i s base
          split at hr
          · rename_i hprods
            obtain ⟨he', ha'⟩ := Bool.and_eq_true_iff.mp hprods
            have shape : e = placeExpr p := by
              cases e with
              | leaf t => exact absurd ha (by simp [Tree.kids])
              | node pe ke =>
                cases a with
                | leaf t => exact absurd hp (by simp [Tree.kids])
                | node pa ka =>
                  have e₁ : ke = [.node pa ka] := ha
                  have e₂ : ka = [p] := hp
                  have e₃ : pe = "expr" := eq_of_beq he'
                  have e₄ : pa = "atom" := eq_of_beq ha'
                  rw [e₁, e₂, e₃, e₄]
                  rfl
            obtain ⟨t, reached, steps⟩ := places _ hx p shape _ _ _ base
            have ht : t = valuesTy := by
              unfold baseTy at reached
              rw [root] at reached
              exact (Option.some.inj reached).symm
            subst ht
            have bracketed : oneSubscript s = true := hr
            have unpaged : pagedAt reversed valuesTy = false := by decide +kernel
            rw [stepsSelect_cons (pageStep_unpaged unpaged s)] at steps
            have step := steps.1
            unfold StepSelects at step
            unfold oneSubscript at bracketed
            split at bracketed
            · rename_i hs
              rw [hs] at step
              have selects : SubscriptSelects secondCaseParams secondCaseSource reversed valuesTy s := step.1
              have slots := selects directSubscript rfl
              have plain : ¬ hasNode s.kids "range_tail" = true := by
                simpa using bracketed
              rw [ite_eq_right plain] at slots
              have zeros : secondCaseTyped (Prelude.arrayFilled 4 (.int 64 false 0)) valuesTy = true :=
                arrayFilled_typed (z := 0) (mtTyped_word.mpr (by decide +kernel))
              obtain ⟨n, h, c, len, _, _, each⟩ := slots (Prelude.arrayFilled 4 (.int 64 false 0)) zeros
              have four : reversed.measure valuesTy "len" (Prelude.arrayFilled 4 (.int 64 false 0)) = some 4 := by
                decide +kernel
              have hn : (n : Int) = 4 := Option.some.inj (len.symm.trans four)
              obtain ⟨k, hk, path⟩ := each 0 (by omega)
              have last : reversed.slot valuesTy (Prelude.arrayFilled 4 (.int 64 false 0)) ((0 : Nat) : Int) = some 3 := by
                decide +kernel
              have hk' : k = 3 := Option.some.inj (hk.symm.trans last)
              subst hk'
              have apart : [Layout.slots, 3] = [Layout.slots, 0] := path
              exact absurd apart (by decide)
            · exact absurd bracketed (by simp)
          · exact absurd hr (by simp)
        · exact absurd hr (by simp)
      · exact absurd hr (by simp)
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
    refine ⟨⟨⟨hn, hp⟩, hr⟩, fun x hx => ?_⟩
    simp only [Bool.not_eq_true', Option.isNone_iff_eq_none]
    exact reading.parameters f hf x hx
  revert all
  decide +kernel

/-! ## The results of a library or host function -/

/-- The items of a program that binds two results of a function it does not
define. -/
def halvesItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let (low, high) = split(value: 3_u64);",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]))

/-- Its source. -/
def halves : Source := readSource (.node "program" (CTree.toTreeList halvesItems))

/-- The function is a host function. -/
def splitTarget : CallTarget := {
  name := "split"
  copy := true
  kind := .host "split" [] false
  params := [("value", .owned)] }

def halvesParams : RowParams :=
  { firstCaseParams with
    callee := fun src path => if path == ["split"] then .external "split" else firstCaseParams.callee src path
    target := fun _ _ => some splitTarget }

/-- The first case's setting, with two fields: `first` before `second`. -/
abbrev halvesSetting : StateSetting :=
  { firstCaseStateSetting with
    field := fun _ name =>
      if name == "first" then some (0, wordMT) else if name == "second" then some (1, wordMT) else none }

/-- A reading that declares `split` with results of these names. -/
def halvesReading (names : List String) : SourceStateParams halvesSetting :=
  { entry := fun _ => none
    declared := fun name =>
      if name == "split" then
        some { params := ["value"], contract := { params := ["value"], result := "", requires := [], ensures := [] },
               resultTy := wordMT, ctx := { results := names.map fun x => (x, wordMT) } }
      else none
    litTy := fun _ => none
    exprTy := fun _ _ _ => none
    refOf := fun _ => none
    stateOf := fun _ => none
    headerInvariants := fun _ _ => []
    localInvariant := fun _ _ => none
    separation := fun _ _ => none
    rowReading := fun _ _ _ => none }

/-- Whether the results of the instance an expression calls, if it calls one,
are the fields of its value in order. -/
def resultsRead {σ : StateSetting} (src : Source) (prm : RowParams) (sp : SourceStateParams σ) (caller : String)
    (e : Tree) : Bool :=
  match (instanceOf? prm src caller none e).bind fun y => sp.declared y.1.name with
  | some d => d.ctx.results.length == 1 ||
      (d.ctx.results.map (·.1)).zipIdx.all fun y => (σ.field d.resultTy y.1).map (·.1) == some y.2
  | none => true

theorem instanceResults_iff {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} :
    InstanceResultsRead src prm sp ↔
      (src.fns.all fun f => (typedExprs f).all fun x => resultsRead src prm sp f.name x.2) = true := by
  constructor
  · intro reading
    refine List.all_eq_true.mpr fun f hf => List.all_eq_true.mpr fun x hx => ?_
    unfold resultsRead
    split
    · rename_i d found
      obtain ⟨⟨t, as⟩, inst, declared⟩ := Option.bind_eq_some_iff.1 found
      by_cases one : d.ctx.results.length = 1
      · exact Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 one))
      · refine Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 fun y mem => beq_iff_eq.2 ?_))
        exact reading f hf x hx t as d inst declared one y.2 y.1 (List.mem_zipIdx_iff_getElem?.1 mem)
    · rfl
  · intro all f hf x hx t as d inst declared several k r at_
    have here := List.all_eq_true.mp (List.all_eq_true.mp all f hf) x hx
    unfold resultsRead at here
    rw [inst, Option.bind_some, declared] at here
    rcases Bool.or_eq_true_iff.1 here with one | each
    · exact absurd (beq_iff_eq.1 one) several
    · exact beq_iff_eq.1 (List.all_eq_true.1 each (r, k) (List.mem_zipIdx_iff_getElem?.2 at_))

/-- The program calls the function and binds what the reading declares, so the
two results below are of that call. -/
theorem halves_called : (halves.fns.any fun f => (typedExprs f).any fun x =>
    (instanceOf? halvesParams halves f.name none x.2).any fun y =>
      ((halvesReading ["first", "second"]).declared y.1.name).any fun d => d.ctx.results.length == 2) = true := by
  decide +kernel

/-- Declared in the order of the fields, the results are read. -/
theorem halves_read : InstanceResultsRead halves halvesParams (halvesReading ["first", "second"]) :=
  instanceResults_iff.2 (by decide +kernel)

/-- Declared in the other order, they are not: the row would write the first
part to the binder of `second`, and the acts would read the second. -/
theorem swapped_not_read : ¬ InstanceResultsRead halves halvesParams (halvesReading ["second", "first"]) := by
  intro reading
  have all := instanceResults_iff.1 reading
  revert all
  decide +kernel

/-! ## The parts a statement moves -/

/-- A call that moves a field of a struct beside every form an offset has: a name, a
field, a range, and the bytes and the borrowed key of a map. -/
def fieldMovedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn part(whole: Pair, runs: &[u64], near: &Near, key: &[u8], i: u64) -> r: unit pure {",
  "  let done = keep(old: move whole.left, a: &runs[i], b: &runs[whole.i], c: &runs[i..whole.i], d: &near^[key], e: &near^[&key^[0_u64..2_u64]]);",
  "  return unit;",
  "}"]))

def fieldMoved : Source := readSource (.node "program" (CTree.toTreeList fieldMovedItems))

/-- An in-place update of an element moves it, and puts a value back. -/
def elementUpdatedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn part(whole: Pair, runs: &[u64], near: &Near, key: &[u8], i: u64) -> r: unit pure {",
  "  set whole.runs[i] = keep(old: move whole.runs[i], a: &runs[i]);",
  "  return unit;",
  "}"]))

def elementUpdated : Source := readSource (.node "program" (CTree.toTreeList elementUpdatedItems))

/-- A call that moves a part of a binding in an offset. -/
def offsetMovedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn part(whole: Pair, runs: &[u64], near: &Near, key: &[u8], i: u64) -> r: unit pure {",
  "  let done = keep(old: move whole.left, a: &runs[move whole.i]);",
  "  return unit;",
  "}"]))

def offsetMoved : Source := readSource (.node "program" (CTree.toTreeList offsetMovedItems))

/-- A call that moves a part through a range. -/
def rangeMovedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes [
  "fn part(whole: Pair, runs: &[u64], near: &Near, key: &[u8], i: u64) -> r: unit pure {",
  "  let done = keep(old: move whole.runs[0_u64..i].left);",
  "  return unit;",
  "}"]))

def rangeMoved : Source := readSource (.node "program" (CTree.toTreeList rangeMovedItems))

/-- The calls and the update are read as operands, so the results below are of
them. -/
theorem parts_moved : ([fieldMoved, elementUpdated, offsetMoved, rangeMoved].all fun src => src.fns.any fun f =>
    (fnPositions f).any fun pos => (stmtAt f.body pos).any fun s0 => (rowExprs s0.stmt).any fun e =>
      (operandsOf e).any fun a => (movedPart? a).isSome) = true := by
  decide +kernel

/-- A field is moved as an operand, and no offset moves a part. -/
theorem field_moved_directly : PartsMovedDirectly fieldMoved :=
  partsDirect_iff.2 (by decide +kernel)

/-- An in-place update of an element is allowed. -/
theorem element_updated_directly : PartsMovedDirectly elementUpdated :=
  partsDirect_iff.2 (by decide +kernel)

/-- An offset that moves a part is refused [OWN-16]. -/
theorem offset_moved_refused : ¬ PartsMovedDirectly offsetMoved := by
  rw [partsDirect_iff]
  decide +kernel

/-- So is a part moved out of an element of a range [WIN-3]. -/
theorem range_moved_refused : ¬ PartsMovedDirectly rangeMoved := by
  rw [partsDirect_iff]
  decide +kernel

end Kernel.StateReadingControls
