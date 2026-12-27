import Fixtures.ReturnedOperations
import Whitefoot.StateReadingProof
import Whitefoot.OpProof.DomainFailure

/-!
# Controls of `RowsTake`

`RowTakesActs` (`Whitefoot/DescribeStatements.lean`) says that a row takes the
acts of its edge, and that a strand stopped by an operation reached a site
that is undefined. Each program here has a reading of places, or a premise,
under which that is false (#1911).

- The place of every root an arrival is read with is compared, by whatever
  name (`Settles`), and only the acts `places` names give one. Read where the
  binding `r` points now, the name `r@[1]^` would have no place before
  `let r = &a;` and one after it, and an assignment to an atomic statement's
  binding would move the statement's state. `placesAt` reads neither so.
- A reading may declare what a call resolves to an operation. The call then
  owes what the declaration requires, and no act applies the operation, so
  where the operation has a Domain of its own nothing refuses an operand
  outside it and no site stands for the stop. `StateReading.total` refuses
  such a reading.
-/

namespace DescribeCounterexamples

open Kernel

/-! ## The place of a name an ordinary reference binding gives -/

/-- Whether an act gives root `r` a place. -/
def places {σ : StateSetting} (r : String) : Act σ → Bool
  | .declare _ root _ _ | .atomic root _ _ _ => root == r
  | _ => false

theorem place_kept_by_act {σ : StateSetting} {st : State σ} {v : SValuation} {a a' : ArrivalAt σ} {act : Act σ}
    {r : String} (h : ActTaken σ st v a a' act) (hr : places r act = false) : a'.place r = a.place r := by
  cases act with
  | write root place w ver =>
    obtain ⟨_, _, _, _, _, _, hs, _⟩ := h
    exact congrFun hs.2.1 r
  | through ref place w ver =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := h
    exact congrFun hs.2.1 r
  | declare y root x ver =>
    obtain ⟨_, _, _, _, _, hp, _⟩ := h
    exact hp r fun e => by simp [places, e] at hr
  | atomic root ver ty site =>
    obtain ⟨_, _, _, _, _, hp, _⟩ := h
    exact hp r fun e => by simp [places, e] at hr
  | branch c truth site => exact congrArg (·.place r) h.2.2
  | _ => exact congrArg (·.place r) h.1

/-- Acts that give a name no place leave the place it has, where some
valuation is admitted after them. -/
theorem place_kept {σ : StateSetting} {st : State σ} {acts : List (Act σ)} {a a' : ArrivalAt σ}
    {prior out : SValuation → Prop} {r : String} (h : ActsTaken σ st acts a a' prior out)
    (hr : ∀ act ∈ acts, places r act = false) (hw : ∃ w, out w) :
    a'.place r = a.place r ∧ ∃ v, prior v := by
  induction h with
  | nil st a prior => exact ⟨rfl, hw⟩
  | cons st act acts a a' a'' prior out _ _ ih =>
    obtain ⟨hp, _, v, _, hv, _, _, ht, _⟩ := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hw
    exact ⟨hp.trans (place_kept_by_act ht (hr act List.mem_cons_self)), v, hv⟩
  | known st act acts a a' a'' prior x h out _ _ _ ih =>
    obtain ⟨hp, _, ⟨v, _, hv, _, _, ht, _⟩, _⟩ := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hw
    exact ⟨hp.trans (place_kept_by_act ht (hr act List.mem_cons_self)), v, hv⟩

/-- A program whose `main` begins with these statements. -/
def mainWith (body : List String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn main() -> status: std::process::ExitStatus pure {"] ++ body ++ [
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))))

def borrowing : Source := mainWith ["  let a = 1_u64;", "  let r = &a;", "  let b = r^;"]

/-- What each arrival of a source's run at a statement of `main` reads, in
order: the statement's position, the activation and the arrival. -/
def arrivals (src : Source) : List (SPos × ArrivalAt firstCaseStateSetting) :=
  let c : SourceCodeK := { source := src, params := firstCaseParams }
  let sym := ReturnedOperationsProbe.sym src
  (arrivalsOf firstCaseStateSetting ValidityDigest.ofTrace sym.joinOf sym.preds sym.opens referentBinding
    (FirstCaseProbe.picked c {} 200 (Machine.start c))).map fun (p, a) => (p.pos, a)

/-- The name of what the binding of the second statement refers to. -/
def pointed : String := referentName (binderName "r" [1])

-- The name keeps one place, which holds nothing.
#guard (arrivals borrowing).map (·.1) == [[0], [1], [2], [3]]
#guard (arrivals borrowing).all fun (_, a) => a.place pointed == some (Place.binding ([], 0) pointed)

-- The statement has an edge, and no act of the code gives the name a place.
#guard
  let c := ReturnedOperationsProbe.sym borrowing
  !(c.actsFrom { fn := "main", pos := [1] }).isEmpty &&
    (c.table.map (·.1)).all fun p => (c.actsFrom p).all (·.all fun act => !places pointed act)

-- Acceptance names nothing against the program's code.
#guard ReturnedOperationsProbe.flow borrowing == []

/-! ## The place of the state an atomic statement opened -/

/-- The statements of an atomic block that points its binding at another
place [REF-1]. -/
def pointsAway : List String :=
  ["  atomic value = &cell {", "    set value^ = 1_u64;", "    set value = &y;", "    let c = value^;", "  }"]

def cellAndY : List String := ["  let cell = shared_new::<u64>(value: 0_u64);", "  let y = 3_u64;"]

def rebinding : Source := mainWith (cellAndY ++ pointsAway)

/-- The same block, entered in two rounds of a loop. -/
def rebindingTwice : Source := mainWith (cellAndY ++ ["  for (i in 0_u64..2_u64) {"] ++ pointsAway ++ ["  }"])

/-- The state's root, of the atomic statement at `pos`. -/
def openedAt (pos : SPos) : String := referentName (binderName "value" (pos ++ [0]))

/-- Whether the root of the state the statement at `pos` opened is read at the
state of an object, and whether the statement's binding points there, at each
arrival of a source's run in the block. -/
def atObject (src : Source) (pos : SPos) : List (SPos × Bool × Bool) :=
  ((arrivals src).filter fun (p, _) => p.length > pos.length + 1 && p.take (pos.length + 1) == pos ++ [0]).map fun (p, a) =>
    (p.drop (pos.length + 1), (a.place (openedAt pos)).any (fun q => match q.root with | .state _ => true | _ => false),
      a.place (openedAt pos) == referredPlace a.store ([], 0) (binderName "value" (pos ++ [0])))

-- The assignment points the binding away, and the root stays at the object.
#guard atObject rebinding [2] == [([0], true, true), ([1], true, true), ([2], true, false)]
#guard atObject rebindingTwice [2, 0, 0] ==
  [([0], true, true), ([1], true, true), ([2], true, false), ([0], true, true), ([1], true, true), ([2], true, false)]

-- One act gives the root a place, the statement's.
#guard
  let c := ReturnedOperationsProbe.sym rebinding
  !(c.actsFrom { fn := "main", pos := [2, 0, 1] }).isEmpty &&
    ((c.table.map (·.1)).filter fun p => (c.actsFrom p).any (·.any (places (openedAt [2])))) == [{ fn := "main", pos := [2] }]

#guard ReturnedOperationsProbe.flow rebinding == []
#guard ReturnedOperationsProbe.flow rebindingTwice == []

/-! ## A declared row of the operation table -/

def shifting : Source := mainWith ["  let a = ishl(1_u64, 64_u32);"]

/-- The first case's parameters, with `ishl` resolved to its row. -/
def shiftParams : RowParams :=
  { firstCaseParams with
    callee := fun src path => if path == ["ishl"] then .operation "ishl" else firstCaseParams.callee src path }

/-- The reading of `shifting`, with or without a declaration of `ishl` that
requires nothing. -/
def shiftReading (declares : Bool) : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf shiftParams shifting
  let word := MT.owned (.int 64 false)
  { sp with declared := fun name =>
      if declares && name == "ishl" then
        some { params := ["a", "b"], contract := { params := ["a", "b"], result := "z", requires := [], ensures := [] },
               resultTy := word, ctx := { params := [("a", word), ("b", MT.owned (.int 32 false))], results := [("z", word)] } }
      else sp.declared name }

/-- What the checks refuse of a source's reading: the applications of rows,
the calls, and what the code leaves out; and how many edges apply `row`. -/
def judged (prm : RowParams) (sp : SourceStateParams firstCaseStateSetting) (src : Source) (row : String) : List Nat :=
  let c := srcCode prm sp src
  let states := statesOf c firstCaseDerives
  [(rowRejections sp c firstCaseDerives).length, (callRejections c firstCaseDerives).length,
   (missingCalls prm sp src c).length, (unformedCalls c states).length,
   (incompleteFlow prm src c states).length,
   ((c.table.map (·.1)).filter fun p => (c.actsFrom p).any fun acts => (actsBeforeRow row acts).isSome).length]

/-- Whether a source's run stops at the Domain of `row`. -/
def stopsAt (prm : RowParams) (src : Source) (row : String) : Bool :=
  let c : SourceCodeK := { source := src, params := prm }
  (List.range 6).any fun n =>
    match divisionAfter c (List.replicate n []) with
    | some m => stuckFor c m [] (domainFailureText row)
    | none => false

-- Without the declaration the row's Domain is judged and refused; with it
-- nothing is refused and no act applies the row. The run stops either way.
#guard judged shiftParams (shiftReading false) shifting "ishl" == [1, 0, 0, 0, 0, 1]
#guard judged shiftParams (shiftReading true) shifting "ishl" == [0, 0, 0, 0, 0, 0]
#guard stopsAt shiftParams shifting "ishl"
#guard stuckOwner (domainFailureText "ishl") == some .operations

theorem shift_declared (bound : List (String × Owned)) :
    ¬ StateReading shifting shiftParams (shiftReading true) bound := by
  intro h
  refine h.total ["ishl"] "ishl" (by simp [shiftParams]) (by simp [shiftReading]) [] [.int 64 false 1, .int 32 false 64] (domainFailureText "ishl") ?_ ?_
  · have spelled : OpFamily.ofSpelling? "ishl" = some (.op .ishl) := by decide +kernel
    show firstCaseParams.operation "ishl" [] [.int 64 false 1, .int 32 false 64] = .error (domainFailureText "ishl")
    rw [firstCase_table "ishl" [] _ .ishl spelled]
    exact (tableDomainFailure _ _ _).mpr ⟨.ishl, [], spelled, rfl, by decide +kernel, by decide +kernel⟩
  · decide +kernel

-- Without the declaration the condition says nothing of the row.
#guard ((shiftReading false).declared "ishl").isNone

/-! ## A function of the source read as an operation -/

def renamed : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    "fn over(a: u64) -> r: u64 pure {", "  return a;", "}",
    "fn main() -> status: std::process::ExitStatus pure {", "  let a = over(a: 1_u64);",
    "  return std::process::exit_status(code: 0_u8);", "}"])))

/-- The first case's parameters, with a call of `over` resolved to an
operation of that name whose Domain holds nowhere. -/
def renamedParams : RowParams :=
  { firstCaseParams with
    callee := fun src path => if path == ["over"] then .operation "over" else firstCaseParams.callee src path
    operation := fun row targs ws =>
      if row == "over" then .error (domainFailureText "over") else firstCaseParams.operation row targs ws }

def renamedReading : SourceStateParams firstCaseStateSetting := stateParamsOf renamedParams renamed

-- The function's own declaration makes the call one that owes nothing, and
-- nothing is refused.
#guard (renamedReading.declared "over").isSome
#guard judged renamedParams renamedReading renamed "over" == [0, 0, 0, 0, 0, 0]
#guard stopsAt renamedParams renamed "over"

theorem renamed_declared (bound : List (String × Owned)) (declared : (renamedReading.declared "over").isSome = true) :
    ¬ StateReading renamed renamedParams renamedReading bound := by
  intro h
  refine h.total ["over"] "over" (by simp [renamedParams]) declared [] [] (domainFailureText "over")
    (by simp [renamedParams]) ?_
  decide +kernel

end DescribeCounterexamples
