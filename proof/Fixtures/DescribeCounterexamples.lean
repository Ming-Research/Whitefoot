import Fixtures.ReturnedOperations
import Whitefoot.StuckOwners

/-!
# Three programs for which `RowsTake` is false as it is stated

`RowTakesActs` (`Whitefoot/DescribeStatements.lean`) says that a row takes the
acts of its edge, and that a strand stopped by an operation reached a site
that is undefined. Both parts fail of a program the premises admit (#1911).

- The place of every root an arrival is read with is compared, by whatever
  name (`Settles`). A name `x^` is read where the binding `x` points
  (`referentBinding`), so the name `r@[1]^` has no place before `let r = &a;`
  and one after it, while no act of the edge gives that name a place. The
  state an atomic statement opened is read where the binding points now, so an
  assignment to the binding moves it.
- A reading may declare a name that is a row of the operation table. Its
  application is then a call with nothing owed, and no act applies the row,
  so nothing refuses an operand outside the row's Domain and no site stands
  for the stop.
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

/-- A program whose `main` begins with these statements. -/
def mainWith (body : List String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn main() -> status: std::process::ExitStatus pure {"] ++ body ++ [
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))))

def borrowing : Source := mainWith ["  let a = 1_u64;", "  let r = &a;", "  let b = r^;"]

/-- Whether the name `r` has a place at each arrival of a source's run at the
statements of `main` in order. -/
def placed (src : Source) (r : String) : List (SPos × Bool) :=
  let c : SourceCodeK := { source := src, params := firstCaseParams }
  (arrivalsOf firstCaseStateSetting (fun _ => ()) (fun _ => none) (fun _ => []) referentBinding
    (FirstCaseProbe.picked c {} 40 (Machine.start c))).map fun (p, a) => (p.pos, (a.place r).isSome)

/-- The name of what the binding of the second statement refers to. -/
def pointed : String := referentName (binderName "r" [1])

#guard placed borrowing pointed == [([0], false), ([1], false), ([2], true), ([3], true)]

-- The statement has an edge, and no act of the code gives the name a place.
#guard
  let c := ReturnedOperationsProbe.sym borrowing
  !(c.actsFrom { fn := "main", pos := [1] }).isEmpty &&
    (c.table.map (·.1)).all fun p => (c.actsFrom p).all (·.all fun act => !places pointed act)

-- Acceptance names nothing against the program's code.
#guard ReturnedOperationsProbe.flow borrowing == []

/-! ## The place of the state an atomic statement opened -/

/-- A program that points an atomic statement's binding at another place
inside the block [REF-1]. -/
def rebinding : Source := mainWith ["  let cell = shared_new::<u64>(value: 0_u64);", "  let y = 3_u64;",
  "  atomic value = &cell {", "    set value^ = 1_u64;", "    set value = &y;", "    let c = value^;", "  }"]

/-- The binding of the third statement, and the state's root. -/
def opener : String := binderName "value" [2, 0]
def opened : String := referentName opener

/-- Whether the state's root is read at the state of an object, at each
arrival of a source's run in the block. -/
def atObject (src : Source) : List (SPos × Bool) :=
  let c : SourceCodeK := { source := src, params := firstCaseParams }
  ((arrivalsOf firstCaseStateSetting (fun _ => ()) (fun _ => none) (fun _ => []) referentBinding
    (FirstCaseProbe.picked c {} 60 (Machine.start c))).filter (·.1.pos.length > 2)).map fun (p, a) =>
      (p.pos, (a.place opened).any fun q => match q.root with | .state _ => true | _ => false)

-- After the assignment the root is read at `y`, though the statement still
-- holds the object, and the code has one act that gives it a place.
#guard atObject rebinding == [([2, 0, 0], true), ([2, 0, 1], true), ([2, 0, 2], false)]

#guard
  let c := ReturnedOperationsProbe.sym rebinding
  !(c.actsFrom { fn := "main", pos := [2, 0, 1] }).isEmpty &&
    ((c.table.map (·.1)).filter fun p => (c.actsFrom p).any (·.any (places opened))) == [{ fn := "main", pos := [2] }]

#guard ReturnedOperationsProbe.flow rebinding == []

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

/-- What the checks refuse: the applications of rows, the calls, and what the
code leaves out; and how many edges apply `ishl`. -/
def shiftJudged (declares : Bool) : List Nat :=
  let sp := shiftReading declares
  let c := srcCode shiftParams sp shifting
  let states := statesOf c firstCaseDerives
  [(rowRejections sp c firstCaseDerives).length, (callRejections c firstCaseDerives).length,
   (missingCalls shiftParams sp shifting c).length, (unformedCalls c states).length,
   (incompleteFlow shiftParams shifting c states).length,
   ((c.table.map (·.1)).filter fun p => (c.actsFrom p).any fun acts => (actsBeforeRow "ishl" acts).isSome).length]

-- Without the declaration the row's Domain is judged and refused; with it
-- nothing is refused and no act applies the row.
#guard shiftJudged false == [1, 0, 0, 0, 0, 1]
#guard shiftJudged true == [0, 0, 0, 0, 0, 0]

-- The run stops at the row's Domain either way.
#guard
  let c : SourceCodeK := { source := shifting, params := shiftParams }
  (List.range 6).any fun n =>
    match divisionAfter c (List.replicate n []) with
    | some m => stuckFor c m [] (domainFailureText "ishl")
    | none => false

#guard stuckOwner (domainFailureText "ishl") == some .operations

end DescribeCounterexamples
