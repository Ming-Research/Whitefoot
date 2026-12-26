import Fixtures.DeclaredPlaces
import Whitefoot.FirstCaseDivisionFacts
import Whitefoot.StateAcceptance
import Whitefoot.StateJudgments

/-!
# What a return that ends its activation makes

A return that releases nothing and joins nothing ends its activation at
once, so its row goes to no point of the machine. Its value is still made of
operations and calls, each of which owes what it owes anywhere else [OP-17,
REL-6], and the function's postconditions are read of it [REL-3]. The
symbolic code therefore gives the end a point of its own
(`SrcCode.exits`), and `incompleteFlow` names a return whose end is missing.
-/

namespace ReturnedOperationsProbe

open Kernel

/-- A program whose function `half` has the body `body`. -/
def halved (body : List String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn half(a: u64, b: u64) -> r: u64 pure {"] ++ body ++ [
    "}",
    "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let q = half(a: 6_u64, b: 0_u64);",
    "  return std::process::exit_status(code: 0_u8);",
    "}"]))))

def sym (src : Source) : SrcCode firstCaseStateSetting :=
  srcCode firstCaseParams (stateParamsOf firstCaseParams src) src

/-- How many points have an edge that applies `/`. -/
def divisions (src : Source) : Nat :=
  (((sym src).table.map (·.1)).filter fun p =>
    ((sym src).actsFrom p).any fun acts => (actsBeforeRow "/" acts).isSome).length

def flow (src : Source) : List SourcePt :=
  incompleteFlow firstCaseParams src (sym src) (statesOf (sym src) firstCaseDerives)

def returned : Source := halved ["  return a / b;"]
def bound : Source := halved ["  let q = a / b;", "  return q;"]

/-- Whether the source runs to a division stuck at its domain. -/
def stuck (src : Source) : Bool :=
  let c : SourceCodeK := { source := src, params := firstCaseParams }
  (List.range 8).any fun n =>
    match divisionAfter c (List.replicate n []) with
    | some m => stuckFor c m [] divisionDomainFails
    | none => false

#guard stuck returned && stuck bound
#guard divisions bound == 1
#guard divisions returned == 1
#guard flow returned == [] && flow bound == []

/-- How many operation rows the states of a source refuse. -/
def refused (src : Source) : Nat :=
  (rowRejections (stateParamsOf firstCaseParams src) (sym src) firstCaseDerives).length

#guard refused returned == 1 && refused bound == 1

/-- The division's return, and the points `incompleteFlow` names once the end
there has no point. -/
def returnPoint : SourcePt := { fn := "half", pos := [0] }

#guard
  let c := sym returned
  let gone := (c.exits.filter (·.arrive.src == returnPoint)).map (·.point)
  gone.length == 1 &&
    incompleteFlow firstCaseParams returned { c with table := c.table.filter fun (q, _) => !gone.contains q }
      (statesOf c firstCaseDerives) == [returnPoint]

/-! ## A returned operation whose declaration has a requirement -/

/-- `exit_status` with the requirement `code <= most`, the rest of its
declaration as it is. -/
def statusUpTo (most : Int) (src : Source) : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf firstCaseParams src
  { sp with declared := fun name =>
      if name == "std::process::exit_status" then
        (sp.declared name).map fun d =>
          { d with contract := { d.contract with requires := [.rel (.cmp .le (.name "code") (.lit 8 false most))] } }
      else sp.declared name }

/-- The call stands before the end, and its requirement is judged: derived
where the argument 0 meets it, rejected where it does not. -/
def returnedCall (most : Int) : Bool × Nat :=
  let c := srcCode firstCaseParams (statusUpTo most bound) bound
  let ends := (c.exits.filter (·.arrive.src.fn == "main")).map fun x => (c.table.lookup x.point, x.arrive.called)
  (ends.length == 1 && (ends.all fun
      | (some (.step p _), some q) => p == q && c.continuations.any fun (s, _, info) =>
          s == { fn := "main", pos := [1] } && info.callee == "std::process::exit_status"
      | _ => false) &&
    missingCalls firstCaseParams (statusUpTo most bound) bound c == [] &&
    unformedCalls c (statesOf c firstCaseDerives) == [],
   (callRejections c firstCaseDerives).length)

#guard returnedCall 3 == (true, 0)
#guard returnedCall (-1) == (true, 1)

/-! ## A returned result list -/

open DeclaredPlaces Fixture in
/-- The value the end of `halves` holds is the one its row returns. -/
def listReturned : Bool :=
  (treeOf (program "fn halves(n: u64) -> (a: u64, b: u64) pure {\n  return 5_u64, 4_u64;\n}\n\n"
      ["  let (a, b) = halves(n: 6_u64);"])).any fun tree =>
    let c := symOf tree
    let v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
    let int := fun (z : Int) => Owned.int 64 false z
    match c.exits.filter (·.arrive.src.fn == "halves") with
    | [x] => (Kernel.stateAt c srcDerives x.point).any fun st =>
        sameHeld (contentIn (evalAll _ v st) (st.canon x.value)) (some (.owned (packResults [int 5, int 4]))) &&
          !sameHeld (contentIn (evalAll _ v st) (st.canon x.value)) (some (.owned (packResults [int 4, int 5])))
    | _ => false

#guard listReturned

/-- A program whose function `pair` returns the list `list`. -/
def pairing (binds list : String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes [
    s!"fn pair(v: u64) -> ({binds}) pure \{", s!"  return {list};", "}", "",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  return std::process::exit_status(code: 0_u8);",
    "}"])))

/-- The first case's reading with a type for what `pair` returns, which no
check here reads. -/
def pairRead (src : Source) : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf firstCaseParams src
  { sp with declared := fun name =>
      if name == "pair" then
        some { params := ["v"], contract := { params := ["v"], result := "", requires := [], ensures := [] },
               resultTy := MT.owned (.int 64 false) }
      else sp.declared name }

/-- What the end of `pair` holds for each result of a list whose expressions
the row evaluates one at a time, and the points of `pair` from which the code
does not go on. -/
def handleListed (binds list : String) : List (List (SStep × String)) × List SourcePt :=
  let src := pairing binds list
  let c := srcCode firstCaseParams (pairRead src) src
  let kind := fun (st : State firstCaseStateSetting) (v : String) =>
    match st.node? (st.canon v) with
    | some ⟨_, .val .own, _⟩ => "a handle"
    | some ⟨_, .val (.lit _), _⟩ => "a literal"
    | _ => "nothing"
  let ends := (c.exits.filter (·.arrive.src.fn == "pair")).map fun x =>
    match (stateAt c firstCaseDerives x.point).bind fun st => (st.node? (st.canon x.value)).map (st, ·) with
    | some (st, ⟨_, .val (.construct _ fields), _⟩) => fields.map fun (r, v) => (r, kind st v)
    | _ => []
  (ends, (incompleteFlow firstCaseParams src c (statesOf c firstCaseDerives)).filter (·.fn == "pair"))

#guard handleListed "made: Shared<u64>, count: u64" "shared_new::<u64>(value: v), 1_u64" ==
  ([[(.field "made", "a handle"), (.field "count", "a literal")]], [])
#guard handleListed "count: u64, made: Shared<u64>" "1_u64, shared_new::<u64>(value: v)" ==
  ([[(.field "count", "a literal"), (.field "made", "a handle")]], [])

end ReturnedOperationsProbe
