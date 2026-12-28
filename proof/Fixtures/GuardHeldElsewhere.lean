import Fixtures.FirstCaseCorners
import Fixtures.DeclaredPlaces
import Whitefoot.StuckOwners

/-!
# A guard is not tested while another context holds its object (#2123) [SHARE-2, STATE-2]

`main` waits at `atomic s = &cell when part^[s^.at] == 1_u64`. The invariant of
the state's type bounds the subscript, and an atomic statement's guard may use
that invariant. The started context writes 9 to the field and then 2 in one block
of its own. Between the two writes the invariant does not hold, and the guard's
test there would stop for an operation's domain, though the guard is one the
language admits.

The machine makes no test there: it waits while another strand holds the object.
So `GroupTakesEdges.guards` may ask that a guard whose test stops for an
operation reaches the operation's site only where no other strand holds an
object of the statement. Without that condition the statement would ask it of the
machine found here, which no step tests at.
-/

namespace GuardHeldElsewhere

open Kernel FirstCaseCorners

private def text : String := textOf ["struct Slot {", "  at: u64;", "  invariant inside(s): s.at < 4_u64;", "}", "",
  "fn turn(cell: Shared<Slot>) -> result: unit pure waits {", "  atomic s = &cell {", "    set s^.at = 9_u64;",
  "    set s^.at = 2_u64;", "  }", "  return unit;", "}", "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let items = array_filled::<u64, 4>(value: 0_u64);", "  set items[2_u64] = 1_u64;",
  "  let part = &items[0_u64..4_u64];", "  let start = Slot(at: 0_u64);", "  let cell = shared_new::<Slot>(value: start);",
  "  let handle = shared_share::<Slot>(shared: &cell);", "  spawn turn(cell: move handle);",
  "  atomic s = &cell when part^[s^.at] == 1_u64 {", "    set s^.at = 3_u64;", "  }",
  "  return std::process::exit_status(code: 0_u8);", "}"]

/-- The first case's parameters with the provisional operations and places, and
the release of the two contexts' handles. -/
private def prm : RowParams :=
  { releasing [("turn", "cell"), ("main", binderName "cell" [4])] with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    operation := Fixture.params.operation
    subscript := Fixture.params.subscript
    step := Fixture.params.step }

/-- The machines of the run in which `main` steps wherever it can. -/
private def turns (code : SourceCodeK) : Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m => match [[], [0]].findSome? (stepBy code {} m) with
    | some next => m :: turns code n next
    | none => [m]

/-- What the test of `main`'s guard gives at a machine where `main` waits, whether
the started context then holds the object, and whether `main` can step only by waiting. -/
private structure Tested where
  gives : Except String Bool
  held : Bool
  waits : Bool

private def testedAt (code : SourceCodeK) (m : Machine SourcePt) : Option Tested := do
  let st ← m.strand? []
  match st.mode with
  | .atomic o h seen _ =>
    return {
      gives := (evalTest (h.held o) (h.test (seen.map (·.1))) m.store []).map (·.1)
      held := (m.strand? [0]).any fun x => x.holding.contains o
      waits := match stepStrand code {} m [] with
        | .stop (.waits (.atomic i)) => i == o
        | _ => false }
  | _ => none

/-- The test stops for the domain of an operation. -/
private def Tested.stops (t : Tested) : Bool :=
  match t.gives with
  | .error why => stuckOwner why == some .operations
  | .ok _ => false

private def Tested.value (t : Tested) : Option Bool :=
  match t.gives with
  | .error _ => none
  | .ok b => some b

#eval expectNone "a guard whose object another context holds" <|
  match codeFor text prm with
  | none => ["the text derives no tree"]
  | some code =>
    let ms := turns code 400 (Machine.start code)
    let tested := ms.filterMap (testedAt code)
    let shown := tested.map fun t => (match t.gives with
      | .error why => why
      | .ok b => toString b, t.held, t.waits)
    problem (tested.any fun t => t.stops && t.held && t.waits) s!"no such stop while the other holds: {shown}" ++
      problem (tested.all fun t => !t.held || t.waits) s!"a test while the other holds: {shown}" ++
      problem (tested.all fun t => t.held || t.value.isSome) s!"a stop with the object free: {shown}" ++
      problem (tested.any fun t => !t.held && t.value == some false) s!"the guard is never false: {shown}" ++
      problem (tested.any fun t => !t.held && t.value == some true) s!"the guard is never true: {shown}" ++
      problem ((ms.getLast?.bind (·.ended)).isSome) s!"the run does not end: {shown}"

end GuardHeldElsewhere
