import Fixtures.FirstCaseCorners
import Whitefoot.SecondCase
import Whitefoot.Realizes

/-!
# What the rows release, and where they put results

Small sources whose rows end scopes, displace values, take results of calls
and return lists, each run on the machine under the first case's parameters
with a list of its own bindings live. A check names the controls the rows of
one point end with (`controlsAt`): the bindings that leave scope, the places
released and the point the row goes to. The rules are GRAM-13 and STOR-3 for
the edges, WIN-4 for an assignment's old value and FN-1 for the result lists.

Last, the names the table gives its own bindings: none of the first or the
second case is one the realization keeps for the machine, but chapter 7's own
temporary of an assignment and the entry targets of reference parameters.
-/

namespace RowReleases

open Kernel FirstCaseCorners

/-- The name a place's root binds. -/
def nameOf : Root → String
  | .binding _ x => x
  | r => reprStr r

/-- A control as a check states it. -/
def shape : Control SourcePt → String
  | .scopeExit ends rel next =>
    s!"ends {ends.map nameOf} releasing {rel.map fun r => nameOf r.1.root} to {next.pos} {next.phase}"
  | .goto next => s!"goes to {next.pos} {next.phase}"
  | .call _ _ dests _ => s!"calls into {dests.map fun d => nameOf d.root}"
  | .ret rs => s!"returns {rs.length}"
  | _ => "another control"

/-- How each run of the row at a point ends, in one execution. -/
def controlsAt (text : String) (prm : RowParams) (pt : SourcePt) : List String :=
  match codeFor text prm with
  | none => ["the text derives no tree"]
  | some c => (picked c {} 4000 (Machine.start c)).filterMap fun m => do
      guard m.ended.isNone
      let st ← m.strand? []
      let f ← st.frames.head?
      guard (st.pending.isEmpty && f.point == pt)
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ ctl => some (shape ctl)
      | .stuck why => some s!"stuck, {why}"

/-- The first case's parameters with a program's own bindings live. -/
def owning (live : List ((String × String) × String)) : RowParams :=
  { firstCaseParams with release := releasesOf live }

/-- Fails the build where a check's value is not the one expected. -/
def same (what : String) (actual expected : List String) : List String :=
  problem (actual == expected) s!"{what}: {actual}, expected {expected}"

def mainLines (body : List String) : List String :=
  ["fn main() -> status: std::process::ExitStatus pure waits {"] ++ body ++
    ["  return std::process::exit_status(code: 0_u8);", "}"]

def loopNames (pos : SPos) (x : String) : List ((String × String) × String) :=
  [(("main", hiddenName "lower" pos), "u64"), (("main", hiddenName "upper" pos), "u64"),
   (("main", binderName x (pos ++ [0])), "u64")]

/-! ## An assignment that ends a block, and a counted loop's exit -/

def lastSet : String := textOf <| mainLines [
  "  for (i in 0_u64..2_u64) {",
  "    let v = 2_u64;",
  "    set v = 3_u64;",
  "  }"]

def lastSetParams : RowParams := owning (loopNames [0] "i" ++ [(("main", binderName "v" [0, 0, 0]), "u64")])

#eval expectNone "an assignment that ends a block" <|
  let v := binderName "v" [0, 0, 0]
  let exit := s!"ends {[v]} releasing {[displacedName, v]} to {[0]} 3"
  let i := binderName "i" [0, 0]
  let loops := [i, hiddenName "upper" [0], hiddenName "lower" [0]]
  same "the old value, then the binding, in one scope exit" (controlsAt lastSet lastSetParams (sp "main" [0, 0, 1]))
      [exit, exit] ++
    same "the loop's header only chooses" (controlsAt lastSet lastSetParams (sp "main" [0] 2))
      [s!"goes to {[0, 0, 0]} 0", s!"goes to {[0, 0, 0]} 0", s!"goes to {[0]} {leavePhase 1}"] ++
    same "the loop's exit is a step of its own" (controlsAt lastSet lastSetParams (sp "main" [0] (leavePhase 1)))
      [s!"ends {loops} releasing {loops} to {[1]} 0"] ++
    problem (endsWith (runText lastSet lastSetParams) 0) (shown (runText lastSet lastSetParams))

-- Parameters that do not say whether the target holds a value stop the row,
-- which does not run as if the target were dead.
#eval expectNone "an assignment under parameters that do not say" <|
  same "the assignment's row" (controlsAt lastSet { lastSetParams with displaced := fun _ _ _ => none }
      (sp "main" [0, 0, 1]))
    ["stuck, whether an assignment's target holds a value waits for part L4"]

/-! ## A conditional without `else` that ends a loop's body -/

def lastIf : String := textOf <| mainLines [
  "  for (i in 0_u64..2_u64) {",
  "    let b = i == 1_u64;",
  "    if b {",
  "      let w = 1_u64;",
  "    }",
  "  }"]

def lastIfParams : RowParams := owning (loopNames [0] "i" ++
  [(("main", binderName "b" [0, 0, 0]), "Bool"), (("main", binderName "w" [0, 0, 1, 0, 0]), "u64")])

#eval expectNone "a conditional without else that ends a loop's body" <|
  let b := binderName "b" [0, 0, 0]
  same "the test only chooses" (controlsAt lastIf lastIfParams (sp "main" [0, 0, 1]))
      [s!"goes to {[0, 0, 1]} {leavePhase 1}", s!"goes to {[0, 0, 1, 0, 0]} 0"] ++
    same "the false edge ends the body's binding" (controlsAt lastIf lastIfParams (sp "main" [0, 0, 1] (leavePhase 1)))
      [s!"ends {[b]} releasing {[b]} to {[0]} 3"] ++
    problem (endsWith (runText lastIf lastIfParams) 0) (shown (runText lastIf lastIfParams))

/-! ## A call as a statement [GRAM-13] -/

def sevenLines : List String := ["fn seven() -> r: u64 pure {", "  return 7_u64;", "}", ""]

def discardText : String := textOf <| sevenLines ++ mainLines ["  for (i in 0_u64..2_u64) {", "    seven();", "  }"]

#eval expectNone "a call statement's result" <|
  let r := hiddenName "result0" [0, 0, 0]
  let exit := s!"ends {[r]} releasing {[r]} to {[0]} 3"
  let prm := owning (loopNames [0] "i")
  same "the call has a place for its result" (controlsAt discardText prm (sp "main" [0, 0, 0]))
      [s!"calls into {[r]}", s!"calls into {[r]}"] ++
    same "the statement's edge releases it" (controlsAt discardText prm (sp "main" [0, 0, 0] discardPhase))
      [exit, exit] ++
    problem (endsWith (runText discardText prm) 0) (shown (runText discardText prm))

/-- A function that starts a call as a whole statement and returns what a call
returned, from its own block or from an atomic one, and `main`'s call of it. -/
def joinedReturn (param arg : String) (make last : List String) : String := textOf <|
  sevenLines ++ ["fn quiet() -> r: unit pure {", "  return unit;", "}", "",
    "fn f(" ++ param ++ ") -> r: u64 pure waits {", "  spawn quiet();"] ++ last ++ ["}", ""] ++
    mainLines (make ++ ["  let v = f(" ++ arg ++ ");"])

-- The value a return's call gave stays in its binding where its type has copy.
-- A join ends no scope, so the edge after it ends the binding [STOR-3].
#eval expectNone "a return of a call's result after a join" <|
  let r := hiddenName "result" [1]
  let text := joinedReturn "" "" [] ["  return seven();"]
  let prm := owning [(("f", r), "u64"), (("main", binderName "v" [0]), "u64")]
  same "the edge after the join ends the call's binding" (controlsAt text prm (sp "f" [1] 9)).eraseDups
      [s!"ends {[r]} releasing {[r]} to {[1]} 4"] ++
    same "the value is returned" (controlsAt text prm (sp "f" [1] 4)) ["returns 1"] ++
    problem (endsWith (runText text prm) 0) (shown (runText text prm))

-- Out of an atomic block the edge to the statement's completion ends it, and
-- the edge after the join does not end it again.
#eval expectNone "a return of a call's result out of an atomic block, after a join" <|
  let r := hiddenName "result" [1, 0, 0]
  let text := joinedReturn "cell: Shared<u64>" "cell: move cell" ["  let cell = shared_new::<u64>(value: 0_u64);"]
    ["  atomic value = &cell {", "    return seven();", "  }"]
  let prm := owning [(("f", r), "u64"), (("f", "cell"), "Shared<u64>"), (("main", binderName "v" [1]), "u64")]
  same "the edge out of the block ends it" (controlsAt text prm (sp "f" [1, 0, 0] 1))
      [s!"ends {[r]} releasing {[r]} to {[1, 0, 0]} 12"] ++
    same "the edge after the join" (controlsAt text prm (sp "f" [1, 0, 0] 9)).eraseDups
      [s!"ends {["cell"]} releasing {["cell"]} to {[1, 0, 0]} 4"] ++
    problem (endsWith (runText text prm) 0) (shown (runText text prm))

/-- A call statement in `main` whose result is a handle. -/
def discardHandle : String := textOf <|
  ["fn make() -> r: Shared<u64> pure waits {", "  let h = shared_new::<u64>(value: 5_u64);", "  return move h;", "}", ""] ++
    mainLines ["  make();"]

-- With no release given for a result whose release does work, the callee's
-- return stops and the program does not end.
#eval expectNone "a call statement's result that owes a release" <|
  match runText discardHandle { owning [] with discarded := fun _ _ => none } with
  | some (.stopped stops _) => problem (stops.contains ([], .stuck whyResultReleaseWork)) s!"stopped with {reprStr stops}"
  | o => [shown o]

/-! ## A result list [FN-1] -/

def pairText (param arg : String) (make : List String) : String := textOf <|
  ["fn two(" ++ param ++ ") -> (a: u64, b: u64) pure waits {", "  return 1_u64, 2_u64;", "}", ""] ++
    mainLines (make ++ ["  let (p, q) = two(" ++ arg ++ ");"])

/-- The rows of the callee's return, one execution of which has one call. -/
def calleeControls (text : String) (prm : RowParams) (phase : Nat) : List String :=
  controlsAt text prm (sp "two" [0] phase)

#eval expectNone "a list of two results" <|
  let keep := pairText "cell: Shared<u64>" "cell: move cell" ["  let cell = shared_new::<u64>(value: 0_u64);"]
  let keepParams := owning [(("two", "cell"), "Shared<u64>"), (("main", binderName "p" [1]), "u64"),
    (("main", binderName "q" [1]), "u64")]
  let plain := pairText "" "" []
  let plainParams := owning [(("main", binderName "p" [0]), "u64"), (("main", binderName "q" [0]), "u64")]
  same "each result has a destination" (controlsAt keep keepParams (sp "main" [1]))
      [s!"calls into {[binderName "p" [1], binderName "q" [1]]}"] ++
    same "a release comes before the return" (calleeControls keep keepParams 0)
      [s!"ends {["cell"]} releasing {["cell"]} to {[0]} 4"] ++
    same "the values are taken back" (calleeControls keep keepParams 4) ["returns 2"] ++
    same "nothing owed returns at once" (calleeControls plain plainParams 0) ["returns 2"] ++
    problem (endsWith (runText keep keepParams) 0) (shown (runText keep keepParams)) ++
    problem (endsWith (runText plain plainParams) 0) (shown (runText plain plainParams))

/-! ## The table's own names -/

/-- The names one execution's stores hold that the realization keeps for the
machine. -/
def machineNames (c : SourceCodeK) : List String :=
  ((picked c {} 4000 (Machine.start c)).flatMap fun m => m.store.roots.filterMap fun (r, _) =>
    match r with
    | .binding _ x => if machineName x then some x else none
    | _ => none).eraseDups

#guard machineNames firstCaseCode == [tempName "old" 0]
-- A call also binds the reference its reference parameter is passed.
#guard (machineNames secondCaseCode).mergeSort == [entryName "values", tempName "old" 0]
#guard displacedName == tempName "old" 0

end RowReleases
