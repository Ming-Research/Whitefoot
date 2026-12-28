import Fixtures.CancellationBesideTesting
import Fixtures.OwnershipHostTesting
import Whitefoot.WalkRealizes
import Whitefoot.MachineKey
import Whitefoot.Attempts

/-!
# Source programs whose statement names a cancellation state (#2125)

The conformance cases `share2-run-readiness-beside-an-unfired-cancellation` and
`share2-run-one-cancellation-named-twice`, linked from their text with
appendix B's bodies of the cancellation functions and the prelude's instances,
so that every row is one the construct table or the prelude gives. `readyBodies`
and `twiceBodies` are the same programs as chapter 7 judges them, node for node
those rows, written by hand from the text.

`stepsFailures` gathers every machine an execution of the linked code reaches, in
any order of its steps, two that differ in their trace and counts alone taken
once (`closureOf`), and tests at each what `RealizesProgram` asks of a step
(`realizedAt`, `strandValuesFit`). `aloneFailures` tests what it asks of the
program alone (`staticPremises`, `noReboundHolders`).

Neither program has the whole relation. The construct table's row of a return
keeps the value and joins the started contexts in one step, and `nodeFormed`
asks that a join stands alone in its node, so no node is both formed and
realized by that row. #1872 gives that join a step of its own in the table. The
steps are tested against bodies with the two in one node, and what is asked of
the program alone against bodies with the join in a node of its own.

The two programs are evaluated at each machine and not proved. The proof that
the table's rows of every program have the relation is #1225's.
`StatesBeside.lean` holds a kernel proof of `RealizesProgram`, of a program
whose rows its fixtures lower.

Each control changes one body and is refused at the statement's begin.
-/

namespace CancellationBesideRealizes

open Kernel Kernel.Prelude CallForms CancellationBesideTesting
open FirstCaseCorners (expectNone problem)
open OwnFixture (T nd B via mv bare lit u bool rowReads cells)

/-- The fixtures' types, the status a type that is moved, as the construct
table's rows take it. -/
def tc : TypeCells T := { cells with copy := fun t => t != "Status" && cells.copy t }

abbrev source := "CancelSource"
abbrev watch := "CancelWatch"
abbrev view := "SharedRead<CancelState>"
abbrev shared := "Shared<CancelState>"

def byte (n : Int) : Owned := .int 8 false n
/-- The scopes an edge leaves, one for each binding. -/
def scopes (xs : List String) : Ev T := .scopeExit (xs.map ([·]))
def move (x : String) : Src T := .leaf (mv (B x))
def copy (p : RPlace T) : Src T := .leaf (bare p)

/-! ## The functions both programs call -/

/-- `cancel_source`. `new` is the number of its instance of `shared_new`. -/
def cancelSource (new : Nat) : Body T :=
  let unfired := binderName "unfired" [0]
  let fresh := binderName "fresh" [1]
  let made := binderName "made" [2]
  { locals := [(unfired, "bool", .own), (fresh, "CancelState", .own), (made, shared, .own)], results := [source]
    nodes := [
      nd [.init unfired (.leaf (lit (bool false)))] [1],
      nd [.init fresh (.agg false 0 [bare (B unfired)])] [2],
      nd [.call new [.own (mv (B fresh))] [] [made] false] [3],
      nd [.ret [.agg false 0 [mv (B made)]] none] []] }

/-- `cancel_watch`, whose instance of `shared_read` is `read`. -/
def cancelWatch (read : Nat) : Body T :=
  let one := binderName "view" [0]
  { params := [("source", source, .ref)], locals := [(one, view, .own)], results := [watch], row := [rowReads "source"]
    nodes := [
      nd [.call read [.ref (via "source" [.field 0])] [] [one] false] [1],
      nd [.ret [.agg false 0 [mv (B one)]] none] []] }

/-- `cancel_state`, whose instance of `shared_read_share` is `share`. -/
def cancelState (share : Nat) : Body T :=
  let one := hiddenName "result" [0]
  { params := [("watch", watch, .ref)], locals := [(one, view, .own)], results := [view], row := [rowReads "watch"]
    nodes := [
      nd [.call share [.ref (via "watch" [.field 0])] [] [one] false] [1],
      nd [.ret [move one] none] []] }

def cancelFire : Body T :=
  let state := binderName "state" [0, 0]
  { params := [("source", source, .ref)], locals := [(state, "CancelState", .ref)], results := ["unit"]
    row := [rowReads "source"]
    nodes := [
      nd [.atomicBegin state (via "source" [.field 0]) {}] [1],
      nd [.assign (via state [.field 0]) (.leaf (lit (bool true))), scopes []] [2],
      nd [.atomicEnd state] [3],
      nd [scopes [state]] [4],
      nd [.ret [.leaf (lit .unit)] none] []] }

def exitStatus : Body T :=
  { params := [("code", "u8", .own)], results := ["Status"], host := some ⟨"std::process::exit_status", false⟩ }

/-- An instance of `shared_new` at the type `t`, whose use of its value is a
copy where `t` copies. -/
def makes (t handle : T) : Body T :=
  let value := if tc.copy t then copy (B "value") else move "value"
  { params := [("value", t, .own)], locals := [(Prelude.resultName, handle, .own)], results := [handle]
    nodes := [nd [.share Prelude.resultName value t] [1], nd [.ret [move Prelude.resultName] none] []] }

/-- An instance of a function that gives a further handle of the object of the
one it reads. -/
def shares (from_ to_ : T) : Body T :=
  { params := [("shared", from_, .ref)], locals := [(Prelude.resultName, to_, .own)], results := [to_]
    row := [rowReads "shared"]
    nodes := [nd [.handle Prelude.resultName (via "shared")] [1], nd [.ret [move Prelude.resultName] none] []] }

/-- The nodes after a call of `exit_status` at `pos`, from number `n`: the
status kept, the started contexts joined, the scopes left and the return. The
construct table's row of a return keeps the value and joins in one step, so they
are one node, but where the join is `apart`. -/
def leaves (apart : Bool) (pos : SPos) (n : Nat) (left : List String) : List (Node T) :=
  let result := hiddenName "result" pos
  let kept := hiddenName "ret0" pos
  let keeps := if apart then [nd [.init kept (move result)] [n + 1], nd [.join] [n + 2]]
    else [nd [.init kept (move result), .join] [n + 1]]
  let n := n + keeps.length
  keeps ++ [nd [scopes (result :: left)] [n + 1], nd [.ret [move kept] none] []]

def exitLocals (pos : SPos) : List (String × T × BindMode) :=
  [(hiddenName "result" pos, "Status", .own), (hiddenName "ret0" pos, "Status", .own)]

/-- The points of a call of `exit_status` at `pos` and of those nodes. -/
def exitPoints (pos : SPos) (n : Nat) : List (SPos × Nat × Nat) := [(pos, 0, n), (pos, 1, n + 1), (pos, 9, n + 2), (pos, 4, n + 3)]

/-! ## The two programs -/

/-- `readiness`' `main`, whose statement's begin is as `head` changes it. -/
def readyMain (head : AtomicHead T → AtomicHead T := id) (apart : Bool := false) : Body T :=
  let past := if apart then 18 else 17
  let source := binderName "source" [0]
  let watch := binderName "watch" [1]
  let stop := binderName "stop" [2]
  let no := binderName "no" [3]
  let ready := binderName "ready" [4]
  let other := binderName "other" [5]
  let fired := binderName "fired" [7]
  let work := binderName "work" [8, 0]
  let state := binderName "state" [8, 0]
  let left := [fired, other, ready, no, stop, watch, source]
  { locals := [(source, "CancelSource", .own), (watch, "CancelWatch", .own), (stop, view, .own), (no, "bool", .own),
      (ready, "Shared<bool>", .own), (other, "Shared<bool>", .own), (fired, "bool", .own), (work, "bool", .ref),
      (state, "CancelState", .ref)] ++ exitLocals [9, 0, 0] ++ exitLocals [10]
    results := ["Status"]
    nodes := [
      nd [.call 2 [] [] [source] false] [1],
      nd [.call 3 [.ref (B source)] [] [watch] false] [2],
      nd [.call 4 [.ref (B watch)] [] [stop] false] [3],
      nd [.init no (.leaf (lit (bool false)))] [4],
      nd [.call 6 [.own (bare (B no))] [] [ready] false] [5],
      nd [.call 7 [.ref (B ready)] [] [other] false] [6],
      nd [.start 1 [mv (B other)] none] [7],
      nd [.init fired (.leaf (lit (bool true)))] [8],
      nd [.atomicBegin work (B ready)
        (head { beside := [(state, B stop)], guard := [via work, via state [.field 0]] })] [9],
      nd [.assign (B fired) (copy (via state [.field 0])), scopes []] [10],
      nd [.atomicEnd work] [11],
      nd [scopes [state, work]] [12],
      nd [.branch (B fired)] [13, past],
      nd [.call 5 [.own (lit (byte 1))] [] [hiddenName "result" [9, 0, 0]] false] [14]] ++ leaves apart [9, 0, 0] 14 left ++ [
      nd [.call 5 [.own (lit (byte 0))] [] [hiddenName "result" [10]] false] [past + 1]] ++ leaves apart [10] (past + 1) left }

def supply : Body T :=
  let yes := binderName "yes" [0]
  let work := binderName "work" [1, 0]
  let kept := hiddenName "ret0" [2]
  { params := [("ready", "Shared<bool>", .own)]
    locals := [(yes, "bool", .own), (work, "bool", .ref), (kept, "unit", .own)], results := ["unit"]
    nodes := [
      nd [.init yes (.leaf (lit (bool true)))] [1],
      nd [.atomicBegin work (B "ready") {}] [2],
      nd [.assign (via work) (copy (B yes)), scopes []] [3],
      nd [.atomicEnd work] [4],
      nd [scopes [work]] [5],
      nd [.init kept (.leaf (lit .unit)), scopes [yes, "ready"]] [6],
      nd [.ret [copy (B kept)] none] []] }

/-- `main`, `supply`, the module's functions, the host function and the
instances, in the order the program is linked in. -/
def readyBodies (head : AtomicHead T → AtomicHead T := id) (apart : Bool := false) : OwnProgram T := [
  readyMain head apart, supply, cancelSource 9, cancelWatch 11, cancelState 8, exitStatus,
  makes "bool" "Shared<bool>", shares "Shared<bool>" "Shared<bool>",
  shares view view, makes "CancelState" shared, shares shared shared, shares shared view]

/-- A program linked, the functions that have a body with the node of each
point, and its host's answers. -/
structure Program where
  code : LinkedCode SourcePt
  points : List (String × List (SPos × Nat × Nat))
  /-- The number of the first instance. -/
  instances : Nat
  env : Env

/-- The node each point of the linked code stands for. -/
def Program.nodeOf (x : Program) : CallPoint SourcePt → Option (Nat × Nat)
  | .source p => do
    let fn ← x.points.findIdx? (·.1 == p.fn)
    let (_, _, n) ← (← x.points[fn]?).2.find? fun (pos, phase, _) => pos == p.pos && phase == p.phase
    return (fn, n)
  | .enter i => some (x.instances + i, 0)
  | .resume i => some (x.instances + i, 1)

/-- The nodes of one step to each statement from number `n`, in order. -/
def inOrder (ps : List SPos) (n : Nat := 0) : List (SPos × Nat × Nat) := ps.zipIdx.map fun (p, i) => (p, 0, n + i)

def cancellationPoints : List (String × List (SPos × Nat × Nat)) := [
  ("std::time::cancel_source", inOrder [[0], [1], [2], [3]]),
  ("std::time::cancel_watch", inOrder [[0], [1]]),
  ("std::time::cancel_state", [([0], 0, 0), ([0], 1, 1)])]

def readyPoints : List (String × List (SPos × Nat × Nat)) := [
  ("main", inOrder [[0], [1], [2], [3], [4], [5], [6], [7], [8], [8, 0, 0]] ++ [([8], 7, 10), ([8], 8, 11), ([9], 0, 12)] ++
    exitPoints [9, 0, 0] 13 ++ exitPoints [10] 17),
  ("supply", inOrder [[0], [1], [1, 0, 0]] ++ [([1], 7, 3), ([1], 8, 4), ([2], 0, 5), ([2], 4, 6)])] ++ cancellationPoints

def answers (n : Int) : Env := answering [(([], 0), .agg false 0 (.full (byte n) .nil))]

/-- What typing says of the two programs: of their statements
(`besideCancellations`), and that each assignment displaces a value, which the
row keeps for its release. -/
def typing (prm : RowParams) : RowParams :=
  { besideCancellations prm with displaced := fun _ _ _ => some (.held Owned.handles) }

/-- The bindings `main` and `supply` still own where their scopes end: those
that hold a handle, and the booleans, whose release does nothing. -/
def readyOwned : List (String × String) :=
  supplied ++ [("supply", binderName "yes" [0]), ("main", binderName "no" [3]), ("main", binderName "fired" [7])]

def ready : Option Program :=
  (link (readiness) bools readyOwned (answers 0) (typed := typing)).map fun l =>
    { code := l.code, points := readyPoints, instances := 6, env := answers 0 }

/-- `namedTwice`'s `main`. -/
def twiceMain (head : AtomicHead T → AtomicHead T := id) (apart : Bool := false) : Body T :=
  let past := if apart then 18 else 17
  let source := binderName "source" [0]
  let watch := binderName "watch" [1]
  let stop := binderName "stop" [2]
  let ready := binderName "ready" [3]
  let agreed := binderName "agreed" [5]
  let code := binderName "code" [6]
  let work := binderName "work" [7, 0]
  let first := binderName "first" [7, 0]
  let second := binderName "second" [7, 0]
  let left := [code, agreed, ready, stop, watch, source]
  { locals := [(source, "CancelSource", .own), (watch, "CancelWatch", .own), (stop, view, .own),
      (ready, "Shared<u8>", .own), (agreed, "bool", .own), (code, "u8", .own), (work, "u8", .ref),
      (first, "CancelState", .ref), (second, "CancelState", .ref)] ++ exitLocals [8, 0, 0] ++ exitLocals [9]
    results := ["Status"]
    nodes := [
      nd [.call 2 [] [] [source] false] [1],
      nd [.call 3 [.ref (B source)] [] [watch] false] [2],
      nd [.call 4 [.ref (B watch)] [] [stop] false] [3],
      nd [.call 7 [.own (lit (byte 3))] [] [ready] false] [4],
      nd [.start 1 [mv (B source)] none] [5],
      nd [.init agreed (.leaf (lit (bool false)))] [6],
      nd [.init code (.leaf (lit (byte 0)))] [7],
      nd [.atomicBegin work (B ready)
        (head { beside := [(first, B stop), (second, B stop)], guard := [via first [.field 0]] })] [8],
      nd [.assign (B agreed) (copy (via second [.field 0])), scopes []] [9],
      nd [.assign (B code) (copy (via work)), scopes []] [10],
      nd [.atomicEnd work] [11],
      nd [scopes [second, first, work]] [12],
      nd [.branch (B agreed)] [13, past],
      nd [.call 6 [.own (bare (B code))] [] [hiddenName "result" [8, 0, 0]] false] [14]] ++ leaves apart [8, 0, 0] 14 left ++ [
      nd [.call 6 [.own (lit (byte 0))] [] [hiddenName "result" [9]] false] [past + 1]] ++ leaves apart [9] (past + 1) left }

def fire : Body T :=
  let kept := hiddenName "ret0" [1]
  { params := [("source", source, .own)], locals := [(kept, "unit", .own)], results := ["unit"]
    nodes := [
      nd [.call 5 [.ref (B "source")] [] [] false] [1],
      nd [.init kept (.leaf (lit .unit)), scopes ["source"]] [2],
      nd [.ret [copy (B kept)] none] []] }

def twiceBodies (head : AtomicHead T → AtomicHead T := id) (apart : Bool := false) : OwnProgram T := [
  twiceMain head apart, fire, cancelSource 9, cancelWatch 11, cancelState 8, cancelFire, exitStatus,
  makes "u8" "Shared<u8>", shares view view, makes "CancelState" shared, shares shared shared, shares shared view]

def twicePoints : List (String × List (SPos × Nat × Nat)) := [
  ("main", inOrder [[0], [1], [2], [3], [4], [5], [6], [7], [7, 0, 0], [7, 0, 1]] ++
    [([7], 7, 10), ([7], 8, 11), ([8], 0, 12)] ++ exitPoints [8, 0, 0] 13 ++ exitPoints [9] 17),
  ("fire", [([0], 0, 0), ([1], 0, 1), ([1], 4, 2)])] ++ cancellationPoints ++
  [("std::time::cancel_fire", [([0], 0, 0), ([0, 0, 0], 0, 1), ([0], 7, 2), ([0], 8, 3), ([1], 0, 4)])]

/-- As `readyOwned`, of `namedTwice`. -/
def twiceOwned : List (String × String) :=
  CancellationBesideTesting.fired 3 ++ [("main", binderName "agreed" [5]), ("main", binderName "code" [6])]

def twice : Option Program :=
  (link namedTwice [("shared_new", [.int 8 false], [])] twiceOwned (answers 3)
    (typed := typing)).map fun l =>
    { code := l.code, points := twicePoints, instances := 7, env := answers 3 }

/-! ## The relation at every machine -/

/-- No body asks a separation. -/
def noAnswers : Nat → Nat → Query T → Bool := fun _ _ _ => false

/-- Every machine the program reaches in any order of its steps, but for its
trace and counts. -/
def Program.machines (x : Program) : Option (List (Machine (CallPoint SourcePt))) :=
  match closureOf x.code x.env.unordered (fun _ => true) id Machine.sameKeyB 4000 with
  | .closed S => some S
  | _ => none

/-- These programs launch no group: every point reads its own activation. -/
instance : PointReading (CallPoint SourcePt) := .own _

/-- What the step a strand takes next fails of the relation, with its node. -/
def Program.stepFailures (x : Program) (bodies : OwnProgram T) (insOf : Nat → Body T → List (Option (AState T)))
    (m : Machine (CallPoint SourcePt)) (st : Strand (CallPoint SourcePt)) : List String :=
  let at_ := toString (st.frames.head?.bind fun f => x.nodeOf f.point)
  let runs := match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      problem (frameRealizedB x.code tc bodies noAnswers x.nodeOf Sym.own insOf m st f) s!"step at {at_}" ++
        problem (frameFactsB x.code tc bodies noAnswers x.nodeOf insOf m st f) s!"facts at {at_}"
    | _, _, _ => []
  let states := problem (strandStatesB x.code tc bodies x.nodeOf m st) s!"states at {at_}"
  let values := problem (strandValuesFit x.code x.env.unordered tc bodies noAnswers x.nodeOf Sym.own m st) s!"values at {at_}"
  if m.ended.isSome then [] else runs ++ states ++ values

/-- What the relation asks of the program alone that the bodies fail. -/
def aloneFailures (bodies : OwnProgram T) : List String :=
  let alone := [("accepted", accepted tc noAnswers bodies), ("formed", programFormed tc noAnswers bodies),
    ("typed", callsTyped tc bodies), ("rows", rowsCover tc noAnswers bodies && writesFromRows bodies),
    ("names", namesFormed bodies), ("all of the program alone", staticPremises tc noAnswers bodies),
    ("rebound", noReboundHolders tc noAnswers bodies), ("read-only states", readOnlyStatesKept tc noAnswers bodies),
    ("an entry that receives nothing", bodies[0]?.all (·.params.isEmpty) && rowsOnRefParams bodies)]
  (alone.filter (!·.2)).map (·.1) ++
    (checkOwnership tc noAnswers bodies).map fun r => s!"{r.rule} at {r.node}: {r.payload}"

/-- What the relation asks of the steps that the bodies fail. -/
def stepsFailures (x : Option Program) (bodies : OwnProgram T) : List String :=
  let ins := bodies.zipIdx.map fun (b, fn) => (analyzeBody tc (noAnswers fn) b).pass.ins
  match x with
  | none => ["the program does not link"]
  | some x => match x.machines with
    | none => ["the machines are not gathered"]
    | some S => (S.flatMap fun m => m.strands.flatMap fun st =>
        x.stepFailures bodies (fun fn _ => (ins[fn]?).getD []) m st).eraseDups

#eval expectNone "readiness beside an unfired cancellation" (aloneFailures (readyBodies id true) ++ stepsFailures ready readyBodies)
#eval expectNone "one cancellation named twice" (aloneFailures (twiceBodies id true) ++ stepsFailures twice twiceBodies)

/-- How many objects the root context holds inside its statement, over the
machines gathered. -/
def heldTogether (x : Option Program) : Option (List Nat) := do
  let S ← (← x).machines
  return ((S.map fun m => ((m.strand? []).map (·.holding.length)).getD 0).filter (· != 0)).eraseDups

-- Inside its statement `main` holds two objects in both programs: the one
-- cancellation is held once under its two names.
#guard heldTogether ready == some [2]
#guard heldTogether twice == some [2]

/-! ## Controls -/

def atBegin (n : Nat) : List String := [s!"step at {toString (some (0, n))}"]

-- The state beside is left out, or taken from the target's handle.
#guard stepsFailures ready (readyBodies fun h => { h with beside := [], guard := h.guard.take 1 }) |>.contains (atBegin 8).head!
#guard stepsFailures ready (readyBodies fun h => { h with beside := h.beside.map fun y => (y.1, B (binderName "ready" [4])) })
  |>.contains (atBegin 8).head!
-- The second name of the one object is left out.
#guard stepsFailures twice (twiceBodies fun h => { h with beside := h.beside.take 1 }) |>.contains (atBegin 7).head!

end CancellationBesideRealizes
