import Fixtures.OwnershipAtomic

/-!
# Testing the realization of further handles and atomic statements (#1223)

Programs beside those of `OwnershipAtomic`, each judged against the active
draft's rules and the construct table, not against the model's own output.

- A program that meets the relation's decidable premises (`accepted`,
  `programFormed`, `callsTyped`) has a walk with no finding that ends with
  status 0 on every interleaving, the property the statements
  `AtomicBeginStepAgrees` and `AtomicEndStepAgrees` and their invariant's
  statements state for every reached machine (`premisesWalkClean`). Two programs, each
  accepted and typed, have walks that are not clean, and the form refuses
  them because a path does not close the statement it begins
  (`Body.atomicsClosed`, `refusedByClosing`):
  - An end that names a reference variable other than the binding of the
    statement that is open: [SHARE-3] completes the statement whose block
    ends, and the construct table's phase 7 ends the statement its phase 8
    then takes the binding of out of scope, so the binding of the open
    statement stops naming the state there. A program whose end names
    another variable leaves the open statement's binding valid in the
    analysis while the machine has completed the statement and, here, ended
    the object's life.
  - A return out of a begun statement with no end: [SHARE-2] ends the
    binding's scope when the block ends by any edge, and the statement
    completes on that edge [SHARE-3], so no program of the table's form leaves
    a statement open past its function's return.
  Each other part of that closing refuses a body of its own: a statement
  begun inside another, an arm that ends the statement joining one that does
  not, and a backedge that leaves a statement open at its loop's head. A
  block with a branch whose arms both stay in it and a loop inside it is
  accepted with no finding.
- Accepted with no finding (`walksClean`): a callee that writes the state
  through a reference parameter it is passed inside the block, typed by the
  caller's statement binding [SHARE-2, REF-1]; a callee's statement on a
  handle it is passed by reference; a statement run twice by a loop; a
  statement whose block a `break` and a `return` leave, each through an end
  and a scope exit of its own; an update of the whole state while another strand waits for the object.
- Refused by the premise named: a further handle written over a live handle
  (`resultsLandDead`); a further handle and a begin on a moved handle (the
  analysis); a further handle of another handle type, and a statement binding
  declared own (`callsTyped`); a return straight after the end, whose
  statement's binding no scope exit ends; a statement binding that is a parameter, two
  statements with one binding, and an end on a backedge (`atomicsFormed`).
-/

namespace OwnFixture

open Kernel

/-- Whether a lowering that meets the relation's decidable premises walks
clean: if it is accepted, formed and typed, its walk has no finding, every
interleaving ends with status 0, and there is one. -/
def premisesWalkClean (n : String) (L : Lowered) : List String :=
  let premises := accepted cells L.pr L.prog && programFormed cells L.pr L.prog && callsTyped cells L.prog
  let r := checkWalk L
  problem (!premises || (r.findings.isEmpty && r.exits.all (· == some 0) && decide (0 < r.paths)))
    s!"{n}: accepted, formed and typed, and the walk is not clean: {r.text}"

/-- Whether a lowering that the analysis accepts and that is typed is refused
by the closing of its atomic statements (`Body.atomicsClosed`), and whether its
walk, which the closing keeps out, is not clean. -/
def refusedByClosing (n : String) (L : Lowered) : List String :=
  let r := checkWalk L
  problem (accepted cells L.pr L.prog && callsTyped cells L.prog) s!"{n}: not accepted or not typed" ++
    problem (!L.prog.all (·.atomicsClosed)) s!"{n}: its statements are closed" ++
    problem (!(r.findings.isEmpty && r.exits.all (· == some 0) && decide (0 < r.paths)))
      s!"{n}: the walk is clean: {r.text}"

/-! ## Accepted and typed, refused by the closing of statements -/

/-- An end naming `w`, a reference variable bound to a local, while the
statement whose binding is `v` is open; the block passed the object's last
handle on, so the machine's completion ends the object's life, and the
assignment through `v` follows it. The end of `v`'s statement and its scope
exit follow, in the form's order. -/
def endNamesOther : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("z", "u64", .own), ("w", "u64", .ref), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "z" (.leaf (lit (u 5)))] [2],
      nd [.formRef "w" (B "z")] [3],
      nd [.atomicBegin "v" (B "h") []] [4],
      nd [.call 1 [.own (mv (B "h"))] [] none false] [5],
      nd [.atomicEnd "w"] [6],
      nd [.scopeExit [["w"]]] [7],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [8],
      nd [.atomicEnd "v"] [9],
      nd [.scopeExit [["v"]]] [10],
      nd [.scopeExit [["h", "z"]]] [11],
      nd [retStatus 0] []] },
  dropHandle] }

#eval expectNone "an end that names another variable than the open statement's binding"
  (premisesWalkClean "end names another" endNamesOther ++ refusedByClosing "end names another" endNamesOther)

/-- A callee that begins a statement on its handle, releases the handle and
returns with the statement open; its caller then runs a statement of its own
on the object. -/
def returnLeavesOpen : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("w", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.call 1 [.own (mv (B "g"))] [] none false] [3],
      nd [.atomicBegin "w" (B "h") []] [4],
      nd [.atomicEnd "w"] [5],
      nd [.scopeExit [["w"]]] [6],
      nd [.scopeExit [["h", "g"]]] [7],
      nd [retStatus 0] []] },
  { params := [("cell", "Shared", .own)], locals := [("v", "u64", .ref)],
    nodes := [
      nd [.atomicBegin "v" (B "cell") []] [1],
      nd [.scopeExit [["cell"]]] [2],
      nd [retUnit] []] }] }

#eval expectNone "a return out of a begun statement"
  (premisesWalkClean "return leaves the statement open" returnLeavesOpen ++
    refusedByClosing "return leaves the statement open" returnLeavesOpen)

/-- A statement begun inside the block of another, the outer statement's
end never reached; the inner statement's end leaves none open at the return,
so only the inner begin's check refuses it. -/
def nestedStatements : Body T :=
  { locals := [("h", "Shared", .own), ("v", "u64", .ref), ("w", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.atomicBegin "w" (B "h") []] [3],
      nd [.atomicEnd "w"] [4],
      nd [.scopeExit [["w"]]] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] }

/-- A branch in the block whose first arm ends the statement and whose second
does not, joined at node 7; the arm that ends it comes first, so only the
join's agreement refuses it. -/
def oneArmEnds : Body T :=
  { locals := [("h", "Shared", .own), ("more", "bool", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "more" (.leaf (lit (bool true)))] [2],
      nd [.atomicBegin "v" (B "h") []] [3],
      nd [.branch (B "more")] [4, 6],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [7],
      nd [.read (B "more")] [7],
      nd [.scopeExit [["h", "more"]]] [8],
      nd [retStatus 0] []] }

/-- A loop body that begins a statement and returns to its head with the
statement open. -/
def openOnBackedge : Body T :=
  { locals := [("h", "Shared", .own), ("i", "u64", .own), ("more", "bool", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "i" (.leaf (lit (u 0))), .init "more" (.leaf (lit (bool true)))] [2],
      nd [.branch (B "more")] [3, 4] none (some "i"),
      nd [.atomicBegin "v" (B "h") []] [] (some 2),
      nd [.scopeExit [["h", "i", "more"]]] [5],
      nd [retStatus 0] []] }

#eval expectNone "statements a path does not close"
  (problem (!nestedStatements.atomicsClosed) "a statement begun inside another is closed" ++
    problem (!oneArmEnds.atomicsClosed) "an arm that ends the statement joining one that does not is closed" ++
    problem (!openOnBackedge.atomicsClosed) "a backedge leaving a statement open is closed")

/-! ## Accepted with no finding -/

/-- The block passes `&value^` to a callee whose row writes its reference
parameter, and the callee writes the state through it. -/
def calleeWritesState : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.call 1 [.ref (via "v")] [via "v"] none false] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h"]]] [6],
      nd [retStatus 0] []] },
  { params := [("p", "u64", .ref)], row := [rowWrites "p"],
    nodes := [
      nd [.assign (via "p") (.leaf (lit (u 5))), .scopeExit []] [1],
      nd [retUnit] []] }] }

#eval expectNone "a callee writing the state through its reference parameter"
  (walksClean "callee writes the state" calleeWritesState)

/-- A callee runs a statement on the handle its caller passes by reference. -/
def statementThroughRefParam : Lowered := { prog := [
  { locals := [("h", "Shared", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.call 1 [.ref (B "h")] [] none false] [2],
      nd [.scopeExit [["h"]]] [3],
      nd [retStatus 0] []] },
  { params := [("p", "Shared", .ref)], locals := [("v", "u64", .ref)], row := [rowReads "p"],
    nodes := [
      nd [.atomicBegin "v" (via "p") []] [1],
      nd [.assign (via "v") (.leaf (lit (u 3))), .scopeExit []] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [retUnit] []] }] }

#eval expectNone "a statement on a handle passed by reference"
  (walksClean "statement through a reference parameter" statementThroughRefParam)

/-- A loop whose body runs twice, each time beginning the statement whose
binding is `v`, writing the state and ending it. -/
def statementInLoop : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("i", "u64", .own), ("more", "bool", .own), ("again", "bool", .own),
      ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "i" (.leaf (lit (u 0))), .init "more" (.leaf (lit (bool true))),
        .init "again" (.leaf (lit (bool true)))] [2],
      nd [.branch (B "more")] [3, 8] none (some "i"),
      nd [.atomicBegin "v" (B "h") []] [4],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [5],
      nd [.atomicEnd "v"] [6],
      nd [.scopeExit [["v"]]] [7],
      nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
        .scopeExit []] [] (some 2),
      nd [.scopeExit [["h", "i", "more", "again"]]] [9],
      nd [retStatus 0] []] }] }

#eval expectNone "a statement run twice by a loop"
  (walksClean "statement in a loop" statementInLoop ++
    let r := checkWalk statementInLoop
    problem (r.atomic && r.holding) s!"the walk meets no begun or holding statement: {r.text}")

/-- A callee one arm of whose block returns, and which then leaves the block
of a statement in a loop's body by a `break`, so that the loop never returns
to its head: each edge has its own end and its own exit of the binding, the
`break`'s with the loop body's scope around it. In `straight` the return goes
on from the end with no scope exit of the binding. -/
def leavesBlock (straight : Bool := false) : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("yes", "bool", .own), ("no", "bool", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "yes" (.leaf (lit (bool true))), .init "no" (.leaf (lit (bool false)))] [2],
      nd [.call 1 [.ref (B "h"), .own (bare (B "yes"))] [] none false] [3],
      nd [.call 1 [.ref (B "h"), .own (bare (B "no"))] [] none false] [4],
      nd [.scopeExit [["h", "yes", "no"]]] [5],
      nd [retStatus 0] []] },
  { params := [("p", "Shared", .ref), ("early", "bool", .own)],
    locals := [("v", "u64", .ref), ("step", "u64", .own), ("w", "u64", .ref)], row := [rowReads "p"],
    nodes := [
      nd [.atomicBegin "v" (via "p") []] [1],
      nd [.branch (B "early")] [2, 5],
      nd [.atomicEnd "v"] [if straight then 4 else 3],
      nd [.scopeExit [["v"]]] [4],
      nd [.scopeExit [["early"]]] [13],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [6],
      nd [.atomicEnd "v"] [7],
      nd [.scopeExit [["v"]]] [8],
      nd [.init "step" (.leaf (lit (u 2)))] [9],
      nd [.atomicBegin "w" (via "p") []] [10],
      nd [.atomicEnd "w"] [11],
      nd [.scopeExit [["w"], ["step"]]] [12],
      nd [.scopeExit [["early"]]] [13],
      nd [retUnit] []] }] }

#eval expectNone "a block left by a return and by a break"
  (walksClean "a block left early" leavesBlock ++
    problem (!programFormed cells (leavesBlock true).pr (leavesBlock true).prog)
      "a return straight after the end is formed")

/-- A block with a branch whose arms both write the state and rejoin in the
block, then a loop inside the block, run once. -/
def branchAndLoopInBlock : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("i", "u64", .own), ("more", "bool", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "i" (.leaf (lit (u 0))), .init "more" (.leaf (lit (bool true)))] [2],
      nd [.atomicBegin "v" (B "h") []] [3],
      nd [.branch (B "more")] [4, 5],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [6],
      nd [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [6],
      nd [.branch (B "more")] [7, 8] none (some "i"),
      nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 6),
      nd [.atomicEnd "v"] [9],
      nd [.scopeExit [["v"]]] [10],
      nd [.scopeExit [["h", "i", "more"]]] [11],
      nd [retStatus 0] []] }] }

#eval expectNone "a branch and a loop inside a block"
  (walksClean "branch and loop in a block" branchAndLoopInBlock)

/-- The starter updates the whole state in place, `set v^ = keep(move v^)`,
between the begin and the effect of the started strand's statement on the same
object in some interleavings [OP-12, SHARE-3]: the taking of the update's first
argument is a write of the state, so the waiting statement's binding stays
valid. -/
def updateWhileWaiting : Lowered := { prog := [
  { locals := [("h", "Shared<Outer>", .own), ("g", "Shared<Outer>", .own), ("v", "Outer", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.start 1 [mv (B "g")] none] [3],
      nd [.atomicBegin "v" (B "h") []] [4],
      nd [.update (via "v") 2 [] []] [5],
      nd [.atomicEnd "v"] [6],
      nd [.scopeExit [["v"]]] [7],
      nd [.join] [8],
      nd [.scopeExit [["h", "g"]]] [9],
      nd [retStatus 0] []] },
  { params := [("h", "Shared<Outer>", .own)], locals := [("v", "Outer", .ref)], result := some "unit",
    nodes := [
      nd [.atomicBegin "v" (B "h") []] [1],
      nd [.atomicEnd "v"] [2],
      nd [.scopeExit [["v"]]] [3],
      nd [.scopeExit [["h"]]] [4],
      nd [retUnit] []] },
  { params := [("old", "Outer", .own)], result := some "Outer",
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

#eval expectNone "an update of the whole state while a strand waits"
  (walksClean "update while waiting" updateWhileWaiting ++
    let r := checkWalk updateWhileWaiting
    problem (r.atomic && r.holding && r.twoLive && decide (1 < r.paths)) s!"the walk meets no wait: {r.text}")

/-! ## Refused -/

/-- A body that shares `h`, then runs `evs`, each in a node of its own, and
closes the scope of `exits`. -/
def afterShare (locals : List (String × T × BindMode)) (evs : List (Ev T)) (exits : List String) : Body T :=
  { locals := ("h", "Shared", .own) :: locals,
    nodes := [nd [.share "h" (.leaf (lit (u 0))) "u64"] [1]] ++
      (List.range evs.length).filterMap (fun i => evs[i]?.map fun e => nd [e] [i + 2]) ++
      [nd [.scopeExit [exits]] [evs.length + 2], nd [retStatus 0] []] }

/-- Whether a one-function program is accepted, formed and typed, each. -/
def premisesOf (b : Body T) : Bool × Bool × Bool :=
  (accepted cells noFacts [b], programFormed cells noFacts [b], callsTyped cells [b])

/-- A further handle written over the live handle in `g`. -/
def handleOverLive : Body T :=
  afterShare [("g", "Shared", .own)] [.handle "g" (B "h"), .handle "g" (B "h")] ["h", "g"]

/-- A further handle of `h` after `h` is moved into `g`. -/
def handleOfMoved : Body T :=
  afterShare [("g", "Shared", .own), ("k", "Shared", .own)]
    [.init "g" (.leaf (mv (B "h"))), .handle "k" (B "h")] ["h", "g", "k"]

/-- A statement on `h` after `h` is moved into `g`. -/
def beginOnMoved : Body T :=
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "g" (.leaf (mv (B "h")))] [2],
      nd [.atomicBegin "v" (B "h") []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "g"]]] [6],
      nd [retStatus 0] []] }

/-- A further handle of a `Shared` handle bound to a binding of another
handle type. -/
def handleOtherType : Body T :=
  afterShare [("g", "Shared<Ring<Shared>>", .own)] [.handle "g" (B "h")] ["h", "g"]

/-- A statement whose binding is declared own. -/
def ownBinding : Body T :=
  { locals := [("h", "Shared", .own), ("v", "u64", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.scopeExit [["h"]]] [5],
      nd [retStatus 0] []] }

/-- A statement whose binding is the function's reference parameter. -/
def paramBinding : Body T :=
  { params := [("v", "u64", .ref)], locals := [("h", "Shared", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.scopeExit [["h"]]] [5],
      nd [retUnit] []] }

/-- Two statements with one binding `v`, one after the other. -/
def twoWithOneBinding : Body T :=
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") []] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.atomicBegin "v" (B "h") []] [5],
      nd [.atomicEnd "v"] [6],
      nd [.scopeExit [["v"]]] [7],
      nd [.scopeExit [["h"]]] [8],
      nd [retStatus 0] []] }

/-- An end on a backedge to node 2, whose one successor is its binding's
scope exit, so only the backedge differs from the form. -/
def endOnBackedge : Body T :=
  { locals := [("h", "Shared", .own), ("i", "u64", .own), ("more", "bool", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "i" (.leaf (lit (u 0))), .init "more" (.leaf (lit (bool false)))] [2],
      nd [.branch (B "more")] [3, 6] none (some "i"),
      nd [.atomicBegin "v" (B "h") []] [4],
      nd [.atomicEnd "v"] [5] (some 2),
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["h", "i", "more"]]] [7],
      nd [retStatus 0] []] }

#eval expectNone "refused further handles and statements"
  (problem (!(programFormed cells noFacts [handleOverLive]))
      s!"a further handle over a live handle is formed: {premisesOf handleOverLive}" ++
    problem (!(accepted cells noFacts [handleOfMoved]))
      s!"a further handle of a moved handle is accepted: {premisesOf handleOfMoved}" ++
    problem (!(accepted cells noFacts [beginOnMoved]))
      s!"a statement on a moved handle is accepted: {premisesOf beginOnMoved}" ++
    problem (!(callsTyped cells [handleOtherType]))
      s!"a further handle of another handle type is typed: {premisesOf handleOtherType}" ++
    problem (!(callsTyped cells [ownBinding]))
      s!"a statement binding declared own is typed: {premisesOf ownBinding}" ++
    problem (!paramBinding.atomicsFormed) "a statement binding that is a parameter is formed" ++
    problem (!twoWithOneBinding.atomicsFormed) "two statements with one binding are formed" ++
    problem (!endOnBackedge.atomicsFormed) "an end on a backedge is formed")

/-! ## A reference into the state that outlives the statement -/

/-- `main` puts a reference into the state in `r` and writes through it, while
`wait_until_set` may wait for the same object. `r` stays in scope after the
statement and is read after it, bound again to a local first or not [SHARE-2,
REF-2]. The analysis and the machine agree on which references are valid at every
machine of every interleaving. -/
def outlives (again : Bool) : Lowered := { guards := [((1, valueW), nonzero)], prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("k", "unit", .own), ("z", "u64", .own), ("y", "u64", .own),
      ("v", "u64", .ref), ("r", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "z" (.leaf (lit (u 7)))] [2],
      nd [.handle "g" (B "h")] [3],
      nd [.start 1 [mv (B "g")] (some "k")] [4],
      nd [.atomicBegin "v" (B "h") []] [5],
      nd [.formRef "r" (via "v")] [6],
      nd [.assign (via "r") (.leaf (lit (u 1))), .scopeExit []] [7],
      nd [.atomicEnd "v"] [8],
      nd [.scopeExit [["v"]]] [9],
      nd (if again then [.formRef "r" (B "z")] else []) [10],
      nd [.init "y" (.leaf (bare (via "r")))] [11],
      nd [.joinOne "k"] [12],
      nd [.scopeExit [["h", "g", "k", "z", "y", "r"]]] [13],
      nd [retStatus 0] []] }, firstWait] }

#eval expectNone "a reference into the state that outlives the statement"
  (walksClean "bound again" (outlives true) ++
    problem ((checkWalk (outlives true)).atomic) "no strand waiting at an atomic statement" ++
    problem (!accepted cells noFacts (outlives false).prog) "its use after the statement is accepted")

end OwnFixture
