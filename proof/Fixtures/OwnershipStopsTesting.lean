import Whitefoot.FirstCase
import Whitefoot.Front
import Whitefoot.ReadBodies.AtomicAuthority
import Fixtures.StopReasons

/-!
# Codes that meet every premise and are stuck (#1878)

`OwnershipStepsProgress` and the statements of its groups take their premises
of any code. A code that meets them all and is stuck for a reason of chapter
7's makes the statement of the reason's group false, so no proof of it can be
found. `stuckWithPremises` lists those of `suspects`; it must be empty. The
reference is the specification's: SHARE-1 and SHARE-2 on a read-only handle,
OP-4 and OWN-17 on a subscript, STOR-3 and FN-1 on a result nothing receives.

The rest are cases the premises of `Attempts.lean` must refuse, beside those
of `OwnershipStuckRows.lean`.
-/

namespace OwnStopsTesting

open Kernel OwnFixture OwnStuck

/-! ## The premises of a code, along its run -/

/-- The machines of a run, the one it is stuck or ends at included. -/
def machines (L : Lowered) : Nat → Machine Pt → List (Machine Pt)
  | 0, _ => []
  | n + 1, m => m :: ((pick L ({} : Env) m).map (machines L n)).getD []

/-- The premises `OwnershipStepsProgress` takes that a code misses, each read
at every machine of its run where it speaks of the run. A premise added to
that statement is added here. `edgeMovesFit` is not read: no suspect moves a
part of a binding. -/
def missed (L : Lowered) : List String :=
  let ms := machines L 60 (Machine.start L)
  let premises : List (String × Bool) :=
    [("accepted", accepted cells L.pr L.prog), ("programFormed", programFormed cells L.pr L.prog),
     ("programArgsApart", programArgsApart cells L.pr L.prog),
     ("EntryRealized", entryHasNoParameter L.prog),
     ("statementsLive", ms.all statementObjectsLiveB),
     ("no race", ms.all fun m => m.record && !racesE m.trace.toList),
     ("RowsAttemptTheirNode", (OwnStops.unattempted L 60 (Machine.start L) []).isEmpty),
     ("HeadersMatchTheirStatements", ms.all (guardsAt L)),
     ("programPlacesNamed", programPlacesNamed cells L.pr L.prog),
     ("readOnlyStatesKept", readOnlyStatesKept cells L.pr L.prog),
     ("resultsReceived", resultsReceived cells L.prog),
     ("programReleasesOwners", programReleasesOwners cells L.pr L.prog),
     ("releaseInputsFormed", releaseInputsFormed L.prog),
     ("literalsWithoutHandles", literalsWithoutHandles L.prog)]
  let ofRun := ["realizes", "CapturesKept", "ApartGround", "JoinsTakeUnboundStarts", "RowsKeepHandles",
    "RowsKeepHandleTypes",
    "ExitsWalkTheirType", "StartsWalkTheirType", "ReturnedCopiesOwnNothing"]
  let report := checkRun L
  (premises.filterMap fun (n, ok) => if ok then none else some n) ++ premisesMissed L ++
    ofRun.filter fun n => !(report.of n).isEmpty

/-! ## Consumption through an atomic binding -/

/-- The ownership pass and the source judgment read the same move. Its
numbered node follows the reference formation in the indirect case.
The fixtures' Slots row abstracts over the capacity. -/
private def stateMove (handle state : T) (indirect : Bool) (outside : Bool := false) :
    Option (List String × Bool × List String × List (String × String)) := do
  let settles := state == "CancelState"
  let ro := cells.readOnly handle
  let object := if settles then "std::time::CancelState" else "Slots<u64, 2>"
  let kind := if ro then "SharedRead" else "Shared"
  let lines := if indirect then ["    let r = &v^;", "    let taken = move r^;"]
    else ["    let taken = move v^;"]
  let text := String.join (([
    "fn main(h: " ++ kind ++ "<" ++ object ++ ">) -> result: unit pure waits {",
    "  atomic v = &h {"] ++ lines ++ ["  }", "  return unit;", "}"]).map (· ++ "\n"))
  let .derived tree _ := judgeRecord .source (bytesOf text) | none
  let src := readSource tree
  let v := binderName "v" [0, 0]
  let r := binderName "r" [0, 0, 0]
  let holder := if indirect then r else v
  let refs := if indirect then [(r, state, BindMode.ref)] else []
  let moveNode := if indirect then 2 else 1
  let movePos := if indirect then [0, 0, 1] else [0, 0, 0]
  let aliasNodes := if indirect then [nd [.formRef r (via v)] [2]] else []
  let b : Body T :=
    { params := [("h", handle, .own)], results := ["unit"]
      locals := [(v, state, .ref), ("taken", state, .own)] ++ refs
      nodes := [nd [.atomicBegin v (B "h") { externalSettling := if outside then [v] else [] }] [1]] ++
        aliasNodes ++ [
          nd [.init "taken" (.leaf (mv (via holder)))] [moveNode + 1],
          nd [.scopeExit [["taken"] ++ refs.map (·.1)]] [moveNode + 2],
          nd [.atomicEnd v] [moveNode + 3],
          nd [.scopeExit [[v]]] [moveNode + 4],
          nd [.scopeExit [["h"]]] [moveNode + 5],
          nd [retUnit] []] }
  let L : Lowered := { prog := [b] }
  let issues := (analyzeBody cells (L.pr 0) b).rejections.filter (·.node == moveNode)
  let aliasPoints : List (ReadBodies.BodyPt × Nat) := if indirect then [(([0, 0, 0], 0), 1)] else []
  let part : ReadBodies.ReadBody T :=
    { body := b, points := [(([0], 0), 0)] ++ aliasPoints ++ [((movePos, 0), moveNode)] }
  let bodies : ReadBodies.ReadBodies T := { prog := L.prog, parts := [("main", some part)] }
  let prm := { firstCaseParams with
    settles := fun _ _ _ => some settles
    readOnlyTarget := fun _ _ _ => some ro }
  let owner : Modules.ModId := { pkg := ["std"], path := ["time"] }
  let writer : Modules.ModId := if outside then { pkg := ["pkg"], path := [] } else owner
  let inp : ReadBodies.Inputs T :=
    { prm, src, tc := cells, types := fun _ => none, sigs := [("main", b)],
      atomicModules := fun _ _ _ => some (writer, owner) }
  let ty ← bodies.atomicTyping inp L.pr
    { firstCaseTyping with
      settles := fun _ _ _ => settles
      handle := fun _ _ _ => if ro then .sharedRead else .shared }
  let refused := (sourceRejections prm src ty).map fun e => (e.rule, e.location)
  return (issues.map (·.rule), readOnlyStatesKept cells L.pr L.prog,
          ty.atomicWrites "main" [0] 0, refused)

-- Even a writable binding cannot surrender ownership. A protected
-- consumption has one SHARE-2 at the move in both judgments. Only the
-- read-only handle sets the selected target's machine bit.
private def moveChecks (indirect : Bool) : Bool :=
  let site := if indirect then "main [0, 0, 1] phase 0 node 2 event 0 access 0"
    else "main [0, 0, 0] phase 0 node 1 event 0 access 0"
  let owned := some (["OWN-1"], true, [site], ([] : List (String × String)))
  let refused := [("SHARE-2", site)]
  stateMove "Shared<Slots<u64>>" "Slots<u64>" indirect == owned &&
    stateMove "Shared<CancelState>" "CancelState" indirect false == owned &&
    stateMove "SharedRead<CancelState>" "CancelState" indirect ==
      some (["SHARE-2"], false, [site], refused) &&
    stateMove "Shared<CancelState>" "CancelState" indirect true ==
      some (["SHARE-2"], true, [site], refused)

#guard moveChecks false
#guard moveChecks true

/-! ## The suspects -/

/-- An atomic statement on a handle of the given type whose block runs
`block`, with its header's `readOnly` as given. -/
def inStatement (readOnly : Bool) (block : List (Ev T)) (rest : OwnProgram T := []) (handle : T := "Shared") :
    Lowered :=
  { prog := { results := ["Status"],
              locals := [("h", handle, .own), ("v", "u64", .ref), ("x", "u64", .own)],
              nodes := [
                nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
                nd [.atomicBegin "v" (B "h") {}] [2],
                nd block [3],
                nd [.atomicEnd "v"] [4],
                nd [.scopeExit [["v"]]] [5],
                nd [.scopeExit [["h"]]] [6],
                nd [retStatus 0] []] } :: rest,
    patch := [((0, 1), patchRow (fun _ v => v) fun
      | .atomicBegin o header next => .atomicBegin o { header with readOnly } next
      | ctl => ctl)] }

/-- The block assigns the state, `set v^ = 2_u64;`. -/
def assignsState (readOnly : Bool) (handle : T := "Shared") : Lowered :=
  inStatement readOnly [.assign (via "v") (.leaf (lit (u 2))), .scopeExit []] [] handle

/-- The block updates the state in place, `set v^ = same(v^);`, whose return
writes it. -/
def updatesState (readOnly : Bool) (handle : T := "Shared") : Lowered :=
  inStatement readOnly [.update (via "v") 1 [] []]
    [{ params := [("x", "u64", .own)], results := ["u64"],
       nodes := [nd [.ret [.leaf (bare (B "x"))] none] []] }] handle

/-- The block copies the state of a read-only handle. -/
def readsState : Lowered :=
  inStatement true [.init "x" (.leaf (bare (via "v"))), .scopeExit [["x"]]] [] "SharedRead"

/-- A call whose first argument consumes the binding the second argument's
subscript is read from, or another one. The binding is no integer, which the
analysis would refuse to consume. -/
def movesSubscript (moved : String) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("a", "Slots<u64>", .own), ("i", "Box<u64>", .own), ("j", "Box<u64>", .own)],
        syms := [(0, "i")],
        nodes := [
          nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
          nd [.init "i" (.leaf (lit (boxed (u 0))))] [2],
          nd [.init "j" (.leaf (lit (boxed (u 0))))] [3],
          nd [.call 1 [.own (mv (B moved)), .own (bare (at_ "a" [.index "Slots<u64>" 0]))] [] [] false] [4],
          nd [.scopeExit [["a", "i", "j"]]] [5],
          nd [retStatus 0] []] },
      { params := [("b", "Box<u64>", .own), ("n", "u64", .own)],
        results := ["unit"],
        nodes := [nd [.scopeExit [["b", "n"]]] [1], nd [retUnit] []] }] }

/-- A function that returns a box, declaring its result or not. -/
def makesBox (declared : Bool) : Body T :=
  { results := if declared then ["Box<u64>"] else [],
    nodes := [nd [.ret [.leaf (lit (boxed (u 1)))] none] []] }

/-- A call of it whose result no destination receives, or `x` does. -/
def callsForBox (declared : Bool) (dest : Option String) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("x", "Box<u64>", .own)],
        nodes := [
          nd [.call 1 [] [] dest.toList false] [1],
          nd [.scopeExit [["x"]]] [2],
          nd [retStatus 0] []] },
      makesBox declared] }

/-- A context started for it as a whole statement. With no declared result
the start carries no walk for one. -/
def startsForBox (declared : Bool) : Lowered :=
  { prog := [
      { results := ["Status"],
        nodes := [nd [.start 1 [] none] [1], nd [.join] [2], nd [retStatus 0] []] },
      makesBox declared] }

/-- The block passes the state to a callee whose row writes it. -/
def passesState (readOnly : Bool) (handle : T := "Shared") : Lowered :=
  inStatement readOnly [.call 1 [.ref (via "v")] [via "v"] [] false]
    [{ params := [("p", "u64", .ref)], results := ["unit"], row := [rowWrites "p"],
       nodes := [nd [.assign (via "p") (.leaf (lit (u 2))), .scopeExit []] [1], nd [retUnit] []] }] handle

/-- The block writes the state through another reference to it. -/
def writesThrough (readOnly : Bool) (handle : T := "Shared") : Lowered :=
  let L := inStatement readOnly
    [.formRef "r" (via "v"), .assign (via "r") (.leaf (lit (u 2))), .scopeExit [["r"]]] [] handle
  { L with prog := L.prog.map fun b => { b with locals := b.locals ++ [("r", "u64", .ref)] } }

/-- The block updates a state whose type has no copy, which the update
consumes. -/
def consumesState (readOnly : Bool) : Lowered :=
  let slots : T := "Slots<u64>"
  { inStatement readOnly [] with prog := [
      { results := ["Status"],
        locals := [("h", "Shared<Slots<u64>>", .own), ("v", slots, .ref)],
        nodes := [
          nd [.share "h" (.leaf (lit (full [u 1]))) slots] [1],
          nd [.atomicBegin "v" (B "h") {}] [2],
          nd [.update (via "v") 1 [] []] [3],
          nd [.atomicEnd "v"] [4],
          nd [.scopeExit [["v"]]] [5],
          nd [.scopeExit [["h"]]] [6],
          nd [retStatus 0] []] },
      { params := [("old", slots, .own)], results := [slots],
        nodes := [nd [.ret [.leaf (mv (B "old"))] none] []] }] }

/-- An update whose target is the binding its other argument's subscript is
read from, or another one. -/
def updatesSubscript (target : String) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("a", "Slots<u64>", .own), ("i", "Box<u64>", .own), ("j", "Box<u64>", .own)],
        syms := [(0, "i")],
        nodes := [
          nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
          nd [.init "i" (.leaf (lit (boxed (u 0))))] [2],
          nd [.init "j" (.leaf (lit (boxed (u 0))))] [3],
          nd [.update (B target) 1 [.own (bare (at_ "a" [.index "Slots<u64>" 0]))] []] [4],
          nd [.scopeExit [["a", "i", "j"]]] [5],
          nd [retStatus 0] []] },
      { params := [("old", "Box<u64>", .own), ("n", "u64", .own)], results := ["Box<u64>"],
        nodes := [nd [.ret [.leaf (mv (B "old"))] none] []] }] }

/-- An assignment that moves into a slot the binding its subscript is read
from, or another one: the value is evaluated before the place. -/
def assignsAtSubscript (moved : String) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("a", "Slots<Box<u64>>", .own), ("i", "Box<u64>", .own), ("j", "Box<u64>", .own)],
        syms := [(0, "i")],
        nodes := [
          nd [.init "a" (.leaf (lit (full [boxed (u 1), boxed (u 2)])))] [1],
          nd [.init "i" (.leaf (lit (boxed (u 0))))] [2],
          nd [.init "j" (.leaf (lit (boxed (u 0))))] [3],
          nd [.assign (at_ "a" [.index "Slots<Box<u64>>" 0]) (.leaf (mv (B moved))), .scopeExit []] [4],
          nd [.scopeExit [["a", "i", "j"]]] [5],
          nd [retStatus 0] []] }] }

/-- `Some` of a box, and what no entry of a map can store: the same with the heap
flag, and the payload under a third variant (`Sparse.pack`). -/
def someBoxed : Owned := .agg false 1 (.full (boxed (u 5)) .nil)
def heapBoxed : Owned := .agg true 1 (.full (boxed (u 5)) .nil)
def thirdBoxed : Owned := .agg false 2 (.full (boxed (u 5)) .nil)

/-- The events `use` on the entry of a map `m` that a key of two bytes names,
`m[k^]`, with the functions `rest`. The entry's type is an enum of an empty
variant and one with the type `e`, or, for `Three`, of a third variant too. -/
def onEntry (use : RPlace T → List (Ev T)) (e : T) (rest : OwnProgram T := []) : Lowered :=
  { prog := { results := ["Status"],
              locals := [("m", s!"Map<{e}>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref)],
              syms := [(5, "k")],
              nodes := [
                nd [.init "m" (.leaf (lit (.emptyMap 0)))] [1],
                nd [.init "bytes" (.leaf (lit (full [.int 8 false 97, .int 8 false 98])))] [2],
                nd [.formRange "k" (B "bytes") 0 2] [3],
                nd (use (at_ "m" [.key 5])) [4],
                nd [.scopeExit [["m", "bytes", "k"]]] [5],
                nd [retStatus 0] []] } :: rest,
    facts := [(0, .le 0 2), (0, .leLen 2 (B "bytes"))] }

/-- A map's entry updated by a function that returns `v`. -/
def updatesEntry (v : Owned) (e : T := "Box<u64>") : Lowered :=
  onEntry (fun p => [.update p 1 [] []]) e
    [{ params := [("x", s!"Option<{e}>", .own)], results := [s!"Option<{e}>"],
       nodes := [nd [.scopeExit [["x"]]] [1], nd [.ret [.leaf (lit v)] none] []] }]

/-- A map's entry assigned `v`. -/
def assignsEntry (v : Owned) (e : T := "Box<u64>") : Lowered :=
  onEntry (fun p => [.assign p (.leaf (lit v)), .scopeExit []]) e

/-- An owned selection of variant 0 of an `Either`, whose field it binds as
the window `w`, and a read of `w.len` in the same node. The value `v` that `e`
holds may be of the other variant, whose field is a word. -/
def selectsThenReads (v : Owned) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("e", "Either", .own), ("w", "Slots<u8>", .own)],
        nodes := [
          nd [.init "e" (.leaf (lit v))] [1],
          nd [.select (mv (B "e")) 0 [("w", 0)] [], .read (at_ "w" [.measure Layout.len]), .scopeExit []] [2],
          nd [.scopeExit [["e", "w"]]] [3],
          nd [retStatus 0] []] }] }

/-- A row with the place of its access at index `i` changed by `g`. -/
def movesAccess (g : Place → Place) : Option Nat → Row Pt → Row Pt
  | i, .read p k => .read (if i == some 0 then g p else p) fun h => movesAccess g (after i) (k h)
  | i, .consume p k mark =>
    .consume (if i == some 0 then g p else p) (fun h => movesAccess g (after i) (k h)) mark
  | i, .write p v next => .write (if i == some 0 then g p else p) v (movesAccess g (after i) next)
  | i, .claim p up k => .claim (if i == some 0 then g p else p) up fun h => movesAccess g (after i) (k h)
  | _, .outside why => .outside why
  | _, .finish c => .finish c
where
  /-- The index from the next access on, if the one to change is still to come. -/
  after : Option Nat → Option Nat
    | some (n + 1) => some n
    | _ => none

/-- The code with a declared result in each function, as each returns a
status. -/
def declaring (L : Lowered) : Lowered :=
  { L with prog := L.prog.map fun b => { b with results := ["Status"] } }

/-- An exchange of a pair's fields, with a change of its row, which reads
both and then writes both. -/
def exchanges (change : Row Pt → Row Pt) : Lowered :=
  { prog := [{
      results := ["Status"],
      locals := [("p", "Pair", .own)],
      nodes := [
        nd [.init "p" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.swap (at_ "p" [.field 0]) (at_ "p" [.field 1]), .scopeExit []] [2],
        nd [.scopeExit [["p"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), change)] }

/-- A reference to a window's first page, whose row reads the window's
length first, with a change of that row. -/
def formsPage (change : Row Pt → Row Pt) : Lowered :=
  { prog := [{
      results := ["Status"],
      locals := [("y", "Paged<u64>", .own), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "y" (.leaf (lit (full [u 2, u 3])))] [1],
        nd [.formRef "s" (at_ "y" [.page "Paged<u64>" 0])] [2],
        nd [.scopeExit [["y", "s"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), change)] }

/-- A place that nothing holds. -/
def nowhere (p : Place) : Place := ⟨p.root, [7]⟩

/-- The block passes the state to a callee that updates it in place, so the
callee's own callee's return writes it. -/
def updatesThrough (readOnly : Bool) (handle : T := "Shared") : Lowered :=
  inStatement readOnly [.call 1 [.ref (via "v")] [via "v"] [] false]
    [{ params := [("p", "u64", .ref)], results := ["unit"], row := [rowWrites "p"],
       nodes := [nd [.update (via "p") 2 [] []] [1], nd [retUnit] []] },
     { params := [("x", "u64", .own)], results := ["u64"],
       nodes := [nd [.ret [.leaf (bare (B "x"))] none] []] }] handle

def suspects : List (String × Lowered) :=
  [("a read-only header, a block that assigns the state", assignsState true),
   ("a read-only header, a block that updates the state", updatesState true),
   ("a subscript's binding consumed by an earlier operand", movesSubscript "i"),
   ("a call that drops an owned result", callsForBox true none),
   ("a call that drops a result its callee does not declare", callsForBox false none),
   ("a start of a function that returns a result it does not declare", startsForBox false),
   ("a read-only handle, a block that assigns the state", assignsState true "SharedRead"),
   ("a read-only handle, a block that updates the state", updatesState true "SharedRead"),
   ("a read-only handle, a callee that writes the state", passesState true "SharedRead"),
   ("a read-only handle, a write through another reference", writesThrough true "SharedRead"),
   ("a read-only header, a block that consumes the state", consumesState true),
   ("an update of the binding an argument's subscript reads", updatesSubscript "i"),
   ("an assignment that moves its own subscript's binding", assignsAtSubscript "i"),
   ("a selection of a variant the value does not hold", selectsThenReads (.agg false 1 (Parts.ofList [some (u 7)]))),
   ("an exchange that writes back to another place", exchanges (movesAccess nowhere (some 2))),
   ("a page whose length is read at another place", formsPage (movesAccess nowhere (some 0))),
   ("a binding formed to another place, read in the same node", declaring (storesOwned (patchRow (fun _ v =>
      if v.targets.isSome then .ref (Place.binding ([], 0) "missing") else v) id))),
   ("a read-only handle, a callee that updates the state", updatesThrough true "SharedRead"),
   ("a map's entry assigned a value with the heap flag", assignsEntry heapBoxed),
   ("a map's entry updated to a value with the heap flag", updatesEntry heapBoxed),
   ("a map's entry assigned a third variant", assignsEntry thirdBoxed "Three"),
   ("a map's entry updated to a third variant", updatesEntry thirdBoxed "Three")]

/-- The same programs without the fault. -/
def sound : List (String × Lowered) :=
  [("assigns", assignsState false), ("updates", updatesState false), ("subscript", movesSubscript "j"),
   ("result received", callsForBox true (some "x")), ("start", startsForBox true),
   ("read-only handle", readsState), ("callee writes", passesState false), ("writes through", writesThrough false),
   ("consumes", consumesState false), ("updates another", updatesSubscript "j"),
   ("assigns another", assignsAtSubscript "j"),
   ("selects the variant held", selectsThenReads (.agg false 0 (Parts.ofList [some (storage 0 0 0 [])]))),
   ("exchanges", exchanges id), ("forms a page", formsPage id), ("reads what it formed", declaring (storesOwned id)),
   ("callee updates", updatesThrough false), ("assigns an entry", assignsEntry someBoxed),
   ("updates an entry", updatesEntry someBoxed)]

/-- The codes stuck for a reason of chapter 7's that miss no premise. -/
def stuckWithPremises (codes : List (String × Lowered)) : List String :=
  codes.filterMap fun (name, L) =>
    match OwnStops.stop L with
    | some (why, site) =>
      if stuckOwner why == some .ownership && (missed L).isEmpty then
        some s!"{name}: {why}, group {reprStr (siteGroup site why)}"
      else none
    | none => none

-- The faultless programs meet every premise and stop nowhere, so a suspect
-- fails for its fault alone.
#eval expectEq "the faultless programs" (sound.map fun (_, L) => ((OwnStops.stop L).map (·.1), missed L))
  (List.replicate 18 (none, []))

-- Each suspect is stuck where its fault says.
#eval expectEq "the suspects' stops" (suspects.map fun (_, L) => (OwnStops.stop L).map fun (why, site) =>
    (why, reprStr site))
  [some (whyWriteUndefined, reprStr StopSite.row), some (whyWriteUndefined, reprStr StopSite.ret),
   some (noRead, reprStr StopSite.row), some (whyResultReleaseWork, reprStr StopSite.ret),
   some (whyResultReleaseWork, reprStr StopSite.ret), some (whyResultReleaseWork, reprStr StopSite.ret),
   some (whyWriteUndefined, reprStr StopSite.row), some (whyWriteUndefined, reprStr StopSite.ret),
   some (whyWriteUndefined, reprStr StopSite.row), some (whyWriteUndefined, reprStr StopSite.row),
   some (noConsumption, reprStr StopSite.row), some (noRead, reprStr StopSite.row),
   some (noRead, reprStr StopSite.row), some (noRead, reprStr StopSite.row),
   some (whyWriteUndefined, reprStr StopSite.row), some (noRead, reprStr StopSite.row),
   some (noRead, reprStr StopSite.row), some (whyWriteUndefined, reprStr StopSite.ret),
   some (whyWriteUndefined, reprStr StopSite.row), some (whyWriteUndefined, reprStr StopSite.ret),
   some (whyWriteUndefined, reprStr StopSite.row), some (whyWriteUndefined, reprStr StopSite.ret)]

-- The target is taken before the later argument reads its offset.
-- Both the overlap check and the naming check detect that use [OWN-17].
#eval expectEq "the update takes the binding its later subscript reads"
  (OwnCounter.rejectionsOf (updatesSubscript "i")) ["OWN-17 at node 3"]

-- Also check the independent typing and realization failures for
-- the heap flag and the third variant of a map entry.
#eval expectEq "the premise that refuses each suspect" (suspects.map fun (_, L) => missed L)
  [["HeadersMatchTheirStatements"], ["HeadersMatchTheirStatements"], ["programPlacesNamed"], ["resultsReceived"],
   ["resultsReceived"], ["resultsReceived"], ["readOnlyStatesKept"], ["readOnlyStatesKept"],
   ["readOnlyStatesKept"], ["readOnlyStatesKept"], ["HeadersMatchTheirStatements"], ["accepted", "programPlacesNamed"],
   ["programPlacesNamed"], ["RowsAttemptTheirNode"], ["RowsAttemptTheirNode"], ["RowsAttemptTheirNode"],
   ["RowsAttemptTheirNode"], ["readOnlyStatesKept"], ["callsTyped"], ["callsTyped", "realizes"],
   ["callsTyped", "realizes"], ["callsTyped", "realizes"]]

-- A code a premise refuses is stuck and not listed.
#eval expectNone "a refused code listed" (stuckWithPremises [("reads a missing binding", readsMissing)])

#eval expectNone "codes that meet every premise and are stuck" (stuckWithPremises suspects)

/-! ## What the statement of the handles takes of the rows

`HandleStopsExcluded` takes three facts of the construct table's rows. Each
code here fails one of them, meets every other premise of it and is stuck at a
release for a reason of the group of handles, so the statement is false
without that fact. Beside each is the same program without the fault. -/

/-- `y` receives a handle of the object `h` names: a further one, or a literal
that repeats `h`'s, which no step gave (`RowsKeepHandles`) and which no
program holds (`literalsWithoutHandles`). -/
def repeatsHandle (literal : Bool) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("h", "Shared", .own), ("y", "Shared", .own)],
        nodes := [
          nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
          nd [if literal then .init "y" (.leaf (lit (.handle ([], 0)))) else .handle "y" (B "h")] [2],
          nd [.scopeExit [["h", "y"]]] [3],
          nd [retStatus 0] []] }] }

/-- An operation takes the handle `h` and gives two in one value: the one it
took, twice, or the one it took and the further handle `g`
(`RowsKeepHandles`). Each is a handle its operand held at the same type. -/
def resultRepeats (twice : Bool) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("h", "Shared", .own), ("g", "Shared", .own), ("p", "RingSlots", .own)],
        nodes := [
          nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
          nd [.handle "g" (B "h")] [2],
          nd [.init "p" (.op "RingSlots" (mv (B "h") :: if twice then [] else [mv (B "g")]))] [3],
          nd [.scopeExit [["h", "g", "p"]]] [4],
          nd [retStatus 0] []] }]
    patch := [((0, 2), patchRow (fun _ _ => .owned (.agg false 0
      (.full (.handle ([], 0)) (.full (.handle ([], 0)) .nil)))) id)] }

/-- A context whose result, a handle, no binding receives. Its start carries
the walk of the result's type, or one that ends a handle of an object that was
never made (`StartsWalkTheirType`). -/
def startsForHandle (other : Bool) : Lowered :=
  { prog := [
      { results := ["Status"],
        nodes := [nd [.start 1 [] none] [1], nd [.join] [2], nd [retStatus 0] []] },
      { locals := [("h", "Shared", .own)], results := ["Shared"],
        nodes := [nd [.share "h" (.leaf (lit (u 0))) "u64"] [1], nd [.ret [.leaf (mv (B "h"))] none] []] }]
    patch := if other then [((0, 0), patchRow (fun _ v => v) fun
      | .start entry args dest next _ => .start entry args dest next (some fun _ => [([], 9)])
      | ctl => ctl)] else [] }

/-- `OwnCounter.walkOnShell` with the status its body returns declared. Its
scope exit walks a value the row has emptied as if it still held a handle
(`ExitsWalkTheirType`), or carries its type's walk. -/
def walksEmptied (asHeld : Bool) : Lowered :=
  let L := OwnCounter.walkOnShell
  { L with
    prog := L.prog.map fun b => { b with results := ["Status"] }
    patch := if asHeld then L.patch else [] }

#eval expectEq "a handle ended that is not there: the stop, its group and the premise that refuses it"
  ([repeatsHandle true, resultRepeats true, walksEmptied true, startsForHandle true].map fun L =>
    ((OwnStops.stop L).map fun (why, site) => (why, reprStr site, reprStr (siteGroup site why)), missed L))
  [(some ("the end of a handle of an object that has none", reprStr StopSite.release, reprStr StopGroup.handles),
     ["literalsWithoutHandles", "RowsKeepHandles"]),
   (some ("the end of a handle of an object that has none", reprStr StopSite.release, reprStr StopGroup.handles),
     ["RowsKeepHandles"]),
   (some ("the end of a handle of an object that has none", reprStr StopSite.release, reprStr StopGroup.handles),
     ["ExitsWalkTheirType"]),
   (some ("the end of a handle of no object", reprStr StopSite.release, reprStr StopGroup.handles),
     ["StartsWalkTheirType"])]

#eval expectEq "the same programs without the fault"
  ([repeatsHandle false, resultRepeats false, walksEmptied false, startsForHandle false].map fun L =>
    ((OwnStops.stop L).map (·.1), missed L))
  (List.replicate 4 (none, []))

/-! ## Rows that depart from their node -/

/-- A row with each place it writes changed. -/
def movesWrites (g : Place → Place) : Row Pt → Row Pt
  | .read p k => .read p fun h => movesWrites g (k h)
  | .consume p k mark => .consume p (fun h => movesWrites g (k h)) mark
  | .write p v next => .write (g p) v (movesWrites g next)
  | .claim p up k => .claim p up fun h => movesWrites g (k h)
  | .outside why => .outside why
  | .finish c => .finish c

/-- A row with a read of `p` before its end. -/
def readsAtEnd (p : Place) : Row Pt → Row Pt
  | .read q k => .read q fun h => readsAtEnd p (k h)
  | .consume q k mark => .consume q (fun h => readsAtEnd p (k h)) mark
  | .write q v next => .write q v (readsAtEnd p next)
  | .claim q up k => .claim q up fun h => readsAtEnd p (k h)
  | .outside why => .outside why
  | .finish c => .read p fun _ => .finish c

def consumesFirst : Row Pt → Row Pt
  | .read p k => .consume p k
  | row => row

-- Another value, another field, an access past the node's last and another
-- kind are each refused though the row completes.
#eval expectEq "rows that depart" ([
    writesField (patchRow (fun p v => if p.path.isEmpty then v else .owned (u 7)) id),
    writesField (movesWrites fun p => if p.path.isEmpty then p else ⟨p.root, [1]⟩),
    writesField (readsAtEnd (Place.binding ([], 0) "p")),
    writesField consumesFirst].map verdict)
  (List.replicate 4 (none, false, true))

/-! ## Guards that depart from their statement -/

/-- `guardReading` with another test. -/
def guardTesting (test : ObjId → Test) : Lowered :=
  { guardReading "v" with patch := [((0, 1), patchRow (fun _ v => v) fun
      | .atomicBegin o _ next => .atomicBegin o { test := fun _ => test o } next
      | ctl => ctl)] }

-- A read past the statement's last, the state read without its binding, and
-- chapter 7's reason given by the test itself.
#eval expectEq "guards that depart" ([
    guardTesting fun o => .read (Place.binding ([], 0) "v") fun _ => .read ⟨.state o, []⟩ fun _ =>
      .read ⟨.state o, []⟩ fun _ => .result true,
    guardTesting fun o => .read ⟨.state o, []⟩ fun _ => .result true,
    guardTesting fun _ => .outside whyReturnRef].map verdict)
  [(none, true, false), (none, true, false), (some whyReturnRef, true, false)]

/-! ## The forms of a program -/

-- The node of a self-tail call goes nowhere and ends in its one scope exit:
-- one with a successor, one a backedge leaves, one with no scope exit and one
-- whose scope exit something follows are not formed.
#eval expectEq "the nodes of self-tail calls" ([
    [nd [.call 0 [] [] [] true, .scopeExit []] []],
    [nd [.call 0 [] [] [] true, .scopeExit []] [1], nd [] []],
    [nd [.call 0 [] [] [] true, .scopeExit []] [] (some 0)],
    [nd [.call 0 [] [] [] true] []],
    [nd [.call 0 [] [] [] true, .scopeExit [], .init "x" (.leaf (lit (u 1)))] []]].map fun nodes =>
      Body.edgesFormed ({ nodes } : Body T))
  [true, false, false, false, false]

/-- A range formation whose upper end is read from `hi`, initialized or not. -/
def rangeEnd (live : Bool) : OwnProgram T :=
  [{ locals := [("a", "Slots<u64>", .own), ("lo", "u64", .own), ("hi", "u64", .own), ("r", "Range<u64>", .ref)],
     syms := [(1, "lo"), (2, "hi")],
     nodes := [
       nd [.init "a" (.leaf (lit (full [u 1])))] [1],
       nd ([.init "lo" (.leaf (lit (u 0)))] ++ if live then [.init "hi" (.leaf (lit (u 1)))] else []) [2],
       nd [.formRange "r" (B "a") 1 2] [3],
       nd [retStatus 0] []] }]

#eval expectEq "a range's end" ([false, true].map fun live => programPlacesNamed cells (fun _ _ _ => true) (rangeEnd live))
  [false, true]
#eval expectEq "a place rooted at a parameter's target"
  (programPlacesNamed cells (fun _ _ _ => false)
    [({ params := [("p", "u64", .ref)], nodes := [nd [.read ⟨.refParam "p", []⟩] []] } : Body T)])
  false

/-! ## A subscript read through a reference

`f(move s, a[r^])`, where `r` refers to the content of a box. An offset is a
value of an integer binding (`Ev.offsets`), so `r^` is a read of its own and
its symbol names no binding. -/

/-- The events `use` on the element of `a` that symbol 0 selects, where `r`
refers to the content of `s` and symbol 0 is read as `syms` gives. -/
def subscriptThrough (syms : List (Sym × String)) (use : List (Ev T)) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("a", "Slots<u64>", .own), ("s", "Box<u64>", .own), ("j", "Box<u64>", .own), ("r", "u64", .ref),
          ("x", "u64", .own)],
        syms,
        nodes := [
          nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
          nd [.init "s" (.leaf (lit (boxed (u 0))))] [2],
          nd [.init "j" (.leaf (lit (boxed (u 0))))] [3],
          nd [.formRef "r" (at_ "s" [.field 0])] [4],
          nd use [5],
          nd [.scopeExit [["a", "s", "j", "r", "x"]]] [6],
          nd [retStatus 0] []] },
      { params := [("b", "Box<u64>", .own), ("n", "u64", .own)],
        results := ["unit"],
        nodes := [nd [.scopeExit [["b", "n"]]] [1], nd [retUnit] []] }] }

/-- The element, read as a value. -/
def offsetRead : Arg T := .own (bare (at_ "a" [.index "Slots<u64>" 0]))

/-- What chapter 7 says of a program, and whether its form names its places. -/
def judged (L : Lowered) : List String × Bool := (OwnCounter.rejectionsOf L, programPlacesNamed cells L.pr L.prog)

-- `let x = a[r^];`: `r^` is read before the element, which meets every premise.
#eval expectEq "a subscript read through a reference"
  (let L := subscriptThrough [] [.read (via "r"), .init "x" (.leaf (bare (at_ "a" [.index "Slots<u64>" 0])))]
   (judged L, missed L, (OwnStops.stop L).map (·.1)))
  (([], true), [], none)

-- A symbol read from `r` itself hides that the move of `s` ends `r`: the
-- analysis accepts it, as `r` is readable before the call and no operand
-- consumes it. The condition refuses it whatever the call moves, and accepts
-- a symbol of an owned binding.
#eval expectEq "a subscript whose symbol is a reference variable"
  (["s", "j"].map fun moved =>
    judged (subscriptThrough [(0, "r")] [.call 1 [.own (mv (B moved)), offsetRead] [] [] false]))
  [([], false), ([], false)]

-- The events have one place for `r^`, before the call, where it is still
-- valid, though the row moves `s` first. Read after the move, it is refused.
#eval expectEq "a reference read before and after the move that ends it"
  ([[.read (via "r"), .call 1 [.own (mv (B "s")), offsetRead] [] [] false],
    [.call 1 [.own (mv (B "s")), offsetRead] [] [] false, .read (via "r")]].map fun use =>
      judged (subscriptThrough [] use))
  [([], true), (["REF-2 at node 4"], true)]

/-! ## The preparation of a reference

The caller of an overlapped launch copies a reference variable a member uses
before any member starts [PAR-1]: a node of `Ev.prepareRef` events, whose row
reads each variable's own binding. The copy asks nothing of the reference
[REF-2], but a variable some way to the node does not bind may hold no value
to copy, so the analysis refuses it there (`preparationRejection`). -/

/-- A body with an owned `x` and `more` and a reference variable `r`. The
points `saving` hold `r` saved, as a reference to `x`. -/
def withReference (nodes : List (Node T)) (saving : List Nat := []) : Lowered :=
  { prog := [{ results := ["Status"],
               locals := [("x", "u64", .own), ("more", "bool", .own), ("r", "u64", .ref)], nodes }],
    saved := saving.map fun j => ((0, j), [("r", .ref (Place.binding ([], 0) "x"))]) }

/-- A body whose nodes prepare `r` after the nodes `before`, each of which
goes to the next. -/
def prepares (before : List (List (Ev T))) (owned : List String) : Lowered :=
  withReference ((before.zipIdx.map fun (evs, i) => nd evs [i + 1]) ++
    [nd [.prepareRef "r"] [before.length + 1], nd [.scopeExit [["r"] ++ owned]] [before.length + 2],
     nd [retStatus 0] []]) [before.length + 1]

/-- `r` is declared and nothing binds it before its preparation. -/
def preparesUnbound : Lowered := prepares [] []

/-- `r` refers to `x` before its preparation. -/
def preparesBound : Lowered :=
  prepares [[.init "x" (.leaf (lit (u 1)))], [.formRef "r" (B "x")]] ["x"]

/-- `r` refers to `x`, which leaves scope before the preparation: the
reference has ended, and its variable still holds it. -/
def preparesEnded : Lowered :=
  prepares [[.init "x" (.leaf (lit (u 1)))], [.formRef "r" (B "x")], [.scopeExit [["x"]]]] []

/-- `r` is bound on the true edge of a branch, and on the false edge where
`both`, and prepared where the edges join. The run takes the false edge. -/
def preparesJoined (both : Bool) : Lowered :=
  withReference [
    nd [.init "x" (.leaf (lit (u 1)))] [1],
    nd [.init "more" (.leaf (lit (bool false)))] [2],
    nd [.branch (B "more")] [3, 4],
    nd [.formRef "r" (B "x")] [5],
    nd (if both then [.formRef "r" (B "x")] else [.read (B "x")]) [5],
    nd [.prepareRef "r"] [6],
    nd [.scopeExit [["r", "more", "x"]]] [7],
    nd [retStatus 0] []]

/-- `r` is prepared at a loop's head, node 3, which the run reaches twice.
Where `entering`, the way into the loop binds it. The loop's body does `back`
on the way to the head. -/
def preparesAtHead (entering : Bool) (back : List (Ev T)) : Lowered :=
  withReference [
    nd [.init "x" (.leaf (lit (u 1)))] [1],
    nd [.init "more" (.leaf (lit (bool true)))] [2],
    nd (if entering then [.formRef "r" (B "x")] else [.read (B "x")]) [3],
    nd [.prepareRef "r"] [4],
    nd [.branch (B "more")] [5, 6],
    nd (.assign (B "more") (.leaf (lit (bool false))) :: back) [] (some 3),
    nd [.scopeExit [["r", "more", "x"]]] [7],
    nd [retStatus 0] []] [4]

/-- `r` leaves scope on the way back. -/
def endsBack : List (Ev T) := [.scopeExit [["r"]]]

/-- `r` is bound again on the way back. -/
def bindsBack : List (Ev T) := [.formRef "r" (B "x"), .scopeExit []]

/-- What `r` holds each time the run is to take the row of its preparation,
node `j`, with nothing of an earlier row left to do. -/
def heldAt (L : Lowered) (j : Nat) : List (Option Held) :=
  (machines L 60 (Machine.start L)).filterMap fun m =>
    (m.strand? []).bind fun st => st.frames.head?.bind fun f =>
      if st.pending.isEmpty && f.point == (0, j) then some (m.store.root? (.binding f.act "r")) else none

/-- `preparesBound` with the references its preparation is said to save, each
by its name and the binding it refers to. -/
def savesInstead (refs : List (String × String)) : Lowered :=
  { preparesBound with
    saved := [((0, 3), refs.map fun (x, target) => (x, Held.ref (Place.binding ([], 0) target)))] }

-- The unbound one is stuck at the copy and meets every premise but the
-- acceptance, which refuses it. A reference that has ended is still copied.
#eval expectEq "the preparation of a reference: its stop, the rejections and the other premises missed"
  ([preparesUnbound, preparesBound, preparesEnded].map fun L =>
    ((OwnStops.stop L).map (·.1), OwnCounter.rejectionsOf L, (missed L).filter (· != "accepted")))
  [(some noRead, ["REF-1 at node 0"], []), (none, [], []), (none, [], [])]

#eval expectEq "a reference one edge of a join does not bind, and one a loop's backedge does or does not deliver"
  ([preparesJoined false, preparesJoined true, preparesAtHead false bindsBack,
      preparesAtHead true endsBack].map fun L =>
    (OwnCounter.rejectionsOf L).filter (·.startsWith "REF-1"))
  [["REF-1 at node 5"], [], ["REF-1 at node 3"], ["REF-1 at node 3"]]

-- A reference bound before the loop, kept or bound again by the backedge, is
-- bound at the head: the analysis accepts both, and their runs prepare it
-- twice and meet every premise.
#eval expectEq "a reference bound before a loop and prepared at its head"
  (([[.scopeExit []], bindsBack] : List (List (Ev T))).map fun back =>
    let L := preparesAtHead true back
    ((OwnStops.stop L).map (·.1), OwnCounter.rejectionsOf L, missed L, (heldAt L 3).map (·.isSome)))
  (List.replicate 2 (none, [], [], [true, true]))

-- A preparing node whose row goes to a point that is no launch, or saves
-- no reference, another one, another name or more than its node prepares, misses
-- the premise on attempts and no other.
#eval expectEq "a preparation whose row does not save what its node prepares"
  (({ preparesBound with saved := [] } ::
      [[], [("r", "more")], [("more", "x")], [("r", "x"), ("r", "x")]].map savesInstead).map missed)
  (List.replicate 5 ["RowsAttemptTheirNode"])

#guard missed (savesInstead [("r", "x")]) == []

-- The reference that has ended is copied as it stands.
#eval expectEq "the preparation of a reference that has ended"
  (OwnCounter.validAt preparesEnded 0 2 "r", OwnCounter.validAt preparesEnded 0 3 "r",
    ((heldAt preparesEnded 3).map fun h => h.any (·.sel?.isSome)).eraseDups)
  (true, false, [true])

/-- A node that prepares a reference does nothing else (`preparationsAlone`). -/
def preparesBeside : Lowered :=
  withReference [
    nd [.init "x" (.leaf (lit (u 1)))] [1],
    nd [.formRef "r" (B "x"), .prepareRef "r"] [2],
    nd [.scopeExit [["r", "x"]]] [3],
    nd [retStatus 0] []]

#guard programFormed cells preparesBound.pr preparesBound.prog
#guard !programFormed cells preparesBeside.pr preparesBeside.prog

end OwnStopsTesting
