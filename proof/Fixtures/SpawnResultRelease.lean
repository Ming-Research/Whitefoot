import Fixtures.Examples
import Fixtures.FirstCaseCorners
import Fixtures.LoweringWalks
import Fixtures.OwnershipCases
import Whitefoot.Realize
import Whitefoot.Summaries
import Whitefoot.TypeProof.Storage
import Whitefoot.Interface.Constructs

/-! WAIT-3 releases a whole-statement start's result in the child before
the starter joins it. A bound result instead reaches the starter's binding. -/

namespace SpawnResultRelease

open Kernel FirstCaseCorners

private def handleFn : List String := [
  "fn new_handle() -> result: Shared<u8> pure waits {",
  "  let handle = shared_new::<u8>(value: 5_u8);",
  "  return move handle;",
  "}",
  ""]

private def program (callee : List String) (start : String) : String := textOf (callee ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  " ++ start,
  "  return std::process::exit_status(code: 0_u8);",
  "}"])

private def statePlace (o : ObjId) : Place := ⟨.state o, []⟩

private def stateRelease (o : ObjId) : EvKind := .access { kind := .consume, place := statePlace o }

private def byte : Ty := .int 8 false

private def sharedByte : Ty := Ty.prelude "Shared" [byte]

private def typeCells : TypeCells Ty := L3.actualCells (Inventory.of []) (fun _ => none)

private def resultTypesAt (_ : SourcePt) (callee : SourceFn) : Option (List Ty) :=
  match callee.name with
  | "new_handle" => some [sharedByte]
  | "give_back" => some [byte]
  | "new_pair" => some [sharedByte, byte]
  | _ => none

private def typedParams (bindings : List (String × String) := []) : RowParams :=
  (releasing bindings).withResultTypes typeCells resultTypesAt

private def relevant (trace : List Event) : List (StrandId × EvKind) :=
  trace.filterMap fun e =>
    match e.kind with
    | .create _ | .handleEnd _ | .endOfLife _ _ | .free _ | .join _ => some (e.strand, e.kind)
    | .access a =>
      match a.place.root with
      | .state o => if e.kind == stateRelease o then some (e.strand, e.kind) else none
      | _ => none
    | _ => none

private def check (name text : String) (resultTypes : List Ty) (params : RowParams)
    (expected : List (StrandId × EvKind)) : List String :=
  let drops := resultTypes.all (decideDrop (Inventory.of []) [])
  let typing : SourceTyping := { viewTyping with resultDrops := fun _ => drops }
  let o := runText text params
  let events := relevant (traceOf o)
  problem (rulesOf text typing == some []) s!"{name}: expected the source to pass the views" ++
    problem (endsWith o 0) s!"{name}: {shown o}" ++
    problem (events == expected) s!"{name}: expected the ordered lifecycle and join events"

private def waitsDuringCleanup (text : String) (params : RowParams) (obj : ObjId) : Bool :=
  match codeFor text params with
  | none => false
  | some c =>
    let machines := picked c {} 100 (Machine.start c)
    let waitsAfter (kind : EvKind) (isOwed : List Pending → Bool) := machines.any fun m =>
      match m.trace.toList.getLast?, m.strand? [0], stepStrand c {} m [] with
      | some e, some child, .stop (.waits (.join [0])) =>
        e.strand == [0] && e.kind == kind && child.frames.isEmpty &&
          isOwed child.pending
      | _, _, _ => false
    waitsAfter (.handleEnd obj) (fun
      | .endOfLife o none :: _ => o == obj
      | _ => false) &&
    waitsAfter (.endOfLife obj false) (fun
      | .release p _ :: _ => p == statePlace obj
      | _ => false) &&
    waitsAfter (stateRelease obj) (fun
      | [.drop act] => act == (obj.1, 0)
      | _ => false)

#eval expectNone "WAIT-3 result release" <|
  let obj : ObjId := ([0], 0)
  let discarded := program (giveBackLines ++ [""] ++ handleFn) "spawn new_handle();"
  check "discarded Shared" discarded [sharedByte] typedParams
    [([0], .create obj), ([0], .handleEnd obj), ([0], .endOfLife obj false),
     ([0], stateRelease obj), ([], .join [0])] ++
  problem (waitsDuringCleanup discarded typedParams obj)
    "discarded Shared: the starter must wait through object cleanup and the activation drop" ++
  check "bound Shared" (program handleFn "let received = spawn new_handle();") [sharedByte]
    (typedParams [("main", binderName "received" [0])])
    [([0], .create obj), ([], .join [0]), ([], .handleEnd obj), ([], .endOfLife obj false),
     ([], stateRelease obj)] ++
  check "discarded u8" (program (giveBackLines ++ [""] ++ handleFn) "spawn give_back(x: 5_u8);") [byte] typedParams
    [([], .join [0])]

private def pairTypes : List Ty := [sharedByte, byte]

private def discardedPair : String := program [
  "fn new_pair() -> (handle: Shared<u8>, number: u8) pure waits {",
  "  let fresh = shared_new::<u8>(value: 5_u8);",
  "  return move fresh, 7_u8;",
  "}",
  ""] "spawn new_pair();"

private def pairEvents : List (StrandId × EvKind) :=
  let obj : ObjId := ([0], 0)
  [([0], .create obj), ([0], .handleEnd obj), ([0], .endOfLife obj false),
   ([0], stateRelease obj), ([], .join [0])]

private def returnOrdinals (values : List Held) : Row Probe.Pt :=
  match ownedValues values with
  | some results => .finish (.ret results)
  | none => .outside whyReturnRef

/-- A start at the end of a nested block leaves the starter's local scope
before the next statement, while its join belongs to the function exit
[STOR-3, WAIT-3]. -/
private def startAtBlockEnd (call : String) : String := textOf (handleFn ++ giveBackLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  if 0_u8 == 0_u8 {",
  "    let cell = shared_new::<u8>(value: 1_u8);",
  s!"    spawn {call};",
  "  }",
  "  let after = 0_u8;",
  "  return std::process::exit_status(code: after);",
  "}"])

private def checkBlockEnd (call : String) (hasHandle : Bool) : List String :=
  let name := binderName "cell" [0, 0, 0]
  let cell := Place.binding ([], 0) name
  let after := Place.binding ([], 0) (binderName "after" [1])
  let localObj : ObjId := ([], 0)
  let childObj : ObjId := ([0], 0)
  let expected : List EvKind := [.scopeEnd [cell.root], .access { kind := .consume, place := cell },
    .handleEnd localObj, .endOfLife localObj false, stateRelease localObj,
    .access { kind := .write, place := after }, .join [0]]
  let o := runText (startAtBlockEnd call) (typedParams [("main", name)])
  let trace := traceOf o
  let root := (trace.filter fun e => e.strand == [] && expected.contains e.kind).map (·.kind)
  let child := (relevant trace).filterMap fun (s, e) => if s == [0] then some e else none
  let childExpected : List EvKind := if hasHandle then
    [.create childObj, .handleEnd childObj, .endOfLife childObj false, stateRelease childObj] else []
  problem (endsWith o 0) s!"{call}: {shown o}" ++
    problem (root == expected) s!"{call}: expected the starter's scope cleanup before its next statement and join" ++
    problem (child == childExpected) s!"{call}: unexpected child cleanup"

#eval expectNone "WAIT-3 block-end start and scope exit" <|
  checkBlockEnd "give_back(x: 5_u8)" false ++ checkBlockEnd "new_handle()" true

/-- After a self-tail transfer the replacement activation returns an outer
handle. The state of that object is the sole handle to another object
[FN-10, WAIT-3, EXEC-2]. -/
private def tailResult : Probe.Script := ⟨[
  [fun _ => .finish (.start (1, 0) [("phase", .owned (Probe.u8 0))] none (0, 1)
      (some (releaseWalk typeCells (Ty.prelude "Shared" [sharedByte])))),
   fun _ => .finish (.join (0, 2)),
   fun _ => .finish (.ret [Probe.statusOwned 0])],
  [fun act => .read (Probe.v act "phase") fun
      | .owned (.int _ _ 0) => .finish (.tail (1, 0) [("phase", .owned (Probe.u8 1))] [])
      | _ => .finish (.goto (1, 1)),
   fun act => .finish (.create .shared (releaseWalk typeCells byte) (Probe.u8 5) (Probe.v act "inner") (1, 2)),
   fun act => .consume (Probe.v act "inner") fun
      | .owned v => .finish (.create .shared (releaseWalk typeCells sharedByte) v (Probe.v act "outer") (1, 3))
      | _ => .outside whyReturnRef,
   fun act => .consume (Probe.v act "outer") fun result => returnOrdinals [result]]]⟩

#eval expectNone "WAIT-3 result release after self-tail transfer" <|
  let first : ActId := ([0], 0)
  let replacement : ActId := ([0], 1)
  let inner : ObjId := ([0], 0)
  let outer : ObjId := ([0], 1)
  let machines := picked tailResult {} 100 (Machine.start tailResult)
  let waitsOnInnerState := machines.any fun m =>
    match m.trace.toList.getLast?, m.strand? [0], stepStrand tailResult {} m [] with
    | some e, some st, .stop (.waits (.join [0])) =>
      e.strand == [0] && e.kind == .endOfLife inner false && st.frames.isEmpty &&
        !m.store.acts.contains first && m.store.acts.contains replacement &&
        (match st.pending with
        | .release p _ :: [.drop act] => p == statePlace inner && act == replacement
        | _ => false)
    | _, _, _ => false
  match Kernel.run tailResult {} 100 with
  | .ended status m =>
    problem (status == [Probe.status 0]) "expected status 0" ++
    problem (relevant m.trace.toList ==
      [([0], .create inner), ([0], .create outer), ([0], .handleEnd outer),
       ([0], .endOfLife outer false), ([0], stateRelease outer), ([0], .handleEnd inner),
       ([0], .endOfLife inner false), ([0], stateRelease inner), ([], .join [0])])
      "expected ordered nested cleanup before the join" ++
    problem waitsOnInnerState "the starter must wait while the inner state release is pending" ++
    problem (!m.store.acts.contains replacement) "the replacement activation must be retired"
  | .stopped stops _ => [s!"stopped with {reprStr stops}"]
  | .outOfFuel _ => ["ran out of steps"]

/-- Return separate values in ordinal order as `ReturnsHeld` does. With
two handles, return them in reverse creation order. -/
private def ordinalResults (twoHandles : Bool) : Probe.Script := ⟨[
  [fun _ =>
      let types := if twoHandles then [sharedByte, byte, sharedByte] else pairTypes
      .finish (.start (1, 0) [] none (0, 1) (some (resultListWalk typeCells types))),
    fun _ => .finish (.join (0, 2)),
    fun _ => .finish (.ret [Probe.statusOwned 0])],
  [fun act => .finish (.create .shared (releaseWalk typeCells byte) (Probe.u8 5) (Probe.v act "first") (1, 1)),
    fun act =>
      if twoHandles then
        .finish (.create .shared (releaseWalk typeCells byte) (Probe.u8 6) (Probe.v act "second") (1, 2))
      else .finish (.goto (1, 2)),
    fun act => .consume (Probe.v act "first") fun first =>
      if twoHandles then
        .consume (Probe.v act "second") fun second => returnOrdinals [second, .owned (Probe.u8 7), first]
      else returnOrdinals [first, .owned (Probe.u8 7)]] ]⟩

private def checkOrdinals (twoHandles : Bool) (expected : List (StrandId × EvKind)) : List String :=
  let name := if twoHandles then "three returned ordinals" else "two returned ordinals"
  match Kernel.run (ordinalResults twoHandles) {} 100 with
  | .ended status m =>
    problem (status == [Probe.status 0]) s!"{name}: expected status 0" ++
      problem (relevant m.trace.toList == expected) s!"{name}: expected ordered cleanup before the join"
  | .stopped stops _ => [s!"{name}: stopped with {reprStr stops}"]
  | .outOfFuel _ => [s!"{name}: ran out of steps"]

#eval expectNone "WAIT-3 discarded result ordinals" <|
  let first : ObjId := ([0], 0)
  let second : ObjId := ([0], 1)
  check "source result pair" discardedPair pairTypes typedParams pairEvents ++
    checkOrdinals false pairEvents ++
    checkOrdinals true
      [([0], .create first), ([0], .create second), ([0], .handleEnd second), ([0], .handleEnd first),
       ([0], .endOfLife second false), ([0], stateRelease second),
       ([0], .endOfLife first false), ([0], stateRelease first), ([], .join [0])]

/- A context a whole statement started releases its result, in a binding of
its first activation, and ends that activation at its own completion, before
the starter's join; EXEC-2 ends it at the join. No frame of the context is
left and no reference reaches the activation, a started context holding only
the values moved or copied into it [WAIT-3], so nothing reads its bindings
between the two points: the join takes the context's result, not a binding,
and this is the only way the execution differs from the sentence. -/
#eval expectNone "WAIT-3 a context's first activation before its join" <|
  [false, true].flatMap fun twoHandles =>
    let name := if twoHandles then "three returned ordinals" else "two returned ordinals"
    let machines := picked (ordinalResults twoHandles) {} 100 (Machine.start (ordinalResults twoHandles))
    let before := machines.filter fun m => !(m.trace.toList.any fun e => e.kind == .join [0])
    let gone := before.any fun m =>
      (m.strand? [0]).any (fun st => st.completed && st.frames.isEmpty && st.pending.isEmpty) &&
        !m.store.acts.contains ([0], 0)
    let kept := before.any fun m => (m.strand? [0]).any (fun st => !st.completed) && m.store.acts.contains ([0], 0)
    problem gone s!"{name}: expected the first activation gone before the join" ++
      problem kept s!"{name}: expected the first activation while the context runs"

open OwnFixture in
/-- The existing ring fixture's rotated slots, returned by a started call. -/
private def discardedRing : Lowered :=
  let ring := ((ringRelease false).low.prog[0]?).getD { nodes := [] }
  let child : Body T := {
    ring with
    results := ["Ring<Shared>"]
    nodes := ring.nodes.take 4 ++ [nd [.ret [.leaf (mv (B "r"))] none] []]
  }
  { prog := [
      { nodes := [nd [.start 1 [] none] [1], nd [.join] [2], nd [retStatus 0] []] },
      child] }

#eval expectNone "WAIT-3 discarded ring release order" <|
  match Kernel.run discardedRing {} 100 with
  | .ended _ m =>
    let order := m.trace.toList.filterMap fun e =>
      match e.kind with
      | .handleEnd o => some (e.strand, some o)
      | .join [0] => some (e.strand, none)
      | _ => none
    problem (order == [([0], some ([0], 1)), ([0], some ([0], 0)), ([], none)])
      s!"expected the child to end the ring's handles in logical order before joining, got {reprStr order}"
  | .stopped stops _ => [s!"stopped with {reprStr stops}"]
  | .outOfFuel _ => ["ran out of steps"]

open OwnFixture in
private def ringStartMatches (walk : Option (Owned → List ObjId)) : Bool :=
  let body := discardedRing.prog[0]?.getD { nodes := [] }
  let ctx := ctxAt cells (fun _ _ => false) body 0
  let events : List (Ev T) := [.start 1 [] none]
  controlMatches ctx 0 discardedRing.prog { node := fun p : Pt => some p } (fun _ => 0)
    {} events {} ([], 0) (.start (1, 0) [] none (0, 1) walk)

#guard ringStartMatches (some (releaseWalk OwnFixture.cells "Ring<Shared>"))
#guard !(ringStartMatches none)

/-- The ring's start meets the local release contract for its actual
lowered row. -/
example : RowFinishes (StartWalkAgrees OwnFixture.cells discardedRing.prog { node := fun p : OwnFixture.Pt => some p })
    (Code.rowAt discardedRing (0, 0) ([], 0)) :=
  (OwnFixture.lowering_walkAt discardedRing rfl (0, 0) ([], 0)).mono fun _ walks => walks.2

open OwnFixture in
/-- The entry starts a child that returns its one handle to no binding. With
`empty`, the start carries a walk that visits nothing. -/
private def discardedHandle (empty : Bool) : Lowered :=
  { prog := [
      { nodes := [nd [.start 1 [] none] [1], nd [.join] [2], nd [retStatus 0] []] },
      { locals := [("h", "Shared", .own)], results := ["Shared"],
        nodes := [nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
          nd [.ret [.leaf (mv (B "h"))] none] []] }]
    patch := if empty then [((0, 0), patchRow (fun _ h => h) fun
      | .start entry args dest next _ => .start entry args dest next (some fun _ => [])
      | ctl => ctl)] else [] }

open OwnFixture in
/-- The end, the findings, whether the terminal clause holds, and the handles
of the child's object given, ended and left in a state. -/
private def discardedReport (empty : Bool) : Option Nat × List Finding × Bool × Nat × Nat × Nat :=
  let r := checkRun (discardedHandle empty)
  let o : ObjId := ([0], 0)
  (r.exit, r.findings, r.releasedOnce, handlesGiven r.machine.trace o, handlesEnded r.machine.trace o,
    (stateHandles r.machine.store).count o)

/- `controlMatches` accepts a start with either walk, no result being there to
compare them at. The empty one loses the handle, which no state holds. -/
#eval OwnFixture.expectEq "a discarded result under its type's walk" (discardedReport false) (some 0, [], true, 1, 1, 0)
#eval OwnFixture.expectEq "a discarded result under an empty walk" (discardedReport true)
  (some 0, [("StartsWalkTheirType", "function 1 node 1")], false, 1, 0, 0)

/-- Reuse the handle result type at a supplied entry with no source node.
The next phase has the same function and instance, but cannot start a child. -/
private def suppliedStart : NodeMap Nat OwnFixture.T where
  node _ := none
  supplied
    | 0 => some ⟨1, 0, true, none⟩
    | 1 => some ⟨1, 0, false, none⟩
    | _ => none

example : StartWalkAgrees OwnFixture.cells (discardedHandle false).prog suppliedStart
    (.start 0 [] none 2 (some (releaseWalk OwnFixture.cells "Shared"))) :=
  ⟨1, rfl, rfl⟩

example : StartWalkAgrees OwnFixture.cells (discardedHandle false).prog suppliedStart
    (.start 0 [] (some (Place.binding ([], 0) "h")) 2 none) :=
  ⟨1, rfl, rfl⟩

#guard ({ suppliedStart with node := fun _ => some (1, 0) }).entryFunction 0 == none

example : ¬ StartWalkAgrees OwnFixture.cells (discardedHandle true).prog suppliedStart
    (.start 0 [] none 2 (some fun _ => [])) := by
  rintro ⟨fn, entry, walk⟩
  change some 1 = some fn at entry
  obtain rfl := Option.some.inj entry
  have value := congrFun (Option.some.inj walk) (Owned.handle ([0], 0))
  change ([] : List ObjId) = [([0], 0)] at value
  cases value

example : ¬ StartWalkAgrees OwnFixture.cells (discardedHandle false).prog suppliedStart
    (.start 1 [] none 2 (some (releaseWalk OwnFixture.cells "Shared"))) := by
  rintro ⟨fn, entry, _⟩
  change none = some fn at entry
  cases entry

example : ¬ StartWalkAgrees OwnFixture.cells (discardedHandle false).prog suppliedStart
    (.start 3 [] (some (Place.binding ([], 0) "h")) 2 none) := by
  rintro ⟨fn, entry, _⟩
  change none = some fn at entry
  cases entry

/-- The premise refuses the empty walk. -/
example : ¬ StartWalkAgrees OwnFixture.cells (discardedHandle true).prog
    (fun p : OwnFixture.Pt => some p) (.start (1, 0) [] none (0, 1) (some fun _ => [])) := by
  rintro ⟨fn, entry, walk⟩
  change some 1 = some fn at entry
  obtain rfl := Option.some.inj entry
  have value := congrFun (Option.some.inj walk) (Owned.handle ([0], 0))
  change ([] : List ObjId) = [([0], 0)] at value
  cases value

/-- The ownership realization cannot substitute physical order for the
callee's derived release order. -/
example : ¬ StartWalkAgrees OwnFixture.cells discardedRing.prog
    { node := fun p : OwnFixture.Pt => some p } (.start (1, 0) [] none (0, 1) (some Owned.handles)) := by
  rintro ⟨fn, entry, agrees⟩
  change some 1 = some fn at entry
  obtain rfl := Option.some.inj entry
  have walk := Option.some.inj agrees
  let slots := Owned.agg false 0 (Parts.ofList [some (.handle ([0], 0)), some (.handle ([0], 1))])
  let ring := Owned.agg false 0 (Parts.ofList ([
    OwnFixture.u 2, OwnFixture.u 2, OwnFixture.u 1, slots].map some))
  have value := congrFun walk ring
  change [([0], 0), ([0], 1)] = [([0], 1), ([0], 0)] at value
  cases value

/-- A source-call realization cannot supply an empty walk for a returned
shared handle. -/
example {P K : Type} (r : Realization Ty P) (callee : Fn Ty K) (site : CallSite) (entry next : P)
    (results : callee.boundary.results = [sharedByte]) :
    ¬ sourceCallEnds r callee site (.start entry [] none next (some fun _ => [])) := by
  rintro ⟨_, _, _, ordinary | started⟩
  · obtain ⟨_, _, _, impossible, _⟩ := ordinary
    cases impossible
  · obtain ⟨_, _, _, _, eq, _, walk⟩ := started
    cases eq
    rw [results] at walk
    have value := congrFun (Option.some.inj walk) (Owned.handle ([0], 0))
    change ([] : List ObjId) = [([0], 0)] at value
    cases value

end SpawnResultRelease
