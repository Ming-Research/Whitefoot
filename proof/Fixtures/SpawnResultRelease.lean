import Fixtures.FirstCaseCorners
import Fixtures.OwnershipCases
import Whitefoot.Realize
import Whitefoot.Summaries
import Whitefoot.TypeProof.Storage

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

private def resultTypesAt (_ : SourcePt) (callee : SourceFn) : Option (List Ty) :=
  match callee.name with
  | "new_handle" => some [sharedByte]
  | "give_back" => some [byte]
  | _ => none

private def typedParams (bindings : List (String × String) := []) : Params :=
  (releasing bindings).withResultTypes (L3.actualCells (Inventory.of []) (fun _ => none)) resultTypesAt

private def relevant (o : Option (Outcome SourcePt)) : List (StrandId × EvKind) :=
  (traceOf o).filterMap fun e =>
    match e.kind with
    | .create _ | .handleEnd _ | .endOfLife _ _ | .free _ | .join _ => some (e.strand, e.kind)
    | .access a =>
      match a.place.root with
      | .state o => if e.kind == stateRelease o then some (e.strand, e.kind) else none
      | _ => none
    | _ => none

private def check (name text : String) (resultType : Ty) (params : Params)
    (expected : List (StrandId × EvKind)) : List String :=
  let drops := decideDrop (Inventory.of []) [] resultType
  let typing : SourceTyping := { viewTyping with resultDrops := fun _ => drops }
  let o := runText text params
  let events := relevant o
  problem (rulesOf text typing == some []) s!"{name}: expected the source to pass the views" ++
    problem (endsWith o 0) s!"{name}: {shown o}" ++
    problem (events == expected) s!"{name}: expected the ordered lifecycle and join events"

private def waitsDuringCleanup (text : String) (params : Params) (obj : ObjId) : Bool :=
  match codeFor text params with
  | none => false
  | some c =>
    let machines := picked c {} 100 (Machine.start c)
    let waitsAfter (kind : EvKind) (isOwed : Pending → Bool) := machines.any fun m =>
      match m.trace.toList.getLast?, m.strand? [0], stepStrand c {} m [] with
      | some e, some child, .stop (.waits (.join [0])) =>
        e.strand == [0] && e.kind == kind && child.frames.isEmpty &&
          (child.pending.head?).any isOwed
      | _, _, _ => false
    waitsAfter (.handleEnd obj) (fun
      | .endOfLife o none => o == obj
      | _ => false) &&
    waitsAfter (.endOfLife obj false) (fun
      | .release p _ => p == statePlace obj
      | _ => false)

#eval expectNone "WAIT-3 result release" <|
  let obj : ObjId := ([0], 0)
  let discarded := program (giveBackLines ++ [""] ++ handleFn) "spawn new_handle();"
  check "discarded Shared" discarded sharedByte typedParams
    [([0], .create obj), ([0], .handleEnd obj), ([0], .endOfLife obj false),
     ([0], stateRelease obj), ([], .join [0])] ++
  problem (waitsDuringCleanup discarded typedParams obj)
    "discarded Shared: the starter must wait for both pending stages of object cleanup" ++
  check "bound Shared" (program handleFn "let received = spawn new_handle();") sharedByte
    (typedParams [("main", binderName "received" [0])])
    [([0], .create obj), ([], .join [0]), ([], .handleEnd obj), ([], .endOfLife obj false),
     ([], stateRelease obj)] ++
  check "discarded u8" (program (giveBackLines ++ [""] ++ handleFn) "spawn give_back(x: 5_u8);") byte typedParams
    [([], .join [0])]

open OwnFixture in
/-- The existing ring fixture's rotated slots, returned by a started call. -/
private def discardedRing : Lowered :=
  let ring := ((ringRelease false).low.prog[0]?).getD { nodes := [] }
  let child : Body T := {
    ring with
    result := some "Ring<Shared>"
    nodes := ring.nodes.take 4 ++ [nd [.ret (some (.leaf (mv (B "r")))) none] []]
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
  controlMatches ctx 0 discardedRing.prog (fun p : Pt => some p) (fun _ => 0)
    {} events {} ([], 0) (.start (1, 0) [] none (0, 1) walk)

#guard ringStartMatches (some (releaseWalk OwnFixture.cells "Ring<Shared>"))
#guard !(ringStartMatches none)

/-- The ownership realization cannot substitute physical order for the
callee's derived release order. -/
example : ¬ StartWalkAgrees OwnFixture.cells discardedRing.prog
    (fun p : OwnFixture.Pt => some p) (.start (1, 0) [] none (0, 1) (some Owned.handles)) := by
  intro h
  have walk := Option.some.inj (h 1 rfl)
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
  · obtain ⟨_, _, _, _, eq, walk⟩ := started
    cases eq
    rw [results] at walk
    have value := congrFun (Option.some.inj walk) (Owned.handle ([0], 0))
    change ([] : List ObjId) = [([0], 0)] at value
    cases value

end SpawnResultRelease
