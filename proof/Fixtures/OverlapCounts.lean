import Fixtures.RaceParts
import Fixtures.DerivedSites
import Fixtures.OwnershipCases
import Fixtures.OverlapCase

/-!
# Counts and event order across a taken launch

The scripts use the interpreter's own steps. Each member reads the frozen
value through its handle, contributes to C and ends the handle. The starter
can keep a third handle across the reduction. Like a source call site, the
launch passes references and the members themselves take their arguments.
-/

namespace Probe.OverlapCounts

open Kernel Probe.Concurrency Probe.ConcurrencyPremises Probe.RaceParts

def x : StrandId := [0]
def y : StrandId := [1]
def target := v ([], 0) "C"
def frozenValue : Place := ⟨.frozen firstObject, []⟩

inductive Launch where
  | move | duplicate | omitCell
  deriving DecidableEq

def takeArgument (how : Launch) (amount : Int) (next : Pt) (a : ActId) : Row Pt :=
  .read (v a "r") fun r => match r with
    | .ref p _ =>
      let put := fun h => Row.write (v a "h") h (.write (v a "x") (.owned (u8 amount)) (.finish (.goto next)))
      if how == .duplicate then .read p put else .consume p put
    | _ => .outside "not a reference"

def script (keep nested : Bool) (how : Launch := .move) : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => if keep then
        .read (v a "a") (handleOf fun o => .finish (.share o (v a "k") (0, 3)))
      else .finish (.goto (0, 3)),
    fun a => .write (v a "C") (.owned (u8 5)) (.finish (.goto (0, 4))),
    fun a =>
      let member := fun name => [("r", Held.ref (v a name)), ("c", Held.ref (v a "C"))]
      .finish (.overlap [((1, 5), member "a"), ((1, 6), member "b")]
        (if how == .omitCell then [] else [{ cell := v a "C", family := .op (u8 0) addCodes }]) (0, 5)),
    fun a => .finish (.scopeExit [] (if keep then [(v a "k", Owned.handles)] else []) (0, 6)),
    fun a => exitWith (v a "C") ],
  [ fun a => .finish (.overlap [((2, 0), [("r", .ref (v a "h"))]), ((2, 1), [])] [] (1, 1)),
    fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 2))),
    fun a => accumulateBy addCodes a (1, 3),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []),
    takeArgument how 3 (1, if nested then 0 else 1),
    takeArgument .move 4 (1, 1) ],
  [ fun a => .read (v a "r") fun r => match r with
      | .ref p _ => .read p (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.ret []))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

def choice (order : List StrandId) : Env := { endOrder order with overlap := fun _ _ => true }

def launchTurns : List StrandId := List.replicate 5 []

def counted (m : Machine Pt) : Bool :=
  handlesCountedAt m && placesCounted m firstObject &&
    (m.obj? firstObject).all fun ob => !ob.live || ob.handles == (holders m firstObject).length

def ordered (s : Step Pt) : Bool :=
  handlesOrdered s && conflictsOrdered (fun _ => true) s && !races s.after.trace

def checked (s : Step Pt) : Bool := counted s.after && ordered s

def views : Sites :=
  let view := fun name => { accumulatorView with accesses :=
    [rd ["F"], { use := .consume, place := some [name] }] ++ accumulatorView.accesses }
  { view := fun o _ => if o == x then .run [{ accesses := [rd ["h"], rd ["F"]] }, { accesses := [] }]
      else .run [view "a", view "b"]
    place := fun o _ _ q => if q == ["F"] then some frozenValue
      else if o == x && q == ["h"] then some (v (x, 0) "h") else rootPlace q }

def fits (c : Script) (s : Step Pt) : Bool :=
  sitesAtChoice (choice [x, y]) (pathJudges (identities := ["add"])) views c s.before

/-- The member without a move leaves the old root holding a third handle.
With no copies, the second accumulation reads the first member's write. -/
def control (how : Launch) (turns : List StrandId) : Option (Bool × Bool × Bool) := do
  let c := script false false how
  let steps ← stepsAlong c (choice [x, y]) (launchTurns ++ turns)
  let last ← steps.getLast?
  let launch ← steps[4]?
  guard ((steps.dropLast.all checked) && !races last.before.trace)
  return (fits c launch, counted last.after, ordered last)

def contributions := [x, y, x, y, x, y]

#guard control .move contributions == some (true, true, true)
#guard control .duplicate [x] == some (true, false, true)
#guard control .omitCell contributions == some (false, true, false)

def accessBy (m : Machine Pt) (p : Place) (k : AccessKind) : List StrandId :=
  m.trace.toList.filterMap fun e => match e.kind with
    | .access a => if a.place == p && a.kind == k then some e.origin else none
    | _ => none

def liveCount (m : Machine Pt) (n : Nat) : Bool :=
  (m.obj? firstObject).any fun ob => ob.live && ob.handles == n && handlesHeld m firstObject == n

/-- Check the edge that actually fails rather than accepting any failure
of the conjunction in the control above. -/
def faults : Bool := Id.run do
  let env := choice [x, y]
  let some dup := stepsAlong (script false false .duplicate) env (launchTurns ++ [x]) | return false
  let some d := dup.getLast? | return false
  let some bad := stepsAlong (script false false .omitCell) env (launchTurns ++ contributions) | return false
  let some s := bad.getLast? | return false
  let t := s.after.trace
  return liveCount d.before 2 && (d.after.obj? firstObject).any (fun ob => ob.live && ob.handles == 2) &&
    handlesHeld d.after firstObject == 3 && !handlesCountedAt d.after &&
    handlesOrdered s && races t && !(everyPair t s.before.trace.size fun i j a b =>
      !(a.origin == x && b.origin == y && a.kind == .access { kind := .write, place := target } &&
        b.kind == .access { kind := .read, place := target } && conflict t i j && !hb t i j))

#guard faults

-- The missing cell disagrees with the very same permitted view.
#guard (views.view [] 0).permits (pathJudges (identities := ["add"]))

/-! A separate permission control. The sources differ only in the second
destination. Check the same acceptance fragment as OverlapCaseAccepted,
then run only the sites derived from the source under each choice. -/
def permissionCase (bytes : Bytes) (tree : Tree) : Option (Bool × Bool × Bool) := do
  let .derived parsed _ := judgeRecord .source bytes | none
  guard (parsed == tree && (giveFailures tree).isEmpty)
  let src := readSource tree
  guard (sourceRejections overlapCaseParams src firstCaseTyping).isEmpty
  let (same, granted) ← OverlapCaseProbe.writePair src
  let c := siteCodeOf { source := src, params := overlapCaseParams }
  let calls := c.sites.any fun s => s.fn == "main" && s.first == [2] && s.count == 2
  for take in [false, true] do
    let env : Env := { overlap := fun _ _ => take }
    let .ended _ m := runFrom c env 40 (Machine.start c) | none
    guard (!races m.trace && m.members.any (·.2.taken) == take)
    guard (m.store.get? overlapCaseLeft == some (.owned (.int 64 false (if same then 5 else 3))))
    guard (m.store.get? overlapCaseRight == some (.owned (.int 64 false (if same then 0 else 5))))
  return (same, granted, calls)

#guard permissionCase overlapCaseBytes overlapCaseTree == some (false, true, true)
#guard permissionCase sameBindingBytes (.node "program" (CTree.toTreeList sameBindingItems)) ==
  some (true, true, true)

def localChecks (c : Script) (env : Env) (s : Step Pt) : Bool :=
  sitesAtChoice env (pathJudges (identities := ["add"])) views c s.before &&
    rowsStayLocalAt c env s.before && firstFrameChecks views c s.before &&
    copyNamesAt c s.before && coveredInB views s.after

/-- Look at the last end, death and cleanup separately. The live-object
count alone says nothing once the object is dead. -/
def lifetime (steps : List (Step Pt)) (ends reads : List StrandId) : Bool := Id.run do
  let some last := steps.getLast? | return false
  let some owner := ends.getLast? | return false
  let m := last.after
  let events := m.trace.toList
  let enders := events.filterMap fun e => if e.kind == .handleEnd firstObject then some e.origin else none
  let deaths := events.filterMap fun e => if e.kind == .endOfLife firstObject false then some e.origin else none
  return enders == ends && deaths == [owner] && accessBy m frozenValue .read == reads &&
    accessBy m frozenValue .consume == [owner] && (m.store.get? frozenValue).isNone &&
    steps.any (fun s => liveCount s.before 1 && liveCount s.after 0 &&
      s.after.trace.back?.any (fun e => e.origin == owner && e.kind == .handleEnd firstObject)) &&
    steps.any (fun s => liveCount s.before 0 && (s.after.obj? firstObject).any (fun ob => !ob.live) &&
      s.after.trace.back?.any (fun e => e.origin == owner && e.kind == .endOfLife firstObject false) &&
      s.after.store.get? frozenValue == some (.owned (u8 7)))

def joined (s : Step Pt) (keep : Bool) : Bool :=
  let left := copyPlace (x, 0) 0
  let right := copyPlace (y, 0) 0
  let before := s.before.store
  let after := s.after.store
  before.get? target == some (.owned (u8 5)) && before.get? left == some (.owned (u8 3)) &&
    before.get? right == some (.owned (u8 4)) && after.get? target == some (.owned (u8 12)) &&
    (after.get? left).isNone && (after.get? right).isNone &&
    accessBy s.after target .write == [[], []] && s.after.members.any (·.2.taken) &&
    (if keep then liveCount s.before 1 && liveCount s.after 1
     else (s.before.obj? firstObject).any fun ob => !ob.live)

def taken (keep nested : Bool) (first last : StrandId) : Bool := Id.run do
  let c := script keep nested
  let ends := [first, last] ++ (if keep then [[]] else [])
  let env := choice ends
  let inner := if nested then [x, [0, 0], [0, 1], x] else []
  let ready := launchTurns ++ [x, y] ++ inner ++ [x, y, x, y, x, y, first, last, first] ++
    (if keep then [] else [last, last]) ++ [last]
  let turns := ready ++ [[]] ++ (if keep then [[], [], [], []] else [[]]) ++ [[]]
  let some steps := stepsAlong c env turns | return false
  let some launch := steps[4]? | return false
  let some join := steps[ready.length]? | return false
  let some finish := steps.getLast? | return false
  return launch.before.members.isEmpty && launch.after.members.map (·.2.taken) == [true, true] &&
    liveCount launch.after (if keep then 3 else 2) && steps.all checked &&
    steps.all (localChecks c env) && joined join keep &&
    lifetime steps ends (if nested then [[0, 0], x, y] else [x, y]) &&
    finish.after.ended == some (status 12)

#guard taken false false x y
#guard taken false false y x
#guard taken true false x y
#guard taken true true x y

-- The release order is input. Scheduling Y first cannot change that input.
#guard (stepsAlong (script false false) (choice [x, y])
  (launchTurns ++ contributions ++ [x, y, y])).isNone

def serial : Bool := Id.run do
  let c := script true false
  let env := endOrder [x, y, []]
  let some steps := stepsAlong c env (List.replicate 22 []) | return false
  let some finish := steps.getLast? | return false
  return steps.all checked && finish.after.members.map (·.2.taken) == [false, false] &&
    lifetime steps [x, y, []] [x, y] && finish.after.ended == some (status 12)

#guard serial

/-! The two suspect operations in isolation under the ownership and
source-site judgments. These do not give the scripts a source reading. -/

open OwnFixture in
def transferRules (move : Bool) : List String :=
  let low : Lowered := { prog := [{
    locals := [("a", "Frozen<u64>", .own), ("b", "Frozen<u64>", .own)]
    nodes := [
      nd [.share "a" (.leaf (lit (u 7))) "u64"] [1],
      nd [.init "b" (.leaf ((if move then mv else bare) (B "a")))] [2],
      nd [.scopeExit [["a", "b"]]] [3],
      nd [retStatus 0] []] }] }
  (checkOwnership cells low.pr low.prog).map (·.rule)

#guard (transferRules true).isEmpty
#guard (transferRules false).head? == some "OWN-16"

open DerivedSites in
#guard cellsOfSites (mainOf ["  let s = 5_u64;", "  set s = s +wrap 3_u64;", "  set s = s +wrap 4_u64;"]) ==
  [([1], [cell "s" 0 "+wrap u64"])]

end Probe.OverlapCounts
