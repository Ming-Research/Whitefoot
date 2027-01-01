import Fixtures.FirstCaseExecution
import Whitefoot.FirstCaseProof.Joins
import Whitefoot.FirstCaseSchedules
import Whitefoot.MachineKey
import Whitefoot.ReadyArrivals
import Fixtures.Provisional
import Fixtures.SourceStates

/-!
# Probes of the first concurrent case

`Whitefoot/FirstCase.lean` states the first concurrent case,
`tests/programs/bound_context_block_end.wf`, of one code, `firstCaseCode`.
That its bytes derive its literal tree, that it is accepted, that the case
whose callee does not wait derives its tree and is refused, where its join
is, and its two schedules are kernel theorems (`Whitefoot/FirstCaseProbe.lean`,
`Whitefoot/FirstCaseProof/`, `Whitefoot/FirstCaseSchedules.lean`). These
guards check what no theorem states, by running the code on the machine: the
literal bytes are the lines'; the starting call's row starts a context at
`wait_until_set`'s entry with its argument and goes on to the atomic
statement; in one execution, the root context passes the atomic statement's
end, the join and the counted loop's update in that order, the execution
ends with status 0 after the events in their order, its stores holding 1 and
later 2 in the shared state, and that execution is the first schedule of
`FirstCaseReachable`, the started context beginning its atomic statement
while the state is 0, and not the second; a code that differs only in
joining before the root context's atomic statement stops with both contexts
waiting, and the scan of the kernel's join theorem finds its join there; the
arrivals `arrivalsOf` reads are the points each context passes
through, as the construct table's rows give them, with the entry store, the
edge each join took and the place of each root read by hand from the
machines; the execution as `Execution` lists it, newest first, read from its
start, has those arrivals, every point of them a ready strand's, and a
ready strand at a machine where it does not arrive, and a root that stands
for what the atomic statement's binder refers to is placed at the object's
state; and the code that reads each position off the tree has the rows of
the runner's memo-backed code. Three more programs show joins WAIT-3 places
elsewhere: two bound starting calls joined at the statement that names both;
a starting call in a value initializer's arm joined before the arm's
delivery; and the conformance case
`wait3-pos-join-before-the-using-statement`, whose join comes before the
conditional statement that names the binding in its block, which then exits
with 6, as the manifest states.
-/

namespace FirstCaseProbe

open Kernel

/-- The points at which a strand arrives in an execution, in order. -/
def arrivedPoints (ms : List (Machine SourcePt)) (s : StrandId) : List SourcePt :=
  ((arrivalSteps ms).filter (·.1.strand == s)).map (·.1.frame.point)

/-- Whether `want` occurs in `xs` in order. -/
def inOrder (xs want : List SourcePt) : Bool :=
  match want with
  | [] => true
  | w :: ws =>
    match xs.dropWhile (· != w) with
    | _ :: rest => inOrder rest ws
    | [] => false

/-- The binding of the root context's starting call, in its first
activation. -/
def pendingPlace : Place := Place.binding ([], 0) (binderName "pending" [1, 0, 1])

-- The literal bytes are the lines'.
#guard firstCaseBytes == linesBytes firstCaseLines

-- The row of the starting call reads the moved handle, then starts a
-- context at `wait_until_set`'s entry whose result goes to `pending`.
#guard match Code.rowAt firstCaseCode (sp "main" [1, 0, 1]) ([], 0) with
  | .consume _ k _ =>
    match k (.owned (.handle ([], 0))) with
    | .finish (.start entry args dest next _) =>
      entry == sp "wait_until_set" [0] && args.map (·.1) == ["cell"] && dest == some pendingPlace &&
        next == sp "main" [1, 0, 2]
    | _ => false
  | _ => false

-- In the execution, the root context arrives at the atomic statement's end
-- and edge, the join point of `pending`, the edge after the join and the
-- counted loop's update, in that order.
#guard inOrder (arrivedPoints firstMachines []) [sp "main" [1, 0, 2] 7, sp "main" [1, 0, 2] 8,
  sp "main" [1, 0, 1] 5, sp "main" [1, 0, 1] 6, sp "main" [1] 3]

-- The execution ends with status 0, and its trace holds the start, the root
-- context's atomic effect, the started context's, the end of one of its
-- handles, the join, the shared object's end of life and the end, in order.
#guard match Kernel.run firstCaseCode firstCaseEnv 2000 with
  | .ended h m => h == [.owned (exitStatusValue 0)] && eventsInOrder m.trace.toList firstCaseOrder
  | _ => false

-- The interpreter's own execution is the first schedule of
-- `FirstCaseReachable` and not the second: the root context begins its
-- atomic statement, the started context then begins its own while the state
-- holds 0 and waits there, and only then does the root context's statement
-- take effect. The two schedules themselves, and that each fails the other's
-- check, are kernel theorems of `Whitefoot/FirstCaseSchedules.lean`.
#guard (firstMachines.zip firstMachines.tail).any fun (m, m') => waitsAtZero? firstCaseEnv m m'
#guard !((firstMachines.zip firstMachines.tail).any fun (m, m') => beginsAtOne? m m')

-- The starter and child each own one handle. The child's unfinished
-- statement counts from its begin, even while its guard is false [EXEC-2].
#guard (childStepAfter waitsAtZeroSchedule).any fun (before, after) =>
  waitsAtZero? firstCaseEnv before after && (atAtomic after [0]).any fun o =>
    (before.obj? o).any (fun ob => ob.live && ob.handles == 2) &&
    (after.obj? o).any (fun ob => ob.live && ob.handles == 3) &&
    handlesHeld before o == 2 && handlesHeld after o == 3

-- The one object's handles over the whole execution [EXEC-2]: made by the
-- creation and the share, held by each statement from its begin to its
-- completion, the starter's completing first, then ended with the child's
-- `cell` and the starter's. The start has no object, and the join moves none.
#guard (firstMachines.filterMap fun m => (m.obj? ([], 0)).map (·.handles)).eraseReps == [1, 2, 3, 4, 3, 2, 1, 0]
#guard firstMachines.all fun m => (m.obj? ([], 0)).all fun ob => !ob.live || ob.handles == handlesHeld m ([], 0)

private def invertTest : Test → Test
  | .read p k => .read p fun v => invertTest (k v)
  | .result b => .result (!b)
  | .outside why => .outside why

private def invertGuard (h : Atomic) : Atomic :=
  { h with test := fun vs => invertTest (h.test vs) }

/-- The first schedule at zero and a copy differing only in the child's guard. -/
private def guardPair : Option (Machine SourcePt × Machine SourcePt) := do
  let (before, m) ← childStepAfter waitsAtZeroSchedule
  guard (waitsAtZero? firstCaseEnv before m)
  let st ← m.strand? [0]
  let .atomic o h seen next := st.mode | none
  return (m, m.setStrand { st with mode := .atomic o (invertGuard h) seen next })

-- With the same store and observations, inverting the guard lets the child step.
#guard guardPair.any fun (m, n) =>
  guardValue m [0] == some false && guardValue n [0] == some true &&
    (stepBy firstCaseCode firstCaseEnv m [0]).isNone &&
    (stepBy firstCaseCode firstCaseEnv n [0]).isSome

private def restore := Machine.fixUp (atomicHeaderAt firstCaseParams firstCaseSource) firstCaseWalk

-- The key deliberately identifies the two records. Only the restored
-- representatives can be used to decide which steps are possible.
#guard guardPair.any fun (m, n) =>
  m.sameKeyB m && m.sameKeyB n && guardValue (restore m) [0] == some false &&
    guardValue (restore n) [0] == some false &&
    (stepBy firstCaseCode firstCaseEnv (restore n) [0]).isNone &&
    !(m.sameKeyB { n with trace := #[] }) &&
    !(m.sameKeyB { n with endedByHost := true })

-- Restoring from the wrong code changes the reachable machine itself.
#guard guardPair.any fun (m, _) =>
  let wrong := m.fixUp (fun pt act => invertGuard (atomicHeaderAt firstCaseParams firstCaseSource pt act))
    firstCaseWalk
  guardValue m [0] == some false && guardValue wrong [0] == some true

-- A release walk matters both on the object and in the queue. Distinguish
-- the functions by their result on a handle, keeping its location fixed.
#guard guardPair.any fun (m, _) =>
  let o : ObjId := ([], 0)
  let p : Place := ⟨.state o, []⟩
  let sample := fun (w : Owned → List ObjId) => w (.handle o)
  let queued := fun (w : Owned → List ObjId) (q : Place) (id : ObjId) =>
    { m with walks := [(id, w)], strands := [{ id := [], frames := [], pending := [.release q w] }] }
  let values := fun (a : Machine SourcePt) =>
    match a.walk? o, a.strand? [] with
    | some w, some st =>
      match st.pending with
      | [.release _ r] => some (sample w, sample r)
      | _ => none
    | _, _ => none
  let a := queued Owned.handles p o
  let b := queued (fun _ => []) p o
  a.sameKeyB b && values b == some ([], []) && values (restore b) == some ([o], [o]) &&
    !(a.sameKeyB (queued Owned.handles p ([], 1))) &&
    !(a.sameKeyB (queued Owned.handles (Place.binding ([], 0) "cell") o))

-- Both walks can change, but the object order, each release position
-- and the receiver between the two releases must still match.
#guard guardPair.any fun (m, _) =>
  let a : ObjId := ([], 0)
  let b : ObjId := ([], 1)
  let p : Place := ⟨.state a, []⟩
  let q : Place := ⟨.state b, []⟩
  let build (w : Owned → List ObjId) (ids : List ObjId) (r s : Place) (recv : Option Place) :
      Machine SourcePt :=
    let pending : List Pending := [.release r w, .endOfLife a recv, .release s w, .drop ([], 0)]
    { m with walks := ids.map (fun o => (o, w)), strands := [{ id := [], frames := [], pending }] }
  let empty := fun (_ : Owned) => ([] : List ObjId)
  let x := build Owned.handles [a, b] p q (some q)
  let y := build empty [a, b] p q (some q)
  x.sameKeyB y && y.sameKeyB x &&
    !(x.sameKeyB (build empty [b, a] p q (some q))) &&
    !(x.sameKeyB (build empty [a] p q (some q))) &&
    !(x.sameKeyB (build empty [a, b] q p (some q))) &&
    !(x.sameKeyB (build empty [a, b] p p (some q))) &&
    !(x.sameKeyB (build empty [a, b] p q none))

-- Equal stores can still deliver different changes on the next return.
#guard guardPair.any fun (m, _) =>
  let waiting := fun (receiver : ActId) (len : Nat) =>
    { m with strands := [{ id := [], frames := [],
                           windows := [(receiver, [⟨pendingPlace, len, 0, 2⟩])] }] }
  let a := waiting ([], 0) 1
  a.sameKeyB (restore a) && !(a.sameKeyB (waiting ([], 1) 1)) &&
    !(a.sameKeyB (waiting ([], 0) 2))

-- A tail transfer's final drop and a waiting call's outcome are data.
#guard guardPair.any fun (m, _) =>
  let outstanding := fun (act : ActId) (v : Option Held) =>
    { m with strands := [{ id := [], frames := [], pending := [.drop act],
                           mode := .host 0 pendingPlace [] (sp "main" []) v }] }
  let a := outstanding ([], 0) none
  a.sameKeyB (restore a) && !(a.sameKeyB (outstanding ([], 1) none)) &&
    !(a.sameKeyB (outstanding ([], 0) (some (.owned .unit))))

-- There is no header location without a frame, and a join may carry a
-- combining function that the code's header and release walk cannot recover.
#guard guardPair.any fun (m, _) =>
  match m.strand? [0] with
  | none => false
  | some st =>
    let a := m.setStrand { st with frames := [] }
    let cell : Cell := { cell := pendingPlace, family := .op .unit (fun x _ => x) }
    let b := m.setStrand { st with mode := .joining [] [cell] (sp "main" []) }
    !(a.sameKeyB a) && !(b.sameKeyB b)

/-- Whether some machine of an execution has the state of the object the
started context's atomic statement names holding 1, a later one 2, and a
still later machine ends the execution: the values `FirstCaseProgress` reads
from the stores, as no event carries them. -/
def oneThenTwo (ms : List (Machine SourcePt)) : Bool :=
  match ms.findSome? (atAtomic · [0]) with
  | some o =>
    let idx := (List.range ms.length).zip ms
    idx.any fun (i, mi) => stateIs mi o 1 && idx.any fun (j, mj) =>
      decide (i < j) && stateIs mj o 2 && idx.any fun (n, mn) => decide (j < n) && mn.ended.isSome
  | none => false

-- The root context writes 1 and the started context then writes 2 before
-- the end; the same machines in reverse order do not.
#guard oneThenTwo firstMachines
#guard !oneThenTwo firstMachines.reverse

-- Every successful row execution joins only at pending's point, even
-- for an activation other than the one the scan reads.
example (pt : SourcePt) (act : ActId) (reach : StrandReach) (before after : Store)
    (acc events : List RowEvent) (control : Control SourcePt)
    (ran : execRow reach (Code.rowAt firstCaseCode pt act) before acc = .ok after events control) :
    match control with
    | .join _ => False
    | .joinOne _ _ => pt = { fn := "main", pos := [1, 0, 1], phase := 5 }
    | _ => True := by
  have covered := own_execRow_finishes reach (firstCase_rows_join_only pt act) ran
  cases control with
  | join _ => exact covered
  | joinOne _ _ => simpa only [firstCase_join_scan, List.mem_singleton] using covered
  | _ => trivial

/-- The first case's code with its join moved before the root context's
atomic statement: the statement's point joins `pending` and then goes on to
the statement's row, and the join point WAIT-3 places only goes on. -/
inductive EarlyJoin where
  | mk

instance : Code EarlyJoin SourcePt where
  entry _ := Code.entry firstCaseCode
  rowAt _ q act :=
    if q == sp "main" [1, 0, 2] then
      .finish (.joinOne (Place.binding act (binderName "pending" [1, 0, 1])) (sp "main" [1, 0, 2] 10))
    else if q == sp "main" [1, 0, 2] 10 then Code.rowAt firstCaseCode (sp "main" [1, 0, 2]) act
    else if q == sp "main" [1, 0, 1] 5 then .finish (.goto (sp "main" [1, 0, 1] 6))
    else Code.rowAt firstCaseCode q act

-- Joined before its write, the root context waits for the started context,
-- which waits at its guard: the execution does not end.
#guard match Kernel.run EarlyJoin.mk firstCaseEnv 2000 with
  | .stopped stops m =>
    m.ended.isNone && stops.any (fun (s, x) => s == [] && x == .waits (.join [0])) &&
      stops.any fun (s, x) => s == [0] && (match x with
        | .waits (.atomic _) => true
        | _ => false)
  | _ => false

-- The scan of `Whitefoot/FirstCaseProof/Joins.lean` finds the join where
-- this code makes it, before the atomic statement, and none at the join
-- point WAIT-3 places.
#guard joinPointsOf EarlyJoin.mk firstCaseSource == [sp "main" [1, 0, 2]]

/-- The points the root context of the first case passes through, from the
construct table's rows: its entry; the counted loop's preheader, header and
body; the atomic statement's begin, its block, its end and its edge; the
join and its edge; the update; the header, its exit; the return and the point
after the release of `cell`. -/
def mainPoints : List SourcePt :=
  [sp "main" [0], sp "main" [1], sp "main" [1] 2, sp "main" [1, 0, 0], sp "main" [1, 0, 1],
   sp "main" [1, 0, 2], sp "main" [1, 0, 2, 0, 0], sp "main" [1, 0, 2] 7, sp "main" [1, 0, 2] 8,
   sp "main" [1, 0, 1] 5, sp "main" [1, 0, 1] 6, sp "main" [1] 3, sp "main" [1] 2,
   sp "main" [1] (leavePhase 1), sp "main" [2], sp "main" [2] 4]

/-- The points the started context passes through: its entry, the atomic
statement, its block, its end and its edge, the return and the point after
the release of `cell`. -/
def childPoints : List SourcePt :=
  [sp "wait_until_set" [0], sp "wait_until_set" [0, 0, 0], sp "wait_until_set" [0] 7,
   sp "wait_until_set" [0] 8, sp "wait_until_set" [1], sp "wait_until_set" [1] 4]

-- The arrivals of the execution, from which `arrivalsOf` reads each
-- arrival's point and store, are the points each context passes through,
-- and a list with one of them dropped is not.
#guard arrivedPoints firstMachines [] == mainPoints
#guard arrivedPoints firstMachines [0] == childPoints
#guard arrivedPoints firstMachines [] != mainPoints.eraseIdx 3

/-- The counted loop's header as a join, named `header`. -/
def headerJoin (p : SourcePt) : Option String :=
  if p == sp "main" [1] 2 then some "header" else none

/-- The header's predecessors in a given order. -/
def headerPreds (order : List SourcePt) (p : SourcePt) : List SourcePt :=
  if p == sp "main" [1] 2 then order else []

/-- The header's predecessors as its edges come: the preheader, then the
update. -/
def preheaderThenUpdate : List SourcePt := [sp "main" [1], sp "main" [1] 3]

/-- What `arrivalsOf` reads of the first case's execution, its machines from
the start, under the fragment's state setting, whose history is `Unit`, with
no root standing for a reference's referent. -/
def firstArrivals (preds : SourcePt → List SourcePt) : List (SourcePt × ArrivalAt Fixture.sourceStateSetting) :=
  arrivalsOf Fixture.sourceStateSetting (fun _ => ()) { terminal := headerJoin } preds (fun _ => []) (fun _ => none) firstMachines

/-- Whether two stores hold the same roots and activations. -/
def sameStore (a b : Store) : Bool := a.roots == b.roots && a.acts == b.acts

-- The header's two arrivals took the edge from the preheader, then the one
-- from the update; with the predecessors listed the other way the indices
-- swap.
#guard ((firstArrivals (headerPreds preheaderThenUpdate)).filter (·.1 == sp "main" [1] 2)).map (·.2.took "header") ==
  [some 0, some 1]
#guard ((firstArrivals (headerPreds [sp "main" [1] 3, sp "main" [1]])).filter (·.1 == sp "main" [1] 2)).map
  (·.2.took "header") == [some 1, some 0]

-- Each arrival of the started context's activation has as its entry the
-- store of the machine where that context first exists, read from the
-- machines apart from `arrivalsOf`; at a later arrival the store differs
-- from it; and its root `cell` is the activation's binding.
#guard match firstMachines.find? (fun m => (m.strand? [0]).isSome) with
  | some m0 =>
    let child := (firstArrivals (headerPreds preheaderThenUpdate)).filter (·.1.fn == "wait_until_set")
    child.length == childPoints.length &&
      child.all (fun (_, a) => sameStore a.entry m0.store) &&
      child.any (fun (_, a) => !sameStore a.store a.entry) &&
      child.all fun (_, a) => a.place "cell" == some (Place.binding ([0], 0) "cell")
  | none => false

/-- The first case's machines as `Execution` lists them, newest first. -/
def newest : List (Machine SourcePt) := firstMachines.reverse

/-- The root of the state the started context's atomic statement opens, named
`state` here, with the statement's binder `value`, to which the statement's
row writes its reference. -/
def opensState (p : SourcePt) : List (String × String) :=
  if p == sp "wait_until_set" [0] then [("state", binderName "value" [0, 0])] else []

/-- What `arrivalsOf` reads of the execution as `Execution` lists it, read
from its start, under `referent`. -/
def orderedArrivals (referent : String → Option String) :
    List (SourcePt × ArrivalAt Fixture.sourceStateSetting) :=
  arrivalsOf Fixture.sourceStateSetting (fun _ => ()) { terminal := headerJoin } (headerPreds preheaderThenUpdate) opensState referent
    (fromStart newest)

/-- What `readyArrivals` reads of the execution as `Execution` lists it, read
from its start: each ready strand of each machine. -/
def orderedReady : List (SourcePt × ArrivalAt Fixture.sourceStateSetting) :=
  readyArrivals Fixture.sourceStateSetting (fun _ => ()) { terminal := headerJoin } (headerPreds preheaderThenUpdate)
    (fun _ => []) (fun _ => none) (fromStart newest)

-- Read from its start, the execution as `Execution` lists it has the
-- arrivals of both contexts, the root context's entry first; the header
-- took the edge from the preheader, then the one from the update; and each
-- root-context arrival has the start's store as its entry, each
-- started-context arrival the store where that context first exists, both
-- read from the machines in their run order apart from `arrivalsOf`.
#guard (orderedArrivals fun _ => none).length == mainPoints.length + childPoints.length &&
  (orderedArrivals fun _ => none).head?.map (·.1) == some (sp "main" [0])
#guard ((orderedArrivals fun _ => none).filter (·.1 == sp "main" [1] 2)).map (·.2.took "header") ==
  [some 0, some 1]
#guard match firstMachines.head?, firstMachines.find? (fun m => (m.strand? [0]).isSome) with
  | some start, some m0 =>
    (orderedArrivals fun _ => none).all fun (p, a) =>
      if p.fn == "main" then sameStore a.entry start.store else sameStore a.entry m0.store
  | _, _ => false

-- Each point either context arrives at is a ready strand's point at some
-- machine; and the started context is ready at more machines than it
-- arrives at, one of them a machine whose step was the root context's: the
-- reading is machine by machine.
#guard (mainPoints ++ childPoints).all fun p => orderedReady.any (·.1 == p)
#guard (orderedReady.filter (·.1.fn == "wait_until_set")).length > childPoints.length &&
  ((fromStart newest).zip (fromStart newest).tail).any fun (m, m') =>
    (m'.strand? []).map (·.steps) != (m.strand? []).map (·.steps) && (readyOf m').any (·.1 == [0])

/-- The root `state` stands for what the statement's binder `value` refers
to. -/
def stateReferent (r : String) : Option String :=
  if r == "state" then some (binderName "value" [0, 0]) else none

/-- Where the arrival at the started context's block entry places the root
`state` under `referent`, and what its store holds there. -/
def blockEntryState (referent : String → Option String) : Option (Place × Option Held) :=
  ((orderedArrivals referent).find? (·.1 == sp "wait_until_set" [0, 0, 0])).bind fun (_, a) =>
    (a.place "state").map fun q => (q, a.store.get? q)

-- At the started context's block entry, the state root is where the
-- statement's binder referred to as the block was entered, the state of the object the statement
-- names, which holds the 1 the root context wrote; read as the binding of
-- its name, as a root no reference stands for is, it holds nothing.
#guard match firstMachines.findSome? (atAtomic · [0]) with
  | some o =>
    blockEntryState stateReferent ==
      some (({ root := .state o, path := [] } : Place), some (Held.owned (.int 64 false 1)))
  | none => false
#guard blockEntryState (fun _ => none) == some (Place.binding ([0], 0) "state", (none : Option Held))

/-- The control a row ends with, by its constructor, and the point it goes
to. -/
def controlText : Control SourcePt → String
  | .goto n => s!"goto {reprStr n}"
  | .call e _ _ r => s!"call {reprStr e} {reprStr r}"
  | .ret _ => "ret"
  | .start e _ _ n _ => s!"start {reprStr e} {reprStr n}"
  | .join n => s!"join {reprStr n}"
  | .joinOne _ n => s!"joinOne {reprStr n}"
  | .overlap _ _ n => s!"overlap {reprStr n}"
  | .create _ _ _ _ n => s!"create {reprStr n}"
  | .share _ _ n => s!"share {reprStr n}"
  | .close _ _ n => s!"close {reprStr n}"
  | .scopeExit ends _ n => s!"scopeExit {reprStr ends} {reprStr n}"
  | .atomicBegin _ _ n => s!"atomicBegin {reprStr n}"
  | .atomicEnd n => s!"atomicEnd {reprStr n}"
  | .tail e _ _ => s!"tail {reprStr e}"
  | .host _ _ waits _ _ n => s!"host {waits} {reprStr n}"
  | .input _ n => s!"input {reprStr n}"
  | .endExecution _ _ _ _ => "endExecution"

/-- Whether two rows begin alike: the same first step on the same place, or
the same control to the same point. -/
def sameShape : Row SourcePt → Row SourcePt → Bool
  | .read p _, .read q _ => p == q
  | .consume p _ u, .consume q _ v => p == q && u == v
  | .write p _ _, .write q _ _ => p == q
  | .claim p _ _, .claim q _ _ => p == q
  | .outside a, .outside b => a == b
  | .finish c, .finish d => controlText c == controlText d
  | _, _ => false

-- The code that reads each position off the tree has the rows of the
-- runner's memo-backed code at every point of the first case.
#guard firstCaseSource.fns.all fun f => f.positions.all fun p => (List.range 10).all fun ph =>
  sameShape (Code.rowAt ({ source := firstCaseSource, params := firstCaseParams } : SourceCode) (sp f.name p ph) ([], 0))
    (Code.rowAt firstCaseCode (sp f.name p ph) ([], 0))

/-- The derivation tree of a program's text, read as a source. -/
def sourceOf (text : String) : Option Source :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ => some (readSource t)
  | _ => none

/-- Two starting calls bound in one block, both named by the statement after
them. -/
def twoStarts : String :=
  "fn give_back(x: u8) -> result: u8 pure waits {\n  return x;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
  "  let a = spawn give_back(x: 1_u8);\n  let b = spawn give_back(x: 2_u8);\n" ++
  "  let c = a +wrap b;\n  return std::process::exit_status(code: c);\n}\n"

-- Both start before the first join, both are joined at the statement that
-- names them, and each writes its binding: the status is 1 + 2.
#guard match sourceOf twoStarts with
  | some src =>
    match Kernel.run (Fixture.codeOf src) {} 2000 with
    | .ended h m =>
      Fixture.resultStatus h == some 3 &&
        eventsInOrder m.trace.toList [fun e => e.kind == .start [0], fun e => e.kind == .start [1],
          fun e => e.kind == .join [0], fun e => e.kind == .join [1]]
    | _ => false
  | none => false

/-- A starting call bound in a value initializer's arm, whose next statement
delivers. -/
def startInArm : String :=
  "fn give_back(x: u8) -> result: u8 pure waits {\n  return x;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
  "  let r = if 1_u8 == 1_u8 {\n    let a = spawn give_back(x: 4_u8);\n    give 5_u8;\n" ++
  "  } else {\n    give 6_u8;\n  }\n  return std::process::exit_status(code: r);\n}\n"

-- The delivery leaves the arm, so the join comes before it.
#guard match sourceOf startInArm with
  | some src =>
    let ms := picked (Fixture.codeOf src) {} 2000 (Machine.start (Fixture.codeOf src))
    (match ms.getLast? with
      | some m => m.ended.bind Fixture.resultStatus == some 5
      | none => false) &&
      inOrder (arrivedPoints ms []) [sp "main" [0, 0, 0] 5, sp "main" [0, 0, 0] 6, sp "main" [0, 0, 1]]
  | none => false

/-- The text of `tests/conformance/cases/wait3-pos-join-before-the-using-statement.wf`,
whose binding `weight` is named only inside the block of a later
conditional statement. -/
def joinBeforeUse : String :=
  "fn mark(flag: Shared<u8>) -> result: u8 pure waits {\n  atomic value = &flag {\n" ++
  "    set value^ = 1_u8;\n  }\n  return 5_u8;\n}\n\n" ++
  "fn observe(start: u8) -> result: u8 pure waits {\n" ++
  "  let flag = shared_new::<u8>(value: 0_u8);\n" ++
  "  let handle = shared_share::<u8>(shared: &flag);\n" ++
  "  let weight = spawn mark(flag: move handle);\n  let seen = start;\n" ++
  "  if seen == 0_u8 {\n    atomic value = &flag {\n      set seen = value^;\n    }\n" ++
  "    set seen = seen +wrap weight;\n  }\n  return seen;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
  "  let seen = observe(start: 0_u8);\n  return std::process::exit_status(code: seen);\n}\n"

/-- The first case's parameters, with the releases of `joinBeforeUse` in
place of the first case's: the return of `mark` releases its parameter
`flag`, and the return of `observe` releases its binding `flag`, both
handles of a `Shared<u8>`. Without them the started call would stop at its
return, its parameter still holding a handle [STOR-3]. -/
def joinBeforeUseParams : RowParams :=
  { firstCaseParams with
    release := fun pt act gone =>
      (gone.filter fun b =>
        (pt.fn == "mark" && b == "flag") || (pt.fn == "observe" && b == binderName "flag" [0])).map
        fun b => (Place.binding act b, firstCaseWalk) }

-- The join comes before the conditional statement, not at the use inside
-- it, so its atomic statement reads the 1 the started call wrote, and the
-- program exits with 1 + 5.
#guard match sourceOf joinBeforeUse with
  | some src =>
    let code : SourceCodeK := { source := src, params := joinBeforeUseParams }
    let ms := picked code {} 2000 (Machine.start code)
    (match ms.getLast? with
      | some m => m.ended.bind Fixture.resultStatus == some 6
      | none => false) &&
      inOrder (arrivedPoints ms []) [sp "observe" [2] 5, sp "observe" [2] 6, sp "observe" [4]]
  | none => false

/-- A program whose atomic statement's block leaves by `kind`: a `break` of
the loop around it, a delivery to the value initializer around it, or a
return. Each ends with 0 (`Fixtures/LeavingAtomic.lean`). -/
def leavingProgram (kind : String) : String :=
  let head := "fn main() -> status: std::process::ExitStatus pure waits {\n" ++
    "  let cell = shared_new::<u64>(value: 0_u64);\n"
  let block := fun (leave : String) => "atomic value = &cell {\n      set value^ = 1_u64;\n      " ++ leave ++ "\n    }\n"
  match kind with
  | "break" => head ++ "  loop {\n    " ++ block "break;" ++ "  }\n  return std::process::exit_status(code: 0_u8);\n}\n"
  | "give" => head ++ "  let code = if 1_u8 == 1_u8 {\n    " ++ block "give 0_u8;" ++
      "  } else {\n    give 1_u8;\n  }\n  return std::process::exit_status(code: code);\n}\n"
  | _ => head ++ "  " ++ block "return std::process::exit_status(code: 0_u8);" ++
      "  return std::process::exit_status(code: 1_u8);\n}\n"

/-! ## The host's termination

The host may terminate the first case at its first step, before any host
effect, with a status of its own [HOST-2]. The machine that step gives has
ended with the host's status 7 and takes no further step
(`endedTakesNoStep`), so `FirstCaseEnds`, `FirstCaseProgress` and the second
clause of `GuardedDivisionSafe` take `m.endedByHost = false`. -/

/-- An environment whose host terminates after no host effect, with status 7. -/
def hostEndsAtOnce : Env := { inputs := { termination := some (0, .owned (exitStatusValue 7)) } }

#guard (stepAt firstCaseCode hostEndsAtOnce.unordered (Machine.start firstCaseCode) .terminate).any fun m =>
  m.endedByHost && m.ended == some [(.owned (exitStatusValue 7))]

end FirstCaseProbe
