import Whitefoot.RowCover
import Whitefoot.CallProof.ClosedStates
import Whitefoot.CallProof.OtherAccesses
import Whitefoot.CallProof.RowCovered
import Whitefoot.CallProof.RowOutside
import Fixtures.ArgumentRuns

/-!
# What an activation reaches of what it was passed, over programs [EFF-2, EFF-5]

`Fixtures.ArgumentRuns` gives programs with code that runs them and lists every
execution. Here each access of each execution is put to `RowCoveredFromStart`
and `NodesCoverAccesses`, or to `OtherAccesses`, and each premise of the first
two is evaluated beside them. A program whose code keeps to its rows meets the
three and the premises, with accesses that they speak of (`Case.counts`). One
whose code does not fails a statement and names the premise that refuses it.

`CrossingSlotsTouched` compares the store of every access with every earlier one
its activation had a frame in. It is evaluated of the first of those, in which
the activation began, of the one in which the activation first ran a row, and of
the one in which it ran the node.
-/

namespace ArgumentRuns

open Kernel
open Probe (Pt v statusOwned)
open Probe.Calls (Clause ent)
open OwnFixture (T cells u storage strct natOf expectEq expectNone)
open ViewsFixture (refP valP bnd fnName own par rd wr litArg callTo tailTo)

/-! ## The accesses of an execution -/

/-- An access an execution makes (`MadeAt`). -/
structure Made where
  turn : Nat
  index : Nat
  strand : StrandId
  actor : ActId
  access : Access

/-- An execution with what the checks read of it. -/
structure Run where
  steps : List Taken
  machines : List (Machine Pt)
  begun : List Beginning
  made : List Made

def Run.of (h : List Taken) : Run where
  steps := h
  machines := ArgumentRuns.machines h
  begun := beginnings h
  made := h.zipIdx.flatMap fun (t, k) =>
    (stepAccesses t.before t.after).zipIdx.filterMap fun ((s, a), n) =>
      ((t.before.strand? s).bind Strand.actor).map fun x => ⟨k, n, s, x, a⟩

/-- The activations begun from `A` in the execution. -/
def Run.under (h : Run) (A : ActId) : List ActId := begunFrom h.begun h.steps.length A

/-- `FirstRuns`: the turn at which the begun activation first runs a row. -/
def Run.first (h : Run) (b : Beginning) : Option Nat :=
  (List.range h.machines.length).find? fun e => decide (b.index ≤ e) &&
    (h.machines[e]?).any fun m => (running m).any (·.2.act == b.act)

def precedes (x y : Made) : Bool := decide (x.turn < y.turn) || x.turn == y.turn && decide (x.index < y.index)

/-- `Touched`. -/
def Run.touched (h : Run) (e t n : Nat) (q : Place) : Bool :=
  h.made.any fun x => decide (e ≤ x.turn) && (decide (x.turn < t) || x.turn == t && decide (x.index < n)) &&
    x.access.writes && x.access.place.covers q

/-- The running frames of each turn at a node of the program, with the turn. -/
def Run.atNodes (h : Run) (x : Case) :
    List (Nat × Machine Pt × Strand Pt × Frame Pt × String × Nat × Fn T Clause × BodyView T) :=
  h.machines.zipIdx.flatMap fun (m, q) => (running m).filterMap fun (st, fr) =>
    (x.nodeAt fr.point).map fun (fn, i, f, b) => (q, m, st, fr, fn, i, f, b)

/-- The stores before the accesses of each step (`StoreAt`). -/
def Run.stores (h : Run) (x : Case) : List (Nat × Nat × Store) :=
  h.steps.zipIdx.flatMap fun (t, k) => (k, 0, t.before.store) ::
    match t.frame? with
    | some (st, fr) => (List.range (stepAccesses t.before t.after).length).filterMap fun n =>
        if n == 0 then none else (rowStoreBefore x.rows t.before st fr n).map fun S => (k, n, S)
    | none => []

/-! ## The places an activation was passed -/

/-- `OpensState` in some store of a frame's row, over the machines up to a turn
(`OpenedUnder`): the objects that activations begun from `A` opened. -/
def Run.opened (h : Run) (x : Case) (A : ActId) (t : Nat) : List ObjId :=
  let under := h.under A
  (h.machines.take (t + 1)).flatMap fun m => m.strands.flatMap fun y => y.frames.flatMap fun f =>
    if !under.contains f.act then [] else
      match x.site f.point with
      | none => []
      | some (fn, i) =>
        let stores := m.store :: (List.range 8).filterMap (rowStoreBefore x.rows m y f)
        stores.flatMap fun S => (x.states fn i).openedNames.filterMap fun a => match S.root? (.binding f.act a) with
          | some (.ref ⟨.state o, []⟩ _) => some o
          | _ => none

/-- `CreatedUnder`. -/
def Run.created (h : Run) (A : ActId) (t : Nat) : List ObjId :=
  (h.steps.take (t + 1)).flatMap fun s => (stepEvents s.before s.after).filterMap fun e => match e.kind with
    | .create o => if (((s.before.strand? e.strand).bind Strand.actor).any (h.under A).contains) then some o else none
    | _ => none

def copyRoot : Root → Bool
  | .binding _ n => (List.range 4).any fun i => n == copyName i
  | _ => false

/-- `PassedTo`. -/
def Run.passed (h : Run) (x : Case) (A : ActId) (t : Nat) (q : Place) : Bool :=
  !copyRoot q.root && match q.root with
  | .binding d _ => !(h.under A).contains d
  | .state o => !(h.opened x A t).contains o && !(h.created A t).contains o
  | _ => false

/-- `EndedWhole`. -/
def endedWhole (m : Machine Pt) (q : Place) : Bool :=
  q.path.isEmpty && match q.root with
  | .state o | .frozen o | .word o => (m.obj? o).any (·.handles == 0)
  | _ => false

/-- `OwnRelease`. -/
def ownRelease (m : Machine Pt) (s : StrandId) (a : Access) : Bool :=
  a.kind == .consume && endedWhole m a.place && (m.strand? s).any fun st => !st.pending.isEmpty

def Run.released (h : Run) (y : Made) : Bool :=
  (h.machines[y.turn]?).any fun m => ownRelease m y.strand y.access

/-- `JoinReduces`: the places of the cells that a strand's join combines. -/
def reducedPlaces (m : Machine Pt) (st : Strand Pt) : List Place := match st.pending, st.mode with
  | [], .joining ids cs _ => (joinedParts m.store (ids.map (·, 0)) 0 cs).map fun c => st.reached c.cell
  | _, _ => []

def Run.reduces (h : Run) (y : Made) : Bool :=
  (h.machines[y.turn]?).any fun m => (m.strand? y.strand).any fun st => (reducedPlaces m st).contains y.access.place

def Case.supplies (x : Case) (h : Run) (A : ActId) : Bool :=
  h.machines.any fun m => m.strands.any fun y => y.frames.any fun f => f.act == A && (x.real.supplied f.point).isSome

/-- The accesses `RowCoveredFromStart` speaks of: those
an activation of a function with a body, or one begun from it, makes at a place
the activation was passed. -/
def Case.passedAccesses (x : Case) (h : Run) : List (Beginning × Made) :=
  h.begun.flatMap fun b => if x.supplies h b.act then [] else
    (h.made.filter fun y => (h.under b.act).contains y.actor && !h.released y &&
      h.passed x b.act y.turn y.access.place).map (b, ·)

/-! ## The statements -/

/-- `OverlapAt.CoversDuring`. -/
def coversDuring (o : OverlapAt T) (S : Store) (act : ActId) (write : Bool) (a : CodePath) (d : Place) : Bool :=
  (List.range (a.steps.length + 1)).all fun n => (o.reached write (a.upTo n)).any fun l =>
    (l.duringCall.select o.tc values S act (fun _ => none)).any fun s => (s.accessed write).any (·.covers d)

/-- `InResult`. -/
def inResult (b : Beginning) (d : Place) : Bool :=
  b.after.strands.any fun y => y.frames.any fun f => f.act == b.act && f.dests.any fun q => (y.reached q).covers d

/-- `RowCovers`. -/
def Case.rowCovers (x : Case) (h : Run) (t : Nat) (A : ActId) (S : Store) (write : Bool) (d : Place) : Bool :=
  (h.atNodes x).any fun (q, _, _, fr, fn, i, f, _) => decide (q ≤ t) && fr.act == A &&
    f.boundary.row.any fun e => (!write || e.cat == .writes) &&
      coversDuring (x.states fn i) S A write ⟨.refParam e.root, e.steps⟩ d

/-- `RowCoveredFromStart` of one access. -/
def Case.covered (x : Case) (h : Run) (b : Beginning) (y : Made) : Bool :=
  inResult b y.access.place || (h.first b).any fun e => decide (e ≤ y.turn) &&
    (h.machines[e]?).any fun m => x.rowCovers h y.turn b.act m.store y.access.writes y.access.place

/-- `RunsFor`: the activation `A`, the members of the runs it launched, and those
that self-tail transfers put in its place. -/
def Case.runsFor (x : Case) (h : Run) (A : ActId) : List ActId :=
  h.begun.foldl (fun xs b => if xs.contains b.frame.act &&
    (x.nodeAt b.frame.point).any (fun (_, k, _, gb) => match gb.node k with
      | .call .. => false
      | _ => true) then b.act :: xs else xs) [A]

/-- `RunsWithin`: `A` and the members launched from it at nodes that are no call. -/
def Case.runsWithin (x : Case) (h : Run) (A : ActId) : List ActId :=
  h.begun.foldl (fun xs b => if xs.contains b.frame.act &&
    (x.nodeAt b.frame.point).any (fun (_, k, _, gb) => (gb.node k).callSite?.isNone) then b.act :: xs else xs) [A]

/-- `NodesCoverAccesses` of one access. It says nothing of what a join combines
where the joining activation runs the function's own nodes. -/
def Case.nodeCovers (x : Case) (h : Run) (b : Beginning) (y : Made) : Bool :=
  let d := y.access.place
  let write := y.access.writes
  let runs := (h.machines[y.turn]?).any fun m => (running m).any (·.1.id == y.strand)
  inResult b d || h.reduces y && (x.runsFor h b.act).contains y.actor ||
  (h.atNodes x).any fun (q, m, _, fr, fn, i, _, body) => decide (q ≤ y.turn) &&
      (q == y.turn || (y.actor == fr.act && !runs) ||
        h.begun.any fun b' => b'.index == q + 1 && b'.frame.act == fr.act && (h.under b'.act).contains y.actor) &&
      (nodeContributes x.prog body i).any fun a => (match a.path.root with
          | .refParam _ => true
          | _ => false) && (!write || a.write) &&
        (m :: (h.machines[y.turn]?).toList.filter fun m' => y.actor == fr.act && (m'.strand? y.strand).any fun st =>
            match st.mode with
            | .atomic .. => true
            | _ => false).any fun n =>
          (x.runsFor h b.act).any fun home => (x.runsWithin h home).contains fr.act &&
            coversDuring (x.states fn i) n.store home write (a.path.upTo (anchorSteps a.path.steps).length) d

/-- The class of `OtherPlace` an access is in, by name. -/
def Case.otherClass (x : Case) (h : Run) (A : ActId) (y : Made) : Option String :=
  let q := y.access.place
  let created := fun (o : ObjId) => (h.created A y.turn).contains o
  if (h.machines[y.turn]?).any fun m => ownRelease m y.strand y.access then some "released" else
  if copyRoot q.root then some "copy" else
  match q.root with
  | .binding d _ => if (h.under A).contains d then some "own" else none
  | .state o => if (h.opened x A y.turn).contains o then some "opened" else if created o then some "created" else none
  | .constant _ => if y.access.writes then none else some "constant"
  | .frozen o => if created o then some "created" else if y.access.writes then none else some "frozen"
  | .word o => if created o then some "created" else some "word"

/-- The accesses `OtherAccesses` speaks of, of every activation, each with its
class. -/
def Case.others (x : Case) (h : Run) : List (Option String) :=
  (h.machines.flatMap actsOf).eraseDups.flatMap fun A =>
    (h.made.filter fun y => (h.under A).contains y.actor && !h.passed x A y.turn y.access.place).map (x.otherClass h A)

/-! ## The premises -/

def paramRoot : SRoot → Bool
  | .refParam _ => true
  | _ => false

/-- `NodeReaches`. -/
def Case.nodeReaches (x : Case) (m : Machine Pt) (fr : Frame Pt) (S : Store) (fn : String) (i : Nat) (b : BodyView T)
    (write : Bool) (d : Place) : Bool :=
  decide (i < b.nodes.length) && (nodeContributes x.prog b i).any fun a => paramRoot a.path.root && (!write || a.write) &&
    (List.range ((anchorSteps a.path.steps).length + 1)).all fun n =>
      (x.real.reachedAt m S fr fn i write (a.path.upTo n)).any (·.covers d)

/-- `PassedIn`. -/
def passedIn (binders : List String) (S : Store) (act : ActId) (q : Place) : Bool :=
  match q.root with
  | .binding a _ => a != act
  | .state o => !binders.any fun x => match S.root? (.binding act x) with
      | some (.ref ⟨.state o', []⟩ _) => o == o'
      | _ => false
  | _ => false

/-- `RowReachedByNodeAt` at each turn. -/
def Case.rowsReached (x : Case) (h : Run) : Bool :=
  (h.atNodes x).all fun (_, m, st, fr, fn, i, _, b) =>
    match execRow st.reach (Code.rowAt x.rows fr.point fr.act) m.store [] with
    | .ok _ evs _ => (RowEvent.accesses evs).zipIdx.all fun (a, n) => match rowStoreBefore x.rows m st fr n with
        | some now => !passedIn (x.states fn i).openedNames now fr.act a.place || copyRoot a.place.root ||
            x.nodeReaches m fr now fn i b a.writes a.place
        | none => false
    | .stuck _ => true

/-- `GuardReadsReachedAt` at each turn. -/
def Case.guardsReached (x : Case) (h : Run) : Bool :=
  h.steps.zipIdx.all fun (t, k) => match t.src with
    | .strand s => (t.before.strand? s).all fun st => match st.pending, st.mode, st.frames with
      | [], .atomic o header seen _, fr :: _ =>
        match evalTest (header.held o) (header.test (seen.map (·.1))) t.before.store [] with
        | .ok (true, reads) => reads.all fun a =>
            !(x.site fr.point).all (fun (fn, i) => passedIn (x.states fn i).openedNames t.before.store fr.act a.place) ||
              (h.atNodes x).any fun (q, m, st₀, g, fn, i, _, b) => decide (q ≤ k) && st₀.id == s && g.act == fr.act &&
                g.point == fr.point && x.nodeReaches m fr t.before.store fn i b false a.place
        | _ => true
      | _, _, _ => true
    | _ => true

/-- `SuppliedKeepsRow`. -/
def Case.suppliedKeeps (x : Case) (h : Run) : Bool :=
  h.begun.all fun b => !x.supplies h b.act || (x.nodeAt b.frame.point).all fun (gn, k, _, gb) =>
    h.made.all fun y => y.actor != b.act || !h.passed x b.act y.turn y.access.place || h.released y ||
      inResult b y.access.place || (nodeContributes x.prog gb k).any fun a =>
        (!y.access.writes || a.write) &&
          (!h.passed x b.frame.act y.turn y.access.place || paramRoot a.path.root) &&
          coversDuring (x.states gn k) (rootStore b.before.store b.after.store b.frame.act a.path) b.frame.act
            y.access.writes a.path y.access.place

/-- An activation that a launch gave inputs and no parameters, so no function
(`FunctionAt`). -/
def Run.wraps (h : Run) (A : ActId) : Bool := h.begun.any fun b =>
  let names := fun (pre : String) => b.after.store.roots.any fun (root, _) => match root with
    | .binding d n => d == A && pre.isPrefixOf n
    | _ => false
  b.act == A && names "%arg." && !names (entryName "")

/-- `JoinCoveredByRowAt` at each turn. -/
def Case.joinsCovered (x : Case) (h : Run) : Bool :=
  h.machines.zipIdx.all fun (m, t) => m.strands.all fun st => st.actor.all fun act =>
    (reducedPlaces m st).all fun d => (h.begun.map (·.act)).all fun home =>
      !(x.runsWithin h home).contains act || h.wraps home || x.supplies h home || !h.passed x home t d ||
        x.rowCovers h t home m.store true d

/-- `ControlsNameOwnAt` at each turn. -/
def Case.controlsOwn (x : Case) (h : Run) : Bool :=
  (h.machines.all fun m => (running m).all fun (st, fr) => (controlOf x.rows m st fr).all fun ctl =>
    ctl.ownPlaces.all fun q => match (st.reached q).root with
      | .binding .. | .state _ => true
      | _ => false) &&
  (h.atNodes x).all fun (_, m, st, fr, fn, i, _, _) => (controlOf x.rows m st fr).all fun ctl =>
    ctl.ownPlaces.all fun q => copyRoot (st.reached q).root ||
      !passedIn (x.states fn i).openedNames m.store fr.act (st.reached q)

/-- The paths a frame names at a node (`NamedPath`), resolved. -/
def Case.named (x : Case) (fn : String) (i : Nat) (f : Fn T Clause) (b : BodyView T) : List (RPlace T) :=
  (f.boundary.row.map (fun e => (⟨.refParam e.root, e.steps⟩ : CodePath)) ++
    ((nodeContributes x.prog b i).map (·.path)).flatMap fun a => if paramRoot a.root then
      (List.range (a.steps.length + 1)).map a.upTo else []).filterMap fun a =>
      match (x.states fn i).resolve a with
      | some (.path p) => some p
      | _ => none

/-- `PartsEndPaths`. -/
def Case.partsEnd (x : Case) : Bool :=
  x.prog.all fun f => f.body.all fun b => (List.range b.nodes.length).all fun i =>
    (x.named f.name i f b).all fun p => p.steps.dropLast.all fun
      | .part .. => false
      | _ => true

/-- `StorageAlike`. -/
def alike (E S : Store) (touched : Place → Bool) (q : Place) (step : StepR T) : Bool :=
  (match step.baseTy?, descriptor S q with
    | some t, some (len, head, cap) => match descriptor E q with
      | some (len', head', cap') => head == head' && cap == cap' && (offsets (min len len') (max len len')).all fun o =>
          touched (q.below (Layout.slotPath ((cells.subscript t).slot head cap o)))
      | none => false
    | _, _ => true) &&
  match S.get? q, E.get? q with
    | some (.owned (.agg ..)), some (.owned (.agg ..)) => true
    | some (.owned (.agg ..)), _ => false
    | _, _ => true

/-- `CrossingSlotsTouched`. -/
def Case.crossings (x : Case) (h : Run) : Bool :=
  let stores := h.stores x
  (h.atNodes x).all fun (q, m, _, fr, fn, i, f, b) =>
    let began := h.begun.find? (·.act == fr.act)
    let earlier := [(began.map (·.index)).getD 0, (began.bind h.first).getD 0, q].eraseDups
    let paths := (x.named fn i f b).eraseDups
    stores.all fun (t, n, S) => paths.all fun p =>
      let R := rootStore m.store S fr.act ⟨p.root, []⟩
      (List.range p.steps.length).all fun k => match p.steps[k]?, concretize cells values R fr.act (p.take k) with
        | some step, some (.one w) => (earlier.filter (· ≤ t)).all fun e => h.touched e t n w ||
            (h.machines[e]?).any fun E => alike E.store R (h.touched e t n) w step
        | _, _ => true

/-- `WrittenArgumentsStoredAt` at each call. -/
def Case.argumentsStored (x : Case) (h : Run) : Bool :=
  h.begun.all fun b => (x.nodeAt b.frame.point).all fun (gn, k, _, gb) => match (gb.node k).callSite? with
    | none => true
    | some site => (boundaryOf x.prog site.callee).all fun callee => callee.row.all fun e => e.cat != .writes ||
        match callee.argument site.args e.root with
        | some (.ref paths) => paths.all fun a => ((x.states gn k).resolve a).all fun l =>
            l.targetStored cells values (b.before.store.recall b.after.store b.frame.act) b.frame.act (fun _ => none)
        | _ => true

/-- `RefersTo` of a running frame's activation: a parameter of its function
refers to storage of the root. -/
def Case.refersTo (x : Case) (m : Machine Pt) (fr : Frame Pt) (R : Root) : Bool :=
  (x.nodeAt fr.point).any fun (_, _, f, _) => f.boundary.refParams.any fun p =>
    match rootSel m.store fr.act (.refParam p) with
    | some (.one q) => q.root == R
    | some (.elems b _) => b.root == R
    | none => false

/-- `RowUntouchedFromOutside`. -/
def Case.untouched (x : Case) (h : Run) : Bool :=
  h.begun.all fun b =>
    let under := h.under b.act
    (h.first b).all fun e => (h.machines[e]?).all fun m =>
      ((running m).filter (·.2.act == b.act)).all fun (_, fr) =>
        (h.made.filter fun y => under.contains y.actor && h.passed x b.act y.turn y.access.place && !h.released y &&
          x.refersTo m fr y.access.place.root).all
          fun y => h.made.all fun z => !(decide (e ≤ z.turn) && precedes z y && z.access.writes &&
            z.access.place.covers y.access.place) || under.contains z.actor && !h.released z

/-- What an execution does not meet of the statements, and of the premises. -/
def Case.fails (x : Case) (steps : List Taken) : List String :=
  let h := Run.of steps
  let passed := x.passedAccesses h
  let checks : List (String × Bool) := [
    ("RowCoveredFromStart", passed.all fun (b, y) => x.covered h b y),
    ("NodesCoverAccesses", passed.all fun (b, y) => x.nodeCovers h b y),
    ("OtherAccesses", (x.others h).all (·.isSome)),
    ("RowReachedByNodeAt", x.rowsReached h),
    ("GuardReadsReachedAt", x.guardsReached h),
    ("JoinCoveredByRowAt", x.joinsCovered h),
    ("SuppliedKeepsRow", x.suppliedKeeps h),
    ("ControlsNameOwnAt", x.controlsOwn h),
    ("PartsEndPaths", x.partsEnd),
    ("CrossingSlotsTouched", x.crossings h),
    ("WrittenArgumentsStoredAt", x.argumentsStored h),
    ("RowUntouchedFromOutside", x.untouched h)]
  (checks.filter fun c => !c.2).map (·.1)

/-- Every way the executions of a case fail, the premises `ArgumentRuns` lists
included. -/
def Case.unmet (x : Case) : List (List String) :=
  (x.runs.map fun h => x.fails h ++ x.refused h).eraseDups

/-- The accesses at passed places of an execution, the reads and the writes. -/
def Case.counts (x : Case) : Nat × Nat :=
  let h := Run.of ((x.runs.head?).getD [])
  let ys := x.passedAccesses h
  ((ys.filter fun y => !y.2.access.writes).length, (ys.filter fun y => y.2.access.writes).length)

/-! ## Programs that keep to their rows -/

/-- `main` calls `f(&a)` on `a : ty`, which holds `held`; or `f(&a, i)`, for a
position `i` that a row names, with its value. -/
def oneArg (ty : T) (held : Owned) (row : EffRow) (nodes : List ViewsFixture.View) (callee : List (ActId → Row Pt))
    (position : Option (String × Nat) := none) : Case where
  prog := [main [node [1], (callTo 1 (.ref [own "a"] :: position.toList.map fun i => litArg i.1), [2], [])],
    { name := fnName 1, boundary := bnd (refP "w" ty :: position.toList.map fun i => valP i.1 "u64") row,
      body := bodyOf nodes }]
  code := [[initial held, fun act => call 1 (("w", .ref (v act "a")) ::
      position.toList.map fun i => (i.1, .owned (u i.2))) (0, 2), exit], callee]
  roots := [[(.binding "a", ty)], [(.refParam "w", ty)]]

def writesAll : Entry := ent .writes "w" []
def readsAt (i : String) : Entry := ent .reads "w" [.index i]
def elem (i : String) : CodePath := par "w" [.index i]

/-- Read the element in slot `k` of the window `w` names, then go on. -/
def readSlot (k : Nat) (next : Pt) : ActId → Row Pt := into "w" fun w => .read (slot w k) fun _ => goTo next

/-- `f(w)` takes the last element, then reads the first. -/
def takesThenReads : Case :=
  oneArg "Slots<u64>" (window 4 8) (readsAt "zero" :: takeRow)
    [node [1] (takes (par "w")), node [2] [rd (elem "zero")], finished]
    [into "w" fun w => takeFrom w (goTo (1, 1)), readSlot 0 (1, 2), leave]
    (some ("zero", 0))

/-- `f(w)` removes the first of four elements as `remove_at` does, the three
above it moving down one slot, then reads the new first one. -/
def removesFirst : Case :=
  oneArg "Slots<u64>" (window 4 8) [ent .reads "w" [], ent .writes "w" [.part .filled], writesLen]
    [node [1] [wr (partPath (par "w") .filled), wr (lenPath (par "w"))], node [2] [rd (elem "zero")], finished]
    [into "w" fun w => .consume (slot w 0) fun _ => down w 1 (down w 2 (down w 3
        (.write (lenOfWindow w) (.owned (u 3)) (goTo (1, 1))))), readSlot 0 (1, 2), leave]
    (some ("zero", 0))
where
  down (w : Place) (k : Nat) (next : Row Pt) : Row Pt := .consume (slot w k) fun h => .write (slot w (k - 1)) h next

/-- `f(w)` takes the first element of a ring whose head is at slot 6 of 8, under
`take_front`'s row, then reads the new first one, in slot 7. `moved` leaves the
head there and the length at 3. -/
def takesFront (moved : Place → Row Pt → Row Pt) : Case :=
  oneArg ring4.ty ring4.held [writesAll] [node [1] [wr (par "w")], node [2] [rd (elem "zero")], finished]
    [into "w" fun w => .consume (slot w 6) fun _ => moved w (goTo (1, 1)), readSlot 7 (1, 2), leave]
    (some ("zero", 0))

/-- The window is written as a whole, or its two words alone. -/
def takesFrontWhole : Case := takesFront fun w => .write w (.owned (window 3 8 7))
def takesFrontByWords : Case := takesFront fun w next =>
  .write (w.below [Layout.head]) (.owned (u 7)) (.write (lenOfWindow w) (.owned (u 3)) next)

/-- `f(w)` appends, then reads `w[j]`, the element it appended, whose position is
the length `f` began with. The row's `w` states the read: EFF-5 refuses a call
whose row reads `w[j]` and writes `w[next]`, since `j` is not below the length. -/
def appendsThenReads (a : Shown) (slot : Nat) : Case :=
  oneArg a.ty a.held (ent .reads "w" [] :: appendRow)
    [node [1] (appends (par "w")), node [2] [rd (elem "j")], finished]
    [into "w" fun w => appendTo w (goTo (1, 1)), readSlot slot (1, 2), leave] (some ("j", 4))

/-- `f(w)` appends in a loop until `w` holds seven elements. -/
def appendsInLoop : Case :=
  oneArg "Slots<u64>" (window 4 8) appendRow
    [node [1] (appends (par "w")), node [0, 2] [rd (lenPath (par "w"))], finished]
    [into "w" fun w => appendTo w (goTo (1, 1)),
      into "w" fun w => .read (lenOfWindow w) fun h => goTo (1, if natOf h < 7 then 0 else 2), leave]

/-- `f(w)` takes the last element and places one in its slot. -/
def takesThenAppends : Case :=
  oneArg "Slots<u64>" (window 4 8) [writesLast, writesLen, writesNext]
    [node [1] (takes (par "w")), node [2] (appends (par "w")), finished]
    [into "w" fun w => takeFrom w (goTo (1, 1)), into "w" fun w => appendTo w (goTo (1, 2)), leave]

/-- `f(w)` stores another variant in `w`, then reads its payload. -/
def replacesVariant : Case :=
  oneArg "E" (.agg false 0 (.full (u 1) (.full (u 2) .nil))) [writesAll]
    [node [1] [wr (par "w")], node [2] [rd (par "w" [.payload "1" "0"])], finished]
    [into "w" fun w => .write w (.owned (.agg false 1 (.full (u 3) (.full (u 4) .nil)))) (goTo (1, 1)),
      into "w" fun w => .read (w.below [0]) fun _ => goTo (1, 2), leave]

/-- `f(w)` makes the call `w^ = g()`. -/
def resultInto : Case :=
  let x := oneArg "Slots<u64>" (window 4 8) [writesAll] [(callTo 2 [] 1, [1], [wr (par "w")]), finished]
    [into "w" fun w => call 2 [] (1, 1) [w], leave]
  { x with
    prog := x.prog ++
      [{ name := fnName 2, boundary := bnd [] [] ["Slots<u64>"],
         body := bodyOf [(.ret [(.owned, "Slots<u64>")], [], [])] }]
    code := x.code ++ [[fun _ => .finish (.ret [window 2 8])]] }

/-- `f(w)` passes `w` to a host function that waits and writes through it. -/
def hostWritesInto : Case :=
  let x := oneArg "u64" (u 1) [writesAll] [(callTo 2 [.ref [par "w"]] 1, [1], []), finished]
    [fun act => into "w" (fun w => .finish (.host (fnName 2) [] true (v act "r") [w] (1, 1))) act, leave]
  let host : Fn T Clause :=
    { name := fnName 2, host := true, body := none, boundary := bnd [refP "w" "u64"] [writesAll] ["Slots<u64>"] }
  Case.waiting { x with prog := x.prog ++ [host] } [0, 1, 2]

/-- `f(w, h)` opens `h` where the guard finds `w^` below 5. -/
def guardReads (row : EffRow) (shown : List PathAccess) : Case := ({
    prog := [main [node [1], node [2],
        (callTo 1 [.ref [own "a"], .byValue false none [] "zero"], [3], []), node [4]],
      { name := fnName 1, boundary := bnd [refP "w" "u64", valP "h" "Shared"] row,
        body := bodyOf [node [1] shown, node [2], node [3], finished] }]
    code := [[initial (u 1),
        fun act => .finish (.create .shared Owned.handles (strct [window 1 8]) (v act "h") (0, 2)),
        fun act => .consume (v act "h") fun h => call 1 [("w", .ref (v act "a")), ("h", h)] (0, 3),
        fun _ => goTo (0, 4), exit],
      [fun act => .read (v act "h") fun h => .read (v act "w") fun w =>
          match h, w with
          | .owned (.handle o), .ref p _ =>
            .write (v act "s") (.ref ⟨.state o, []⟩)
              (.finish (.atomicBegin o { test := fun _ => .read p fun k => .result (natOf k < 5) } (1, 1)))
          | _, _ => .outside "not a handle",
        fun _ => .finish (.atomicEnd (1, 2)),
        fun act => .finish (.scopeExit ["s", "h"] [(v act "h", Owned.handles)] (1, 3)), leave]]
    roots := [[(.binding "a", "u64"), (.binding "h", "Shared")], [(.refParam "w", "u64"), (.state "s", "Shelf")]]
    opened := [(1, "s", "Shelf")] } : Case).waiting [0, 1]

def guarded : Case := guardReads [ent .reads "w" []] [rd (par "w")]

/-- `f(w)` reads a constant and `w^`. -/
def readsConstant : Case :=
  { oneArg "u64" (u 1) [ent .reads "w" []] [node [1] [rd (par "w")], finished]
      [into "w" fun w => .read w fun _ => .read ⟨.constant "k", []⟩ fun _ => goTo (1, 1), leave] with
    const := some "k" }

/-- `f(x, w)` calls a supplied definition with `place_back`'s row that reads and
writes what the row names. -/
def suppliedWithin : Case :=
  viaSupplied slots4 [into "window" fun w => appendTo w (.finish (.ret [.unit]))]

/-- The body and the code of function `k`, `f(w)`: two members that overlap add
to `w^`, and `f` reads `w^` once they have joined. -/
def sumBody : List ViewsFixture.View :=
  [node [1, 2, 3], node [3] adds, node [3] adds, node [4] [rd (par "w")], finished]
where
  adds : List PathAccess := [rd (par "w"), wr (par "w")]

def sumCode (k : Nat) : List (ActId → Row Pt) :=
  [into "w" fun w => .finish (.overlap [((k, 1), bound [("w", .ref w)]), ((k, 2), bound [("w", .ref w)])]
      [{ cell := w, family := .op (u 0) fun a b => u (natOf (.owned a) + natOf (.owned b)) }] (k, 3)),
    add, add, into "w" fun w => .read w fun _ => goTo (k, 4), leave, leave]
where
  add : ActId → Row Pt := into "w" fun w => .read w fun h => .write w (.owned (u (natOf h + 1))) (goTo (k, 5))

/-- `main` calls that `f(&a)`, whose row is `row`. -/
def sumsInto (row : EffRow) : Case :=
  { oneArg "u64" (u 1) row sumBody (sumCode 1) with
    inRun := [(1, 1), (1, 2)], ends := [(1, 5)], launches := [((1, 0), [1, 2])], sum := some (par "w") }

/-- `main` calls `g(&a)`, which calls that `f(w)` and then reads `w^`. -/
def sumsBelow : Case :=
  let x := oneArg "u64" (u 1) [writesAll] [(callTo 2 [.ref [par "w"]], [1], []), node [2] [rd (par "w")], finished]
    [into "w" fun w => call 2 [("w", .ref w)] (1, 1), into "w" fun w => .read w fun _ => goTo (1, 2), leave]
  { x with
    prog := x.prog ++ [{ name := fnName 2, boundary := bnd [refP "w" "u64"] [writesAll], body := bodyOf sumBody }]
    code := x.code ++ [sumCode 2]
    roots := x.roots ++ [[(.refParam "w", "u64")]]
    inRun := [(2, 1), (2, 2)], ends := [(2, 5)], launches := [((2, 0), [1, 2])], sum := some (par "w") }

/-- `main` calls that `f(&a)`, whose row is `row`. `f` launches one member, which
launches two that overlap and add to `w^`, and its join combines the two sums in
`w^` itself. The members name `f`'s own binding `w` and have no parameters. -/
def sumsInMember (row : EffRow) : Case :=
  { oneArg "u64" (u 1) row
      [node [1, 4], node [2, 3], node [] adds, node [] adds, node [5] [rd (par "w")], finished]
      [fun f => .finish (.overlap [((1, 1), [("%arg.w", .ref (v f "w"))])] [] (1, 4)),
        through fun p w => .finish (.overlap [((1, 2), [("%arg.w", .ref p)]), ((1, 3), [("%arg.w", .ref p)])]
          [{ cell := w, family := .op (u 0) fun a b => u (natOf (.owned a) + natOf (.owned b)) }] (1, 6)),
        add, add, into "w" fun w => .read w fun _ => goTo (1, 5), leave, leave, leave] with
    inRun := [(1, 1), (1, 2), (1, 3)], ends := [(1, 6), (1, 7)], launches := [((1, 0), [1]), ((1, 1), [2, 3])] }
where
  adds : List PathAccess := [rd (par "w"), wr (par "w")]
  through (k : Place → Place → Row Pt) (a : ActId) : Row Pt :=
    .read (v a "%arg.w") fun
      | .ref p _ => .read p fun
        | .ref w _ => k p w
        | _ => .outside "not a reference to one place"
      | _ => .outside "not a binding"
  add : ActId → Row Pt := through fun _ w => .read w fun h => .write w (.owned (u (natOf h + 1))) (goTo (1, 7))

/-- Of each place that an activation with no parameters combines at its join and
was passed, whether a row read at that activation itself covers it. -/
def Case.wrapperJoins (x : Case) (h : Run) : List Bool :=
  h.machines.zipIdx.flatMap fun (m, t) => m.strands.flatMap fun st => st.actor.toList.flatMap fun act =>
    if !h.wraps act then [] else (reducedPlaces m st).filterMap fun d =>
      if h.passed x act t d then some (x.rowCovers h t act m.store true d) else none

/- The row of `f` covers what its member's join combines. Read at the member it
covers nothing, since the member has no parameters (`JoinCoveredByRowAt`). A row
of `f` that states the write as a read does not cover it. -/
#eval expectEq "a join of a member that runs the function's own statements"
  (let x := sumsInMember [writesAll]
    let hs := x.runs.map Run.of
    (hs.all x.joinsCovered, (hs.flatMap x.wrapperJoins).eraseDups)) (true, [false])
#eval expectEq "the same with a row that omits the write"
  (let x := sumsInMember [ent .reads "w" []]
    (x.runs.map Run.of).all x.joinsCovered) false

/-- The programs that meet every premise, those of `ArgumentRuns` whose paths
stay among them. The build's own `place_back` is apart: it reads the whole
window (`suppliedAppend`). -/
def covering : List (String × Case) :=
  kept.filter (·.1 != "a supplied append") ++ [("a supplied append within its row", suppliedWithin)] ++ [("a removal, then a read", takesThenReads),
    ("a removal of the first element, then a read", removesFirst),
    ("the first element of a ring taken, then a read", takesFrontWhole),
    ("an append, then a read of the element", appendsThenReads slots4 4),
    ("the same on a ring", appendsThenReads ring4 2), ("an append in a loop", appendsInLoop),
    ("a removal, then an append", takesThenAppends), ("a payload of a new variant", replacesVariant),
    ("a result returned into the parameter", resultInto), ("a host that writes through the parameter", hostWritesInto),
    ("a guard that reads the parameter", guarded), ("a constant", readsConstant),
    ("a sum added into the parameter", sumsInto [writesAll]), ("the same, one call below", sumsBelow)]

/- Where a row names a position, `CoverPositionsKeptAt` is listed: its check
(`Case.coversPlain`) asks for no position. `values` gives each position one
value throughout, so the premise holds of these. The sums accumulate through
a reference parameter. Their views have the right number of members, but
`MembersListedAt` for sibling arguments requires accesses under a reference
parameter to name no accumulated cell. Check that distinction on every run. -/
#eval expectNone "accesses under the rows" (covering.flatMap fun x => x.2.unmet.flatMap fun f =>
  let actual := f.filter (· != "CoverPositionsKeptAt")
  let expected := if x.2.sum.isSome then ["MembersListedAt"] else []
  if actual == expected then [] else [s!"{x.1}: expected {expected}, got {actual}"])

/- Every program reaches what it was passed. -/
#eval expectEq "programs with no access at a passed place"
  ((covering.filter fun x => x.2.counts.1 + x.2.counts.2 == 0).map (·.1)) []
#eval expectEq "programs with no write at a passed place"
  ((covering.filter fun x => x.2.counts.2 == 0).map (·.1)) ["a guard that reads the parameter", "a constant"]
#eval IO.println (s!"reads and writes compared at passed places, in one execution of each: " ++
  ", ".intercalate (covering.map fun x => s!"{x.1} {x.2.counts}"))

/- The build's `place_back` fetches the whole window before it writes the slot and
the length, and its row names those two alone [PRE-1]. #2094 narrows the reads. -/
#eval expectEq "the build's own place_back" suppliedAppend.unmet
  [["RowCoveredFromStart", "NodesCoverAccesses", "SuppliedKeepsRow"]]

/- `take_front`'s row writes the whole window. Code that writes the ring's `head`
and `len` alone keeps to that row and meets every statement, but not
`CrossingSlotsTouched`, by which a `head` changes with the whole window alone. -/
#eval expectEq "a ring's head moved by a write of the word"
  (takesFrontByWords.unmet.map (·.filter (· != "CoverPositionsKeptAt"))) [["CrossingSlotsTouched"]]

/-! ### The places no caller passed -/

/-- `main` freezes a value and creates a one-word cell, reads the value, calls
`f`, which reads the value and claims the word, and releases both handles. -/
def objects : Case where
  prog := [main [node [1], node [2], node [3], (callTo 1 [], [4], []), node [5]],
    { name := fnName 1, boundary := bnd [] [], body := bodyOf [node [1], node [2], finished] }]
  code := [[fun act => .finish (.create .frozen Owned.handles (u 3) (v act "k") (0, 1)),
      fun act => .finish (.create .word Owned.handles (u 0) (v act "c") (0, 2)),
      fun act => .read (v act "k") fun
        | .owned (.handle o) => .read ⟨.frozen o, []⟩ fun _ => goTo (0, 3)
        | _ => .outside "not a handle",
      fun act => call 1 [("k", .ref (v act "k")), ("c", .ref (v act "c"))] (0, 4),
      fun act => .finish (.scopeExit ["k", "c"] [(v act "k", Owned.handles), (v act "c", Owned.handles)] (0, 5)), exit],
    [fun act => into "k" (fun p => .read p fun
        | .owned (.handle o) => .read ⟨.frozen o, []⟩ fun _ => goTo (1, 1)
        | _ => .outside "not a handle") act,
      fun act => into "c" (fun p => .read p fun
        | .owned (.handle o) => .claim ⟨.word o, []⟩ (fun h => some (.owned (u (natOf h + 1)))) fun _ => goTo (1, 2)
        | _ => .outside "not a handle") act, leave]]
  roots := [[], []]

/-- Two members add to one cell, each to its copy. -/
def accumulates : Case where
  prog := [main [node [1], node [4], finished, finished, node [5]]]
  code := [[fun act => .write (v act "n") (.owned (u 0)) (goTo (0, 1)),
      fun act => .finish (.overlap [((0, 2), []), ((0, 3), [])]
        [{ cell := v act "n", family := .op (u 0) fun a b => u (natOf (.owned a) + natOf (.owned b)) }] (0, 4)),
      add, add, fun _ => goTo (0, 5), exit]]
  roots := [[(.binding "n", "u64")]]
where
  add : ActId → Row Pt := fun _ => .read (v ([], 0) "n") fun h => .write (v ([], 0) "n") (.owned (u (natOf h + 1)))
    (.finish (.ret []))

/- Each class of `OtherPlace` has an access, and each access has a class. -/
#eval expectNone "classes with no access" (
  let found := ((covering.map (·.2) ++ [objects, accumulates]).flatMap fun x => x.others (Run.of ((x.runs.head?).getD []))).eraseDups
  (if found.contains none then ["an access with no class"] else []) ++
    (["own", "copy", "opened", "created", "constant", "frozen", "word", "released"].filter
      fun c => !found.contains (some c)))
#eval expectEq "the programs of the two last classes reach their end"
  ([objects, accumulates].map fun x => x.runs.all fun h => ((machines h).getLast?).any (·.ended.isSome)) [true, true]

/-! ## Programs that do not -/

/-- What refuses the executions that fail one of the statements, every way once. -/
def Case.reasons (x : Case) : List (List String) :=
  (x.unmet.filter fun f => f.contains "RowCoveredFromStart").map fun f =>
    f.filter (· != "CoverPositionsKeptAt")

/-- `f(w)`, whose row is `row` and whose first node shows `shown`, and whose code
appends and then reads the first element. -/
def appendsAndReads (row : EffRow) (shown : List PathAccess) : Case :=
  oneArg "Slots<u64>" (window 4 8) row [node [1] (appends (par "w")), node [2] shown, finished]
    [into "w" fun w => appendTo w (goTo (1, 1)), readSlot 0 (1, 2), leave]
    (some ("zero", 0))

/-- A row that leaves out a read of the body, and a body that leaves it out too. -/
def omitsRead : Case := appendsAndReads appendRow [rd (elem "zero")]
def hidesRead : Case := appendsAndReads appendRow []

/-- `f(w)` writes the first element, its row `row` and its node showing `shown`. -/
def writesFirst (row : EffRow) (shown : PathAccess) : Case :=
  oneArg "Slots<u64>" (window 4 8) row [node [1] [shown], finished]
    [into "w" fun w => .write (slot w 0) (.owned (u 9)) (goTo (1, 1)), leave] (some ("zero", 0))

/-- A row that states a write as a read, and a body that does so too. -/
def omitsWrite : Case := writesFirst [readsAt "zero"] (wr (elem "zero"))
def hidesWrite : Case := writesFirst [readsAt "zero"] (rd (elem "zero"))

/-- A row that states what the members of a run add to a cell as a read. -/
def omitsSum : Case := sumsInto [ent .reads "w" []]

/-- A row that leaves out what the guard reads, and a body that does so too. -/
def omitsGuard : Case := guardReads [] [rd (par "w")]
def hidesGuard : Case := guardReads [] []

/-- `f(w)` moves the head of a ring, then reads the element at position 3. -/
def movesHead : Case :=
  oneArg "Ring<u64>" (window 4 8 6) (readsAt "i" :: appendRow)
    [node [1] (appends (par "w")), node [2] [rd (elem "i")], finished]
    [into "w" fun w => .write (w.below [Layout.head]) (.owned (u 5)) (goTo (1, 1)), readSlot 0 (1, 2), leave]
    (some ("i", 3))

/-- `f(w)` sets the length to `k`, then writes slot `n`, its `last` or `next`. -/
def setsLength (k n : Nat) (part : WinPart) (row : EffRow) : Case :=
  oneArg "Slots<u64>" (window 4 8) row
    [node [1] [wr (lenPath (par "w"))], node [2] [wr (partPath (par "w") part)], finished]
    [into "w" fun w => .write (lenOfWindow w) (.owned (u k)) (goTo (1, 1)),
      into "w" fun w => .write (slot w n) (.owned (u 9)) (goTo (1, 2)), leave]

/-- The length raised over slots with no element, and lowered with the slot
left as it is. -/
def raisesLength : Case := setsLength 8 7 .last takeRow
def lowersLength : Case := setsLength 2 2 .next appendRow

/-- A write of a constant stops the execution. -/
def writesConstant : Case :=
  { oneArg "u64" (u 1) [ent .reads "w" []] [node [1] [rd (par "w")], finished]
      [fun _ => .write ⟨.constant "k", []⟩ (.owned (u 1)) (goTo (1, 1)), leave] with
    const := some "k" }

/-- `h(w)` runs two members on the window `w`: one calls `f(w)`, which appends,
the other `g(w)`, which takes the last element. No judgment permits the run. -/
def crossedMembers : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1, boundary := bnd [refP "w" "Slots<u64>"] [writesLast, writesLen, writesNext],
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w"]], [3], []), (callTo 3 [.ref [par "w"]], [3], []),
        finished] },
    { name := fnName 2, boundary := bnd [refP "w" "Slots<u64>"] appendRow,
      body := bodyOf [node [1] (appends (par "w")), finished] },
    { name := fnName 3, boundary := bnd [refP "w" "Slots<u64>"] takeRow,
      body := bodyOf [node [1] (takes (par "w")), finished] }]
  code := [[initial (window 4 8), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
    [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]), ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
      into "w" fun w => call 2 [("w", .ref w)] (1, 4), into "w" fun w => call 3 [("w", .ref w)] (1, 4), leave, leave],
    appending 2, [into "w" fun w => takeFrom w (goTo (3, 1)), leave]]
  roots := [(SRoot.binding "a", "Slots<u64>")] :: List.replicate 3 [(.refParam "w", "Slots<u64>")]
  inRun := [(1, 1), (1, 2)]
  ends := [(1, 4)]
  launches := [((1, 0), [1, 2])]

#eval expectEq "a read the row leaves out" omitsRead.reasons [["RowCoveredFromStart", "Accepted"]]
#eval expectEq "a read the body leaves out" hidesRead.reasons
  [["RowCoveredFromStart", "NodesCoverAccesses", "RowReachedByNodeAt"]]
#eval expectEq "a write the row leaves out" omitsWrite.reasons [["RowCoveredFromStart", "Accepted"]]
#eval expectEq "a write the body leaves out" hidesWrite.reasons
  [["RowCoveredFromStart", "NodesCoverAccesses", "RowReachedByNodeAt"]]
#eval expectEq "a sum the row leaves out" omitsSum.reasons
  [["RowCoveredFromStart", "JoinCoveredByRowAt", "Accepted", "MembersListedAt"]]
#eval expectEq "a guard's read the row leaves out" omitsGuard.reasons [["RowCoveredFromStart", "Accepted"]]
#eval expectEq "a guard's read the body leaves out" hidesGuard.reasons
  [["RowCoveredFromStart", "NodesCoverAccesses", "GuardReadsReachedAt"]]
#eval expectEq "a head moved beside an element" (movesHead.reasons.map (·.contains "CrossingSlotsTouched")) [true]
#eval expectEq "a length raised over empty slots" raisesLength.reasons [["RowCoveredFromStart", "CrossingSlotsTouched"]]
#eval expectEq "a length lowered over an element" lowersLength.reasons [["RowCoveredFromStart", "CrossingSlotsTouched"]]
#eval expectEq "a constant written" (writesConstant.unmet.all (·.contains "ends")) true
#eval expectEq "a write of another member's callee"
  (crossedMembers.reasons.isEmpty,
    crossedMembers.reasons.all fun f => f.contains "RowUntouchedFromOutside" && f.contains "PermittedChoice") (false, true)

#print axioms Kernel.CallProof.calleesOpenNoState
#print axioms Kernel.CallProof.rowCoveredFromStart
#print axioms Kernel.CallProof.nodesCoverAccesses
#print axioms Kernel.CallProof.otherAccesses
#print axioms Kernel.CallProof.untouched

end ArgumentRuns
