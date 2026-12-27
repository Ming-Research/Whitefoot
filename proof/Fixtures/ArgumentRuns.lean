import Whitefoot.ArgumentStatements
import Whitefoot.LaunchViews
import Whitefoot.Prelude.Supplied
import Fixtures.Dedup
import Fixtures.OwnershipAtomicRealizes
import Fixtures.ViewsAgree
import Fixtures.WindowVectors

/-!
# A call's argument paths while it runs, over programs [EFF-5, REF-1, WIN-2]

Each case is a program in chapter 9's view with code that runs it. `Case.runs`
lists every execution of the code, and at every machine of each execution the
checks below evaluate the conclusion of `ArgumentsStillSelect` (`Case.lost`)
and its premises (`Case.refused`). A case whose paths stay has to meet every
premise. A case whose paths are lost names the premises that refuse it, so a
premise that said nothing of the case would show. `Case.brokenBy` does the same
for the statement on the members of a run (`SiblingsKeepArguments`), of which a
case gives the sites and what each member's view lists.

`LawfulCells` is proved, of the one table every case reads (`states_lawful`).
Each other premise is evaluated, except where this list says why it holds:

- A premise that speaks of every way a row ends (`RealizesCalls`,
  `ControlCellsStructural`, `MembersRealized`, `SuppliedCodeConfined`,
  `StartArgsAreValues`) is evaluated at the steps the executions take. Every row
  runs in some execution (`Case.idleRows`), but for `endsWithin`, whose
  execution stops. The rows' other ends are the
  `outside` reasons `into` and `inState` write, no reason chapter 9's judgments
  exclude (`l6Reasons`), and those of the build's own `place_back`, whose code
  is confined by proof (`linkedEntriesConfined`).
- `RealizesCalls` also fixes a start's release walk and a guard's test, which
  are functions: the one start carries the walk of its callee's results, and
  each guard is the constant true.
- Of `PathsResolveByStep`, `cells`, `rooted`, `resolved`, `appended` and `cut`:
  `Case.states` reads one table, keeps the root, gives no referent step and
  resolves the steps one after another. It gives every node of a function the
  same paths, so the other fields are evaluated at one node of the callee.
- `CoverPositionsKeptAt`: `values` gives a position one value throughout. That
  no compared cover has a position is evaluated.
- `EntryCallMade`: each entry takes no argument, so the call that starts the
  execution passes nothing.
-/

namespace ArgumentRuns

open Kernel
open Probe (Pt v statusOwned)
open Probe.Calls (Clause ent)
open Probe.Dedup (Rows)
open OwnFixture (T cells u storage strct natOf expectEq expectNone)
open ViewsFixture (refP valP bnd fnName own par rd wr litArg callTo tailTo stepIn)

/-- A program, the rows of its code at each point `(function, node)`, and what
the reading of its paths needs: the type of each function's roots. -/
structure Case where
  prog : Prog T Clause
  code : List (List (ActId → Row Pt))
  roots : List (List (SRoot × T))
  /-- What the state at a node answers. -/
  facts : List (Pt × Query T) := []
  /-- The bindings of the atomic statements of a function, each with its state's type. -/
  opened : List (Nat × String × T) := []
  /-- The points members of an overlapped run execute, and those they end at. -/
  inRun : List Pt := []
  ends : List Pt := []
  /-- The points that launch a run, each with its members' nodes. -/
  launches : List (Pt × List Nat) := []
  /-- The members' nodes of which the view says nothing. -/
  unlisted : List Nat := []
  /-- The pairs of paths the judges separate on no ground. -/
  believed : List (CodePath × CodePath) := []
  /-- The path of the cell that the members of a run add to [PAR-4]. -/
  sum : Option CodePath := none
  /-- The name of a constant, whose value is 3. -/
  const : Option String := none

/-- The code of a case: its rows, and its constant if it names one. -/
structure CaseCode where
  rows : Rows
  const : Option String

instance : Code CaseCode Pt where
  entry c := Code.entry c.rows
  rowAt c := Code.rowAt c.rows
  consts c := (c.const.map fun k => (k, u 3)).toList
  consts_static := by
    rintro ⟨_, _ | k⟩
    · rfl
    · first | rfl | simp [Owned.releaseWork, Owned.handles, Owned.allocations, u]
  consts_names := by
    rintro ⟨_, _ | k⟩
    · exact List.nodup_nil
    · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

/-! ## The realization of a case -/

/-- A step of a place of type `t`, a window's `cap` and `head` included. -/
def readStep (t : T) : RStep → Option (StepR T)
  | .measure "cap" => some (.measure Layout.cap)
  | .measure "head" => some (.measure Layout.head)
  | s => stepIn t s

def readSteps : T → List RStep → Option (List (StepR T))
  | _, [] => some []
  | t, s :: rest => (readStep t s).bind fun a =>
      (stepTy cells t a).bind fun w => (readSteps w rest).map (a :: ·)

/-- The value of each position the cases name: `i` 3, `j` 4, `one` 1 and
every other 0. -/
def values : Valuation
  | .at 100 => 3
  | .at 101 => 4
  | .at 104 => 1
  | _ => 0

/-- What a host's call gives: a window of two elements. -/
def outcome : Held := .owned (storage 2 8 0 ((List.range 8).map fun k => if k < 2 then some (u k) else none))

/-- Every overlapped run is taken; a case with none has no choice to make. A
host writes 5 through each reference it is passed. -/
def env : Env :=
  { overlap := fun _ _ => true, inputs := { hostOutcome := fun _ _ => outcome, hostWrites := fun _ _ => [.owned (u 5)] } }

namespace Case

def rows (x : Case) : CaseCode := ⟨Rows.ofFns x.code, x.const⟩

def number (x : Case) (fn : String) : Nat :=
  ((List.range x.prog.length).find? fun k => fnName k == fn).getD x.prog.length

def site (x : Case) (pt : Pt) : Option (String × Nat) :=
  if x.ends.contains pt then none else
    ((x.prog[pt.1]?).bind (·.body)).bind fun b =>
      if pt.2 < b.nodes.length then some (fnName pt.1, pt.2) else none

def states (x : Case) (fn : String) (i : Nat) : OverlapAt T where
  tc := cells
  pr := fun q => !q.isApart && x.facts.contains ((x.number fn, i), q)
  resolve := fun a => (((x.roots[x.number fn]?).getD []).lookup a.root).bind fun t =>
    (readSteps t a.steps).map fun s => .path ⟨a.root, s⟩
  opened := (x.opened.filter fun o => o.1 == x.number fn).map (·.2)

def real (x : Case) : Realization T Pt where
  site := x.site
  entry := fun fn => if x.number fn < x.prog.length then some (x.number fn, 0) else none
  supplied := fun pt => (x.prog[pt.1]?).bind fun f => if f.body.isNone && !f.host then some f.name else none
  inMember := fun pt => if x.inRun.contains pt then some (fnName pt.1) else none
  memberEnd := fun pt => if x.ends.contains pt then some (fnName pt.1) else none
  states := x.states
  val := fun _ _ => values
  variantOf := fun _ _ => none
  okTag := 0
  errTag := 1

/-- The node a point is at, with its function and body (`AtNode`). -/
def nodeAt (x : Case) (pt : Pt) : Option (String × Nat × Fn T Clause × BodyView T) :=
  (x.site pt).bind fun (fn, i) => (x.prog.fn? fn).bind fun f => f.body.map fun b => (fn, i, f, b)

/-! ### The views of its sites -/

/-- The state of a site's judgment: the node's, with the function's row. -/
def stateAt (x : Case) (pt : Pt) : OverlapAt T :=
  match x.nodeAt pt with
  | some (fn, i, f, _) => (x.states fn i).withRow f.boundary
  | none => x.states "" 0

/-- What a member at node `i` accesses, as PAR-1 lists it: what the node
contributes, a call by its callee's substituted row alone; and whether it calls
a function that waits. -/
def memberOf (x : Case) (pt : Pt) (i : Nat) : Member (Pt × CodePath) :=
  { mayWait := !x.unlisted.contains i && (((x.prog[pt.1]?).bind (·.body)).bind fun b =>
      ((b.node i).callSite?).bind fun site => x.prog.fn? site.callee).any (·.boundary.waits)
    accesses := if x.unlisted.contains i then [] else
      (((x.prog[pt.1]?).bind (·.body)).map fun b => (nodeContributes x.prog b i).map fun a =>
        { use := if x.sum == some a.path then (if a.write then .opWrite 0 "+" true true else .cellRead 0 true)
            else if a.write then .write else .read
          place := some (pt, a.path) }).getD [] }

/-- The reading of a case's sites. A place is a path at the point of its
site. -/
def reading (x : Case) : LaunchReading Pt (Pt × CodePath) T where
  views := fun pt => .run (((x.launches.lookup pt).getD []).map (x.memberOf pt))
  states := x.stateAt
  loc := fun pt q => (x.stateAt pt).resolve q.2
  val := fun _ _ => values
  targets := fun _ _ _ => none

/-- OWN-7's judgment at the point of a site, and the pairs believed on no
ground. -/
def judges (x : Case) : Judges (Pt × CodePath) where
  separate p q :=
    let o := x.stateAt p.1
    if x.believed.contains (p.2, q.2) || x.believed.contains (q.2, p.2) then .proved else
      match o.resolve p.2, o.resolve q.2 with
      | some l, some r => if judgeLoc o.tc o.pr l r == .disjoint then .proved else .unproved
      | _, _ => .unproved
  obligations := fun _ => .proved
  separateWith := fun _ _ _ => .unproved
  steps := fun _ => { form := fun _ => .ok [], derive := fun _ => .ok [] }
  basis := fun _ _ => false
  identity := fun cell row => x.sum.isSome && cell == 0 && row == "+"
  body := fun _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => false
  nodes := []
  holdsHandle := fun _ => false

end Case

/-! ## Executions -/

/-- One step of an execution. -/
structure Taken where
  before : Machine Pt
  src : StepSource
  after : Machine Pt

/-- Every execution from `m`, each as its steps, up to a number of steps. -/
def runsFrom (c : CaseCode) : Nat → Machine Pt → List (List Taken)
  | 0, _ => [[]]
  | n + 1, m =>
    let next := m.strands.flatMap fun st => [StepSource.strand st.id, .host st.id].filterMap fun src =>
      (stepAt c env m src).map fun m' => (src, m')
    if next.isEmpty then [[]]
    else next.flatMap fun (src, m') => (runsFrom c n m').map (⟨m, src, m'⟩ :: ·)

def Case.runs (x : Case) : List (List Taken) := runsFrom x.rows 40 (Machine.start x.rows)

/-- The machines an execution passes, its first included. -/
def machines (h : List Taken) : List (Machine Pt) :=
  h.map (·.before) ++ (h.getLast?.map (·.after)).toList

/-- The frames that run a row at machine `m` (`RunningFrame`). -/
def running (m : Machine Pt) : List (Strand Pt × Frame Pt) :=
  if m.ended.isSome then [] else m.strands.filterMap fun st =>
    match st.pending, st.mode, st.frames with
    | [], .run, fr :: _ => some (st, fr)
    | _, _, _ => none

/-- The frame whose row a step runs, if it runs one. -/
def Taken.frame? (t : Taken) : Option (Strand Pt × Frame Pt) :=
  match t.src with
  | .strand s => (running t.before).find? fun x => x.1.id == s
  | _ => none

def actsOf (m : Machine Pt) : List ActId := m.strands.flatMap fun y => y.frames.map (·.act)

/-- An activation that began (`BeginsAt`), with the number of the machine it
began in. -/
structure Beginning where
  index : Nat
  before : Machine Pt
  frame : Frame Pt
  after : Machine Pt
  act : ActId

def beginnings (h : List Taken) : List Beginning :=
  h.zipIdx.flatMap fun (t, k) =>
    match t.frame? with
    | some (_, g) => ((actsOf t.after).filter fun a => !(actsOf t.before).contains a).map fun a =>
        { index := k + 1, before := t.before, frame := g, after := t.after, act := a }
    | none => []

/-- The activations begun from `act` by the `p`-th machine (`BegunFrom`). -/
def begunFrom (bs : List Beginning) (p : Nat) (act : ActId) : List ActId :=
  bs.foldl (fun xs b => if decide (b.index ≤ p) && xs.contains b.frame.act then b.act :: xs else xs) [act]

/-- Whether an activation is in use at machine `m`, the `p`-th (`InUse`). -/
def inUse (bs : List Beginning) (p : Nat) (m : Machine Pt) (act : ActId) : Bool :=
  (actsOf m).any (begunFrom bs p act).contains

/-! ## The conclusion -/

/-- Whether the argument of parameter `y` is kept up to machine `m`
(`ParamKept`). -/
def paramKept (m : Machine Pt) (f : Fn T Clause) (y : String) : Bool :=
  f.boundary.row.any (·.root == y) || m.members.all fun z => !z.2.taken

def rootsIn (x : Sel) (ok : Root → Bool) : Bool :=
  x.places.all (fun p => ok p.root) && x.base?.all fun b => ok b.root

def sameSel (x y : Sel) : Bool := x.places == y.places && x.base? == y.base?

/-- `Sel.IsPrefix`. -/
def prefixSel (x y : Sel) : Bool :=
  match x, y with
  | .one p, .one q => p == q
  | .elems p xs, .elems q ys => p == q && xs.isPrefixOf ys && (!p.keyed || xs == ys)
  | _, _ => false

/-- What `ArgumentsStillSelectAt` asks at machine `m` of an activation of
function `f` that began as `b` and has a frame at `n`. `later` compares the
parameter's referent with what its path selects now. -/
def Case.keeps (x : Case) (later : Sel → Sel → Bool) (b : Beginning) (f : Fn T Clause) (n m : Machine Pt) : Bool :=
  let named := fun (y : String) => (comparedCovers f.boundary).any fun (_, c) => c.root == .refParam y
  match x.nodeAt b.frame.point with
  | none => true
  | some (gn, k, _, gb) =>
    let act := b.frame.act
    let clear := fun (w : Sel) => rootsIn w fun R =>
      !n.store.recalls m.store b.act R && !b.before.store.recalls m.store act R
    match (gb.node k).callSite? with
    | some site =>
      let st := b.before.store.recall m.store act
      let o := x.states gn k
      let selects := fun (y : String) (a : CodePath) =>
        (rootSel n.store b.act (.refParam y)).all fun w => clear w && (!paramKept m f y ||
          (o.resolve a).any fun l => l.heldAt o.tc values st act (fun _ => none) &&
            l.targetHeld o.tc values st act (fun _ => none) &&
            (l.select o.tc values st act (fun _ => none)).any (later w))
      let passed := fun (y : String) (a : CodePath) =>
        match x.real.selectedAt b.before b.frame gn k a, rootSel b.after.store b.act (.refParam y) with
        | some w, some w' => prefixSel w' w
        | _, _ => false
      site.callee != f.name || (heldWellFormed st act && f.boundary.refParams.all fun y =>
        match f.boundary.argument site.args y with
        | some (.ref paths) => paths.any fun a => passed y a && (!named y || selects y a)
        | _ => !named y)
    | none => gn != f.name || f.boundary.refParams.all fun y =>
        match rootSel n.store b.act (.refParam y) with
        | none => true
        | some w => !named y || ((rootSel b.before.store act (.refParam y)).any (sameSel w) && clear w)

/-- The activations whose argument paths no longer select what was passed at
the `p`-th machine of an execution. `lent` leaves out the activations that are
not in use there. -/
def Case.lostAt (x : Case) (lent : Bool) (later : Sel → Sel → Bool) (h : List Taken) (p : Nat) : List ActId :=
  let ms := machines h
  let bs := beginnings h
  match ms[p]? with
  | none => []
  | some m => ((ms.take (p + 1)).zipIdx.flatMap fun (n, q) => (running n).filterMap fun (_, fr) =>
      (x.nodeAt fr.point).bind fun (_, _, f, _) =>
        if (!lent || inUse bs p m fr.act) &&
            bs.any (fun b => b.act == fr.act && decide (b.index ≤ q) && !x.keeps later b f n m) then some fr.act
        else none).eraseDups

def Case.lostIn (x : Case) (lent : Bool) (later : Sel → Sel → Bool) (h : List Taken) : Bool :=
  (List.range (h.length + 1)).any fun p => !(x.lostAt lent later h p).isEmpty

/-- Whether some execution loses an argument path of an activation. -/
def Case.lost (x : Case) (lent : Bool := true) (later : Sel → Sel → Bool := prefixSel) : Bool :=
  x.runs.any (x.lostIn lent later)

/-! ## The premises -/

/-- The control the row of a running frame ends with. -/
def controlOf (c : CaseCode) (m : Machine Pt) (st : Strand Pt) (fr : Frame Pt) : Option (Control Pt) :=
  match execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] with
  | .ok _ _ ctl => some ctl
  | .stuck _ => none

def Taken.control? (c : CaseCode) (t : Taken) : Option (Control Pt) :=
  t.frame?.bind fun (st, fr) => controlOf c t.before st fr

/-- `Store.KeepsStorage`, of the first segments of a type the cases name. -/
def keepsStorage (st st' : Store) (w : Place) : Bool :=
  (match descriptor st w, descriptor st' w with
    | some (n, h, c), some (n', h', c') => h == h' && c == c' && decide (n ≤ n') && (decide (c < n) || decide (n' ≤ c))
    | some _, none => false
    | none, _ => true) &&
  (match st.get? w, st'.get? w with
    | some (.owned (.agg ..)), some (.owned (.agg ..)) => true
    | some (.owned (.agg ..)), _ => false
    | _, _ => true) &&
  match st.get? w, st'.get? w with
    | some (.owned v), some (.owned v') => ["Slots<u64>", "Ring<u64>", "Paged<u64>", "Segments<u64>"].all fun t =>
        (List.range 9).all fun i => cells.segmentExtent t v i == cells.segmentExtent t v' i
    | _, _ => true

/-- `OverlapAt.NamesStorage`, of an exact path. -/
def namesStorage (o : OverlapAt T) (st : Store) (act : ActId) (a : CodePath) (w : Place) : Bool :=
  let opened := match a.root with
    | .state s => o.openedNames.contains s
    | _ => true
  opened && match o.resolve a with
  | some (.path q) =>
    let selects := fun (q : RPlace T) => if q.heldAt o.tc values st act then concretize o.tc values st act q else none
    (selects q).any (·.holds w) ||
      match q.steps.getLast?, selects (q.take (q.steps.length - 1)) with
      | some (.part _ part), some (.one z) => part.holdsLast && z == w
      | _, _ => false
  | _ => false

/-- `Realization.WriteNames`. -/
def Case.writeNames (x : Case) (m : Machine Pt) (fr : Frame Pt) (now : Store) (w : Place) : Bool :=
  (x.nodeAt fr.point).any fun (fn, i, _, b) => (nodeContributes x.prog b i).any fun a =>
    a.write && namesStorage (x.states fn i) (m.store.recall now fr.act) fr.act a.path w

/-- The storages an argument's path of an activation begun as `b` steps
through in the store of `m` (`Realization.ArgumentStorage`). -/
def Case.argumentStorages (x : Case) (b : Beginning) (m : Machine Pt) : List Place :=
  match x.nodeAt b.frame.point with
  | none => []
  | some (gn, k, _, gb) =>
    let o := x.states gn k
    let st := b.before.store.recall m.store b.frame.act
    let paths := (((gb.node k).callSite?.map (·.args)).getD []).flatMap fun
      | .ref paths => paths
      | _ => []
    (paths.filterMap o.resolve).flatMap fun l =>
      if !l.heldAt o.tc values st b.frame.act (fun _ => none) then [] else
        (List.range l.known.steps.length).filterMap fun n =>
          match (l.known.steps[n]?).map StepR.readsStorage, concretize o.tc values st b.frame.act (l.known.take n) with
          | some true, some (.one w) => some w
          | _, _ => none

/-- What `StorageChangesNamedAt` asks of a step that does not keep a storage,
of the frame at the head of its strand. -/
def Case.changeNamed (x : Case) (ms : List (Machine Pt)) (bs : List Beginning) (t : Taken) (p : Nat) (w : Place) :
    Bool :=
  match t.before.strand? t.src.concerns with
  | none => false
  | some st => match st.pending, st.frames with
    | [], fr :: rest =>
      let own := match w.root with
        | .binding a _ => a == fr.act
        | _ => false
      let returns := ((t.after.strand? st.id).map (·.frames.map (·.act))) == some (rest.map (·.act))
      let held := match w.root with
        | .binding _ _ => true
        | .state o => st.reach.holding.contains o
        | _ => false
      let on := fun (m : Machine Pt) (g : Frame Pt) =>
        (running m).any fun y => y.1.id == st.id && y.2.act == g.act && y.2.point == g.point
      let last := ((ms.take (p + 1)).filterMap fun m =>
        ((running m).find? fun y => y.1.id == st.id && y.2.act == fr.act).map fun y => (m, y.2)).getLast?
      let ran := last.any fun (m, g) => x.writeNames m g t.before.store w
      held && (own || ran || bs.any fun b => decide (b.index ≤ p) && on b.before b.frame &&
        ((b.act == fr.act && (x.real.supplied fr.point).isSome) ||
          (returns && (rest.head?).any fun g => g.act == b.frame.act)) &&
        x.writeNames b.before b.frame t.before.store w)
    | _, _ => false

/-- `StorageChangesNamedAt` of the `p`-th step. -/
def Case.changesNamed (x : Case) (ms : List (Machine Pt)) (bs : List Beginning) (t : Taken) (p : Nat) : Bool :=
  bs.all fun b => !(decide (b.index ≤ p) && inUse bs (p + 1) t.after b.act) ||
    (x.argumentStorages b t.before).all fun w =>
      keepsStorage t.before.store t.after.store w || x.changeNamed ms bs t p w

/-- Whether each place the rows, controls and passed values of a step name is
one its frame may name, the places of `RowsStayLocalIn`. -/
def Taken.staysLocal (c : CaseCode) (t : Taken) : Bool :=
  t.frame?.all fun (st, fr) =>
    match execRow st.reach (Code.rowAt c fr.point fr.act) t.before.store [] with
    | .ok _ evs ctl =>
      let s := t.before.store
      let passed := ctl.passes.flatMap (Held.sources s (ctl.argumentReads t.before fr evs))
      (RowEvent.places evs ++ ctl.places ++ passed).all fun q => match q.root with
        | .binding a _ => a == fr.act || st.reach.redirect.any (fun e => e.2.covers q) || s.roots.any fun (r, h) =>
            match r with
            | .binding a' _ => a' == fr.act && h.places.any fun z => z.covers q
            | _ => false
        | _ => true
    | .stuck _ => true

/-- `ReferencesKept`. -/
def Case.referencesKept (x : Case) (ms : List (Machine Pt)) (bs : List Beginning) : Bool :=
  let names := (x.prog.flatMap fun f => f.boundary.refParams).eraseDups
  let holding := fun (r : Root) => ms.any fun m => m.store.holdsReference r
  (ms.zipIdx.all fun (m, q) => (actsOf m).all fun act => names.all fun y =>
    ((ms.drop q).all fun m' => !(actsOf m').contains act ||
      m'.store.root? (.binding act (entryName y)) == m.store.root? (.binding act (entryName y))) &&
    (rootSel m.store act (.refParam y)).all fun u => rootsIn u fun r => !holding r) &&
  bs.all fun b => (x.nodeAt b.frame.point).all fun (_, k, _, gb) => match (gb.node k).callSite? with
    | none => names.all fun y => (rootSel b.after.store b.act (.refParam y)).all fun u =>
        (rootSel b.before.store b.frame.act (.refParam y)).any (sameSel u)
    | some _ => true

/-- `PassedStatesHeldAt` of the `p`-th machine. -/
def Case.statesHeld (x : Case) (ms : List (Machine Pt)) (bs : List Beginning) (p : Nat) (m : Machine Pt) : Bool :=
  let names := (x.prog.flatMap fun f => f.boundary.refParams).eraseDups
  let contexts := (m.strands.filter fun z => !z.member && !z.id.isEmpty).map (·.id)
  (ms.take (p + 1)).all fun n => (actsOf n).eraseDups.all fun act => names.all fun y =>
    (rootSel n.store act (.refParam y)).all fun u => m.strands.all fun t => t.frames.all fun h =>
      !(begunFrom bs p act).contains h.act ||
        ((contexts.any (fun z => z.isPrefixOf t.id && !z.isPrefixOf act.1) || rootsIn u fun
            | .state o => t.reach.holding.contains o
            | _ => true) &&
          (!(running m).any (fun r => r.2.act == h.act) || (x.site h.point).all fun (fn, i) =>
            (x.states fn i).openedNames.all fun a => (rootSel m.store h.act (.state a)).all fun w =>
              rootsIn u fun r => rootsIn w fun r' => r != r'))

/-- The argument paths take no part and no measure, and a state one starts at
is one the function opened (`PathsResolveByStep.passed`, `opened`). -/
def Case.pathsPlain (x : Case) : Bool :=
  x.prog.all fun f => f.body.all fun b => (List.range b.nodes.length).all fun i =>
    (b.node i).callSite?.all fun site => site.args.all fun
      | .ref paths => paths.all fun a =>
          (((x.states f.name i).resolve a).all fun l => l.allSteps.all fun t => !t.isNamed) &&
            match a.root with
            | .state o => (x.states f.name i).openedNames.contains o
            | _ => true
      | _ => true

/-- `ActivationPathsKept` of an activation begun as `b`, in the store of `m`;
with `all`, of every parameter a cover names, whether kept or not. -/
def Case.pathsKept (x : Case) (b : Beginning) (m : Machine Pt) (all : Bool := false) : Bool :=
  (x.nodeAt b.frame.point).all fun (gn, k, _, gb) => (gb.node k).callSite?.all fun site =>
    (x.prog.fn? site.callee).all fun f => f.body.isNone || f.boundary.refParams.all fun y =>
      !(comparedCovers f.boundary).any (fun (_, c) => c.root == .refParam y) ||
        (rootSel b.after.store b.act (.refParam y)).all fun u =>
          let o := x.states gn k
          let act := b.frame.act
          let st := b.before.store.recall m.store act
          match f.boundary.argument site.args y with
          | some (.ref paths) => paths.any fun a =>
              (x.real.selectedAt b.before b.frame gn k a).any (prefixSel u) && ((!all && !paramKept m f y) ||
                (o.resolve a).any fun l => l.heldAt o.tc values st act (fun _ => none) &&
                  l.targetHeld o.tc values st act (fun _ => none) &&
                  (l.select o.tc values st act (fun _ => none)).any (prefixSel u))
          | _ => false

/-- `SiblingsKeepArguments` of the `p`-th step: it keeps the argument paths of
every activation in use after it whose strand lies under another member of an
overlapped run than the stepping strand does. -/
def Case.siblingsKeep (x : Case) (bs : List Beginning) (t : Taken) (p : Nat) : Bool :=
  let members := t.after.members.filter (·.2.taken)
  let s := t.src.concerns
  let lost := fun (q : Nat) (m : Machine Pt) =>
    (bs.filter fun b => decide (b.index ≤ q) && !x.pathsKept b m).map (·.act)
  ((lost (p + 1) t.after).filter (inUse bs (p + 1) t.after)).all fun act =>
    (lost p t.before).contains act || !members.any fun (y, key) => members.any fun (z, key') =>
      y != z && key.origin == key'.origin && key.site == key'.site && y.isPrefixOf s && z.isPrefixOf act.1

/-- A control no node kind owns (`ownedByNoKind`). -/
def kindless : Control Pt → Bool
  | .call .. | .start .. | .host .. | .endExecution .. | .ret .. | .tail .. => false
  | _ => true

/-- The control is one the kind of its node ends with (`NodeRealized`). The host
writes through as many places as its row does. -/
def Case.kindRealized (x : Case) (f : Fn T Clause) (node : NodeView T) (ctl : Control Pt) : Bool :=
  match node, ctl with
  | .call site _, .host fn _ waits _ writes _ => (x.prog.fn? site.callee).any fun g =>
      g.host && fn == g.name && waits == g.boundary.waits &&
        writes.length == (g.boundary.row.filter fun e => e.cat == .writes).length
  | .call site _, .call e _ dests _ => (x.prog.fn? site.callee).any fun g =>
      !g.host && !site.starts && x.real.entry site.callee == some e && dests.length == g.boundary.results.length
  | .call site _, .start e _ dest _ walk => (x.prog.fn? site.callee).any fun g =>
      site.starts && x.real.entry site.callee == some e && (dest.isNone || g.boundary.results.length == 1) &&
        walk.isSome == dest.isNone
  | .ret _, .ret rs => rs.length == f.boundary.results.length
  | .tail _ _, .tail e _ _ => x.real.entry f.name == some e
  | .other, ctl => kindless ctl
  | _, _ => false

/-- A call's results go where its node says (`ResultsTo`). -/
def resultsTo (places : CodePath → List Place) (act : ActId) (contrib : List PathAccess) (dests : List Place) :
    Bool :=
  let targets := contrib.filter (·.write)
  if targets.isEmpty then
    dests.all fun d => d.path.isEmpty && match d.root with
      | .binding a _ => a == act
      | _ => false
  else dests.length == targets.length && (dests.zip targets).all fun (d, a) => (places a.path).contains d

/-- `RealizesCalls` at a step: the control is one of the node's kind, its
results go where the node says, and what it passes is what the node's arguments
name (`RefArgsRealized`, `ValueArgsRealized`). -/
def Case.controlRealized (x : Case) (t : Taken) : Bool :=
  match t.frame?, t.control? x.rows with
  | some (_, fr), some ctl =>
    match x.nodeAt fr.point with
    | none => true
    | some (fn, i, f, b) =>
      let resultsGo := fun (dests : List Place) =>
        resultsTo (x.real.placesAt t.before fr fn i) fr.act (b.contributes i) dests
      let returned := match ctl with
        | .call _ _ dests _ => resultsGo dests
        | .start _ _ dest _ _ => resultsGo dest.toList
        | .host _ _ _ dest _ _ => resultsGo [dest]
        | _ => true
      let passed : Option (List (String × Held)) :=
        match ctl with
        | .call _ args _ _ => some args
        | .start _ args _ _ _ => some args
        | .tail _ args _ => some args
        | _ => none
      let named :=
        match (b.node i).callSite?, passed with
        | some site, some args => (x.prog.fn? site.callee).any fun g =>
            decide (site.args.length ≤ args.length) && site.args.zipIdx.all fun (arg, k) =>
              match arg, args[k]?, g.boundary.params[k]? with
              | .ref paths, some (_, h), some q =>
                paths.any (fun a => h.targets == some (x.real.placesAt t.before fr fn i a)) &&
                  args.contains (entryName q.name, h)
              | .byValue _ _ _ y, some (_, .owned v), some _ => match v with
                | .int _ _ z => (ViewsFixture.positionSym y).all fun s => (values s : Int) == z
                | _ => true
              | _, _, _ => false
        | none, none => true
        | some _, none => match ctl with
          | .host .. => true
          | _ => false
        | _, _ => false
      x.kindRealized f (b.node i) ctl && returned && named
  | _, _ => true

/-- `ControlCellsStructural` of the entries: the code starts at a function with
a body, and each such function starts at its body's entry. -/
def Case.entriesPlaced (x : Case) : Bool :=
  Code.entry x.rows == (0, 0) && (x.prog[0]?).any (·.body.isSome) && x.prog.zipIdx.all fun (f, k) =>
    f.body.all fun b => b.numbered && x.real.entry f.name == some (k, 0) && x.site (k, 0) == some (f.name, b.entry)

/-- `ControlCellsStructural` at a step: it goes on at a successor of its node or
at a member's end, and members start at nodes the entry reaches or there. -/
def Case.goesOn (x : Case) (t : Taken) : Bool :=
  match t.frame?, t.control? x.rows with
  | some (_, fr), some ctl => (x.nodeAt fr.point).all fun (fn, i, _, b) =>
      let within := fun (js : List Nat) (n : Pt) => x.real.memberEnd n == some fn ||
        (x.site n).any fun (gn, j) => gn == fn && js.contains j
      ctl.continuations.all (within (b.succ i)) && ctl.memberEntries.all (within (reachableVertices b))
  | _, _ => true

/-- `MembersRealized` of the points: a member's end returns nothing, members
run at nodes of their function, and no function starts at either. -/
def Case.membersPlaced (x : Case) : Bool :=
  let neither := fun (pt : Pt) => (x.real.inMember pt).isNone && (x.real.memberEnd pt).isNone
  (x.ends.all fun pt => (x.site pt).isNone && (x.real.supplied pt).isNone && (x.real.inMember pt).isNone &&
    match Code.rowAt x.rows pt ([], 0) with
    | .finish (.ret []) => true
    | _ => false) &&
  (x.inRun.all fun pt => (x.site pt).any (·.1 == fnName pt.1)) &&
  (List.range x.prog.length).all fun k => neither (k, 0)

/-- `MembersRealized` at a step: members start and stay at member points, and
no other row goes on at one. -/
def Case.membersStay (x : Case) (t : Taken) : Bool :=
  match t.frame?, t.control? x.rows with
  | some (_, fr), some ctl => (x.nodeAt fr.point).all fun (fn, _, _, _) =>
      let member := fun (n : Pt) => x.real.inMember n == some fn || x.real.memberEnd n == some fn
      ctl.memberEntries.all member &&
        if x.real.inMember fr.point == some fn then !ctl.leaves && ctl.continuations.all member
        else ctl.continuations.all fun n => (x.real.inMember n).isNone && (x.real.memberEnd n).isNone
  | _, _ => true

/-- `SuppliedCodeConfined` of the points: a function with no body starts at a
point of its own, which is no node's. -/
def Case.suppliedPlaced (x : Case) : Bool :=
  x.prog.zipIdx.all fun (f, k) => f.body.isSome || f.host ||
    x.real.entry f.name == some (k, 0) && x.real.supplied (k, 0) == some f.name && (x.site (k, 0)).isNone

/-- `SuppliedCodeConfined` at a step: supplied code returns its results or
stays among its points. -/
def Case.suppliedConfined (x : Case) (t : Taken) : Bool :=
  match t.frame?, t.control? x.rows with
  | some (_, fr), some ctl => (x.real.supplied fr.point).all fun fn => (x.prog.fn? fn).any fun f =>
      match ctl with
      | .ret rs => rs.length == f.boundary.results.length
      | ctl => kindless ctl && ctl.memberEntries.isEmpty && ctl.continuations.all fun n => x.real.supplied n == some fn
  | _, _ => true

/-- `Boundary.NamesNoSummary` of every function, over types that carry no
invariant. -/
def Case.namesNoSummary (x : Case) : Bool :=
  x.prog.all fun f => (f.boundary.row.all fun e => !e.steps.any RStep.isBelow) &&
    (f.boundary.requires ++ f.boundary.ensures).all fun k => (ContractReads.reads k).all fun rd =>
      !rd.steps.any FootStep.isBelow

/-- The covers of each body resolve (`PathsResolveByStep.covers`, `own`); a call
substitutes each entry of its callee's row into a path that resolves to the
argument's location and steps of the entry's shapes (`call`, `called`); and a
self-tail transfer names its function (`selfTail`). -/
def Case.pathsSubstitute (x : Case) : Bool :=
  x.prog.all fun f => f.body.all fun b =>
    ((comparedCovers f.boundary).all fun (_, c) => ((x.states f.name b.entry).resolve c).isSome) &&
    (List.range b.nodes.length).all fun i =>
      (match b.node i with
        | .tail site facts => !facts.directSelf || site.callee == f.name
        | _ => true) &&
      (b.node i).callSite?.all fun site => (x.prog.fn? site.callee).all fun g => g.body.isNone ||
        g.boundary.row.all fun e => match g.boundary.argument site.args e.root with
          | some (.ref paths) => paths.all fun a =>
              let o := x.states f.name i
              match (x.states g.name 0).resolve ⟨.refParam e.root, e.steps⟩, o.resolve a,
                o.resolve { a with steps := a.steps ++ e.steps.map (substStep g.boundary site.args) } with
              | some (.path c), some (.path p), some (.path q) => q.root == p.root &&
                  q.steps.take p.steps.length == p.steps &&
                  (q.steps.drop p.steps.length).map StepR.shape == c.steps.map StepR.shape
              | some _, some _, _ => false
              | _, _, _ => true
          | _ => true

/-- No compared cover has a position for `CoverPositionsKeptAt` to speak of. -/
def Case.coversPlain (x : Case) : Bool :=
  x.prog.all fun f => (comparedCovers f.boundary).all fun (_, c) =>
    ((x.states f.name 0).resolve c).all fun l => l.allSteps.all fun s => s.syms.isEmpty

/-- `ParametersMissOpenedStatesAt`. -/
def Case.parametersMiss (x : Case) (m : Machine Pt) : Bool :=
  (running m).all fun (_, fr) => (x.nodeAt fr.point).all fun (fn, i, f, _) => f.boundary.refParams.all fun y =>
    (x.states fn i).openedNames.all fun a => (rootSel m.store fr.act (.refParam y)).all fun u =>
      (rootSel m.store fr.act (.state a)).all fun w => rootsIn u fun r => rootsIn w fun r' => r != r'

/-- `OpenedStatesApartAt`. -/
def Case.openedApart (x : Case) (m : Machine Pt) : Bool :=
  (running m).all fun (_, fr) => (x.nodeAt fr.point).all fun (fn, i, _, _) =>
    let opened := (x.states fn i).opened
    opened.all fun (a, t) => opened.all fun (a', t') => t == t' ||
      (rootSel m.store fr.act (.state a)).all fun u => (rootSel m.store fr.act (.state a')).all fun w =>
        rootsIn u fun r => rootsIn w fun r' => r != r'

/-- `LawfulCells` of every node of every case. -/
theorem states_lawful (x : Case) (fn : String) (i : Nat) : LawfulCells (x.states fn i).tc := OwnFixture.cells_lawful

/-- `StartArgsAreValues`, of the starts that ran. -/
def Case.startsPassValues (x : Case) (t : Taken) : Bool :=
  match t.control? x.rows with
  | some (.start _ args _ _ _) => args.all fun (_, h) => h.targets.isNone
  | _ => true

/-- `CallsJudgedTrulyAt`: at a call node, the verdicts EFF-5 takes stand on
those of the state's answers that are true at the machine, all of them given. -/
def Case.judgedTruly (x : Case) (m : Machine Pt) : Bool :=
  (running m).all fun (_, fr) => (x.nodeAt fr.point).all fun (fn, i, f, b) => (b.node i).callSite?.all fun site =>
    (x.prog.fn? site.callee).all fun g =>
      let o := (x.states fn i).withRow f.boundary
      let given := fun q => o.pr q && (q.isApart || q.holds cells values m.store fr.act)
      (comparedPairs (callAccesses g.boundary site.args) (footprint g.boundary site.args) (keySetReads site)).all
        fun (a, b) => !(a.access.write || b.access.write) ||
          match o.resolve a.access.path, o.resolve b.access.path with
          | some l, some l' => judgeLoc o.tc o.pr l l' != .disjoint || judgeLoc o.tc given l l' == .disjoint
          | _, _ => true

/-! ### What the reading of its sites gives -/

/-- The running frames of machine `m` that stand at a site, each with the
number of its members. Every site is taken. -/
def Case.atSites (x : Case) (m : Machine Pt) : List (Frame Pt × Nat) :=
  (running m).filterMap fun (st, fr) => match controlOf x.rows m st fr with
    | some (.overlap members _ _) => some (fr, members.length)
    | _ => none

/-- `PermittedChoice` at the last machine: the judgment permits the view of
each point a run was launched from. -/
def Case.permittedAt (x : Case) (m : Machine Pt) : Bool :=
  m.launches.all fun l => (x.reading.views l.2).permits x.judges

/-- `RunsViewedAt`. The states are the node's by construction. -/
def Case.viewed (x : Case) (m : Machine Pt) : Bool :=
  (x.atSites m).all fun (fr, n) => (x.nodeAt fr.point).isNone || match x.reading.views fr.point with
    | .run xs => xs.length == n && (List.range 4).all fun cell => (x.judges.accOf .statements xs cell).isNone
    | _ => false

/-- The locations of two members at a point that the judges separate
(`LaunchReading.Separated`). -/
def Case.separated (x : Case) (pt : Pt) : List (Loc T × Loc T) :=
  let v := x.reading.views pt
  let ids := List.range ((x.launches.lookup pt).getD []).length
  let places := fun (k : Nat) => (v.member k).accesses.filterMap (·.place)
  ids.flatMap fun k => (ids.filter (· != k)).flatMap fun k' => (places k).flatMap fun p =>
    (places k').filterMap fun q =>
      if x.judges.separate p q != .proved then none else
        match x.reading.loc pt p, x.reading.loc pt q with
        | some l, some l' => some (l, l')
        | _, _ => none

/-- `SeparatesAt` at each site a frame stands at. -/
def Case.separates (x : Case) (m : Machine Pt) : Bool :=
  (x.atSites m).all fun (fr, _) => (x.separated fr.point).all fun (l, l') =>
    judgeLoc (x.stateAt fr.point).tc (x.stateAt fr.point).pr l l' == .disjoint

/-- `LaunchesJudgedTrulyAt`: the verdicts stand on those of the state's answers
that are true at the machine, all of them given. -/
def Case.launchesTruly (x : Case) (m : Machine Pt) : Bool :=
  (x.atSites m).all fun (fr, _) => (x.separated fr.point).all fun (l, l') =>
    let o := x.stateAt fr.point
    judgeLoc o.tc o.pr l l' != .disjoint ||
      judgeLoc o.tc (fun q => o.pr q && (q.isApart || q.holds cells values m.store fr.act)) l l' == .disjoint

/-- The members of the runs an execution launched (`MemberBegins`), each with
its key. -/
def memberBegins (bs : List Beginning) : List (Beginning × MemberKey) :=
  bs.filterMap fun b => (b.after.members.find? fun y => b.act == (y.1, 0) && y.2.taken).map fun y => (b, y.2)

/-- `MembersListedAt`. Each position has one value throughout, so equal
locations read alike. -/
def Case.listed (x : Case) (ms : List (Machine Pt)) (bs : List Beginning) : Bool :=
  (memberBegins bs).all fun (b, key) => (ms.drop b.index).all fun m => (running m).all fun (_, fr) =>
    fr.act != b.act || (x.nodeAt fr.point).all fun (fn, i, _, body) =>
      (nodeContributes x.prog body i).all fun a => match a.path.root, (x.states fn i).resolve a.path with
        | .refParam _, some l => ((x.reading.views b.frame.point).member key.index).accesses.any fun u =>
            !u.own && (!a.write || u.use.writes) && (u.place.bind (x.reading.loc b.frame.point)) == some l
        | _, _ => true

/-- `MembersCallAt`. -/
def Case.membersCall (x : Case) (bs : List Beginning) : Bool :=
  (memberBegins bs).all fun (b, _) => bs.all fun b' => b'.frame.act != b.act ||
    (x.nodeAt b'.frame.point).all fun (_, i, _, body) => (body.node i).callSite?.isSome

/-- `MembersWaitAsViewedAt`. -/
def Case.membersWait (x : Case) (bs : List Beginning) : Bool :=
  (memberBegins bs).all fun (b, key) => bs.all fun b' => b'.frame.act != b.act ||
    (x.nodeAt b'.frame.point).all fun (_, i, _, body) =>
      (((body.node i).callSite?).bind fun site => x.prog.fn? site.callee).all fun g => !g.boundary.waits ||
        (match x.reading.views b.frame.point with
          | .run xs => decide (2 ≤ xs.length)
          | _ => false) && ((x.reading.views b.frame.point).member key.index).mayWait

/-- `OpensOnlyWhereWaiting`. -/
def Case.opensWait (x : Case) : Bool :=
  x.prog.all fun f => f.body.all fun b => (reachableVertices b).all fun i =>
    (x.states f.name i).opened.isEmpty || f.boundary.waits

/-- `MembersPassNoStateAt`. -/
def Case.membersPass (x : Case) (ms : List (Machine Pt)) (bs : List Beginning) : Bool :=
  (memberBegins bs).all fun (b, _) => ms.all fun m => (running m).all fun (_, fr) => fr.act != b.act ||
    (x.nodeAt fr.point).all fun (_, i, _, body) => (nodeContributes x.prog body i).all fun a =>
      match a.path.root with
      | .state _ => false
      | _ => true

/-- `CalleesOpenNoStateAt` of an execution, which `CallProof.calleesOpenNoState`
proves from the premises. -/
def Case.calleesClosed (x : Case) (h : List Taken) : Bool :=
  let ms := machines h
  let bs := beginnings h
  (memberBegins bs).all fun (b, _) =>
    let under := (begunFrom bs ms.length b.act).filter (· != b.act)
    ms.all fun m => (running m).all fun (_, fr) => !under.contains fr.act ||
      (x.site fr.point).all fun (fn, i) => (x.states fn i).opened.isEmpty

/-- `AnswersHoldAt`, which no premise asks for: a member that overlaps may end
an answer another's state still gives. -/
def Case.answersHold (x : Case) (m : Machine Pt) : Bool :=
  (running m).all fun (_, fr) => (x.nodeAt fr.point).all fun (fn, i, _, _) =>
    x.facts.all fun (pt, q) => pt != (x.number fn, i) || q.holds cells values m.store fr.act

/-- `FramesHoldReferencesAt`. -/
def referencesHeld (m : Machine Pt) : Bool :=
  m.strands.all fun y => y.frames.all fun h => heldWellFormed m.store h.act

/-- `PassedPathsStandAt`, of an activation a call node began. -/
def Case.passedStand (x : Case) (b : Beginning) : Bool :=
  (x.nodeAt b.frame.point).all fun (gn, k, _, gb) => (gb.node k).callSite?.all fun site =>
    (x.prog.fn? site.callee).all fun f => f.boundary.refParams.all fun y =>
      match f.boundary.argument site.args y with
      | some (.ref paths) => paths.any fun a =>
          let o := x.states gn k
          let act := b.frame.act
          let st := b.before.store.recall b.after.store act
          (rootSel b.after.store b.act (.refParam y)).any fun u =>
            (x.real.selectedAt b.before b.frame gn k a).any (prefixSel u) && (!paramKept b.after f y ||
              (o.resolve a).any fun l => l.heldAt o.tc values st act (fun _ => none) &&
                l.targetHeld o.tc values st act (fun _ => none) &&
                (l.select o.tc values st act (fun _ => none)).any (prefixSel u))
      | _ => (rootSel b.after.store b.act (.refParam y)).isNone

/-- The premises an execution does not meet, by name. An execution that stops
before the entry returns shows nothing, so that is listed too. -/
def Case.refused (x : Case) (h : List Taken) : List String :=
  let ms := machines h
  let bs := beginnings h
  let steps := h.zipIdx
  let checks : List (String × Bool) := [
    ("ends", ms.getLast?.any fun m => m.ended.isSome),
    ("Accepted", x.prog.all fun f => (fnCheck x.prog (x.states f.name) f).isNone),
    ("RealizesCalls", h.all x.controlRealized),
    ("ControlCellsStructural", x.entriesPlaced && h.all x.goesOn),
    ("MembersRealized", x.membersPlaced && h.all x.membersStay),
    ("SuppliedCodeConfined", x.suppliedPlaced && h.all x.suppliedConfined),
    ("ConstArgsUnwritten", constArgsUnwritten x.prog),
    ("PathsResolveByStep", x.pathsPlain && x.pathsSubstitute),
    ("NamesNoSummary", x.namesNoSummary),
    ("CoverPositionsKeptAt", x.coversPlain),
    ("ParametersMissOpenedStatesAt", ms.all x.parametersMiss),
    ("OpenedStatesApartAt", ms.all x.openedApart),
    ("StorageChangesNamedAt", steps.all fun (t, p) => x.changesNamed ms bs t p),
    ("StartArgsAreValues", h.all x.startsPassValues),
    ("RowsStayLocalIn", h.all (·.staysLocal x.rows)),
    ("ReferencesKept", x.referencesKept ms bs),
    ("PassedStatesHeldAt", ms.zipIdx.all fun (m, p) => x.statesHeld ms bs p m),
    ("PermittedChoice", ms.getLast?.all x.permittedAt),
    ("RunsViewedAt", ms.all x.viewed),
    ("SeparatesAt", ms.all x.separates),
    ("LaunchesJudgedTrulyAt", ms.all x.launchesTruly),
    ("MembersListedAt", x.listed ms bs),
    ("MembersCallAt", x.membersCall bs),
    ("MembersWaitAsViewedAt", x.membersWait bs),
    ("OpensOnlyWhereWaiting", x.opensWait),
    ("MembersPassNoStateAt", x.membersPass ms bs),
    ("CallsJudgedTrulyAt", ms.all x.judgedTruly),
    ("FramesHoldReferencesAt", ms.all referencesHeld),
    ("PassedPathsStandAt", bs.all x.passedStand)]
  (checks.filter fun c => !c.2).map (·.1)

/-- What refuses each execution of a case that loses a path, every way once. -/
def Case.refusals (x : Case) : List (List String) :=
  ((x.runs.filter (x.lostIn true prefixSel)).map x.refused).eraseDups

/-- What refuses each execution of a case in which a step under one member loses
a path passed for another (`SiblingsKeepArguments`), every way once. -/
def Case.brokenBy (x : Case) : List (List String) :=
  ((x.runs.filter fun h => !h.zipIdx.all fun (t, p) => x.siblingsKeep (beginnings h) t p).map x.refused).eraseDups

/-- What a case whose paths should stay fails of: a lost path, or a premise
some execution does not meet. -/
def Case.failures (x : Case) : List String :=
  (if x.lost then ["the conclusion"] else []) ++ (x.runs.flatMap x.refused).eraseDups

/-- The points whose rows run in no execution. -/
def Case.idleRows (x : Case) : List Pt :=
  let ran := (x.runs.flatMap fun h => h.filterMap fun t => t.frame?.map (·.2.point)).eraseDups
  (x.code.zipIdx.flatMap fun (rows, k) => (List.range rows.length).map fun i => (k, i)).filter fun pt =>
    !ran.contains pt

/-! ## Rows of code -/

def slot (w : Place) (k : Nat) : Place := w.below (Layout.slotPath k)
def lenOfWindow (w : Place) : Place := w.below [Layout.len]

/-- A row over the place the reference binding `y` holds. -/
def into (y : String) (k : Place → Row Pt) (a : ActId) : Row Pt :=
  .read (v a y) fun h =>
    match h with
    | .ref p _ => k p
    | _ => .outside "not a reference to one place"

/-- Place an element at the end of the window at `w`, then go on in one step. -/
def appendTo (w : Place) (next : Row Pt) : Row Pt :=
  .read (lenOfWindow w) fun h => .read (w.below [Layout.cap]) fun cap => .read (w.below [Layout.head]) fun head =>
    .write (slot w ((natOf head + natOf h) % natOf cap)) (.owned (u 7))
      (.write (lenOfWindow w) (.owned (u (natOf h + 1))) next)

/-- Take the last element of the `Slots` at `w`, whose head is 0, then go on in one step. -/
def takeFrom (w : Place) (next : Row Pt) : Row Pt :=
  .read (lenOfWindow w) fun h =>
    .consume (slot w (natOf h - 1)) fun _ => .write (lenOfWindow w) (.owned (u (natOf h - 1))) next

def goTo (p : Pt) : Row Pt := .finish (.goto p)

/-- A case whose functions of the given numbers wait. -/
def Case.waiting (x : Case) (fns : List Nat) : Case :=
  { x with prog := x.prog.zipIdx.map fun (f, k) =>
      if fns.contains k then { f with boundary := { f.boundary with waits := true } } else f }

/-- What a call binds: its arguments in order, then each reference argument
again as the parameter's entry target. -/
def bound (xs : List (String × Held)) : List (String × Held) :=
  xs ++ (xs.filter fun x => x.2.targets.isSome).map fun x => (entryName x.1, x.2)

def call (callee : Nat) (args : List (String × Held)) (resume : Pt) (dests : List Place := []) : Row Pt :=
  .finish (.call (callee, 0) (bound args) dests resume)

/-- Pass on both of the caller's own reference parameters. -/
def passOn (k : List (String × Held) → Row Pt) (a : ActId) : Row Pt :=
  .read (v a "x") fun x => .read (v a "w") fun w => k [("x", x), ("w", w)]

def exit : ActId → Row Pt := fun _ => .finish (.ret [statusOwned 0])
def leave : ActId → Row Pt := fun _ => .finish (.ret [])

/-! ## Programs -/

/-- A body of nodes in order, a node with no successor returning. -/
def bodyOf (nodes : List ViewsFixture.View) : Option (BodyView T) := some (ViewsFixture.body nodes)

def node (next : List Nat) (contributes : List PathAccess := []) : ViewsFixture.View := (.other, next, contributes)
def finished (contributes : List PathAccess := []) : ViewsFixture.View := (.ret [], [], contributes)

/-- The entry: it returns a status. -/
def main (nodes : List ViewsFixture.View) : Fn T Clause :=
  { name := fnName 0, boundary := bnd [] [] ["Status"],
    body := bodyOf (nodes ++ [(.ret [(.owned, "Status")], [], [])]) }

def lenPath (p : CodePath) : CodePath := { p with steps := p.steps ++ [.measure "len"] }
def partPath (p : CodePath) (w : WinPart) : CodePath := { p with steps := p.steps ++ [.part w] }

/-- What a placement at the end of the window at `p` contributes, and what
taking its last element does. -/
def appends (p : CodePath) : List PathAccess := [wr (lenPath p), wr (partPath p .next)]
def takes (p : CodePath) : List PathAccess := [wr (partPath p .last), wr (lenPath p)]

/-- `f(x: &u64, w: &window) reads(x), written`, with a body whose first node
contributes the row and whose last returns. -/
def pairFn (k : Nat) (window : T) (written : EffRow) (xTy : T := "u64") : Fn T Clause :=
  { name := fnName k, boundary := bnd [refP "x" xTy, refP "w" window] (ent .reads "x" [] :: written),
    body := bodyOf [node [1] (rd (par "x") :: written.map fun e => wr (par "w" e.steps)), finished] }

def writesLen : Entry := ent .writes "w" [.measure "len"]
def writesNext : Entry := ent .writes "w" [.part .next]
def writesLast : Entry := ent .writes "w" [.part .last]
def appendRow : EffRow := [writesLen, writesNext]
def takeRow : EffRow := [writesLast, writesLen]

/-- A window of `len` elements from slot `head` on, wrapped at `cap`. -/
def window (len cap : Nat) (head : Nat := 0) : Owned :=
  storage len cap head ((List.range cap).map fun k => if (k + cap - head) % cap < len then some (u k) else none)

/-- A window with its type and the slot that holds its element 3. -/
structure Shown where
  ty : T
  held : Owned
  third : Nat

def slots4 : Shown := { ty := "Slots<u64>", held := window 4 8, third := 3 }

/-- A ring whose head is at slot 6 of 8, so its element 3 is in slot 1. -/
def ring4 : Shown := { ty := "Ring<u64>", held := window 4 8 6, third := 1 }

/-- That ring at capacity 9, where its element 3 is in slot 0. -/
def wider : Owned := window 4 9 6

/-- The first node of an entry: `a` is the window `w`. -/
def initial (w : Owned) (a : ActId) : Row Pt := .write (v a "a") (.owned w) (goTo (0, 1))

/-- `f(&a[3], &a)` on the window `a`, the callee's code given by its rows. -/
def pairWith (a : Shown) (f : Fn T Clause) (callee : List (ActId → Row Pt)) (more : List (Fn T Clause) := [])
    (code : List (List (ActId → Row Pt)) := []) : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a" [.index "i"]], .ref [own "a"]], [2], [])], f] ++ more
  code := [[initial a.held,
      fun act => call 1 [("x", .ref (slot (v act "a") a.third)), ("w", .ref (v act "a"))] (0, 2), exit], callee] ++
    code
  roots := [[(.binding "a", a.ty)], [(.refParam "x", "u64"), (.refParam "w", a.ty)],
    [(.refParam "x", "u64"), (.refParam "w", a.ty), (.refParam "window", a.ty)]]
  facts := [((0, 1), .ltLen (.at 100) ⟨.binding "a", []⟩)]

def pairOn (a : Shown) (written : EffRow) (callee : List (ActId → Row Pt)) : Case :=
  pairWith a (pairFn 1 a.ty written) callee

/-! ## An append keeps the element beside it -/

/-- The callee's first node appends and its last returns. -/
def appending (k : Nat) : List (ActId → Row Pt) := [into "w" fun w => appendTo w (goTo (k, 1)), leave]

def appendOnce : Case := pairOn slots4 appendRow (appending 1)
def appendTwice : Case := pairOn slots4 appendRow [into "w" fun w => appendTo w (appendTo w (goTo (1, 1))), leave]
def appendOnRing : Case := pairOn ring4 appendRow (appending 1)

/-- `g(x, w)` passes both on to `f(x, w)`, which appends. -/
def passedOn : Case :=
  pairWith slots4
    { pairFn 1 "Slots<u64>" appendRow with
      body := bodyOf [(callTo 2 [.ref [par "x"], .ref [par "w"]], [1], []), finished] }
    [passOn fun args => call 2 args (1, 1), leave] [pairFn 2 "Slots<u64>" appendRow] [appending 2]

/-- `f(x, w)` appends and transfers to itself until `w` holds six elements. -/
def tailAppends : Case :=
  pairWith slots4
    { pairFn 1 "Slots<u64>" appendRow with
      body := bodyOf [node [1, 2] (rd (par "x") :: appends (par "w")),
        (tailTo 1 [.ref [par "x"], .ref [par "w"]], [], []), finished] }
    [into "w" fun w => appendTo w (.read (lenOfWindow w) fun h => goTo (1, if natOf h < 6 then 1 else 2)),
      passOn fun args => .finish (.tail (1, 0) (bound args) []), leave]

/-- `f(&a[page 0], &a)`, whose callee appends to the page of three elements. -/
def pageGrows : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a" [.page "k"]], .ref [own "a"]], [2], [])],
    pairFn 1 "Paged<u64>" appendRow "Range<u64>"]
  code := [[initial (window 3 8),
      fun a => call 1 [("x", .range (v a "a").run ([0, 1, 2].map (slot (v a "a")))), ("w", .ref (v a "a"))] (0, 2),
      exit], appending 1]
  roots := [[(.binding "a", "Paged<u64>")], [(.refParam "x", "Range<u64>"), (.refParam "w", "Paged<u64>")]]

/-- PRE-1's `place_back` on a `Slots<u64>`. -/
def placeBack? : Option (Fn Ty RelClause) :=
  Prelude.instanceOf "place_back" [Ty.prelude "Slots" [Ty.u64], Ty.u64]

/-- `place_back` as a definition the build supplies, its row the declared one. -/
def suppliedFn (t : T) : Fn T Clause :=
  { name := fnName 2, body := none,
    boundary := { bnd [refP "window" t, valP "value" "u64"] ((placeBack?.map (·.boundary.row)).getD []) ["unit"] with
      supplied := true } }

/-- The build's own rows of `place_back`. -/
def placeBackCode : List (ActId → Row Pt) :=
  match placeBack?.bind fun fn => Prelude.supplyWindow (P := Pt) (L3.actualCells (Inventory.of []) fun _ => none)
      fn [Ty.prelude "Slots" [Ty.u64], Ty.u64] winPlaceBack (2, 0) (2, 1) with
  | some d => [d.first]
  | none => []

/-- `f(x, w)` makes the call `let r = place_back(w, 0)` of a supplied
definition whose code is given. -/
def viaSupplied (a : Shown) (supplied : List (ActId → Row Pt)) : Case :=
  pairWith a
    { pairFn 1 a.ty appendRow with
      body := bodyOf [(callTo 2 [.ref [par "w"], litArg] 1, [1], [rd (par "x")]), finished] }
    [fun act => into "w" (fun p => call 2 [("window", .ref p), ("value", .owned (u 0))] (1, 1) [v act "r"]) act, leave]
    [suppliedFn a.ty] [supplied]

def suppliedAppend : Case := viaSupplied slots4 placeBackCode

/-! ### Inside an opened state -/

/-- `atomic s = &h { f(&s.0[3], &s.0) }`, where `s` is a struct of type `shape`
whose first field is the window. -/
def inState (shape : T) (a : Shown) (others : List Owned) (written : EffRow) (callee : List (ActId → Row Pt)) :
    Case := ({
    prog := [main [node [1], node [2],
      (callTo 1 [.ref [⟨.state "s", [.field "0", .index "i"]⟩], .ref [⟨.state "s", [.field "0"]⟩]], [3], []),
      node [4]],
    pairFn 1 a.ty written]
    code := [[
      fun act => .finish (.create .shared Owned.handles (strct (a.held :: others)) (v act "h") (0, 1)),
      fun act => .read (v act "h") fun h =>
        match h with
        | .owned (.handle o) => .write (v act "s") (.ref ⟨.state o, []⟩) (.finish (.atomicBegin o {} (0, 2)))
        | _ => .outside "not a handle",
      into "s" fun s => call 1 [("x", .ref (slot (s.below [0]) a.third)), ("w", .ref (s.below [0]))] (0, 3),
      fun _ => .finish (.atomicEnd (0, 4)), exit], callee]
    roots := [[(.state "s", shape), (.binding "h", "Shared")], [(.refParam "x", "u64"), (.refParam "w", a.ty)]]
    facts := [((0, 2), .ltLen (.at 100) ⟨.state "s", [.field 0]⟩)]
    opened := [(0, "s", shape)] } : Case).waiting [0]

def appendInState : Case := inState "Shelf" slots4 [] appendRow (appending 1)

/-! ### Beside a member of an overlapped run -/

/-- `h(w)` runs two members: one calls `f(&w[3])`, the other `g(w)`, which
launches a run of its own whose only member is `inner`, which contributes
`written`. -/
def besideMember (written : EffRow) (inner : Place → Row Pt) : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1, boundary := bnd [refP "w" "Slots<u64>"] (ent .reads "w" [] :: written),
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w" [.index "i"]]], [3], []),
        (callTo 3 [.ref [par "w"]], [3], []), finished] },
    { name := fnName 2, boundary := bnd [refP "x" "u64"] [ent .reads "x" []],
      body := bodyOf [finished [rd (par "x")]] },
    { name := fnName 3, boundary := bnd [refP "w" "Slots<u64>"] written,
      body := bodyOf [node [1, 2], node [2] (written.map fun e => wr (par "w" e.steps)), finished] }]
  code := [[initial (window 4 8), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
    [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]), ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
      into "w" fun w => call 2 [("x", .ref (slot w 3))] (1, 4),
      into "w" fun w => call 3 [("w", .ref w)] (1, 4), leave, leave],
    [leave],
    [into "w" fun w => .finish (.overlap [((3, 1), bound [("w", .ref w)])] [] (3, 2)), into "w" inner, leave, leave]]
  roots := [[(.binding "a", "Slots<u64>")], [(.refParam "w", "Slots<u64>")], [(.refParam "x", "u64")],
    [(.refParam "w", "Slots<u64>")]]
  facts := [0, 1].map fun k => ((1, k), .ltLen (.at 100) ⟨.refParam "w", []⟩)
  inRun := [(1, 1), (1, 2), (3, 1)]
  ends := [(1, 4), (3, 3)]
  launches := [((1, 0), [1, 2]), ((3, 0), [1])]

def memberAppends : Case := besideMember appendRow fun w => appendTo w (goTo (3, 3))

/-- `memberAppends`, whose `h(w)` creates a shared object after the run of two
members and opens it in an atomic statement. PAR-1 refuses a member that
contains a waiting step, and neither member does. The state is not among what
the members pass, though `OverlapAt.opened` names it at their nodes too. -/
def opensAfterRun : Case :=
  { memberAppends.waiting [0, 1] with
    prog := (memberAppends.waiting [0, 1]).prog.modify 1 fun f => { f with
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w" [.index "i"]]], [3], []),
        (callTo 3 [.ref [par "w"]], [3], []), node [4], node [5], node [6], node [7], finished] }
    code := memberAppends.code.set 1
      [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]), ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
        into "w" fun w => call 2 [("x", .ref (slot w 3))] (1, 8),
        into "w" fun w => call 3 [("w", .ref w)] (1, 8),
        fun act => .finish (.create .shared Owned.handles (strct [window 1 8]) (v act "h") (1, 4)),
        fun act => .read (v act "h") fun h =>
          match h with
          | .owned (.handle o) => .write (v act "s") (.ref ⟨.state o, []⟩) (.finish (.atomicBegin o {} (1, 5)))
          | _ => .outside "not a handle",
        fun _ => .finish (.atomicEnd (1, 6)),
        fun act => .finish (.scopeExit ["s", "h"] [(v act "h", Owned.handles)] (1, 7)), leave, leave]
    ends := [(1, 8), (3, 3)]
    opened := [(1, "s", "Shelf")] }

/-- The cases whose paths stay, with every premise met. -/
def kept : List (String × Case) :=
  [("one append", appendOnce), ("two appends in one node", appendTwice), ("an append on a ring", appendOnRing),
    ("the pair passed on", passedOn), ("a self-tail transfer", tailAppends), ("a page that grows", pageGrows),
    ("a supplied append", suppliedAppend), ("an append in an opened state", appendInState),
    ("an append by a nested member", memberAppends), ("an atomic statement after a run", opensAfterRun)]

#eval expectNone "argument paths that stay" (kept.flatMap fun x => x.2.failures.map fun f => s!"{x.1}: {f}")

/- A page's path selects the new element too, so the referent is a prefix of
its selection and not the whole of it. -/
#eval expectEq "a page's referent against its whole selection" (pageGrows.lost true sameSel) true

/- Rows cut before a window part refuse the pair, so a statement that took
`coarseCallsOk` as a premise would say nothing of it. -/
#eval expectEq "the cases whose calls EFF-5 accepts under rows cut before a window part"
  ((kept.filter fun x => coarseCallsOk x.2.prog x.2.states).map (·.1))
  ["an append by a nested member", "an atomic statement after a run"]

/-! ## Code that loses an argument's path -/

/-- A callee whose first step sets a word of the window `w` names. -/
def setting (word k : Nat) : List (ActId → Row Pt) :=
  [into "w" fun w => .write (w.below [word]) (.owned (u k)) (goTo (1, 1)), leave]

/-- The callee writes `w.len` alone and lowers it below the element. -/
def onlyLen : Case := pairOn slots4 [writesLen] (setting Layout.len 2)

/-- The callee's code writes a ring's `head` alone, while its body exhibits
`written`. -/
def onlyHead (written : EffRow) : Case := pairOn ring4 written (setting Layout.head 2)

/-- `f(x: &u64) reads(x)`. -/
def readsOne : Fn T Clause :=
  { name := fnName 1, boundary := bnd [refP "x" "u64"] [ent .reads "x" []],
    body := bodyOf [node [1] [rd (par "x")], finished] }

def readsOneCode : List (ActId → Row Pt) := [fun _ => goTo (1, 1), leave]
def readsOneRoots : List (List (SRoot × T)) := [[(.binding "a", "Slots<u64>")], [(.refParam "x", "u64")]]

/-- `f(&a[3])` returns, then `take_back(&a)`. -/
def takenAfter : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a" [.index "i"]]], [2], []), node [3] (takes (own "a"))], readsOne]
  code := [[initial (window 4 8), fun a => call 1 [("x", .ref (slot (v a "a") 3))] (0, 2),
      fun a => takeFrom (v a "a") (goTo (0, 3)), exit], readsOneCode]
  roots := readsOneRoots
  facts := [((0, 1), .ltLen (.at 100) ⟨.binding "a", []⟩)]

/-- `f(&a[3])` is started, and its starter takes the element back before the
join. -/
def startedWithReference : Case where
  prog := [main [node [1],
      (NodeView.call { callee := fnName 1, args := [.ref [own "a" [.index "i"]]], starts := true } 0, [2], []),
      node [3] (takes (own "a")), node [4]], readsOne]
  code := [[initial (window 4 8),
      fun a => .finish (.start (1, 0) (bound [("x", .ref (slot (v a "a") 3))]) none (0, 2)
        (some (resultListWalk cells []))),
      fun a => takeFrom (v a "a") (goTo (0, 3)), fun _ => .finish (.join (0, 4)), exit], readsOneCode]
  roots := readsOneRoots
  facts := [((0, 1), .ltLen (.at 100) ⟨.binding "a", []⟩)]

/-- In an opened state, the callee's code lowers the length while its body
exhibits `written`. -/
def lowersInState (written : EffRow) : Case := inState "Shelf" slots4 [] written (setting Layout.len 2)

/-- In an opened state, the callee's code overwrites the whole ring with one
of another capacity, while its body exhibits an append. -/
def overwritesInState : Case :=
  inState "RingPair" ring4 [window 0 8] appendRow [into "w" fun w => .write w (.owned wider) (goTo (1, 1)), leave]

/-- Supplied code with `place_back`'s row that lowers the length, and one that
overwrites the ring with one of another capacity. -/
def suppliedLowers : Case :=
  viaSupplied slots4 [into "window" fun w => .write (lenOfWindow w) (.owned (u 2)) (.finish (.ret [.unit]))]
def suppliedOverwrites : Case :=
  viaSupplied ring4 [into "window" fun w => .write w (.owned wider) (.finish (.ret [.unit]))]

/-- `f(x, w)` appends and then makes the call `w^ = g()`, which returns a
window of two elements, at a node that shows `shown`. -/
def returnsInto (shown : List PathAccess) : Case :=
  pairWith slots4
    { pairFn 1 "Slots<u64>" appendRow with
      body := bodyOf [node [1] (rd (par "x") :: appends (par "w")), (callTo 2 [] 1, [2], shown), finished] }
    [into "w" fun w => appendTo w (goTo (1, 1)), into "w" fun w => call 2 [] (1, 2) [w], leave]
    [{ name := fnName 2, boundary := bnd [] [] ["Slots<u64>"],
       body := bodyOf [(.ret [(.owned, "Slots<u64>")], [], [])] }]
    [[fun _ => .finish (.ret [window 2 8])]]

/-- `returnsInto` with a host function in place of `g`, whose call waits. While
it waits, the frame of `f` stands at the point after the call. -/
def hostReturnsInto (shown : List PathAccess) : Case :=
  let x := returnsInto shown
  { x with
    prog := x.prog.map fun f =>
      { f with
        body := if f.name == fnName 2 then none else f.body
        host := f.name == fnName 2
        boundary := { f.boundary with waits := true } }
    code := [(x.code[0]?).getD [], [into "w" fun w => appendTo w (goTo (1, 1)),
      into "w" fun w => .finish (.host (fnName 2) [] true w [] (1, 2)), leave]] }

/-- The callee's code sets what its first parameter was passed to the window. -/
def retargets : Case :=
  pairOn slots4 appendRow
    [fun a => .read (v a "w") fun h => .write (v a (entryName "x")) h (goTo (1, 1)), leave]

/-- The callee's code ends the statement its caller is in. -/
def endsWithin : Case := inState "Shelf" slots4 [] appendRow [fun _ => .finish (.atomicEnd (1, 1)), leave]

/-- A member of a nested run takes back the element the other member's callee
was passed. -/
def memberTakes : Case := besideMember takeRow fun w => takeFrom w (goTo (3, 3))

#eval expectEq "a length lowered with no element named" onlyLen.refusals [["StorageChangesNamedAt"]]
#eval expectEq "a head moved with an append shown" (onlyHead appendRow).refusals [["StorageChangesNamedAt"]]
/- A row that states the write of `head` is no row of a program either [EFF-1]. -/
#eval expectEq "a head moved by its own word" (onlyHead [ent .writes "w" [.measure "head"]]).refusals
  [["Accepted", "StorageChangesNamedAt"]]
#eval expectEq "a reference passed to a started call" startedWithReference.refusals [["StartArgsAreValues"]]
#eval expectEq "a length lowered in a state" (lowersInState appendRow).refusals [["StorageChangesNamedAt"]]
#eval expectEq "a length lowered in a state that no path of the body writes" (lowersInState []).refusals
  [["StorageChangesNamedAt"]]
#eval expectEq "a window overwritten in a state" overwritesInState.refusals [["StorageChangesNamedAt"]]
#eval expectEq "supplied code that lowers a length" suppliedLowers.refusals [["StorageChangesNamedAt"]]
#eval expectEq "supplied code that overwrites a window" suppliedOverwrites.refusals [["StorageChangesNamedAt"]]
#eval expectEq "a parameter's entry target set to the window" retargets.refusals [["ReferencesKept"]]
#eval expectEq "a statement ended by the call within it" (endsWithin.failures.contains "PassedStatesHeldAt") true

/- The write of a call's result is named at the call, so a body whose row leaves
it out is refused by EFF-2. Where the call's node shows no write, the code
realizes no such call, whose result would go to a binding of the caller
(`ResultsTo`), and the change of the window is one no node names. -/
#eval expectEq "a shorter window returned into the parameter"
  ((returnsInto [wr (par "w")]).refusals, (returnsInto []).refusals)
  ([["Accepted"]], [["RealizesCalls", "StorageChangesNamedAt"]])
/- The write a host makes is named at the node that made the call. -/
#eval expectEq "a shorter window a host returns into the parameter"
  ((hostReturnsInto [wr (par "w")]).refusals, (hostReturnsInto []).refusals)
  ([["Accepted"]], [["RealizesCalls", "StorageChangesNamedAt"]])

#eval expectNone "rows of a case that no execution runs"
  ((kept.map (·.2) ++ [onlyLen, onlyHead appendRow, startedWithReference, lowersInState appendRow, overwritesInState,
    suppliedLowers, suppliedOverwrites, returnsInto [], hostReturnsInto [], retargets, memberTakes, takenAfter]).zipIdx.flatMap
      fun (x, k) => x.idleRows.map fun pt => s!"case {k}: {pt}")

/-- `memberAppends` on a window of three elements, where `3 < w^.len`, which the
state still gives at the launch, is not true. -/
def shortAtLaunch : Case :=
  { memberAppends with
    code := (initial (window 3 8) :: ((memberAppends.code[0]?).getD []).drop 1) :: memberAppends.code.drop 1 }

/-- A member that launches a run of its own from its own node. -/
def launchesItself : Case where
  prog := [main [node [1, 3], node [2, 3], node [3]]]
  code := [[fun _ => .finish (.overlap [((0, 1), [])] [] (0, 3)), fun _ => .finish (.overlap [((0, 2), [])] [] (0, 4)),
    fun _ => goTo (0, 4), exit, leave]]
  roots := [[]]
  inRun := [(0, 1), (0, 2)]
  ends := [(0, 4)]
  launches := [((0, 0), [1]), ((0, 1), [2])]

/-- A group inside an atomic statement: `atomic s = &h` runs `f(&s.0)` and
`f(&s.1)` as two members, `f` an append to a ring. Each member reads `s` where
its starter holds it. -/
def membersInState : Case := ({
    prog := [main [node [1], node [2], node [3, 4, 5], (callTo 1 [.ref [⟨.state "s", [.field "0"]⟩]], [5], []),
        (callTo 1 [.ref [⟨.state "s", [.field "1"]⟩]], [5], []), node [6]],
      { name := fnName 1, boundary := bnd [refP "w" "Ring<u64>"] appendRow,
        body := bodyOf [node [1] (appends (par "w")), finished] }]
    code := [[
        fun act => .finish (.create .shared Owned.handles (strct [ring4.held, window 0 8]) (v act "h") (0, 1)),
        fun act => .read (v act "h") fun h =>
          match h with
          | .owned (.handle o) => .write (v act "s") (.ref ⟨.state o, []⟩) (.finish (.atomicBegin o {} (0, 2)))
          | _ => .outside "not a handle",
        fun _ => .finish (.overlap [((0, 3), []), ((0, 4), [])] [] (0, 5)),
        fun _ => into "s" (fun s => call 1 [("w", .ref (s.below [0]))] (0, 7)) ([], 0),
        fun _ => into "s" (fun s => call 1 [("w", .ref (s.below [1]))] (0, 7)) ([], 0),
        fun _ => .finish (.atomicEnd (0, 6)), exit, leave], appending 1]
    roots := [[(.state "s", "RingPair"), (.binding "h", "Shared")], [(.refParam "w", "Ring<u64>")]]
    opened := [(0, "s", "RingPair")]
    inRun := [(0, 3), (0, 4)]
    ends := [(0, 7)]
    launches := [((0, 2), [3, 4])] } : Case).waiting [0]

/-- `memberAppends` whose second member calls a function that has a state open
and waits. -/
def memberWaits : Case := { memberAppends.waiting [0, 1, 3] with opened := [(3, "s", "Shelf")] }

/-- Cases that break a premise no case above does: a callee that goes on where
its body does not, a member that starts at no member point, supplied code that
goes on in its caller, a cover that resolves nowhere, a row that names an unknown
descendant, one that names a position, a callee that opens again the state it was
passed, a state opened as two types, a call and a launch judged by a bound that
is not true, a view with a member too few, a member that launches a run itself,
one that calls a function that waits of which the view says nothing, a function
that has a state open and does not wait, and members that name a state their
starter opened. -/
def broken : List (String × Case) :=
  [("ControlCellsStructural", pairWith slots4
      { pairFn 1 "Slots<u64>" appendRow with
        body := bodyOf [node [2] (rd (par "x") :: appends (par "w")), finished, finished] } (appending 1)),
    ("MembersRealized", { memberAppends with inRun := [(1, 1), (1, 2)] }),
    ("SuppliedCodeConfined", viaSupplied slots4 [fun _ => goTo (1, 1)]),
    ("PathsResolveByStep", { appendOnce with roots := appendOnce.roots.take 1 }),
    ("NamesNoSummary", pairOn slots4 (ent .writes "w" [.below 0 "r"] :: appendRow) (appending 1)),
    ("CoverPositionsKeptAt", pairOn slots4 (ent .reads "w" [.index "i"] :: appendRow) (appending 1)),
    ("ParametersMissOpenedStatesAt", { inState "Shelf" slots4 [] appendRow
      [fun a => into "w" (fun w => .write (v a "s") (.ref ⟨w.root, []⟩) (goTo (1, 1))) a, leave] with
        opened := [(0, "s", "Shelf"), (1, "s", "Shelf")] }),
    ("OpenedStatesApartAt", { appendInState with opened := [(0, "s", "Shelf"), (0, "s", "Slots<u64>")] }),
    ("CallsJudgedTrulyAt", pairOn { slots4 with held := window 3 8 } appendRow (appending 1)),
    ("LaunchesJudgedTrulyAt", shortAtLaunch),
    ("RunsViewedAt", { memberAppends with launches := [((1, 0), [1]), ((3, 0), [1])] }),
    ("MembersCallAt", launchesItself),
    ("MembersWaitAsViewedAt", { memberWaits with unlisted := [2] }),
    ("OpensOnlyWhereWaiting", { memberAppends with opened := [(3, "s", "Shelf")] }),
    ("MembersPassNoStateAt", membersInState)]

#eval expectNone "premises that do not refuse the case that breaks them"
  ((broken.filter fun x => !x.2.failures.contains x.1).map (·.1))

/-- Whether some execution of a case has a state open below a member
(`CalleesOpenNoStateAt`). -/
def Case.opensBelow (x : Case) : Bool := x.runs.any fun h => !x.calleesClosed h

/- `CallProof.calleesOpenNoState`: no accepted case has a state open below a
member. A callee that has one either waits, and then the judgment refuses its
member, or is read as one that does not. -/
#eval expectEq "states open below a member"
  ((kept.filter fun x => x.2.opensBelow).map (·.1), memberWaits.opensBelow, memberWaits.failures,
    { memberAppends with opened := [(3, "s", "Shelf")] }.opensBelow,
    { memberAppends with opened := [(3, "s", "Shelf")] }.failures)
  ([], true, ["PermittedChoice"], true, ["OpensOnlyWhereWaiting"])

/- A group inside an atomic statement. Its members' activations hold no binding
`s`, so the paths they pass select nothing there, and their rows read the
binding of another activation: the premises that speak of either fail beside
`MembersPassNoStateAt`. -/
#eval expectEq "a group inside an atomic statement" (membersInState.failures, membersInState.opensBelow)
  (["the conclusion", "RealizesCalls", "RowsStayLocalIn", "MembersPassNoStateAt", "PassedPathsStandAt"], false)

/- The caller may take the element once the call has returned. Asked of every
activation that ever ran, the conclusion would be false of this program, which
meets every premise. -/
#eval expectEq "a removal after the return" (takenAfter.failures, takenAfter.lost false) ([], true)

/- PAR-1 permits no such overlap. An interleaving where the member takes the
element before the other member makes its call is refused by the path that call
passes too, which no longer stands. -/
#eval expectEq "a removal by a nested member"
  (memberTakes.refusals.contains ["PermittedChoice"],
    memberTakes.refusals.filter fun r => r != ["PermittedChoice"] && r != ["PermittedChoice", "PassedPathsStandAt"])
  (true, [])
#eval expectEq "a removal by a nested member, of the paths of the other" (memberAppends.brokenBy, memberTakes.brokenBy)
  ([], [["PermittedChoice"]])

/-! ## A removal beside an element [EFF-5] -/

def arrayA : RPlace T := ⟨.binding "a", []⟩

/-- EFF-5's verdict on `f(&a[..], &a)` for a callee that reads the first
argument and writes `written` through the second. -/
def accepts (arg : List RStep) (facts : List (Query T)) (written : EffRow) : Bool :=
  let x : Case := { appendOnce with facts := facts.map fun q => ((0, 1), q) }
  (eff5Check (x.states (fnName 0) 1) (pairFn 1 "Slots<u64>" written).boundary
    { callee := fnName 1, args := [.ref [own "a" arg], .ref [own "a"]] }).isNone

/- An append is accepted beside each argument, a removal beside neither, though
the range `a[4..4]` has no element. -/
#eval expectEq "EFF-5 beside an element"
  ([appendRow, takeRow].map (accepts [.index "i"] [.ltLen (.at 100) arrayA])) [true, false]
#eval expectEq "EFF-5 beside an empty range"
  ([appendRow, takeRow].map (accepts [.range "j" "j"] [.leLen (.at 101) arrayA, .le (.at 101) (.at 101)])) [true, false]

/-- What `x` selects lies in no slot of the window at `w`, and `x` is no range
over it. -/
def outsideSlots (w : Place) (x : Sel) : Bool :=
  x.places.all (fun p => !(w.below [Layout.slots]).covers p) &&
    x.base?.all fun (b : RunBase) => b.toPlace != w && !(w.below [Layout.slots]).covers b

/-- An activation whose `w` is the window `a` and whose `x` is `held`. -/
def activation (held : Held) : Store :=
  { roots := [(.binding ([], 0) "a", .owned (window 4 8)), (.binding ([], 1) (entryName "x"), held),
      (.binding ([], 1) (entryName "w"), .ref (v ([], 0) "a"))],
    acts := [([], 1), ([], 0)] }

/-- For the covers `x`, `w.last` and `w.len`: whether each written one is
beside `x` and clear of what the other's shorter path ends at (`CoversApart`),
and whether `x`'s referent is outside the slots of the window. -/
def clauses (held : Held) : Option (Bool × Bool × Bool) := do
  let sel := fun (y : String) (s : List (StepR T)) => concretize cells values (activation held) ([], 1) ⟨.refParam y, s⟩
  let x ← sel "x" []
  let w ← sel "w" []
  let last ← sel "w" [.part "Slots<u64>" .last]
  let len ← sel "w" [.measure Layout.len]
  let misses := fun (p q : Sel) => p.places.all fun a =>
    q.places.all (fun b => !a.overlaps b) && q.base?.all fun (b : RunBase) => !a.covers b
  let clears := fun (p q : Sel) => !p.holds q.storage
  return ([last, len].all fun p => misses p x && misses x p,
    clears x w && [last, len].all fun p => clears p x, outsideSlots w.storage x)

/- The clauses that ask of places alone hold beside an empty range over the
window, and the one on the window's slots does not. -/
#eval expectEq "an empty range over a window whose last element is written"
  (clauses (.range (v ([], 0) "a").run [])) (some (true, true, false))
#eval expectEq "the last element beside itself"
  ((clauses (.ref (slot (v ([], 0) "a") 3))).map fun c => (c.1, c.2.2)) (some (false, false))
#eval expectEq "a range over another window" (clauses (.range (v ([], 0) "b").run [])) (some (true, true, true))

/-! ## The operations' rows [OP-10, OP-17, PRE-1] -/

namespace Operations

open WindowVectors (mk slotsTy ringTy elemTy e u64)

def pagedTy : Ty := Ty.prelude "Paged" [elemTy]

/-- Each storage row with the type arguments and operands of one application. -/
def applications : List (WindowRow × List Ty × Option (List Owned)) :=
  let ring := mk ringTy [1, 2, 3] 5 3
  let slots := mk slotsTy [1, 2, 3] 5 0
  [(winPlaceBack, [slotsTy, elemTy], slots.map fun w => [w, e 9]),
    (winPlaceBack, [ringTy, elemTy], ring.map fun w => [w, e 9]),
    (winTakeBack, [ringTy, elemTy], ring.map fun w => [w]),
    (winInsertAt, [ringTy, elemTy], ring.map fun w => [w, u64 1, e 9]),
    (winRemoveAt, [ringTy, elemTy], ring.map fun w => [w, u64 1]),
    (winAppend, [ringTy, slotsTy], (mk ringTy [1] 5 2).bind fun d => slots.map fun w => [d, w]),
    (winSplitOff, [ringTy, slotsTy], ring.bind fun w => (mk slotsTy [] 4 0).map fun d => [w, u64 1, d]),
    (winGrow, [elemTy], slots.map fun w => [rebox w, u64 7]),
    (winGrowPaged, [elemTy], (mk pagedTy [1, 2] 4 0).map fun w => [rebox w, u64 8]),
    (winPlaceFront, [ringTy, elemTy], ring.map fun w => [w, e 9]),
    (winTakeFront, [ringTy, elemTy], ring.map fun w => [w]),
    (winClear, [ringTy, elemTy], ring.map fun w => [w])]

/-- What an operation did to one window: whether its `len` fell or its `head`
moved, and whether its `cap` changed. -/
def changes (before after : Owned) : Bool × Bool :=
  let word := fun (w : Owned) (i : Nat) => natAt? ((unbox w).getD w) [i]
  let falls := match word before Layout.len, word after Layout.len with
    | some k, some k' => decide (k' < k)
    | _, _ => true
  (falls || word before Layout.head != word after Layout.head, word before Layout.cap != word after Layout.cap)

/-- What a row says too little of, where the operation leaves its windows with
the second content: no write names a word of a window but its `len`; a window
whose `len` falls or `head` moves is written whole or has its `last` or `filled`
part written; and one whose `cap` changes is written whole. -/
def problems (row : EffRow) (windows : List (String × Owned × Owned)) : List String :=
  let written := row.filter fun e => e.cat == .writes
  let words := written.filter fun e =>
    match e.steps.getLast? with
    | some (.measure m) => m != "len"
    | _ => false
  words.map Entry.text ++ windows.flatMap fun (x, before, after) =>
    let whole := written.any fun e => e.root == x && e.steps == []
    let taken := written.any fun e => e.root == x && (e.steps == [.part .last] || e.steps == [.part .filled])
    let c := changes before after
    (if c.1 && !(whole || taken) then [s!"{x}: its elements leave or move"] else []) ++
      (if c.2 && !whole then [s!"{x}: its capacity changes"] else [])

/-- One application: the row PRE-1 declares and each window parameter's
content before and after. -/
def applied (op : WindowRow) (types : List Ty) (args : List Owned) :
    Option (EffRow × List (String × Owned × Owned)) := do
  let fn ← Prelude.instanceOf op.op.spelling types
  let params := fn.boundary.params
  let result ← op.eval Layouts.machine (params.map (·.type)) args
  let windows := (params.zip args).filter fun x => x.1.mode != .owned
  guard (windows.length == result.windows.length)
  return (fn.boundary.row, (windows.zip result.windows).map fun x => (x.1.1.name, x.1.2, x.2))

/-- The problems of each operation's declared row, changed by `change`. -/
def checked (change : EffRow → EffRow) : List (String × List String) :=
  applications.map fun (op, types, args) => (op.op.spelling,
    match args.bind (applied op types) with
    | some (row, windows) => problems (change row) windows
    | none => ["not applied"])

#eval expectNone "the declared rows of the window operations"
  ((checked id).flatMap fun x => x.2.map fun p => s!"{x.1}: {p}")

/-- A row that writes the length and the next slot of each window alone. -/
def onlyAppends (row : EffRow) : EffRow :=
  ((row.filter fun e => e.cat == .writes).map (·.root)).eraseDups.flatMap fun x =>
    [ent .writes x [.measure "len"], ent .writes x [.part .next]]

/- Such a row is wrong of each operation that takes or moves elements or
changes the capacity. -/
#eval expectEq "the operations of which an append's row says too little"
  ((checked onlyAppends).filterMap fun x => if x.2.isEmpty then none else some x.1)
  ["take_back", "remove_at", "append", "split_off", "grow", "grow_paged", "place_front", "take_front", "clear"]

#eval expectEq "a row that writes a capacity"
  ((checked fun row => row ++ [ent .writes "window" [.measure "cap"]]).all fun x => !x.2.isEmpty) true

/-- The windows chapter 7 reads as losing elements or gaining them among the
filled slots (`windowChanges`), for a row whose parameters are `Slots`. -/
def changing (row : EffRow) : List String :=
  let params := (row.map (·.root)).eraseDups.map fun x => (x, "Slots<u64>", BindMode.ref)
  let c : Ctx T := { tc := cells, pr := fun _ _ => false, node := 0, body := { params } }
  let writes := (row.filter fun e => e.cat == .writes).filterMap fun e =>
    (readSteps "Slots<u64>" e.steps).map fun s => (⟨.refParam e.root, s⟩ : RPlace T)
  (windowChanges c writes).filterMap fun x =>
    match x.1.root with
    | .refParam y => some y
    | _ => none

/-- The windows that lose elements, are not written whole, and are none
chapter 7 reads as changed, with each operation's row changed by `change`. -/
def unread (change : EffRow → EffRow) : List String :=
  applications.flatMap fun (op, types, args) =>
    match args.bind (applied op types) with
    | none => ["not applied"]
    | some (row, windows) => windows.filterMap fun (x, before, after) =>
        if (changes before after).1 && !(change row).contains (ent .writes x []) && !(changing (change row)).contains x
        then some s!"{op.op.spelling}: {x}" else none

#eval expectNone "a removal chapter 7 does not read of a declared row" (unread id)
#eval expectEq "a removal chapter 7 does not read of an append's row" (unread onlyAppends)
  ["take_back: window", "remove_at: window", "append: source", "split_off: source", "place_front: window",
    "take_front: window", "clear: window"]

end Operations

end ArgumentRuns
