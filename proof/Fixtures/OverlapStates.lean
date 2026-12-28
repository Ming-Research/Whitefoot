import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Whitefoot.OverlapCase
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseSchedules
import Whitefoot.ReadyArrivals
import Whitefoot.RootPlaces
import Whitefoot.StateAnswers
import Whitefoot.DescribeStatements

/-!
# The states of a program with an overlap site, executed in order

A site's members run as activations of their own even where the site's
permission is not taken, one after another [PAR-1]. Each is a statement of the
activation that reached the site, and the state of its point is that
activation's. The checks here run programs with sites in order to their end:

- every root the state at an arrival's point gives a content is there, as
  `ArrivalsCoveredIn` reads the arrival, at the members' entries and at their
  return points as at every other point;
- each arrival is where the edges of the symbolic code lead from the arrival
  before it in the same activation, `steps`: the beginning of a site changes
  nothing, a member's return is the point after its statement's call, and the
  second member goes on from what the first left;
- the row that begins a site is none of which `CallsTake` speaks, since it
  evaluates no argument, and a member's entry's is one;
- every machine is one `SiteFrames` describes: the frames of a strand are of
  origins it runs, and the activation that reached a site waits below its
  members.

The programs are the first overlap case, a site at the end of a conditional's
arm, one that is a loop's body, one that ends a scope, one that begins where the
arms of a conditional join, and one in a function that a member calls. Each runs again with statements that release their calls'
results.
The controls read a member in its own activation, begin the second member in
the store before the first, alter a state, and count a strand's activations by
its own number alone: each is refused.
-/

namespace OverlapStatesProbe

open Kernel Fixture

/-! ## The first overlap case, as the arrivals' statement reads it -/

def sym : SrcCode firstCaseStateSetting :=
  srcCode overlapCaseParams (stateParamsOf overlapCaseParams overlapCaseSource) overlapCaseSource

/-- The machines of a run of the root context under an environment, newest
first, for at most `n` steps after `ms`. -/
def machines {C : Type} [Code C SourcePt] (c : C) (env : Env) :
    Nat → List (Machine SourcePt) → List (Machine SourcePt)
  | 0, ms => ms
  | n + 1, ms =>
    match ms.head?.bind fun m => stepBy c env m [] with
    | some m => machines c env n (m :: ms)
    | none => ms

/-- The machines of the run that overlaps nothing, from its start. -/
def inOrder {C : Type} [Code C SourcePt] (c : C) : List (Machine SourcePt) :=
  fromStart (machines c {} 200 [Machine.start c])

/-- The arrivals of that run, as `ArrivalsCoveredIn` reads them. -/
def arrivals {C : Type} [Code C SourcePt] (c : C) : List (SourcePt × ArrivalAt firstCaseStateSetting) :=
  readyArrivals firstCaseStateSetting ValidityDigest.ofTrace sym.joinOf sym.preds sym.opens referentBinding (inOrder c)

/-- Each root whose content a state gives and an arrival's store lacks. The
contents read are literals', which no valuation changes. -/
def missing {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) : List String :=
  let v : SValuation := { base := fun _ => none, own := fun _ => none, took := fun _ => none, place := fun _ => none }
  st.roots.filterMap fun (r, ver) =>
    match contentIn (evalAll σ v st) ver, (a.place r).bind a.store.get? with
    | some _, none => some r
    | _, _ => none

/-- Each arrival at a point with no state, and each root missing at one: the
point's position and phase and the root's name. -/
def uncovered {C : Type} [Code C SourcePt] (c : C) : List (SPos × Nat × String) :=
  (arrivals c).flatMap fun (pt, a) =>
    match stateAt sym firstCaseDerives (SPt.of pt) with
    | none => [(pt.pos, pt.phase, "no state")]
    | some st => (missing st a).map (pt.pos, pt.phase, ·)

/-- The arrivals at members' entries and return points. -/
def atMembers {C : Type} [Code C SourcePt] (c : C) : List (SPos × Nat) :=
  (arrivals c).filterMap fun (pt, _) =>
    if pt.callAct?.isSome then some (pt.pos, pt.phase) else none

/-- Whether the run ends. -/
def whole {C : Type} [Code C SourcePt] (c : C) : Bool := ((inOrder c).getLast?.bind (·.ended)).isSome

-- The run is whole, and arrives at both members' entries and return points.
#guard whole overlapCaseCode
#guard atMembers overlapCaseCode == [([2], 0), ([2], 3), ([3], 0), ([3], 3)]
#guard uncovered overlapCaseCode == []
#guard whole overlapCasePlainCode
#guard atMembers overlapCasePlainCode == []
#guard uncovered overlapCasePlainCode == []

/-- How chapter 7's questions read the case's arrivals. -/
def answers : ArrivalReading firstCaseStateSetting SourcePt :=
  { history := ValidityDigest.ofTrace, joinOf := sym.joinOf, preds := sym.preds, opens := sym.opens,
    referent := referentBinding }

/-- The members' points at which `ArrivalReading.readAt` finds an arrival with
every root its point's state gives, along the run in order. -/
def answered : List (SPos × Nat) :=
  let ms := inOrder overlapCaseCode
  (ms.zip (arrivalRecords sym.joinOf sym.preds sym.opens ms)).flatMap fun (m, w) =>
    (readyOf m).filterMap fun (s, f) => do
      guard f.point.callAct?.isSome
      let a ← answers.readAt w s f m
      let st ← stateAt sym firstCaseDerives (SPt.of f.point)
      guard (missing st a).isEmpty
      return (f.point.pos, f.point.phase)

#guard answered == [([2], 0), ([2], 3), ([3], 0), ([3], 3)]

/-- Whether every machine of a run took no group's permission (`NoneTaken`). -/
def noneTaken (ms : List (Machine SourcePt)) : Bool := ms.all fun m => m.members.all fun x => !x.2.taken

-- The run in order takes none; the one that overlaps the site does, and
-- nothing here is said of it.
#guard noneTaken (inOrder overlapCaseCode)
#guard !noneTaken (machines overlapCaseCode overlapTaken 60 [Machine.start overlapCaseCode])

/-- Whether a member's return stands on the way along its statement's edge. -/
def midCall (pt : SourcePt) : Bool := pt.callAct?.isSome && pt.phase == memberReturnPhase

/-! ## Each step is its symbolic step -/

section Steps

variable {σ : StateSetting}

/-- A code with sites, and the symbolic code of its source, with its states. -/
structure Subject (σ : StateSetting) where
  code : SiteCode
  F : FactsSpec σ
  states : List (SPt × State σ)

def Subject.state (S : Subject σ) (p : SPt) : Option (State σ) := S.states.lookup p

/-- An arrival of the run: its machine, with the records and the activations'
witnesses there, whether it begins a site, and, where it is a callee's return,
the store before the return and the value returned. -/
structure Visit where
  m : Machine SourcePt
  records : ArrivalState SourcePt
  strand : StrandId
  frame : Frame SourcePt
  wit : Wit
  launch : Bool
  given : Option (Store × Owned)

/-- An arrival as STATE-1 reads it. -/
def Subject.read (S : Subject σ) (x : Visit) : ArrivalAt σ :=
  arrivalRead σ S.F.hist S.F.referent (some x.records) x.strand x.frame x.m

/-- The valuation of an arrival under a witness of its activation. -/
def Subject.value (S : Subject σ) (x : Visit) (w : Wit) : SValuation :=
  witnessValuation S.F.src (S.read x) x.frame.readAct (PointReading.statement x.frame.point) w

/-- What the run carries from machine to machine: the machine, the records,
each activation's witness, the value a call gave a member whose statement's
edge has not ended, the arrivals so far and what is wrong with them. -/
structure Carried where
  prev : Option (Machine SourcePt) := none
  records : ArrivalState SourcePt := []
  wits : List (ActId × Wit) := []
  owed : List (ActId × Owned) := []
  visits : List Visit := []
  problems : List String := []

/-- The value the row of the frame that stepped returned, where it is a
callee's. -/
def Subject.returned (S : Subject σ) (prev : Machine SourcePt) (a : StepArrival SourcePt) : Option (Store × Owned) := do
  guard (a.how == .back)
  let f ← a.stepped
  let st ← prev.strand? a.strand
  match execRow st.reach (Code.rowAt S.code f.point f.act) prev.store [] with
  | .ok _ _ (.ret [v]) => some (prev.store, v)
  | _ => none

/-- The run after one arrival into `m`, whose records are `records`. The
witness of an activation goes along the edges of its statements: a site's
beginning takes none, and a member's return is on the way along one, which the
next arrival ends. -/
def Subject.arrive (S : Subject σ) (records : ArrivalState SourcePt) (m : Machine SourcePt) (k : Carried)
    (a : StepArrival SourcePt) : Carried :=
  let act := a.frame.readAct
  let pt := a.frame.point
  let here := PointReading.statement pt
  let launch := a.how == .enter && pt.callAct?.isSome
  let given := k.prev.bind fun prev => S.returned prev a
  let owed := (given.map fun x => (act, x.2)).toList ++ k.owed
  let old := (k.wits.lookup act).getD { last := here }
  let visit := fun (w : Wit) =>
    ({ m, records, strand := a.strand, frame := a.frame, wit := w, launch, given } : Visit)
  let (w, problems) :=
    if launch || midCall pt || (k.wits.lookup act).isNone then (old, [])
    else
      match S.F.sym.arrive old.last here, S.state (SPt.of pt) with
      | [x], some st =>
        let w := match x.result.bind fun name => (owed.lookup act).map (name, ·) with
          | some (name, v) => { old with own := (name, .owned v) :: old.own.filter (·.1 != name) }
          | none => old
        let read := S.read (visit old)
        ({ w.after S.state st x read (S.value (visit old)) (rootHeldBy S.F.referent read.entry m.store read.place act) with
            last := here }, [])
      | es, st => ({ old with last := here },
          [s!"{es.length} edges from {old.last.pos}, {old.last.phase} to {pt.pos}, {pt.phase}, state {st.isSome}"])
  { k with
    owed := if midCall pt then owed else owed.filter (·.1 != act)
    wits := (act, w) :: k.wits.filter (·.1 != act)
    visits := k.visits ++ [visit w]
    problems := k.problems ++ problems }

/-- Whether a point launches a site with what its members are given: the step
that reads those comes from the same statement, and the symbolic code has no
edge for it (#2117). -/
def launching (pt : SourcePt) : Bool :=
  match pt.caller with
  | some (.launch _ _ _) => true
  | _ => false

/-- The arrivals of the run in order, but at a point that launches a site: the
activation stands at the statement it arrived at before. -/
def Subject.run (S : Subject σ) : Carried :=
  (inOrder S.code).foldl (init := {}) fun k m =>
    let as := (match k.prev with
      | none => startArrivals m
      | some prev => stepArrivals prev m).filter fun a => !launching a.frame.point
    let records := arrivalsInto S.F.sym.joinOf S.F.sym.preds S.F.sym.opens k.records as m
    let k := as.foldl (S.arrive records m) k
    { k with prev := some m, records }

variable [DecidableEq σ.Ty]

open StatementInstances

/-- The arrival and the valuation at `q` after the edges of the symbolic code
from `p`, found from `q` backwards, each state on the way covering what its
edge leaves. The values the acts make, and those the machine gave, are taken
from `later`. A call that enters a function has the store and the value
`called`; one a row makes in place has what its operation gives. -/
def Subject.reach (S : Subject σ) (later : SValuation) (called : Option (Store × Owned)) (p : SPt) (a0 : ArrivalAt σ)
    (v0 : SValuation) : Nat → SPt → Option (ArrivalAt σ × SValuation)
  | 0, _ => none
  | n + 1, q =>
    if q = p then some (a0, v0) else
    let along := fun (r : SPt) (acts : List (Act σ)) =>
      (S.reach later called p a0 v0 n r).bind fun x => (S.state r).bind fun st => takeActs later st acts x.1 x.2
    let covered := fun (x : ArrivalAt σ × SValuation) =>
      (S.state q).bind fun st => if coversB st x.1 x.2 then some (x.1, placed x.2 x.1) else none
    match SymCode.into S.F.sym q with
    | .step r acts => (along r acts).bind covered
    | .invariant r acts _ _ => (along r acts).bind covered
    | .join j _ inputs =>
      (later.took j).bind fun i => inputs[i]?.bind fun (r, acts) => (along r acts).bind fun x =>
        covered ({ x.1 with took := fun y => if y == j then some i else x.1.took y }, x.2)
    | .header e eacts h =>
      let input := headerInput S.F.sym p q e eacts
      (S.state e).bind fun entering => (along input.1.1 input.1.2).bind fun x =>
        let st := entering.applyAll eacts
        let v := placed (renewed st x.2 later) x.1
        if keepsB st x.2 v && ((h.rootValues st x.1).all fun z => sameHeld (v.own z.1) z.2) &&
          binderB h st x.1 input.2
        then covered (x.1, v) else none
    | .continuation r before info after =>
      (S.state r).bind fun st => (along r before).bind fun x =>
        let st := st.applyAll before
        let gives := match called with
          | some g => some g
          | none => ((argsOf st x.2 info).bind (σ.apply info.callee)).map (x.1.store, ·)
        gives.bind fun (store, result) =>
          let a := { x.1 with store }
          let v := placed ((renewed st x.2 later).supply [(info.result, some (.owned result))]) a
          let back := callContinuation σ st info
          if keepsB st x.2 v && coversB back a v then (takeActs later back after a v).bind covered else none
    | .entry _ => none

/-- Whether an arrival is another at every root of a state, and at the name of
what each root refers to. -/
def alike (st : State σ) (a b : ArrivalAt σ) : Bool :=
  (namesOf st).all fun r => a.place r == b.place r && (a.place r).all fun p => sameHeld (a.store.get? p) (b.store.get? p)

/-- One step of an activation: the arrival before, and the one it leads to,
with the valuation the edges leave there, none where they do not lead there. -/
structure Passed where
  before : Option Visit
  here : Visit
  value : Option SValuation

/-- The steps of the arrivals `xs`, given each activation's last arrival and
the valuation there. The values an unfinished edge makes are those of the
witness the activation has once the edge has ended. -/
def Subject.stepsFrom (S : Subject σ) :
    List ((StrandId × ActId) × Visit × SValuation) → List Visit → List Passed
  | _, [] => []
  | lasts, x :: xs =>
    let key := recordKey x.strand x.frame
    let ended := if midCall x.frame.point then
        ((xs.find? fun y => recordKey y.strand y.frame == key).map (·.wit)).getD x.wit
      else x.wit
    let a := S.read x
    let own := S.value x ended
    let q := SPt.of x.frame.point
    match lasts.lookup key with
    | none =>
      let ok := (S.state q).any fun st => coversB st a own
      { before := none, here := x, value := if ok then some own else none } ::
        S.stepsFrom ((key, x, own) :: lasts) xs
    | some (y, v0) =>
      let value := (S.reach own x.given (SPt.of y.frame.point) (S.read y) v0 8 q).bind fun z =>
        (S.state q).bind fun st => if alike st z.1 a && coversB st a z.2 then some (placed z.2 a) else none
      { before := some y, here := x, value } ::
        S.stepsFrom ((key, x, if midCall x.frame.point then value.getD own else own) ::
          lasts.filter (·.1 != key)) xs

def Subject.steps (S : Subject σ) : List Passed := S.stepsFrom [] S.run.visits

/-- Whether the row at an arrival that returns a value, by no call of its own,
is at an end of the symbolic code that names the value; none at another row. -/
def Subject.ends (S : Subject σ) (x : Visit) : Option Bool := do
  let st ← x.m.strand? x.strand
  let .ok _ _ (.ret [v]) := execRow st.reach (Code.rowAt S.code x.frame.point x.frame.act) x.m.store [] | none
  let p := SPt.of x.frame.point
  let own := S.value x x.wit
  return S.F.sym.exits.any fun e => { e.point with tag := "" } == p &&
    (S.reach own none p (S.read x) own 8 e.point).any fun z =>
      (S.state e.point).any fun st => sameHeld (contentIn (evalAll σ z.2 st) (st.canon e.value)) (some (.owned v))

def label (x : Visit) : String :=
  s!"{x.frame.point.fn} {x.frame.point.pos}, {x.frame.point.phase}{if x.frame.point.callAct?.isSome then " of a site" else ""}"

/-- What fails of a run: its end, its arrivals, its steps, the rows that
return, and the index a join took. -/
def Subject.failures (S : Subject σ) : List String :=
  let k := S.run
  (if whole S.code then [] else ["the run does not end"]) ++ k.problems ++
    (S.steps.filter (·.value.isNone)).map (fun s =>
      s!"{(s.before.map label).getD "the entry"} does not lead to {label s.here}") ++
    k.visits.flatMap fun x =>
      (if S.ends x == some false then [s!"{label x} is at no end that names what it returns"] else []) ++
      match S.F.sym.joinOf (PointReading.statement x.frame.point) with
      | some j => if ((S.read x).took j).isNone then [s!"{label x} took no edge of its join"] else []
      | none => []

end Steps

/-! ## The rows of a site, and whose activations the frames are -/

/-- How the row a ready strand executes next ends. -/
def rowControl (code : SiteCode) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : Option (Control SourcePt) :=
  (m.strand? s).bind fun st =>
    match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
    | .ok _ _ c => some c
    | _ => none

/-- On the actual first taken edge the source still has the in-order
guarantee. Its row is the launch itself. -/
def firstPermission (steps : List (Machine SourcePt)) : Bool :=
  (steps.zip (steps.drop 1)).any fun (m, n) =>
    noneTaken [m] && !noneTaken [n] && (readyOf m).any fun (s, f) =>
      match rowControl overlapCaseCode m s f with
      | some (.overlap ..) => true
      | _ => false

#guard firstPermission (fromStart (machines overlapCaseCode overlapTaken 60 [Machine.start overlapCaseCode]))
#guard !firstPermission (inOrder overlapCaseCode)

/-- The member reads the activation still on the stack under its own frame.
Reading its own activation must fail even at the first call. -/
def memberReads (read : Frame SourcePt → ActId) : List (SPos × Nat) :=
  (inOrder overlapCaseCode).flatMap fun m =>
    (readyOf m).filterMap fun (s, f) => do
      let caller ← f.point.callAct?
      let st ← m.strand? s
      guard (caller != f.act && read f == caller && st.frames.tail.any fun g => g.act == caller)
      return (f.point.pos, f.point.phase)

#guard memberReads (·.readAct) == [([2], 0), ([2], 3), ([3], 0), ([3], 3)]
#guard (memberReads (·.act)).isEmpty

/-- What `CallsTake` asks at the points a site adds: before a launch the row
begins the site and evaluates no argument, and at a member's entry the row
calls and evaluates them. -/
def rowFailures (ms : List (Machine SourcePt)) (code : SiteCode) : List String :=
  let at_ := fun (f : Frame SourcePt) => s!"{f.point.fn} {f.point.pos}, {f.point.phase}"
  let entered := ms.flatMap fun m => (readyOf m).filterMap fun (s, f) =>
    if f.point.callAct?.isSome && f.point.phase == 0 then
      match rowControl code m s f with
      | some c@(.call ..) =>
        if c.evaluatesArguments then none else some s!"nothing is said of the arguments at the entry {at_ f}"
      | _ => some s!"the row at the entry {at_ f} is no call"
    else none
  let launched := (ms.zip (ms.drop 1)).flatMap fun (m, m') =>
    if m'.members.length ≤ m.members.length then [] else
      let sites := (readyOf m).filterMap fun (s, f) =>
        match rowControl code m s f with
        | some c@(.overlap ..) => some (f, c.evaluatesArguments)
        | _ => none
      if sites.isEmpty then ["members begin with no row that begins a site"]
      else sites.filterMap fun (f, evaluates) =>
        if evaluates then some s!"the row that begins the site at {at_ f} is taken to evaluate arguments" else none
  entered ++ launched

/-- The machines `SiteFrames` does not describe, and whether the reading that
counts a strand's activations by its own number alone is refused at a member. -/
def frameFailures (ms : List (Machine SourcePt)) : List String :=
  (ms.zipIdx.filterMap fun (m, i) => if decide (SiteFrames m) then none else some s!"machine {i} has a frame out of place") ++
    if ms.any fun m => m.strands.any fun st => st.frames.any fun f => f.act.1 != st.id then []
    else ["every frame is of its strand's own number"]

/-! ## The programs -/

def stores : List String := ["fn store(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  set slot^ = value;", "  return unit;", "}", ""]

def text (decls body : List String) : String :=
  DeclaredPlaces.program ("".intercalate ((stores ++ decls).map (· ++ "\n"))) body

/-- The first overlap case. -/
def caseText : String := "".intercalate (overlapCaseLines.map (· ++ "\n"))

/-- A site at the end of a conditional's arm, before a join. -/
def armText : String := text [] ["  let left = 0_u64;", "  let right = 0_u64;", "  if left == 0_u64 {",
  "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 5_u64);", "  }", "  let sum = left +wrap right;"]

/-- A site that is the body of a loop of two iterations. -/
def loopText : String := text [] ["  let left = 0_u64;", "  let right = 0_u64;", "  for (i in 0_u64..2_u64) {",
  "    store(slot: &left, value: i);", "    store(slot: &right, value: 5_u64);", "  }", "  let sum = left +wrap right;"]

/-- A site that ends the scope of the bindings its members write. -/
def scopeText : String := text [] ["  let one = 0_u64;", "  if one == 0_u64 {", "    let left = 0_u64;",
  "    let right = 0_u64;", "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 5_u64);", "  }",
  "  let sum = one +wrap one;"]

/-- A site whose first statement is at a join: at both of that member's points
the record keeps the edge the join took. -/
def joinText : String := text [] ["  let left = 0_u64;", "  let right = 0_u64;", "  if left == 0_u64 {",
  "    set right = 1_u64;", "  }", "  store(slot: &left, value: 3_u64);", "  store(slot: &right, value: 5_u64);",
  "  let sum = left +wrap right;"]

/-- A site in a function that the members of another call. -/
def nestedText : String := text ["fn both(out: &u64, first: u64) -> result: unit writes(out) {", "  let left = 0_u64;",
    "  let right = 0_u64;", "  store(slot: &left, value: first);", "  store(slot: &right, value: 5_u64);",
    "  set out^ = left +wrap right;", "  return unit;", "}", ""]
  ["  let one = 0_u64;", "  let two = 0_u64;", "  both(out: &one, first: 1_u64);", "  both(out: &two, first: 2_u64);",
   "  let sum = one +wrap two;"]

/-- The sites the judgment derives whose members are all call statements: a
member that is none runs in an activation the symbolic code does not read yet
(#2117). -/
def callSites (prm : RowParams) (src : Source) : List SourceSite :=
  (sitesOf prm src).filter fun s => s.form == .run && (src.fn? s.fn).any fun f =>
    s.positions.all fun p => (posInfo f p).any fun pi => callStatement prm src pi.stmt

/-- A program's code with those sites, and its symbolic code. -/
def subject (tree : Tree) : Subject (sourceStateSettingOf (typeDeclsOf tree)) :=
  let src := readSource tree
  let sym := DeclaredPlaces.symOf tree
  { code := ⟨{ source := src, params := DeclaredPlaces.params }, callSites DeclaredPlaces.params src⟩,
    F := { src, sym, derives := srcDerives, hist := fun _ => (), referent := referentBinding },
    states := Kernel.statesOf sym srcDerives }

/-- The arrivals at the members of a program's sites. -/
def membersOf (visits : List Visit) : List (String × SPos × Nat) :=
  visits.filterMap fun x =>
    if x.frame.point.callAct?.isSome then some (x.frame.point.fn, x.frame.point.pos, x.frame.point.phase) else none

/-- What a member at a position passes. -/
def member (fn : String) (p : SPos) : List (String × SPos × Nat) := [(fn, p, 0), (fn, p, memberReturnPhase)]

/-- What fails of a program's run, and of the members it is to arrive at. -/
def checkOf {σ : StateSetting} [DecidableEq σ.Ty] (what : String) (S : Subject σ)
    (members : List (String × SPos × Nat)) : List String :=
  let got := membersOf S.run.visits
  let ms := inOrder S.code
  (S.failures ++ rowFailures ms S.code ++ frameFailures ms ++
    if got == members then [] else [s!"the members passed are {got}"]).map (s!"{what}: " ++ ·)

/-- The same, of the program a text spells. -/
def check (what source : String) (members : List (String × SPos × Nat)) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => [s!"{what}: the source has no tree"]
  | some tree => checkOf what (subject tree) members

/-- The members of `both`, entered from a member of `main`. -/
def bothFrom (p : SPos) : List (String × SPos × Nat) :=
  [("main", p, 0)] ++ member "both" [2] ++ member "both" [3] ++ [("main", p, memberReturnPhase)]

#eval show IO Unit from do
  let bad := check "the first overlap case" caseText (member "main" [2] ++ member "main" [3]) ++
    check "a site that ends an arm" armText (member "main" [2, 0, 0] ++ member "main" [2, 0, 1]) ++
    check "a site that is a loop's body" loopText
      (member "main" [2, 0, 0] ++ member "main" [2, 0, 1] ++ member "main" [2, 0, 0] ++ member "main" [2, 0, 1]) ++
    check "a site that ends a scope" scopeText (member "main" [1, 0, 2] ++ member "main" [1, 0, 3]) ++
    check "a site at a join" joinText (member "main" [3] ++ member "main" [4]) ++
    check "a site in a member's callee" nestedText (bothFrom [2] ++ bothFrom [3])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-! ## The second member's entry, and the controls -/

/-- What a run of the first overlap case's statements shows at its members'
entries, and what the controls find there. -/
def controlsOf {σ : StateSetting} [DecidableEq σ.Ty] (S : Subject σ) : List String :=
  let entry := fun (p : SPos) => S.steps.find? fun s => s.here.frame.point.pos == p && s.here.launch == (p == [2]) &&
    s.here.frame.point.callAct?.isSome && s.here.frame.point.phase == 0
  match entry [2], entry [3] with
  | some first, some second =>
    match S.state (SPt.of second.here.frame.point), second.value, second.before with
    | some st, some v, some before =>
      let a := S.read second.here
      let left := binderName "left" [0]
      let right := binderName "right" [1]
      let holds := fun (a : ArrivalAt _) (r : String) (z : Int) =>
        sameHeld ((a.place r).bind a.store.get?) (some (.owned (.int 64 false z)))
      let expect := fun (what : String) (ok : Bool) => if ok then [] else [what]
      -- The reading in the frame's own activation.
      let plain := { second.here with frame := { second.here.frame with
        point := PointReading.statement second.here.frame.point } }
      -- The second member from the store before the first.
      let early := { a with store := first.here.m.store }
      -- The state that keeps `left` as it was at the first member's entry.
      let stale := ((S.state (SPt.of first.here.frame.point)).bind (·.rootVer left)).map (st.setRoot left)
      expect "`left` is not 3 at the second member's entry" (holds a left 3) ++
      expect "`right` is not 0 at the second member's entry" (holds a right 0) ++
      expect "`left` is not 0 at the first member's entry" (holds (S.read first.here) left 0) ++
      expect "the state does not cover the second member's entry" (StatementInstances.coversB st a v) ++
      expect "a member read in its own activation is covered"
        (!StatementInstances.coversB st (S.read plain) v && !(missing st (S.read plain)).isEmpty) ++
      expect "a second member begun in the store before the first is covered"
        (!StatementInstances.coversB st early v) ++
      expect "the edges from the first member's return lead to the store before it"
        ((S.reach v none (SPt.of before.frame.point) (S.read before)
            (S.value before second.here.wit) 8 (SPt.of second.here.frame.point)).all fun z => !alike st z.1 early) ++
      expect "a state in which `left` is 0 covers the second member's entry"
        (stale.any fun st => !StatementInstances.coversB st a v)
    | _, _, _ => ["the second member's entry has no state or no step"]
  | _, _ => ["the run does not enter both members"]

/-- What fails of the first overlap case. -/
def controls : List String :=
  match DeclaredPlaces.treeOf caseText with
  | none => ["the source has no tree"]
  | some tree => controlsOf (subject tree)

#eval show IO Unit from do
  unless controls.isEmpty do throw (IO.userError ("\n".intercalate controls))

/-! ## Statements that release their results -/

/-- The parameters that release a call statement's results. -/
def releasing : RowParams := { DeclaredPlaces.params with discarded := fun _ g => some (g.resultTypes.map fun _ => firstCaseWalk) }

/-- The subject of a tree under those parameters. -/
def subjectReleasing (tree : Tree) : Subject (sourceStateSettingOf (typeDeclsOf tree)) :=
  let src := readSource tree
  let sym := DeclaredPlaces.symOf tree none releasing
  { code := ⟨{ source := src, params := releasing }, callSites releasing src⟩,
    F := { src, sym, derives := srcDerives, hist := fun _ => (), referent := referentBinding },
    states := Kernel.statesOf sym srcDerives }

def failuresReleasing (what source : String) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => [s!"{what}: the source has no tree"]
  | some tree =>
    let S := subjectReleasing tree
    (S.failures ++ (if (membersOf S.run.visits).isEmpty then ["no member is passed"] else [])).map (s!"{what}: " ++ ·)

#eval show IO Unit from do
  let bad := failuresReleasing "case" caseText ++ failuresReleasing "arm" armText ++ failuresReleasing "loop" loopText ++
    failuresReleasing "nested" nestedText ++ failuresReleasing "scope" scopeText ++
    failuresReleasing "join" joinText
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end OverlapStatesProbe
