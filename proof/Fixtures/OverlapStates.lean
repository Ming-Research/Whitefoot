import Whitefoot.SafetyProof.LaunchRecord
import Whitefoot.SafetyProof.LaunchSelection
import Fixtures.ArrivalMoments
import Fixtures.StatementInstances
import Fixtures.DeclaredPlaces
import Whitefoot.OverlapCase
import Whitefoot.FirstCaseState
import Whitefoot.FirstCaseSchedules
import Whitefoot.ReadyArrivals
import Whitefoot.RootPlaces
import Whitefoot.StateAnswers
import Whitefoot.DescribeStatements.Sites
import Whitefoot.MemberView
import Fixtures.DerivedSites
import Fixtures.MemberProbe.Programs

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

- each arrival finds, at every binding of its activation, what the run of the
  source without sites finds there, and every reference as valid, `differs`.

The programs are the first overlap case, a site at the end of a conditional's
arm, one that is a loop's body, one that ends a scope, one that begins where the
arms of a conditional join, one in a function that a member calls, and those
whose members are no calls: declarations, assignments, conditionals and the
iterations of counted loops. Those with calls run again with statements that
release their calls' results.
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

/-- The member that ends at a point, where it is none that is a call. -/
def memberEnd? (pt : SourcePt) : Option MemberAt :=
  match pt.caller with
  | some (.member w) => if pt.phase == memberReturnPhase then some w else none
  | _ => none

/-- Whether a point is where a member that is no call has ended, or where the
starting strand goes on once a site's last member has. -/
def betweenStatements (pt : SourcePt) : Bool :=
  (memberEnd? pt).isSome || pt.sourcePhase == runLeavePhase || pt.sourcePhase == loopLaunchPhase

/-- A code with sites, and the symbolic code of its source, with its states,
and how a machine of the run is read. -/
structure Subject (σ : StateSetting) where
  code : SiteCode
  history : StatementInstances.HistoryOf σ := fun _ _ _ h => h
  view : Machine SourcePt → Machine SourcePt := Machine.asSource
  /-- The points at which a strand stands between two statements of the source,
  where no arrival is read. -/
  between : SourcePt → Bool := betweenStatements
  F : FactsSpec σ
  states : List (SPt × State σ)

def Subject.state (S : Subject σ) (p : SPt) : Option (State σ) := S.states.lookup p

/-- An arrival of the run: its machine, as it is and as it is read, with the
records and the activations' witnesses there, whether it begins a site, which
leaves its activation at the statement it was at, and, where it is a callee's
return, the store before the return and the value returned. -/
structure Visit where
  index : Nat
  synthetic : Bool
  actualRecords : ArrivalState SourcePt
  raw : Machine SourcePt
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
edge has not ended, what a call gave that returned where a member ends, the
arrivals so far and what is wrong with them. -/
structure Carried where
  index : Nat := 0
  actualRecords : ArrivalState SourcePt := []
  prev : Option (Machine SourcePt) := none
  records : ArrivalState SourcePt := []
  wits : List (ActId × Wit) := []
  owed : List (ActId × Owned) := []
  kept : List (ActId × Store × Owned) := []
  visits : List Visit := []
  problems : List String := []

/-- The value the row of the frame that stepped returned, where it is a
callee's. -/
def Subject.returned (S : Subject σ) (prev : Machine SourcePt) (a : StepArrival SourcePt) : Option (Store × Owned) := do
  guard (a.how == .back)
  let f ← a.stepped
  let st ← prev.strand? a.strand
  match execRow st.reach (Code.rowAt S.code f.point f.act) prev.store [] with
  | .ok _ _ (.ret [v]) => some ((S.view prev).store, v)
  | _ => none

/-- The run after one arrival into the machine `raw`. The
witness of an activation goes along the edges of its statements: a site's
beginning takes none, and a member's return is on the way along one, which the
next arrival ends. -/
def Subject.arrive (S : Subject σ) (raw : Machine SourcePt) (k : Carried) (a : StepArrival SourcePt)
    (synthetic : Bool := false) : Carried :=
  let m := S.view raw
  let records := arrivalsInto S.F.sym.joinOf S.F.sym.preds S.F.sym.opens k.records [a] m
  let actualRecords := if synthetic then k.actualRecords else
    arrivalStep S.F.sym.joinOf S.F.sym.preds S.F.sym.opens k.actualRecords a m
  let act := a.frame.readAct
  let pt := a.frame.point
  let here := PointReading.statement pt
  let launch := !pt.returnsMember && (k.wits.lookup act).any (·.last == here)
  let given := (k.prev.bind fun prev => S.returned prev a) <|> k.kept.lookup act
  let owed := (given.map fun x => (act, x.2)).toList ++ k.owed
  let old := (k.wits.lookup act).getD { last := here }
  let visit := fun (w : Wit) =>
    ({ raw, m, records, synthetic, index := k.index, actualRecords, strand := a.strand, frame := a.frame, wit := w, launch, given } : Visit)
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
    actualRecords
    records
    kept := k.kept.filter (·.1 != act)
    owed := if midCall pt then owed else owed.filter (·.1 != act)
    wits := (act, w) :: k.wits.filter (·.1 != act)
    visits := k.visits ++ [visit w]
    problems := k.problems ++ problems }

/-- The run after one arrival of a step from `prev`. Where the step ends an
iteration of a counted loop, the source updates the binder and tests the range
before it goes on, at points where no strand of the machine stands: they are
read in the machine the iteration ended in and, where the step begins the next
iteration or leaves the loop, in the machine it leads to. A call that is the
last statement of a member returns where the member ends: what it gave is the
source's at the next statement, whose arrival gets it. -/
def Subject.passes (S : Subject σ) (prev : Option (Machine SourcePt)) (m : Machine SourcePt) (k : Carried)
    (a : StepArrival SourcePt) : Carried :=
  let ended := a.stepped.bind fun f => (memberEnd? f.point).bind fun w =>
    if w.region.length % 2 == 0 then some (f, w) else none
  let k := match ended, prev with
    | some (f, w), some prev =>
      let at_ := fun (f : Frame SourcePt) (phase : Nat) =>
        ({ a with
            frame := { f with point := { fn := w.fn, pos := w.region.dropLast, phase, caller := some (.member w) } }
            how := .transfer, stepped := none } : StepArrival SourcePt)
      let k := S.arrive prev k (at_ f 3) true
      if S.between a.frame.point then k
      else S.arrive m k (at_ a.frame 2) true
    | _, _ => k
  if S.between a.frame.point then
    match prev.bind fun prev => S.returned prev a with
    | some given => { k with kept := (a.frame.readAct, given) :: k.kept }
    | none => k
  else S.arrive m k a

/-- The arrivals of the run in order. -/
def Subject.run (S : Subject σ) : Carried :=
  (inOrder S.code).foldl (init := {}) fun k m =>
    let k := match k.prev with
      | none => k
      | some prev =>
        match retiredAttempt? prev m with
        | none => k
        | some a => { k with
            records := k.records.surviving prev m
            actualRecords := k.actualRecords.surviving prev m
            wits := survivingWits k.wits prev m
            owed := k.owed.filter fun x => !a.localAct x.1
            kept := k.kept.filter fun x => !a.localAct x.1 }
    let as := match k.prev with
      | none => startArrivals m
      | some prev => stepArrivals prev m
    { as.foldl (S.passes k.prev m) k with prev := some m, index := k.index + 1 }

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
      (S.reach later called p a0 v0 n r).bind fun x => (S.state r).bind fun st => takeActsWith S.history later st acts x.1 x.2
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
          if keepsB st x.2 v && coversB back a v then (takeActsWith S.history later back after a v).bind covered else none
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
  let st ← x.raw.strand? x.strand
  let .ok _ _ (.ret [v]) := execRow st.reach (Code.rowAt S.code x.frame.point x.frame.act) x.raw.store [] | none
  let p := SPt.of x.frame.point
  let own := S.value x x.wit
  return S.F.sym.exits.any fun e => { e.point with tag := "" } == p &&
    (S.reach own none p (S.read x) own 8 e.point).any fun z =>
      (S.state e.point).any fun st => sameHeld (contentIn (evalAll σ z.2 st) (st.canon e.value)) (some (.owned v))

def label (x : Visit) : String :=
  s!"{x.frame.point.fn} {x.frame.point.pos}, {x.frame.point.phase}{if x.frame.point.callAct?.isSome then " of a site" else ""}"

/-- The two traversals operate on the same execution, so even private roots
and activation identities must agree. -/
def storesAgree (a b : Store) : Bool :=
  a.acts == b.acts && decide (a.roots = b.roots)

def recordsAgree (a b : ArrivalState SourcePt) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) =>
    x.1 == y.1 && storesAgree x.2.entry y.2.entry &&
      PointReading.statement x.2.last == PointReading.statement y.2.last &&
      x.2.took == y.2.took && x.2.opened == y.2.opened

/-- Compare the real traversal used in FactsHoldAt with the raw traversal
above. Only the latter inserts the source's missing loop edges. Compare
indices before zipping so losing one arrival fails at that very machine. -/
def Subject.projectionError (S : Subject σ) (ms : List (Machine SourcePt)) : Option (Nat × String) := Id.run do
  let expected := S.run.visits.filter (!·.synthetic)
  let sym := S.F.sym
  let records := arrivalRecords sym.joinOf sym.preds sym.opens ms
  let readings := arrivalsOf σ S.F.hist sym.joinOf sym.preds sym.opens S.F.referent ms
  let mut i := 0
  for (m, j) in ms.zipIdx do
    let visits := expected.filter (·.index == j)
    let actual := arrivalsAt ms j
    if actual.length != visits.length then return some (j, "arrival count")
    for (x, a) in visits.zip actual do
      let some (pt, read) := readings[i]? | return some (j, "missing reading")
      let some rs := records[j]? | return some (j, "missing records")
      if recordKey x.strand x.frame != recordKey a.strand a.frame ||
          pt != a.frame.point || PointReading.statement pt != PointReading.statement x.frame.point then
        return some (j, "point or activation")
      if !recordsAgree x.actualRecords rs then return some (j, "record")
      let want := arrivalRead σ S.F.hist S.F.referent (some x.actualRecords) x.strand x.frame x.m
      if !storesAgree want.entry read.entry || !storesAgree want.store read.store then
        return some (j, "store")
      let some st := S.state (SPt.of pt) | return some (j, "state")
      for (n, _) in st.roots do
        let r := Root.binding x.frame.readAct n
        if want.place n != read.place n || refValid x.m.trace r != refValid m.trace r then
          return some (j, s!"place or validity of {n}")
      if let some recd := rs.get (recordKey a.strand a.frame) then
        for (name, edge) in recd.took do
          if read.took name != some edge then return some (j, s!"edge of {name}")
      i := i + 1
  if i != expected.length || i != readings.length then return some (ms.length, "length")
  return none

def Subject.projectionFailures (S : Subject σ) : List String :=
  match S.projectionError ((inOrder S.code).map (Machine.asStatements S.code)) with
  | none => []
  | some (j, why) => [s!"machine {j}: projected {why}"]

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

/-! ## Each arrival is the source's -/

/-- What a run's arrival shows that the source's does not: a binding of the
activation that holds otherwise, or whose reference is otherwise valid. -/
structure Differs where
  /-- `holds`, `valid`, or `path` where the two are at two statements. -/
  what : String
  name : String := ""
  at_ : String
  point : Option (String × SPos × Nat) := none
  deriving BEq, Repr

/-- What is held, whatever activation the binding of a place is of: the run
with sites and the one without number the callees' activations otherwise. -/
def anywhere : Option Held → Option Held :=
  Option.map fun h => h.renamed fun
    | .binding _ n => .binding ([], 0) n
    | r => r

/-- Where two arrivals differ at the bindings in scope, and at what the
parameters were passed on entry. A binding whose scope has ended holds what
it held last in the source's store, and no statement names it; nor does one
name what the statement about to run declares, which holds what an earlier
iteration left there. -/
def Visit.against (src : Source) (x source : Visit) : List Differs :=
  let mine := ValidityDigest.ofTrace x.m.trace
  let theirs := ValidityDigest.ofTrace source.m.trace
  let of_ := fun (y : Visit) (n : String) => Root.binding y.frame.readAct n
  let pt := source.frame.point
  let scope := ((src.fn? pt.fn).map fun f =>
    let declared := if pt.phase == 0 then
      ((posInfo f pt.pos).toList.flatMap fun pi => bindsAfter pi.stmt).map (binderName · pt.pos) else []
    (pointScopeBy posInfo f pt.pos pt.phase).filter (!declared.contains ·) ++ f.refParams.map entryName).getD []
  let names := source.m.store.roots.filterMap fun
    | (.binding a n, _) => if a == source.frame.readAct && scope.contains n then some n else none
    | _ => none
  let point := some (pt.fn, pt.pos, pt.phase)
  names.flatMap fun n =>
    (if sameHeld (anywhere (x.m.store.get? ⟨of_ x n, []⟩)) (anywhere (source.m.store.get? ⟨of_ source n, []⟩)) then []
      else [{ what := "holds", name := n, at_ := label x, point }]) ++
    if mine.valid (of_ x n) == theirs.valid (of_ source n) then []
    else [{ what := "valid", name := n, at_ := label x, point }]

/-- Where the run differs from the run of the source without sites, arrival by
arrival. The beginning of a site is compared with the arrival at its first
statement, and a call member's return, which the source passes, with none. -/
def Subject.differs (S : Subject σ) : List Differs :=
  let plain := ({ S with code := ⟨S.code.base, []⟩ }.run.visits).toArray
  let (n, found) := S.run.visits.foldl (init := (0, [])) fun (n, found) x =>
    if x.frame.point.returnsMember then (n, found) else
    let n := if x.launch then n else n + 1
    let here := PointReading.statement x.frame.point
    (n, found ++ match plain[n - 1]? with
      | some y => if y.frame.point == here then x.against S.F.src y else [{ what := "path", at_ := label x }]
      | none => [{ what := "path", at_ := label x }])
  found ++ if n == plain.size then [] else [{ what := "path", at_ := s!"{n} of {plain.size} arrivals" }]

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

/-- A conditional whose arm ends the scope of the bindings its last two
statements write, before a last statement of the program. -/
def scopeBefore (last : String) : String := text [] ["  let one = 0_u64;", "  if one == 0_u64 {", "    let left = 0_u64;",
  "    let right = 0_u64;", "    store(slot: &left, value: 3_u64);", "    store(slot: &right, value: 5_u64);", "  }", last]

/-- A site that ends the scope of the bindings its members write. The
conditional is in no site: the statement after it writes what it reads. -/
def scopeText : String := scopeBefore "  set one = 1_u64;"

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

/-- A program's code with the sites the judgment derives, or those written by
hand, and its symbolic code. -/
def subject (tree : Tree) (sites : Option (List SourceSite) := none) :
    Subject (sourceStateSettingOf (typeDeclsOf tree)) :=
  let src := readSource tree
  let sym := DeclaredPlaces.symOf tree
  { code := ⟨{ source := src, params := DeclaredPlaces.params }, sites.getD (sitesOf DeclaredPlaces.params src)⟩,
    F := { src, sym, derives := srcDerives, hist := fun _ => (), referent := referentBinding },
    states := Kernel.statesOf sym srcDerives }

/-- The arrivals at the call members of a program's sites. -/
def membersOf (visits : List Visit) : List (String × SPos × Nat) :=
  visits.filterMap fun x =>
    if x.frame.point.callAct?.isSome then some (x.frame.point.fn, x.frame.point.pos, x.frame.point.phase) else none

/-- What a member at a position passes. -/
def member (fn : String) (p : SPos) : List (String × SPos × Nat) := [(fn, p, 0), (fn, p, memberReturnPhase)]

/-- What fails of a program's run, and of the members it is to arrive at. -/
private def checkRun {σ : StateSetting} [DecidableEq σ.Ty] (what : String) (S : Subject σ)
    (members : List Visit → List String) : List String :=
  let ms := inOrder S.code
  (S.failures ++ S.projectionFailures ++ S.differs.map (fun d => s!"{d.what} otherwise at {d.at_}: {d.name}") ++
    rowFailures ms S.code ++ frameFailures ms ++ members S.run.visits).map (s!"{what}: " ++ ·)

/-- A run with the given arrivals at call members. -/
def checkOf {σ : StateSetting} [DecidableEq σ.Ty] (what : String) (S : Subject σ)
    (members : List (String × SPos × Nat)) : List String :=
  checkRun what S fun visits =>
    let got := membersOf visits
    if got == members then [] else [s!"the members passed are {got}"]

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

/-! ## Members that are no calls -/

/-- A program whose `main` calls `f` with a reference `r` to its local. -/
def given (local_ row : String) (body : List String) : String :=
  text ([s!"fn f(r: {row} \{"] ++ body ++ ["  return unit;", "}", ""]) [local_, "  f(r: &a);"]

/-- A conditional that writes a local of its own through a reference to it,
beside another conditional. -/
def localText : String := text [] ["  let x = 0_u64;", "  let y = x;", "  if x == 0_u64 {", "    let k = 5_u64;",
  "    let r = &k;", "    set r^ = 6_u64;", "    set x = k;", "  }", "  if y == 0_u64 {", "    let k = 7_u64;",
  "    set y = k;", "  }"]

/-- The same, where the function `store` writes through the reference. -/
def lentText : String := text [] ["  let x = 0_u64;", "  let y = x;", "  if x == 0_u64 {", "    let k = 5_u64;",
  "    let r = &k;", "    store(slot: r, value: 6_u64);", "    set x = k;", "  }", "  if y == 0_u64 {",
  "    let k = 7_u64;", "    set y = k;", "  }"]

/-- Two assignments through a reference parameter. -/
def throughText : String :=
  given (DerivedSites.array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
    ["  set r^[0_u64] = 1_u64;", "  set r^[1_u64] = 2_u64;"]

/-- The same in a conditional that is a member. -/
def throughInside : String :=
  given (DerivedSites.array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
    ["  if 0_u64 == 0_u64 {", "    set r^[0_u64] = 1_u64;", "    set r^[1_u64] = 2_u64;", "  }", "  let z = 3_u64;"]

/-- A block that binds `r` to a local of its own, and two assignments after it
that are a site: `r` has ended and is in scope there, and still names the
local. -/
def endedLocal (cond after : String) : List String := ["  let a = 1_u64;", "  let r = &a;", s!"  if {cond} == 0_u64 \{",
  "    let k = 5_u64;", "    set r = &k;", "  }", s!"  set {cond} = 1_u64;", s!"  set {after} = 2_u64;"]

/-- The same inside a conditional that is a member. -/
def endedInside : String := text [] (["  let x = 0_u64;", "  let y = x;", "  if x == 0_u64 {", "    let z = 0_u64;"] ++
  (endedLocal "z" "x").map ("  " ++ ·) ++ ["  }", "  if y == 0_u64 {", "    set y = 3_u64;", "  }"])

/-- Both members are calls, and each reads the reference parameter. Only
these two statements form a site, so no earlier member can affect the test. -/
def callsReading : String :=
  given "  let a = 7_u64;" "&u64) -> result: unit reads(r)"
    ["  let b = 0_u64;", "  let c = 0_u64;", "  store(slot: &b, value: r^);", "  store(slot: &c, value: r^);"]

/-- Expected dynamic entries at a particular site. A loop with no entries
must still have its own header and exit. -/
structure Target where
  fn : String
  pos : SPos
  form : SiteForm
  count : Nat := 1
  binders : List Int := []
  binder : String := "i"
  parent : Option SPos := none
  repeats : Nat := 1

def runAt (fn : String) (pos : SPos) (parent : Option SPos := none) (count : Nat := 2) (repeats : Nat := 1) : Target :=
  { fn, pos, parent, count, repeats, form := .run }

def loopAt (fn : String) (pos : SPos) (binders : List Int := [0, 1, 2])
    (parent : Option SPos := none) (form : SiteForm := .loop) : Target :=
  { fn, pos, form, binders, parent }

def Target.check (t : Target) (code : SiteCode) (visits : List Visit)
    (explicitSite : Bool := false) : List String := Id.run do
  let some site := code.sites.find? (fun s =>
      s.fn == t.fn && s.first == t.pos && s.form == t.form && s.count == t.count) |
    return [s!"missing site {t.fn} {t.pos} {repr t.form}, got {repr code.sites}"]
  -- Hand-written sites lack the derivation's outer list. The stack check
  -- below always requires the actual launching frame.
  if !explicitSite && site.outer.getLast?.map SoloMember.region != t.parent then
    return [s!"{t.fn} {t.pos}: unexpected enclosing site {repr site.outer}"]
  let real := visits.filter fun x => !x.synthetic && x.frame.point.fn == t.fn
  let entries := real.filter fun x =>
    let pt := x.frame.point
    pt.phase == 0 && match pt.caller with
      | some (.member w) => if t.form == .run then site.positions.contains w.region && pt.pos == w.region
          else w.region == t.pos ++ [0] && pt.pos == w.region ++ [0]
      | some (.call _) => t.form == .run && site.positions.contains pt.pos
      | _ => false
  let width := if t.form == .run then t.count else t.binders.length
  if entries.length != t.repeats * width then
    return [s!"{t.fn} {t.pos}: expected {t.repeats * width} entries, got {entries.map label}"]
  if t.form != .run then
    let origins := (real.filterMap fun x => do
      let w ← x.frame.point.inside
      guard (w.region == t.pos ++ [0])
      return x.frame.origin).eraseDups
    if origins != entries.map (·.frame.origin) then return [s!"{t.fn} {t.pos}: unexpected iteration identities"]
    for phase in [2, leavePhase 1] do
      unless real.any (fun x => x.frame.point.pos == t.pos && x.frame.point.sourcePhase == phase &&
          x.frame.point.inside.map (·.region) == t.parent) do
        return [s!"{t.fn} {t.pos}: missing loop phase {phase}"]
  for (x, i) in entries.zipIdx do
    let k := i % width
    let f := x.frame
    let some key := x.raw.members.lookup f.origin | return [s!"{label x}: missing member identity"]
    if f.act != (f.origin, 0) || key.index != k || key.taken then return [s!"{label x}: wrong member {repr key}"]
    let some starter := (x.raw.strand? x.strand).bind (fun st => st.frames.tail.find? (·.origin == key.origin)) |
      return [s!"{label x}: no starter"]
    if starter.point.fn != t.fn || starter.point.inside.map (·.region) != t.parent then
      return [s!"{label x}: wrong starter {repr starter.point}"]
    if t.form == .run then
      unless site.positions[k]? == some f.point.pos do return [s!"{label x}: wrong statement {k}"]
    else
      let name := binderName t.binder (t.pos ++ [0])
      let want := t.binders[k]?.map fun n => Held.owned (.int 64 false n)
      unless sameHeld (x.raw.store.root? (.binding f.act name)) want &&
          sameHeld (x.m.store.root? (.binding f.readAct name)) want do
        return [s!"{label x}: wrong binder at iteration {k}"]
  return []

open DerivedSites in
/-- The programs, by what each shows. Each has a site. -/
def programs : List (String × String × List Target) := [
  ("two declarations", text [] ["  let x = 1_u64;", "  let y = 2_u64;"],
    [runAt "main" [0]]),
  ("two assignments", text [] ["  let x = 0_u64;", "  let y = x;", "  set x = 1_u64;", "  set y = 2_u64;"],
    [runAt "main" [2]]),
  ("two elements", text [] [array "a" 3, "  set a[0_u64] = 1_u64;", "  set a[1_u64] = 2_u64;"],
    [runAt "main" [1]]),
  ("two conditionals", text [] ["  let x = 0_u64;", "  let y = x;", "  if x == 0_u64 {", "    let k = 5_u64;",
    "    set x = k;", "  }", "  if y == 0_u64 {", "    let k = 6_u64;", "    set y = k;", "  }"],
    [runAt "main" [2]]),
  ("a conditional that writes through a reference to its local", localText,
    [runAt "main" [2]]),
  ("a conditional that lends its local to a function", lentText, [runAt "main" [2]]),
  ("two elements through a reference parameter", throughText, [runAt "f" [0]]),
  ("two elements through a reference parameter in a conditional that is a member", throughInside,
    [runAt "f" [0], runAt "f" [0, 0, 0] (some [0])]),
  ("a run that ends a scope", text [] ["  let x = 0_u64;", "  let y = x;", "  if 0_u64 == 0_u64 {",
    "    let k = 5_u64;", "    set x = k;", "    set y = k;", "  }"], [runAt "main" [2, 0, 1]]),
  ("a loop", text [] (array "a" 3 :: times 3 ["    set a[i] = i;"]), [loopAt "main" [1]]),
  ("a loop with a local", text [] (array "a" 4 :: times 3 ["    let k = i + 1_u64;", "    set a[k] = i;"]),
    [loopAt "main" [1]]),
  ("a loop over an empty range", text [] [array "a" 3, "  for (i in 2_u64..2_u64) {", "    set a[i] = 1_u64;", "  }",
    "  let x = 1_u64;", "  let y = 2_u64;"], [loopAt "main" [1] [] (some [1])]),
  ("a site of calls in a conditional that is a member", scopeBefore "  let sum = one +wrap one;",
    [runAt "main" [1, 0, 2] (some [1])]),
  ("a loop whose iterations end in a call",
    text ["fn ignore(value: u64) -> result: unit pure {", "  return unit;", "}", ""]
      (array "a" 3 :: times 3 ["    set a[i] = i;", "    ignore(value: i);"]),
    [loopAt "main" [1]]),
  ("two loops, each a site inside a member", text []
    ([array "a" 3, array "b" 3] ++ times 3 ["    set a[i] = i;"] ++ times 3 ["    set b[i] = i;"]),
    [runAt "main" [2], loopAt "main" [2] [0, 1, 2] (some [2]), loopAt "main" [3] [0, 1, 2] (some [3])]),
  ("a loop through a reference beside another", given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
    ([array "b" 3] ++ times 3 ["    set r^[i] = i;"] ++ times 3 ["    set b[i] = i;"]),
    [runAt "f" [0], loopAt "f" [1] [0, 1, 2] (some [1]), loopAt "f" [2]])]

open DerivedSites in
def parameterPair (copy : Bool) : String :=
  let row := if copy then "reads(b), writes(a)" else "writes(a), writes(b)"
  let body := if copy then times 3 ["    let x = b^[i];", "    set a^[i] = x;"]
    else ["  set a^[0_u64] = 1_u64;", "  set b^[0_u64] = 2_u64;"]
  text ([s!"fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit {row} \{"] ++ body ++
    ["  return unit;", "}", ""]) [array "a" 3, "  let b = array_filled::<u64, 3>(value: 5_u64);", "  pour(a: &a, b: &b);"]

open DerivedSites in
def innerLoop (header : List String) (x : String) : String :=
  text [] ([array "a" 3, array "c" 3] ++ times 3 (["    let j = 0_u64;"] ++ header ++
    [s!"      let v = c[{x}];", "      set j = q;", "    }", "    set a[i] = j;"]))

open DerivedSites in
/-- The remaining executable sites of MemberProbe and DerivedSites. Supply
a caller to the function-only cases. -/
def morePrograms : List (String × String × List Target) := [
  ("two iterations", text [] (array "a" 2 :: times 2 ["    set a[i] = i;"]), [loopAt "main" [1] [0, 1]]),
  ("a multiple", text [] (array "a" 6 :: times 3 ["    let k = i * 2_u64;", "    set a[k] = i;"]), [loopAt "main" [1]]),
  ("a guarded sum", text [] (array "a" 4 :: times 3 ["    let k = i +wrap 1_u64;", "    if k < 4_u64 {",
    "      set a[k] = i;", "    }"]), [loopAt "main" [1]]),
  ("a fixed element", text [] [array "a" 3, "  for (i in 1_u64..3_u64) {", "    let x = a[0_u64];",
    "    set a[i] = x;", "  }"], [loopAt "main" [1] [1, 2]]),
  ("copy parameters", parameterPair true, [loopAt "pour" [0]]),
  ("write parameters", parameterPair false, [runAt "pour" [0]]),
  ("read a parameter twice", callsReading, [runAt "f" [2]]),
  ("a conditional beside an assignment", text [] (words ++ ["  if x == 0_u64 {", "    set x = 1_u64;", "  }",
    "  set y = 2_u64;"]), [runAt "main" [2]]),
  ("an unchanged reference", text [] (words ++ ["  let r = &x;"] ++ times 2 ["    let z = i;"]),
    [runAt "main" [2], loopAt "main" [3] [0, 1] (some [3])]),
  ("by its own name", text [] ([array "a" 3, "  let r = &a;"] ++ times 3 ["    set a[i] = i;"]),
    [runAt "main" [1], loopAt "main" [2] [0, 1, 2] (some [2])]),
  ("three declarations", text [] (words ++ ["  let z = 1_u64;", "  set y = 1_u64;"]), [runAt "main" [0] none 3]),
  ("a call with a body", text ["fn one() -> result: u64 pure {", "  return 1_u64;", "}"]
    (words ++ ["  set x = one();", "  set y = 1_u64;"]), [runAt "main" [2]]),
  ("a bound before the run", text ["fn ask(k: u64) -> result: unit pure contract {", "  ensures k < 3_u64;", "} {",
    "  if k < 3_u64 {", "    return unit;", "  }", "  loop {", "  }", "}",
    "fn write(a: &Array<u64, 3>, k: u64) -> result: unit writes(a) {", "  if 3_u64 <= k {", "    return unit;", "  }",
    "  ask(k: k);", "  set a^[k] = 1_u64;", "  return unit;", "}"] [array "a" 3, "  write(a: &a, k: 1_u64);"],
    [runAt "write" [1]]),
  ("an inner bound", innerLoop ["    for (q in 0_u64..3_u64) {"] "q",
    [loopAt "main" [2], runAt "main" [2, 0, 1, 0, 0] (some [2, 0]) 2 9])]

open DerivedSites in
/-- Local references and captured offsets from DerivedSites and MemberProbe.
The caller of part leaves three elements between its two bounds. -/
def referencePrograms : List (String × String × List Target) :=
  let localArray := [array "a" 3, "  let r = &a;"]
  let element := [array "a" 3, "  let k = 1_u64;", "  let r = &a[k];"]
  let writes := ["  set r^ = 1_u64;", "  set a[2_u64] = 2_u64;"]
  let sixCells := fun body => text [] (array "a" 6 :: body)
  let callPart := fun body => text (part body) ["  part(lo: 1_u64, hi: 4_u64);"]
  let outer := ["    let q = &a[lo..hi];"]
  let computed := ["    let m = lo + 1_u64;", "    let q = &a[m..hi];"]
  [("through a local reference", text [] (localArray ++ times 3 ["    set r^[i] = i;"]), [loopAt "main" [2]]),
   ("through a copy", text [] (localArray ++ ["  let q = r;"] ++ times 3 ["    set q^[i] = i;"]),
    [loopAt "main" [3]]),
   ("through an iteration's copy", text [] (localArray ++ times 3 ["    let q = r;", "    set q^[i] = i;"]),
    [loopAt "main" [2]]),
   ("reference beside array", text [] (localArray ++ ["  set r^[1_u64] = 1_u64;", "  set a[2_u64] = 2_u64;"]),
    [runAt "main" [2]]),
   ("captured element", text [] (element ++ writes), [runAt "main" [3]]),
   ("captured element after assignment", text [] (element ++ ["  set k = 2_u64;"] ++ writes),
    [runAt "main" [3] none 3]),
   ("declarations before aliasing writes", text [] (element ++ ["  set r^ = 1_u64;", "  set a[1_u64] = 2_u64;"]),
    [runAt "main" [0]]),
   ("declarations before rebinding", text [] ([array "a" 3, array "b" 3, "  let r = &a;", "  set r = &b;"] ++
    times 3 ["    set r^[i] = i;"]), [runAt "main" [0]]),
   ("declarations before changing a range bound", sixCells ["  let k = 1_u64;", "  let r = &a[k..4_u64];",
    "  set k = 2_u64;", "  let q = &a[k..4_u64];", "  set r^[1_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"],
    [runAt "main" [0]]),
   ("declarations before changing a bound in a loop", sixCells ("  let x = 0_u64;" ::
    times 3 ["    let q = &a[x..6_u64];", "    set x = 1_u64;", "    set q^[i] = i;"]), [runAt "main" [0]]),
   ("range", sixCells ("  let r = &a[2_u64..6_u64];" :: times 3 ["    set r^[i] = i;"]), [loopAt "main" [2]]),
   ("range between parameters", callPart ["  let n = hi - lo;", "  let r = &a[lo..hi];",
    "  for (i in 0_u64..n) {", "    set r^[i] = i;", "  }"], [loopAt "part" [6]]),
   ("same parameter range twice", callPart ["  let r = &a[lo..hi];", "  let q = &a[lo..hi];",
    "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"], [runAt "part" [6]]),
   ("same local range twice", sixCells ["  let k = 1_u64;", "  let r = &a[k..4_u64];", "  let q = &a[k..4_u64];",
    "  set r^[0_u64] = 1_u64;", "  set q^[1_u64] = 2_u64;"], [runAt "main" [4]]),
   ("range from outer bounds", callPart (times 2 (outer ++ ["    set q^[i] = i;"])), [loopAt "part" [4] [0, 1]]),
   ("range from computed bound", callPart (times 2 (computed ++ ["    set q^[i] = i;"])), [loopAt "part" [4] [0, 1]]),
   ("separate ranges", sixCells ["  let r = &a[0_u64..2_u64];", "  let q = &a[2_u64..4_u64];",
    "  set r^[1_u64] = 1_u64;", "  set q^[0_u64] = 2_u64;"], [runAt "main" [3]]),
   ("past a range", sixCells ["  let r = &a[0_u64..2_u64];", "  set r^[0_u64] = 1_u64;", "  set a[2_u64] = 2_u64;"],
    [runAt "main" [2]]),
   ("subrange", sixCells (partOfRun ++ times 2 ["    set q^[i] = 7_u64;"]), [loopAt "main" [3] [0, 1]]),
   ("nested at zero", text [] ([array "a" 4, "  let r = &a[0_u64..4_u64];", "  let q = &r^[0_u64..2_u64];"] ++
    times 2 ["    set q^[i] = i;"]), [loopAt "main" [3] [0, 1]]),
   ("before a subrange", sixCells (partOfRun ++ ["  set q^[0_u64] = 1_u64;", "  set r^[0_u64] = 2_u64;"]),
    [runAt "main" [3]]),
   ("copies before and inside loops", sixCells (["  let r = &a;", "  let c = r;"] ++
    times 2 ["    set c^[i] = 5_u64;"] ++ times 2 ["    let q = r;", "    let k = i + 2_u64;", "    set q^[k] = 6_u64;"]),
    [runAt "main" [3], loopAt "main" [3] [0, 1] (some [3]), loopAt "main" [4] [0, 1] (some [4])]),
   ("ranges formed by successive loops", sixCells (["  let lo = 1_u64;", "  let hi = 6_u64;"] ++
    times 2 (outer ++ ["    set q^[i] = 3_u64;"]) ++ times 2 (computed ++ ["    set q^[i] = 4_u64;"])),
    [loopAt "main" [3] [0, 1], loopAt "main" [4] [0, 1]]),
   ("range loop and five writes", text [] ([array "a" 7, "  let r = &a[0_u64..3_u64];"] ++
    times 2 ["    set r^[i] = 5_u64;"] ++ ["  let p = &r^[1_u64..3_u64];", "  let q = &a[3_u64..5_u64];",
    "  let w = &a;", "  set p^[0_u64] = 1_u64;", "  set r^[0_u64] = 2_u64;", "  set q^[0_u64] = 3_u64;",
    "  set w^[5_u64] = 6_u64;", "  set a[6_u64] = 4_u64;"]), [loopAt "main" [2] [0, 1], runAt "main" [6] none 5])]

open DerivedSites in
/-- The accumulation cases run in order, including a run within a loop
iteration and a loop whose inner binder is a different name. -/
def accumulatingPrograms : List (String × String × List Target) :=
  let four := [loopAt "main" [1] [0, 1, 2, 3]]
  let sum := fun body => text [] ("  let s = 10_u64;" :: times 4 body)
  let paired := [loopAt "main" [2] [0, 1, 2, 3], runAt "main" [2, 0, 0] (some [2, 0]) 2 4]
  let besideCase := fun inside other => text [] (["  let c = 0_u64;", "  let s = 1_u64;", "  let y = 0_u64;",
    "  let r = &s;", "  let z = r^ +wrap 4_u64;", "  if c == 0_u64 {"] ++ inside ++ ["  }"] ++ other)
  let besideSites := [runAt "main" [0] none 3, runAt "main" [5]]
  [("saturating sum", text [] ("  let s = 250_u8;" :: times 2 ["    set s = s +sat 3_u8;"]),
    [loopAt "main" [1] [0, 1]]),
   ("Boolean xor", text [] ("  let b = 0_u64 == 0_u64;" :: times 3 ["    let bit = i == 1_u64;",
    "    set b = bxor(bit, b);"]), [loopAt "main" [1]]),
   ("sum", sum [add], four),
   ("sum and element", text [] ([array "a" 4, "  let s = 10_u64;"] ++ times 4 [add, "    set a[i] = i;"]), paired),
   ("right operand", sum ["    set s = i +wrap s;"], four),
   ("minimum", sum ["    let k = i +wrap 4_u64;", "    set s = imin(s, k);"], four),
   ("mark", sum ["    if i == 2_u64 {", "      set s = 7_u64;", "    }"], four),
   -- The join of the loop reads each iteration's copy of `s`, so the loop is no
   -- site inside the run whose first statement writes `s`.
   ("unreached mark", sum ["    if i == 9_u64 {", "      set s = 7_u64;", "    }"], [runAt "main" [0]]),
   ("unreached mark outside a run", text [] (["  let s = 10_u64;", "  let n = 1_u64;"] ++
    times 4 ["    let k = n;", "    if i == 9_u64 {", "      set s = 7_u64;", "    }"]),
    [runAt "main" [0], loopAt "main" [2] [0, 1, 2, 3]]),
   ("Boolean mark", text [] ("  let found = False();" :: times 2 ["    set found = True();"]),
    [loopAt "main" [1] [0, 1]]),
   ("conditional Boolean mark", text [] ("  let b = 0_u64 == 1_u64;" ::
    times 4 ["    if i == 2_u64 {", "      set b = True();", "    }"]), four),
   ("two accumulators", text [] (["  let t = 1_u64;", "  let s = 10_u64;"] ++
    times 4 [add, "    set t = t *wrap 3_u64;"]), paired),
   ("adjacent additions", text [] ["  let s = 1_u64;", "  set s = s +wrap 2_u64;", "  set s = 3_u64 +wrap s;"],
    [runAt "main" [1]]),
   ("nested sums", text [] ("  let s = 10_u64;" :: times 2 ["    for (j in 0_u64..3_u64) {",
    "      set s = s +wrap j;", "    }"]), [loopAt "main" [1] [0, 1],
      { loopAt "main" [1, 0, 0] [0, 1, 2] (some [1, 0]) with binder := "j", repeats := 2 }]),
   ("same spelling in callee", text twice ("  let s = 10_u64;" ::
    times 4 ["    let v = twice(k: i);", "    set s = s +wrap v;"]), four),
   ("sum through parameter", text (["fn total(r: &u64) -> result: u64 reads(r) {", "  let s = 0_u64;"] ++
    times 3 ["    let v = r^;", "    set s = s +wrap v;"] ++ ["  return s;", "}"])
    ["  let a = 7_u64;", "  let t = total(r: &a);"], [loopAt "total" [1]]),
   ("read after addition", besideCase [addOne, "    set y = s;"] ["  set z = 2_u64;"], besideSites),
   ("write after addition", besideCase [addOne, "    set s = z;"] ["  let k = 2_u64;"], besideSites),
   ("reference after addition", besideCase [addOne, "    set y = r^;"]
    ["  if z == 5_u64 {", "    let k = 1_u64;", "  }"], besideSites),
   ("conditional without construction", text ["struct Index {", "  value: u64;",
    "  invariant bounded(index): index.value < 4_u64;", "}",
    "fn settled(value: u64) -> result: unit pure contract {", "  ensures value < 4_u64;", "} {",
    "  if value < 4_u64 {", "    return unit;", "  }", "  loop {", "  }", "}",
    "fn example(x: u64, flag: Bool) -> result: unit pure {", "  let one = settled(value: x);",
    "  if flag {", "    let idx = x;", "  }", "  return unit;", "}"]
    ["  let yes = True();", "  example(x: 1_u64, flag: yes);"], [runAt "example" [0]])]

/-- The run must actually enter a member that is no call. A site that is
never launched, or a run of calls alone, cannot witness the reading. -/
def entersMember (visits : List Visit) : List String :=
  if visits.any fun x => x.frame.point.caller matches some (.member _) then []
  else ["no statement of a non-call member ran"]

def checkTargets (what : String) (tree : Tree) (targets : List Target) : List String :=
  let S := subject tree
  checkRun what S fun visits => entersMember visits ++ targets.flatMap fun t => t.check S.code visits

/-- What fails of a program that exercises the reading of a member. -/
def fails (what source : String) (targets : List Target) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => [s!"{what}: the source has no tree"]
  | some tree => checkTargets what tree targets

/-- Both the source reader and the type reader take the declaration of
each item. Keep the parsed declaration trees, including function bodies. -/
def declarationTree (decls : List Tree) : Tree :=
  .node "program" (decls.map fun d => .node "item" [d])

/-- Hand-back can follow a replacement that ended a reference. Use the
machine's event history at arrivals and the acts' events between them. -/
def tracedSubject (tree : Tree) (sites : List SourceSite) :
    Subject (ArrivalMoments.tracedOf (typeDeclsOf tree)) :=
  let src := readSource tree
  let sym := Kernel.srcCode DeclaredPlaces.params (ArrivalMoments.tracedParams tree) src
  let derives : State (ArrivalMoments.tracedOf (typeDeclsOf tree)) → Obligation → Bool :=
    ObligationProblem.derives
  { code := ⟨{ source := src, params := DeclaredPlaces.params }, sites⟩
    history := ArrivalMoments.recorded
    F := { src, sym, derives, hist := fun t => t, referent := referentBinding }
    states := Kernel.statesOf sym derives }

/- The hand-back examples specify their groups directly. Check the same
groups in order, including both levels of a nested run. The moved-reference
probe is a reading control below and makes no state claim. -/
#eval show IO Unit from do
  let cases := MemberProbe.programs.filter fun p =>
    p.sites.isSome && p.name != (MemberProbe.moved 1).name
  let bad := cases.flatMap fun p =>
    let S := tracedSubject (declarationTree p.source.decls) (p.sites.getD [])
    checkRun p.name S fun visits => entersMember visits ++ S.code.sites.flatMap fun site =>
      let parent := match site.first with
        | [i, 0, 0] => some [i]
        | _ => none
      (runAt site.fn site.first parent site.count).check S.code visits true
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- Reuse the exact programs that exercise reference rebinding. A missing
fixture is a failure, as is reaching only an unrelated declaration group. -/
def scheduledReferences : List (String × Target) := [
  ("put at the iteration's index", loopAt "main" [1]),
  ("put from the caller's index beside a write", runAt "main" [4]),
  ("a loop over a parameter that is a part of an array", loopAt "pour" [0]),
  ("the original prefix and rebound suffix of a slice at a nonzero offset", runAt "paint" [3]),
  ("a declaration by a conditional", runAt "main" [2]),
  ("a loop through a reference that an assignment has rebound", loopAt "main" [4]),
  ("a loop through a reference that a branch has rebound", loopAt "main" [5]),
  ("a copy of a reference rebound since beside the element that one leads to", runAt "main" [4] none 3),
  ("a loop through a reference that each round rebinds alike",
    { loopAt "main" [3, 0, 0, 0, 0] with repeats := 2 }),
  ("a loop through a reference that each round rebinds to another shape",
    { loopAt "main" [4, 0, 0, 0, 0] with repeats := 2 })]

open DerivedSites in
/-- Additional permission examples. Supply a caller only for a standalone
function. Run both choices where a branch selects a reference. -/
def selectedReferences : List (String × List String × Target) :=
  let pick := fun (c : Nat) => [s!"  pick(c: {c}_u64);"]
  let grid := [array "v" 4, "  let a = array_filled::<Array<u64, 4>, 2>(value: v);", "  pour(r: &a[0_u64..2_u64]);"]
  let slice := [array "a" 6, "  pour(r: &a[2_u64..5_u64]);"]
  let choices := [0, 1].flatMap fun c => [
    ("the call never writes d", pick c, loopAt "pick" [5]),
    ("a reference that a branch has rebound", pick c, loopAt "pick" [5]),
    ("its elements from an array it never leads to", pick c, loopAt "pick" [5]),
    ("a reference that a selection gives", pick c, loopAt "pick" [3]),
    ("one of two parts beside the elements between them", pick c, runAt "pick" [3, 0, 0]),
    ("one of two parts beside a run between them", pick c, runAt "pick" [4, 0, 0]),
    ("each element of two parts that share none", pick c, loopAt "pick" [3, 0, 0] [0, 1])]
  choices ++ [
    ("a borrowed argument beside a different element", [], runAt "main" [2]),
    ("two elements after an invariant, which is no member", [], runAt "main" [4]),
    ("an element through it beside the array it led to before", [], runAt "main" [4]),
    ("a parameter rebound to a local", [array "a" 3, array "b" 3, "  pour(a: &a, b: &b);"], loopAt "pour" [2]),
    ("two parts of the one run a reference leads to", [], runAt "main" [5]),
    ("the copy of one rebound to another array since, beside that array", [], runAt "main" [4] none 3),
    ("a part of a run whose reference is rebound since", [], runAt "main" [4]),
    ("the element the round before formed it for beside this round's of another array", [],
      runAt "main" [3, 0, 0] none 2 2),
    ("a copy of it, the reference rebound since", [], { loopAt "main" [4, 0, 2, 0, 0] with repeats := 2 }),
    ("an element through it beside another array", [], runAt "main" [4, 0, 0, 0, 0] none 2 2),
    ("a reference that each of two loops, one in the other, rebinds to another shape", [],
      { loopAt "main" [4, 0, 0, 0, 0, 0, 0] with repeats := 4 }),
    ("what it led to in the outer loop's round beside another array", [], runAt "main" [4, 0, 1, 0, 0, 0, 0] none 2 4),
    ("the elements of a parameter that is a run", slice, loopAt "pour" [0]),
    ("the elements of a run of arrays, each written whole", grid, loopAt "pour" [0] [0, 1]),
    ("an element of it through a reference beside another", grid, runAt "pour" [1]),
    ("the elements of one such parameter from another's first",
      [array "a" 6, array "b" 6, "  pour(a: &a[1_u64..4_u64], b: &b[2_u64..5_u64]);"], loopAt "pour" [0])]

-- The state fixture's arrayCells constructs contiguous slices only. The
-- paged formal has the same loop, but passing this array slice to it must
-- fail at entry. The contiguous formal above must pass at every arrival.
#eval show IO Unit from do
  let some (_, src, _) := DerivedSites.expected.find? (·.1 == "the elements of a parameter whose run may cross pages")
    | throw (IO.userError "missing paged run fixture")
  let caller := DerivedSites.mainOf [DerivedSites.array "a" 6, "  pour(r: &a[2_u64..5_u64]);"]
  let S := subject (declarationTree (src.decls ++ caller.decls))
  let target := (loopAt "pour" [0]).check S.code S.run.visits
  unless target.isEmpty && S.projectionFailures.isEmpty &&
      S.failures.head? == some "the entry does not lead to pour [0], 0" do
    throw (IO.userError s!"contiguous slice at a paged formal: {target ++ S.projectionFailures ++ S.failures}")

#eval show IO Unit from do
  let runs := scheduledReferences.flatMap fun (what, target) =>
    match MemberProbe.programs.find? (·.name == what) with
    | none => [s!"missing schedule fixture: {what}"]
    | some p => checkTargets what (declarationTree p.source.decls) [target]
  let cases := selectedReferences.flatMap fun (what, body, target) =>
    match DerivedSites.expected.find? (·.1 == what) with
    | none => [s!"missing permission fixture: {what}"]
    | some (_, src, _) =>
      let extra := if body.isEmpty then [] else (DerivedSites.mainOf body).decls
      checkTargets (what ++ " " ++ String.join body) (declarationTree (src.decls ++ extra)) [target]
  unless (runs ++ cases).isEmpty do throw (IO.userError ("\n".intercalate (runs ++ cases)))

open DerivedSites in
/-- Use the declarations parsed by the schedule and permission fixtures.
For a function without a main, append its caller's declarations. -/
def sharedPrograms : List (String × Source × List Target) :=
  let call := fun (src : Source) body => readSource (declarationTree (src.decls ++ (mainOf body).decls))
  let write := fun before after => call (bounded before after) [array "a" 3, "  write(a: &a, k: 1_u64);"]
  let fill := fun clause => call (rowed clause) [array "a" 64, "  fill(a: &a, words: 4_u64);"]
  let q := fun pos parent => { loopAt "write" pos [0, 1, 2] parent with binder := "q" }
  let eight := fun parent => loopAt "fill" [1] [0, 1, 2, 3, 4, 5, 6, 7] parent .certified
  let localFact := "    invariant low: k < 3_u64;"
  let cert := ["    for (", "      i in 0_u64..2_u64,", "      apart(p, q) {", "      }",
    "    ) {", "      set a^[i] = i;", "    }"]
  let branch := fun body => write [] (["  if k != 7_u64 {"] ++ body ++ ["  }"])
  let rowsTarget := [loopAt "fill" [0] [0, 1, 2] none .certified]
  [("rows", MemberProbe.rows, rowsTarget),
   ("named range fact", MemberProbe.limitRows, rowsTarget),
   ("inner invariant needed", held (noted "j <= q") "j", [runAt "main" [0], loopAt "main" [2]]),
   ("inner invariant unused", held (noted "j <= q") "q",
    [runAt "main" [0], loopAt "main" [2], runAt "main" [2, 0, 1, 0, 0] (some [2, 0]) 2 9]),
   ("wrapping sum beside write", afterWrap, [runAt "main" [1, 0, 0] none 2 2]),
   ("one write", oneWrite, [loopAt "main" [1]]),
   ("whole write", wholeWrite, [loopAt "main" [1]]),
   ("later read", laterRead, [runAt "main" [1, 0, 0] none 2 3]),
   ("replace array", MemberProbe.replaceArray, [loopAt "f" [0]]),
   ("guarded writes", MemberProbe.guardedWrites, [loopAt "main" [2]]),
   ("guarded fill", MemberProbe.guardedFill, [loopAt "main" [1]]),
   ("branch index", MemberProbe.branchIndex, [loopAt "main" [1]]),
   ("inner bound per iteration", MemberProbe.innerBound, [loopAt "main" [1] [0, 1]]),
   ("guarded pair", MemberProbe.guardedPair, [runAt "main" [2]]),
   ("exclusive conditions", call (DerivedSites.split "x < 4_u64") [array "a" 3, "  split(a: &a, x: 4_u64);"],
    [runAt "split" [0]]),
   ("invariant after call", write [] (low "3_u64"), [q [1] none]),
   ("invariant before run", write unlessBelow (low "3_u64"), [runAt "write" [1], q [2] (some [2])]),
   ("local fact", branch ["    let gap = 0_u64;", localFact], [runAt "write" [0]]),
   ("certificate after call", fill "", [eight none]),
   ("certificate with requirement", fill "  requires 1_u64 <= words;", [runAt "fill" [0], eight (some [1])]),
   ("fact after certificate", branch (cert ++ [localFact]),
    [runAt "write" [0], loopAt "write" [1, 0, 0] [0, 1] (some [1]) .certified]),
   ("fact before certificate", branch (localFact :: cert),
    [runAt "write" [0], loopAt "write" [1, 0, 1] [0, 1] (some [1]) .certified])]

#eval show IO Unit from do
  let bad := sharedPrograms.flatMap fun (what, src, targets) =>
    checkTargets what (declarationTree src.decls) targets
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

#eval show IO Unit from do
  let bad := (programs ++ morePrograms ++ referencePrograms ++ accumulatingPrograms).flatMap fun (what, source, targets) =>
    fails what source targets
  let some tree := DeclaredPlaces.treeOf caseText | throw (IO.userError "no tree for the two calls")
  let calls := subject tree (some [{ fn := "main", first := [2], count := 2 }])
  let control := checkRun "calls" calls entersMember
  unless control == ["calls: no statement of a non-call member ran"] do
    throw (IO.userError s!"a site of calls alone: {control}")
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- Compare the original binding in the source reading with the
private installation in the physical trace. Keep the two indices distinct. -/
private def copyChecks (c : SiteCode) (region : SPos) : List (Bool × Bool × Bool × Bool) :=
  let x := binderName "r" [1]
  let root := Root.binding ([], 0) x
  (inOrder c).filterMap fun m => do
    let f ← (m.strand? []).bind (·.frames.head?)
    let w ← f.point.inside
    guard (w.region == region && f.point.phase == 0)
    let privateRoot := Root.binding f.act x
    let v ← m.store.root? privateRoot
    let t := (m.asStatements c).trace
    let (i, _, _) ← lastBind t root
    let (j, _, _) ← lastBind m.trace privateRoot
    return (MemberEntry.useAt t root i v root i,
      MemberEntry.useAt m.trace privateRoot j v privateRoot j,
      MemberEntry.useAt t root i v privateRoot j,
      MemberEntry.useAt t root i v root (i + 1))

-- [REF-2] A content write preserves r. Both children read it, but the
-- source bound it only once, even when all copies name the same target.
#eval show IO Unit from do
  let source := text [] ["  let a = 1_u64;", "  let r = &a;", "  set r^ = 2_u64;",
    "  if 0_u64 == 0_u64 {", "    let x = r^;", "    let y = r^;", "  }", "  let z = 3_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "no tree for shared reads")
  let S := subject tree (some [{ fn := "main", first := [3], count := 2 },
    { fn := "main", first := [3, 0, 0], count := 2 }])
  let r := Root.binding ([], 0) (binderName "r" [1])
  let a := Place.binding ([], 0) (binderName "a" [0])
  let seen := (inOrder S.code).filterMap fun m => do
    let f ← (m.strand? []).bind (·.frames.head?)
    let w ← f.point.inside
    guard (f.point.phase == 0 && w.given.contains (binderName "r" [1]) &&
      (w.region == [3, 0, 0] || w.region == [3, 0, 1]))
    let h := (m.asStatements S.code).trace
    let bindings := h.toList.filterMap fun e => match e.kind with
      | .refBind q ts _ => if q == r then some ts else none
      | _ => none
    return (w.region, refValid h r, bindings)
  for region in [[3, 0, 0], [3, 0, 1]] do
    unless copyChecks S.code region == [(true, true, false, false)] do
      throw (IO.userError s!"wrong binding evidence at {region}")
  unless whole S.code && seen == [([3, 0, 0], true, [[a]]), ([3, 0, 1], true, [[a]])] do
    throw (IO.userError s!"source bindings at the two reads: {repr seen}")

/-! ### A reference that ended before the launch -/

/-- Two statements after `r`'s referent is moved away, of which the first names
`r` and does not use it. -/
def movedText : String := text [] [DerivedSites.array "a" 3, "  let y = 0_u64;", "  let z = 0_u64;", "  let r = &a;",
  "  let b = move a;", "  if y == 1_u64 {", "    let v = r^[0_u64];", "  }", "  set z = 3_u64;"]

/-- How a reading of the run differs from the source, its site written by hand:
the judgment of references refuses the use of `r`, so the states of the
program are not asked. -/
def movedDiffers (view : Machine SourcePt → Machine SourcePt) : Option (List Differs) :=
  (DeclaredPlaces.treeOf movedText).map fun tree =>
    { subject tree (some [{ fn := "main", first := [5], count := 2 }]) with view }.differs

/-- The second conditional names the ended reference. The first gets a copy
too, then starts two members of its own, neither of which names it. As in
`movedText`, the sites are explicit and we ask only about the reading. -/
def movedNested : String := text [] [DerivedSites.array "a" 3, "  let r = &a;", "  let b = move a;",
  "  if 0_u64 == 0_u64 {", "    let x = 1_u64;", "    let y = 2_u64;", "  }",
  "  if 0_u64 == 1_u64 {", "    let v = r^[0_u64];", "  }"]

/-- Validity at the launch, at the two inner entries and on resuming the
outer member. Read the actual machines, including the scope exit. -/
def nestedValidity (c : SiteCode) : List (String × Bool) :=
  let r := binderName "r" [1]
  (inOrder c).filterMap fun m => do
    let f ← (m.strand? []).bind (·.frames.head?)
    let w ← f.point.inside
    let where_ ←
      if w.region == [3] && (m.store.root? (.binding f.act r)).isSome then
        if c.launchesRun f.point then some "before"
        else if m.members.length == 4 then some "after" else none
      else if f.point.phase == 0 && w.given.isEmpty then
        if w.region == [3, 0, 0] then some "x" else if w.region == [3, 0, 1] then some "y" else none
      else none
    return (where_, refValid (m.asStatements c).trace (.binding ([], 0) r))

#eval show IO Unit from do
  let some tree := DeclaredPlaces.treeOf movedNested | throw (IO.userError "no tree for nested references")
  let S := subject tree (some [{ fn := "main", first := [3], count := 2 },
    { fn := "main", first := [3, 0, 0], count := 2 }])
  unless (copyChecks S.code [3]).head? == some (false, true, false, false) do
    throw (IO.userError "a private binding must not revive the moved original")
  let seen := nestedValidity S.code
  unless whole S.code && seen.take 3 == [("before", false), ("x", false), ("y", false)] &&
      !(seen.drop 3).isEmpty && (seen.drop 3).all (· == ("after", false)) do
    throw (IO.userError s!"validity of r across the inner launch: {repr seen}, ended: {whole S.code}")

/-- Hold the second member's physical root, selection and original
index fixed while comparing the installation and the later entry. -/
private def waitingCopy (c : SiteCode) : Option (Bool × Bool × Bool × Bool) := do
  let ms := inOrder c
  let atRegion := fun (region : SPos) => ms.find? fun m =>
    ((m.strand? []).bind (·.frames.head?)).any fun f =>
      f.point.phase == 0 && f.point.inside.any fun w => w.region == region
  let installed ← atRegion [2]
  let later ← atRegion [3]
  let f ← (later.strand? []).bind (·.frames.head?)
  let x := binderName "r" [1]
  let source := Root.binding ([], 0) x
  let copy := Root.binding f.act x
  let v ← installed.store.root? copy
  guard (later.store.root? copy == some v)
  let t := (installed.asStatements c).trace
  let u := (later.asStatements c).trace
  let (i, _, _) ← lastBind t source
  let (j, _, _) ← lastBind installed.trace copy
  guard (lastBind u source == lastBind t source && t.size < u.size)
  return (MemberEntry.useAt t source i v source i, MemberEntry.useAt installed.trace copy j v copy j,
    MemberEntry.useAt u source i v source i, MemberEntry.useAt later.trace copy j v copy j)

-- Both members receive r. The first moves the target after installation.
-- Check the second member before the untaken branch, without claiming acceptance.
#eval show IO Unit from do
  let src := text [] [DerivedSites.array "a" 3, "  let r = &a;", "  let b = move a;",
    "  if 0_u64 == 1_u64 {", "    let v = r^[0_u64];", "  }"]
  let some tree := DeclaredPlaces.treeOf src | throw (IO.userError "no tree for a move after launch")
  let S := subject tree (some [{ fn := "main", first := [2], count := 2 }])
  let start := copyChecks S.code [2]
  let later := copyChecks S.code [3]
  unless whole S.code && waitingCopy S.code == some (true, true, false, false) &&
      start.head? == some (true, true, false, false) &&
      later.head? == some (false, false, false, false) do
    throw (IO.userError s!"move after installation: {repr start} then {repr later}")

#eval show IO Unit from do
  let some tree := DeclaredPlaces.treeOf callsReading | throw (IO.userError "no tree for calls reading r")
  let S := subject tree (some [{ fn := "f", first := [2], count := 2 }])
  let ms := (inOrder S.code).map (Machine.asStatements S.code)
  let sym := S.F.sym
  let xs := arrivalsOf (sourceStateSettingOf (typeDeclsOf tree)) S.F.hist sym.joinOf sym.preds sym.opens S.F.referent ms
  let roles := xs.filterMap fun (pt, _) => match pt.caller with
    | some (.launch none refs none) => some (pt.pos, refs.map (·.1))
    | some (.call _) => if pt.phase == 0 then some (pt.pos, []) else none
    | none => none
    | _ => some (pt.pos, ["unexpected member"])
  unless whole S.code && roles == [([2], ["r"]), ([2], []), ([3], [])] do
    throw (IO.userError s!"the launch and entries of two calls reading r: {repr roles}")

-- The model itself holds a reference to a reference variable. It has a
-- private input name, distinct from the copy the source reads.
#eval show IO Unit from do
  let some tree := DeclaredPlaces.treeOf throughInside | throw (IO.userError "no tree for the outer parameter")
  let S := subject tree
  let found := (inOrder S.code).any fun m => m.running.any fun (act, w) =>
    w.fn == "f" && w.region == [0] && w.given.contains "r" && (m.store.root? (.binding act "r")).isSome &&
      sameHeld (m.store.root? (.binding act "%arg.r")) (some (Held.ref (Place.binding w.base "r"))) &&
      sameHeld (m.store.root? (.binding act "r")) (m.store.root? (.binding w.base "r"))
  unless found do throw (IO.userError "no member holds both the private input and the copy of r")

-- A real binding by the outer member has to move to the base even while
-- the member is suspended. Removing just that binding exposes the old target.
#eval show IO Unit from do
  let source := text [] ["  let x = 1_u64;", "  let y = x;", "  if x == 1_u64 {",
    "    let r = &x;", "    set r = &y;", "    let k = 3_u64;", "    let l = 4_u64;", "    set r^ = k;", "  }",
    "  let z = 5_u64;"]
  let some tree := DeclaredPlaces.treeOf source | throw (IO.userError "no tree for rebinding")
  let S := subject tree (some [{ fn := "main", first := [2], count := 2 },
    { fn := "main", first := [2, 0, 2], count := 2 }])
  let r := Root.binding ([], 0) (binderName "r" [2, 0, 0])
  let x := Place.binding ([], 0) (binderName "x" [0])
  let y := Place.binding ([], 0) (binderName "y" [1])
  let targets := (inOrder S.code).filterMap fun m => do
    let f ← (m.strand? []).bind (·.frames.head?)
    let w ← f.point.inside
    guard (f.point.phase == 0 && w.region == [2, 0, 2])
    let h := (m.asStatements S.code).trace
    let old := h.filter fun e => match e.kind with
      | .refBind q ts _ => !(q == r && ts == [y])
      | _ => true
    return ((lastBind h r).map (·.2.1), (lastBind old r).map (·.2.1))
  unless whole S.code && targets == [(some [y], some [x])] do
    throw (IO.userError s!"rebinding at the inner entry: {repr targets}")

/-! ### A reference to a local of an ended block -/

/-- The arrivals the edges of the source do not lead to in a reading of a
program's run: the position, and whether the arrival begins a site. -/
def unled (source : String) (view : Machine SourcePt → Machine SourcePt) : List (SPos × Bool) :=
  match DeclaredPlaces.treeOf source with
  | none => []
  | some tree =>
    let S := { subject tree with view }
    (S.steps.filter (·.value.isNone)).map fun s => (s.here.frame.point.pos, s.here.launch)

/-- `endedLocal` in `main`. -/
def endedOutside : String := text [] (["  let x = 0_u64;", "  let y = x;"] ++ endedLocal "y" "x")

/-! ### Readings that are refused -/

/-- The trace where the launch's binding of a given reference is the reaching
activation's too. -/
def keepsLaunch (m : Machine SourcePt) : Machine SourcePt :=
  let base := fun (r : Root) => m.running.foldl (fun r x => x.2.asBase x.1 r) r
  { m.asSource with
    trace := m.asSource.trace.map fun e => { e with kind := match e.kind with
      | .refBind r ts b => .refBind (base r) ts b
      | k => k } }

/-- The store under an exchange of other names. -/
def exchanging (home : MemberAt → ActId → String → ActId) (m : Machine SourcePt) : Machine SourcePt :=
  { m.asSource with
    store := m.store.renamed fun r => m.running.foldr (fun x r => swapOwner x.2.base (home x.2 x.1) r) r }

/-- A loop of three iterations. -/
def loopOfThree : String := text [] (DerivedSites.array "a" 3 :: DerivedSites.times 3 ["    set a[i] = i;"])

/-- The machines of that loop, the starting strand's binder left at the lower
endpoint once the iterations have run. -/
def keepsLower (m : Machine SourcePt) : Machine SourcePt :=
  if m.members.isEmpty || !m.running.isEmpty then m.asSource else
    let held := fun (a : ActId) (h : Held) => (m.store.get? (Place.binding a (hiddenName "lower" [1]))).getD h
    { m with store := { m.store with roots := m.store.roots.map fun (r, h) =>
        (r, match r with
          | .binding a n => if n == binderName "i" [1, 0] then held a h else h
          | _ => h) } }

/-- The points at which the edges of the source do not lead on, in a reading of
that loop's run, and where none lead there. -/
def loopRefused (view : Machine SourcePt → Machine SourcePt) (between : SourcePt → Bool) : List Nat × Nat :=
  match DeclaredPlaces.treeOf loopOfThree with
  | none => ([], 0)
  | some tree =>
    let S := { subject tree with view, between }
    ((S.steps.filter (·.value.isNone)).map (·.here.frame.point.phase), S.run.problems.length)

-- Expose the first iteration's end or hide its first statement. In each
-- case change only the mode of one strand at one machine.
#eval show IO Unit from do
  let some tree := DeclaredPlaces.treeOf loopOfThree | throw (IO.userError "no loop tree")
  let S := subject tree
  let ms := inOrder S.code
  let actual := ms.map (Machine.asStatements S.code)
  unless (S.projectionError actual).isNone do throw (IO.userError "wrong projected loop arrivals")
  unless (S.projectionError ms).isSome do
    throw (IO.userError "unrenamed loop history passed as statements")
  for phase in [memberReturnPhase, 0] do
    let some j := ms.findIdx? (fun m => ((m.strand? []).bind (·.frames.head?)).any fun f =>
      f.point.phase == phase && f.point.inside.any (·.region == [1, 0])) |
      throw (IO.userError s!"missing iteration phase {phase}")
    let changed := actual.zipIdx.map fun (m, k) =>
      if j != k then m else
        { m with strands := m.strands.map fun st => match st.frames with
          | f :: _ => { st with mode := if phase == 0 then .joining [] [] f.point else .run }
          | [] => st }
    unless S.projectionError changed == some (j, "arrival count") do
      throw (IO.userError s!"phase {phase} at {j}: {repr (S.projectionError changed)}")

/-! ### What a launch leaves of the names -/

/-- A launch of a run in an execution: its arrival, and how it goes on, by what
the strand stands at after the step, and whether the site is in a member. -/
structure LaunchSeen where
  inside : Bool
  to : String
  deriving BEq, Repr

/-- The launches of a run's sites, each with the parts of `Reader.NamesKept`
that fail between the machine before the step and the one after it, as the
subject reads the two. -/
def Subject.launchNames {σ : StateSetting} (S : Subject σ) : List (LaunchSeen × List String) :=
  let ms := inOrder S.code
  let steps := fun (m : Machine SourcePt) (s : StrandId) => (m.strand? s).map (·.steps)
  (S.run.visits.filter fun x => S.code.launchesRun x.frame.point).map fun x =>
    match (ms.zip (ms.drop 1)).find? fun y => steps y.1 x.strand == steps x.raw x.strand,
        S.state (SPt.of x.frame.point) with
    | some (_, next), some st =>
      let m := S.view next
      let a := S.read x
      let act := x.frame.readAct
      let to := match ((next.strand? x.strand).bind (·.frames.head?)).bind (·.point.caller) with
        | some (.call _) => "a call"
        | some (.member _) => "a member"
        | some (.launch ..) => "the references read"
        | none => "no member"
      let read := st.roots.filterMap fun r => (a.place r.1).map (·.root)
      let roots := read.all fun r => sameHeld (m.store.root? r) (x.m.store.root? r)
      let acts := read.all fun
        | .binding b _ => m.store.acts.contains b == x.m.store.acts.contains b
        | _ => true
      let before := (m.trace.toList.take x.m.trace.size).toArray
      let history := st.roots.all fun r =>
        !refValid before (.binding act r.1) || refValid x.m.trace (.binding act r.1)
      let later := (m.trace.toList.drop x.m.trace.size).all fun e => match e.kind with
        | .refBind q _ _ => st.roots.all fun r => q != .binding act r.1
        | _ => true
      ({ inside := x.frame.point.inside.isSome, to := to },
        [(roots, "roots"), (acts, "acts"), (history, "history"), (later, "later")].filterMap fun y =>
          if y.1 then none else some y.2)
    | _, _ => ({ inside := x.frame.point.inside.isSome, to := "nothing" }, ["no state or no step"])

/-- The same, of the program a text spells, in a reading of its run. -/
def launchNames (source : String) (view : Machine SourcePt → Machine SourcePt := Machine.asSource) :
    List (LaunchSeen × List String) :=
  match DeclaredPlaces.treeOf source with
  | none => []
  | some tree => { subject tree with view }.launchNames

-- `LaunchNamesKept` holds at the launches of the programs above, of which there
-- is one of each way a launch goes, outside a member and inside one: a call that
-- is a member of a site in a member is entered as that member. In each
-- reading refused above, the part of it that the reading breaks fails.
#eval show IO Unit from do
  let sources := ((programs ++ morePrograms).map fun x => (x.1, x.2.1)) ++ [("a site at a join", joinText), ("a site in a member's callee", nestedText),
    ("a reference to a local of an ended block", endedOutside), ("the same inside a member", endedInside)]
  let seen := sources.map fun (what, source) => (what, launchNames source)
  let bad := seen.flatMap fun (what, xs) => (xs.filter (!·.2.isEmpty)).map fun x => s!"{what}: {repr x}"
  let all := seen.flatMap fun x => x.2.map (·.1)
  let ways := [("a call", false), ("a member", false), ("a member", true),
    ("the references read", false), ("the references read", true)]
  let absent := ways.filterMap fun (to, inside) =>
    if all.contains { to := to, inside := inside } then none else some s!"no launch goes to {to}, inside a member: {inside}"
  let refused := fun (what source part : String) (view : Machine SourcePt → Machine SourcePt) =>
    if (launchNames source view).any (·.2.contains part) then []
    else [s!"{what}: {part} holds, {repr (launchNames source view)}"]
  let bad := bad ++ absent ++
    refused "names exchanged by scope alone" endedOutside "roots" (exchanging fun w own n =>
      if w.outer.any fun e => e.1 == n || entryName e.1 == n then w.home own n else own) ++
    refused "every name exchanged" localText "roots" (exchanging fun _ own _ => own) ++
    refused "the launch's binding kept" throughText "later" keepsLaunch
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- Whether a reading of a program's run differs from the source, each time in
one way at one of the bindings `names`, by their names in the source. -/
def refusedFor (source what : String) (names : List String) (point : String × SPos × Nat)
    (view : Machine SourcePt → Machine SourcePt) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => ["a control's source has no tree"]
  | some tree =>
    let found := { subject tree with view }.differs
    if !found.any (·.point == some point) then [s!"expected {what} of {names} at {repr point}, got {repr found}"]
    else (found.filter fun d => !(d.what == what && names.contains (d.name.takeWhile (· != '@')).toString)).map fun d =>
      s!"a reading is refused for {repr d}, not for {what} of {names}"

#eval show IO Unit from do
  let bad :=
    (if movedDiffers Machine.asSource == some [] then [] else
      [s!"a reference that ended before the launch: {repr (movedDiffers Machine.asSource)}"]) ++
    (match movedDiffers keepsLaunch with
      | some (d :: ds) => (if d.point == some ("main", [5], 0) then [] else [s!"launch: {repr d}"]) ++
        (d :: ds).filterMap fun d =>
          if d.what == "valid" && d.name.startsWith "r" then none else some s!"the launch's binding kept: {repr d}"
      | _ => ["a trace that keeps the launch's binding is not refused"]) ++
    refusedFor localText "holds" ["k", "r"] ("main", [2, 0, 1], 0) (fun m => { m with trace := m.asSource.trace }) ++
    refusedFor localText "valid" ["r"] ("main", [2, 0, 2], 0) (fun m => { m.asSource with trace := m.trace }) ++
    refusedFor localText "holds" ["x", "y"] ("main", [2], 0) (exchanging fun _ own _ => own) ++
    refusedFor throughText "holds" [entryName "r"] ("f", [0], 0) (exchanging fun w own n =>
      if (w.outer.any fun e => entryName e.1 == n) then own else w.home own n) ++
    refusedFor loopOfThree "holds" ["i"] ("main", [1], leavePhase 1) keepsLower ++
    -- The arrivals read here have no history, in which the block's end would end
    -- the reference, so no reading leads out of the block; the launch and what
    -- follows it are led to.
    (if unled endedOutside Machine.asSource == [([5], false)] &&
        unled endedInside Machine.asSource == [([2, 0, 4], false)]
      then [] else [s!"after an ended block: {unled endedOutside Machine.asSource}, " ++
        s!"{unled endedInside Machine.asSource}"]) ++
    ([(endedOutside, [5]), (endedInside, [2, 0, 4])].filterMap fun (source, p) =>
      let byScope := exchanging fun w own n =>
        if w.outer.any fun e => e.1 == n || entryName e.1 == n then w.home own n else own
      if (unled source byScope).contains (p, true) then none
      else some "a reading by the names in scope alone is not refused at a launch after an ended block") ++
    (if loopRefused Machine.asSource betweenStatements == ([], 0) then [] else ["the loop is refused as it is read"]) ++
    (if (loopRefused keepsLower betweenStatements).1.contains (leavePhase 1) then []
      else ["a loop left with its binder at the lower endpoint is not refused"])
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
  { code := ⟨{ source := src, params := releasing }, sitesOf releasing src⟩,
    F := { src, sym, derives := srcDerives, hist := fun _ => (), referent := referentBinding },
    states := Kernel.statesOf sym srcDerives }

def failuresReleasing (what source : String) : List String :=
  match DeclaredPlaces.treeOf source with
  | none => [s!"{what}: the source has no tree"]
  | some tree =>
    let S := subjectReleasing tree
    (S.failures ++ S.projectionFailures ++
      (if (membersOf S.run.visits).isEmpty then ["no member is passed"] else [])).map (s!"{what}: " ++ ·)

#eval show IO Unit from do
  let bad := failuresReleasing "case" caseText ++ failuresReleasing "arm" armText ++ failuresReleasing "loop" loopText ++
    failuresReleasing "nested" nestedText ++ failuresReleasing "scope" scopeText ++
    failuresReleasing "join" joinText
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- An owned argument emits nothing. The waiting frame follows two
bindings, with no start event in the ordered branch. -/
private def orderedOffsets : Bool :=
  let a : ActId := ([0], 0)
  let b : ActId := ([1], 0)
  let v := Held.ref (Place.binding ([], 0) "x")
  let args := [("n", Held.owned (.int 64 false 1)), ("r", v), ("q", v)]
  let t := Creation.appendEvents #[] [] [] (bindEvents a args ++ bindEvents b args)
  let check := fun (act : ActId) (index : Nat) =>
    MemberEntry.useAt t (.binding act "r") index v (.binding act "r") index
  check a 0 && check b 2 && !check a 1 && !check b 1 && !check b 3

private def sameValueWrite : Bool :=
  let act : ActId := ([], 0)
  let p := Place.binding act "r"
  let v := Held.ref (Place.binding act "x")
  let t := Creation.appendEvents #[] [] [] (bindEvents act [("r", v)])
  let writes := RowEvent.ofWrite { kind := .write, place := p } p v
  let u := Creation.appendEvents t [] [] (writes.map RowEvent.toEvKind)
  MemberEntry.useAt t p.root 0 v p.root 0 &&
    !MemberEntry.useAt u p.root 0 v p.root 0 &&
    MemberEntry.useAt u p.root 2 v p.root 2

#guard orderedOffsets
#guard sameValueWrite

/-- A member formed r itself and handed it to the caller. The caller's
target survives the scope exit, but the member's holder does not.
The new outer record alone also passes when the target was consumed. -/
private def afterHandBack (moved : Bool) : Bool :=
  let outer : ActId := ([], 0)
  let inner : ActId := ([0], 0)
  let x := Place.binding outer "x"
  let v := Held.ref x
  let src := Place.binding inner "r"
  let dst := Place.binding outer "r"
  let store : Store := { roots := [(src.root, v), (dst.root, v)], acts := [inner, outer] }
  let formed := bindEvents inner [("r", v)]
  let loss : List EvKind := if moved then [.access {kind := .consume, place := x}] else []
  let prior := Creation.appendEvents #[] [] [] (formed ++ loss)
  let put := RowEvent.ofWrite {kind := .write, place := dst} dst v
  let handed := Creation.appendEvents prior [] []
    (.access {kind := .read, place := src} :: put.map RowEvent.toEvKind)
  let ended := Creation.appendEvents handed [] [] [.scopeEnd (store.activationRoots inner)]
  (refValid prior src.root == !moved) &&
    !refValid ended src.root && refValid ended dst.root &&
    !MemberEntry.useAt ended src.root 0 v src.root 0 &&
    (MemberEntry.handBackUse prior ended [] [] src.root dst.root 0 v dst.root (prior.size + 2) == !moved) &&
    !MemberEntry.handBackUse prior ended [] [] src.root dst.root 0 v dst.root 0 &&
    !MemberEntry.handBackUse prior ended [] [] src.root dst.root 0 v src.root (prior.size + 2)

#guard afterHandBack false
#guard afterHandBack true

/-- Run both physical rows, including the read on the skipped path.
The starter already has a different reference, so a skipped write must
leave both its old value and its old record in place. -/
private def handBackThenPrepare (skip moved : Bool) : Bool := Id.run do
  let outer : ActId := ([], 0)
  let inner : ActId := ([0], 0)
  let member : MemberAt := ⟨"main", [], outer, [("r", outer)], ["r"], [], ["r"]⟩
  let old := Held.ref (Place.binding outer "y")
  let target := Place.binding (if skip then inner else outer) "x"
  let value := Held.ref target
  let src := Root.binding inner "r"
  let dst := Root.binding outer "r"
  let loss : List EvKind := if moved then [.access {kind := .consume, place := target}] else []
  let prior := Creation.appendEvents #[] [] []
    (bindEvents outer [("r", old)] ++ bindEvents inner [("r", value)] ++ loss)
  let roots := [(src, value), (dst, old), (Root.binding outer "y", Held.owned (.int 64 false 1))]
  let store : Store := { acts := [inner, outer], roots :=
    if moved then roots else (target.root, Held.owned (.int 64 false 0)) :: roots }
  let .ok written events (.ret []) := execRow {} (member.handBack inner) store [] | return false
  let row : Machine SourcePt := { store := written, trace := prior }
  let handed := row.emit [] (events.map RowEvent.toEvKind)
  let resumed := (handed.emit [] (activationEnd handed inner)).dropActivation inner
  let next := readRefs (homeIn none outer) ["r"] [] fun refs =>
    .finish (.goto {fn := "main", pos := [], caller := some (.launch none refs none)})
  let .ok _ [.access read none] (.goto pt) := execRow {} next resumed.store [] | return false
  let [("r", saved)] := pt.refs | return false
  unless read.place.root == dst && read.kind == .read && (resumed.store.root? src).isNone do
    return false
  if skip then
    return events.length == 1 && saved.sameRef old &&
      lastBind resumed.trace dst == lastBind prior dst &&
      MemberEntry.useAt resumed.trace dst 0 old dst 0
  return events.length == 3 && saved.sameRef value && refValid resumed.trace dst &&
    (MemberEntry.handBackUse prior resumed.trace [] [] src dst 1 saved dst (prior.size + 2) == !moved)

#guard handBackThenPrepare false false
#guard handBackThenPrepare false true
#guard handBackThenPrepare true false

/-- With no old outer value, skipping a first transfer leaves the
next preparation stuck. This is a machine control, with no site
permission or source acceptance asserted. -/
private def skippedDeclaration : Bool := Id.run do
  let outer : ActId := ([], 0)
  let inner : ActId := ([0], 0)
  let member : MemberAt := ⟨"main", [], outer, [("r", outer)], [], [], ["r"]⟩
  let value := Held.ref (Place.binding inner "x")
  let store : Store := { acts := [inner, outer], roots :=
    [(.binding inner "r", value), (.binding inner "x", .owned (.int 64 false 0))] }
  let .ok written [.access a none] (.ret []) := execRow {} (member.handBack inner) store [] | return false
  let resumed := written.dropActivation inner
  let next := readRefs (homeIn none outer) ["r"] [] fun refs =>
    .finish (.goto {fn := "main", pos := [], caller := some (.launch none refs none)})
  let .stuck _ := execRow {} next resumed [] | return false
  return a.kind == .read && a.place == Place.binding inner "r" &&
    (resumed.root? (.binding outer "r")).isNone

#guard skippedDeclaration

/-- Keep the executable function fixed and change only the declaration
used to read parameter types. The mixed Source is a control for the
two readers, with no claim that all chapter premises hold. -/
private def aliasDeclaration (mixed : Bool) : Option Bool := do
  let program := fun ty => given "  let a = 7_u64;" (ty ++ ") -> result: unit reads(r)")
    ["  let q = r;", "  let pad = 1_u64;", "  let x = q^;"]
  let tree ← DeclaredPlaces.treeOf (program "&u64")
  let other ← DeclaredPlaces.treeOf (program "u64")
  let original := readSource tree
  let src := if mixed then {original with decls := (readSource other).decls} else original
  let f ← src.fn? "f"
  let q := binderName "q" [0]
  guard ((boundRefs f [0] [q]).contains q && (usedRefs f [[2]]).contains q)
  let view := FnReads.of DeclaredPlaces.params src f
  let t ← view.tys.lookup q
  return match t with
    | .owned _ => mixed && (view.formsAt [0]).isNone
    | .ref _ => !mixed && ((view.formsAt [0]).map Prod.fst == some q)
    | .unread _ => false

#eval show IO Unit from do
  for mixed in [false, true] do
    unless aliasDeclaration mixed == some true do
      throw (IO.userError s!"alias declaration mismatch control failed with mixed={mixed}")


/-- Two explicit sites on one ordered execution. The first member
rebinds r. A later member reads through the value that left the first
site. Revival restores the array contents but not the earlier selection. A
failure names the first requirement the run misses. -/
private def transferRun (skip moved : Bool) : Except String Unit := do
  let need := fun (what : String) (held : Bool) => (if held then .ok () else .error what : Except String Unit)
  let body := if skip then [DerivedSites.array "local_array" 3, "    set r = &local_array;"]
    else ["    set r = &b;"] ++
      (if moved then ["    let old = move b;", "    set b = move old;"] else [])
  let src := text [] ([DerivedSites.array "a" 3, DerivedSites.array "b" 3,
    "  let r = &a;", "  if 0_u64 == 0_u64 {"] ++ body ++
    ["  }", "  let pad = 1_u64;", "  let z = r^[0_u64];", "  let last = 2_u64;"])
  let some tree := DeclaredPlaces.treeOf src | throw "the source has no tree"
  let c := (subject tree (some [{fn := "main", first := [3], count := 2},
    {fn := "main", first := [5], count := 2}])).code
  let ms := inOrder c
  let atFrame := fun (test : Frame SourcePt → Bool) => ms.find? fun m =>
    ((m.strand? []).bind (·.frames.head?)).any test
  let top := fun (m : Machine SourcePt) => (m.strand? []).bind (·.frames.head?)
  let some returning := atFrame fun f => f.point.phase == memberReturnPhase &&
    f.point.inside.any (fun w => w.region == [3]) | throw "the first member does not return"
  let some first := top returning | throw "the first member has no frame"
  let name := binderName "r" [2]
  let inner := Root.binding first.act name
  let outer := Root.binding ([], 0) name
  let some v := returning.store.root? inner | throw "the member's own name has no value"
  let some old := returning.store.root? outer | throw "the declaring activation's name has no value"
  let some (i, _, _) := lastBind returning.trace inner | throw "the member's own name has no record"
  let some oldRecord := lastBind returning.trace outer | throw "the outer name has no record"
  let some resumed := stepBy c {} returning [] | throw "the return does not step"
  need "the member's name ends" ((resumed.store.root? inner).isNone && !refValid resumed.trace inner)
  let expected := if skip then old else v
  need "the member rebinds the name" (!v.sameRef old)
  need "the outer name after the return" (resumed.store.root? outer == some expected)
  let some prepared := atFrame fun f => f.point.pos == [5] && f.point.caller.isNone && f.point.phase == 0
    | throw "the second site is not reached"
  let some launch := stepBy c {} prepared [] | throw "the preparation does not step"
  let some saved := top launch | throw "the launch has no frame"
  need "the saved references" (saved.point.refs == [(name, expected)])
  need "the outer name at the preparation" (prepared.store.root? outer == some expected)
  let some use := stepBy c {} launch [] | throw "the launch does not step"
  let some child := top use | throw "the member has no frame"
  need "the second member begins with the reference" (child.point.inside.any (fun w => w.region == [5]) &&
    use.store.root? (.binding child.act name) == some expected)
  let some next := stepBy c {} use [] | throw "the second member does not step"
  let target := if skip then binderName "a" [0] else binderName "b" [1]
  need "the read of the target" ((next.trace.toList.drop use.trace.size).any fun e => match e.kind with
    | .access a => a.kind == .read && a.place.root == .binding ([], 0) target
    | _ => false)
  let some (j, _, _) := lastBind use.trace outer | throw "the outer name has lost its record"
  need "the run is whole" (whole c)
  need "the outer reference stays valid" (refValid use.trace outer)
  if skip then
    need "the outer record stays" (lastBind use.trace outer == some oldRecord)
    need "the use is of the outer record" (MemberEntry.useAt use.trace outer oldRecord.1 old outer j)
  else
    need "the hand-back is the last record" (j == returning.trace.size + 2)
    need "the use is of the hand-back" (MemberEntry.handBackUse returning.trace use.trace [] first.origin inner outer
      i v outer j == !moved)

#eval show IO Unit from do
  for (skip, moved) in [(false, false), (true, false), (false, true)] do
    if let .error what := transferRun skip moved then
      throw (IO.userError s!"ordered transfer failed with skip={skip}, moved={moved}: {what}")

/-- The table's own step at `let q = r;`, where an inner reference `r` hides
an owned one. With the inner root's type in the table `q` is a reference.
Without it the step reads the owned type of the outer root, the mistake a
table that lacks a type would make. Only the reading is run, with no claim
that the source is accepted. -/
private def filteredAlias (present : Bool) : Option Bool := do
  let tree ← DeclaredPlaces.treeOf (text [] ["  let a = 7_u64;", "  let r = a;", "  if 0_u64 == 0_u64 {",
    "    let r = &a;", "    let q = r;", "  }"])
  let src := readSource tree
  let f ← src.fn? "main"
  let d := SiteTypes.read src
  let step := bindingStep f d.base.field (d.expr DeclaredPlaces.params src f.name)
    (d.inside DeclaredPlaces.params src f.name)
  let pos : SPos := [2, 0, 1]
  let before := ((bindingPositions f).takeWhile (· != pos)).foldl step (d.params src f.name)
  let inner := binderName "r" [2, 0, 0]
  let outer := binderName "r" [1]
  let q := binderName "q" pos
  guard (((scopeAt f pos).filter (·.1 == "r")).map (·.2) == [inner, outer] &&
    (before.lookup inner).any (·.same (.ref (.one .u64))) &&
    (before.lookup outer).any (·.same (.owned .u64)) && (before.lookup q).isNone)
  let prior := if present then before else before.filter (·.1 != inner)
  return ((step prior pos).lookup q).any (·.same (if present then .ref (.one .u64) else .owned .u64))

#eval show IO Unit from do
  for present in [false, true] do
    unless filteredAlias present == some true do
      throw (IO.userError s!"wrong type of an alias with present={present}")

/-- The struct makes the site reader resolve signatures. The small
parameter reader alone does not resolve this two-argument Result. -/
private def payloadMode (through deliver : Bool) : Option Bool := do
  let ty := (if through then "&" else "") ++ "Result<u64, u64>"
  let start := if deliver then "  let x = match &r^ {" else
    if through then "  match r^ {" else "  match r {"
  let finish := if deliver then
    ["      give q;", "    }", "    Err(error: other) => {", "      give other;", "    }",
     "  }", "  let y = if 0_u64 == 0_u64 {", "    give x;", "  } else {",
     "    give x;", "  }", "  let n = y^;"]
    else [if through then "      let n = q^;" else "      let n = q;",
      "    }", "    Err(..) => {", "    }", "  }"]
  let tree ← DeclaredPlaces.treeOf (text (["struct Marker {", "  number: u64;", "}",
    "fn f(r: " ++ ty ++ ") -> result: unit " ++ (if through then "reads(r) {" else "pure {"),
    start, "    Ok(value: payload) => {", "      let q = payload;"] ++ finish ++
    ["  return unit;", "}"]) [])
  let src := readSource tree
  let f ← src.fn? "f"
  let sig ← (SiteTypes.read src).signatures.lookup "f"
  let param ← sig.params.lookup "r"
  let mode := fun t => if through then MT.ref (.one t) else MT.owned t
  guard (param.same (mode (Ty.prelude "Result" [.u64, .u64])) && f.refParams.contains "r" == through)
  let view := FnReads.of DeclaredPlaces.params src f
  let payload := binderName "payload" [0, 0]
  let q := binderName "q" [0, 0, 0]
  let exactType := fun name => (view.tys.lookup name).any (·.same (mode .u64))
  guard (exactType payload && exactType q &&
    (scopeAt f [0, 0, 0]).lookup "payload" == some payload &&
    (((view.formsAt [0, 0, 0]).map Prod.fst == some q) == through))
  if deliver then
    let b ← sourceBindingAt f [0, 0, 1]
    let other ← sourceBindingAt f [1, 0, 0]
    let receiver := fun (binding : SourceBinding) =>
      binding.declaration == some [0] && binding.name == binderName "x" [0]
    guard (receiver b && !receiver other && other.declaration == some [1] &&
      other.name == binderName "y" [1] && exactType b.name && exactType other.name &&
      (scopeAt f [0, 0, 1]).lookup "q" == some q)
    let first ← stmtAt f.body [0, 0, 1]
    let d := SiteTypes.read src
    let step := bindingStep f d.base.field (d.expr DeclaredPlaces.params src f.name)
      (d.inside DeclaredPlaces.params src f.name)
    let before := fun (pos : SPos) =>
      ((bindingPositions f).takeWhile (· != pos)).foldl step (d.params src f.name)
    let prior := before [0, 0, 1]
    let typesAt := fun (pos : SPos) => (scopeAt f pos).filterMap fun (k, root) =>
      ((before pos).lookup root).map (k, ·)
    guard (((typesAt [0, 0, 0]).lookup "payload").any (·.same (mode .u64)) &&
      ((typesAt [0, 0, 1]).lookup "q").any (·.same (mode .u64)) &&
      (prior.lookup b.name).isNone && (prior.lookup other.name).isNone)
    -- Looking up the field before removing the explicit borrow loses the binder.
    -- formsAt alone cannot distinguish a missing type from a reference.
    let initial ← stmtAt f.body [0]
    let m ← valueForm? initial.stmt
    let e ← m.kids.find? (·.prod == "expr")
    let readTy := d.expr DeclaredPlaces.params src f.name [("r", param)]
    let raw ← readTy e
    let dispatched ← readTy (dispatchedExpr e)
    let (_, field) ← d.base.payloadField dispatched "Ok" "value"
    guard (raw.same param && (d.base.payloadField raw "Ok" "value").isNone &&
      dispatched.same (.owned (Ty.prelude "Result" [.u64, .u64])) &&
      field.same (.owned .u64))
    let inserted := step prior [0, 0, 1]
    let e ← first.stmt.kids.find? (·.prod == "expr")
    let supplied ← d.expr DeclaredPlaces.params src f.name (typesAt [0, 0, 1]) e
    guard (supplied.same (mode .u64) &&
      ((before [0, 1, 0]).lookup b.name).any (·.same supplied) &&
      ((before [1, 0, 0]).lookup other.name).isNone &&
      ((typesAt [1, 0, 0]).lookup "x").any (·.same supplied))
    guard ((inserted.lookup b.name).any (·.same (mode .u64)) &&
      (inserted.lookup other.name).isNone)
    let later ← stmtAt f.body [0, 1, 0]
    let kept := deliveryTypes f [0, 1, 0] later.stmt inserted (fun _ => some (.owned .u64))
    guard ((kept.lookup b.name).any (·.same (mode .u64)))
  return true

#eval show IO Unit from do
  for (through, deliver) in [(true, false), (false, false), (true, true)] do
    unless payloadMode through deliver == some true do
      throw (IO.userError s!"wrong match binding with through={through}, deliver={deliver}")

end OverlapStatesProbe
