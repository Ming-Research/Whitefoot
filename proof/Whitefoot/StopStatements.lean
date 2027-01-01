module

public import Whitefoot.Attempts
public import Whitefoot.MemberKinds
public import Whitefoot.RowPrefix
public import Whitefoot.WaitingForm

/-!
# Why no strand is stuck for a reason of chapter 7's (part L4)

`stopTable` gives chapter 7 twenty-four of the reasons a step can be stuck
for. This file splits them by the step that gives them (`StopSite`) and what
excludes them (`StopGroup`), and states each group's exclusion: the reads,
writes and consumptions of rows and guards (`RowStopsExcluded`, #1934), the
handles a step names (`HandleStopsExcluded`, #1894), the releases and the
places results land in (`ReleaseStopsExcluded`), what the machine
itself keeps (`MachineStopsExcluded`), the places the host's values land in
(`HostStopsExcluded`), and the steps no realized program takes
(`UnadmittedStopsExcluded`). `OwnProofs/Stops.lean` proves the machine's and
the unadmitted ones, `OwnProofs/RowStops.lean` the rows and guards,
`OwnProofs/HandleStops.lean` the handles, `OwnProofs/HostStops.lean` the host's
and `OwnProofs/ReleaseStops.lean` the releases. Together they give
`OwnershipStepsProgress` (`ownershipStepsProgress`, `OwnProofs/RowStops.lean`),
the form part L14 takes chapter 7's exclusion in.

One text can come from steps of two groups: a write of a place that is not
there comes from a row and from a return's delivery. So a stop is named by
its site and its text, and each statement speaks of the stops of its group
alone (`StopsAt`).
-/

@[expose] public section


namespace Kernel

section Runs

variable {C P : Type} [Code C P]

/-- No machine an execution of the code reaches has a race. -/
def RaceFreeRuns (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m → ¬ Race m.trace

/-- No strand of an execution of the code is stuck for a reason the given
part excludes. -/
def StopsExcluded (c : C) (env : Env) (owner : StopOwner) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (why : String), Reaches c env (Machine.start c) m →
    stepStrand c env m s = .stop (.stuck why) → stuckOwner why ≠ some owner

/-- The ownership stops on one side of the first taken launch. The
machine about to launch still satisfies `NoneTaken`. The other side
includes any write by a reduction at the join (#2118). -/
def OwnershipStopsIn (c : C) (env : Env) (part : Machine P → Prop) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (why : String), Reaches c env (Machine.start c) m → part m →
    stepStrand c env m s = .stop (.stuck why) → stuckOwner why ≠ some .ownership

end Runs

/-! ## The step a strand is stuck at -/

/-- The part of a strand's step that gives a stuck reason of chapter 7's. -/
inductive StopSite where
  /-- An access of a row, or a reason the row gives itself. -/
  | row
  /-- An atomic statement's guard at the point. -/
  | guard
  /-- A release the strand owes. -/
  | release
  /-- An object's end of life. -/
  | endOfLife
  /-- The retirement of the activation a self-tail transfer left. -/
  | tailDrop
  /-- The retirement of the activation of a started context whose result no
  binding receives. -/
  | discardedDrop
  /-- A return. -/
  | ret
  /-- An exit of scopes with the releases it owes. -/
  | scopeExit
  /-- A self-tail transfer that is a control of its own (`Control.tail`). -/
  | tail
  | create
  | share
  | close
  /-- The completion of an atomic statement. -/
  | atomicEnd
  /-- A host call that does not wait: its writes and its result. -/
  | hostCall
  | input
  /-- The result of a joined context, written to its binding. -/
  | joinedResult
  /-- The reduction of a member's copies into a cell, or a result at such a
  join. -/
  | reduction
  /-- The result of a waiting host call, at its resume. -/
  | hostResume
  deriving DecidableEq, Repr

/-- What excludes a stuck step. -/
inductive StopGroup where
  | rows
  | handles
  | releases
  | machine
  | hosts
  | unadmitted
  deriving DecidableEq, Repr

/-- The site of a control's own reasons, for the controls that have one of
chapter 7's. -/
def controlSite {P : Type} : Control P → Option StopSite
  | .ret _ => some .ret
  | .scopeExit .. => some .scopeExit
  | .tail .. => some .tail
  | .create .. => some .create
  | .share .. => some .share
  | .close .. => some .close
  | .atomicEnd _ => some .atomicEnd
  | .host .. => some .hostCall
  | .input .. => some .input
  | _ => none

/-- The site of the step strand `s` would take: what it owes first, then
what its mode does (`stepStrand`). -/
def siteAt {C P : Type} [Code C P] (c : C) (m : Machine P) (s : StrandId) : Option StopSite :=
  match m.strand? s with
  | none => none
  | some st =>
    match st.pending with
    | .release .. :: _ => some .release
    | .endOfLife .. :: _ => some .endOfLife
    | .drop _ :: _ => if st.frames.isEmpty then some .discardedDrop else some .tailDrop
    | [] =>
      match st.mode with
      | .run =>
        match st.frames with
        | [] => none
        | f :: _ =>
          match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | .stuck _ => some .row
          | .ok _ _ ctl => controlSite ctl
      | .joining _ cells _ => if cells.isEmpty then some .joinedResult else some .reduction
      | .host .. => some .hostResume
      | .atomic .. => some .guard

/-- The reasons of an end of life that only the machine excludes. The others
are of an end of life with a receiver, which only a close passes, and are in the
group of handles. -/
def machineReasons : List String :=
  ["the end of life of no object", "a second end of life of an object",
   "the end of life of an object whose creation gave no walk"]

/-- The group of a reason at a site. -/
def siteGroup (site : StopSite) (why : String) : StopGroup :=
  match site with
  | .row | .guard => .rows
  | .release => if why = "a release of a place that holds no value" then .releases else .handles
  | .endOfLife => if why ∈ machineReasons then .machine else .handles
  | .share => if why = whyWriteUndefined then .releases else .handles
  | .atomicEnd | .close => .handles
  | .tailDrop | .tail | .discardedDrop | .ret | .scopeExit | .create | .joinedResult => .releases
  | .hostCall | .input | .hostResume => .hosts
  | .reduction => .unadmitted

/-- What the exclusion of a reason at a site rests on. -/
inductive StopGround where
  /-- The rules of chapters 2 and 7, and those that place releases, whose
  judgments exclude it. -/
  | rules (names : List String)
  /-- What every machine of an execution keeps [EXEC-2]. -/
  | machine (fact : String)
  /-- No realized program takes the step, for the reason given. -/
  | notTaken (because : String)
  deriving DecidableEq, Repr

structure StopEntry where
  site : StopSite
  why : String
  group : StopGroup
  ground : StopGround
  deriving DecidableEq, Repr

/-- Each reason `stopTable` gives chapter 7, at each site a step gives it,
with its group and ground. `Fixtures/StopSites.lean` checks that these are
exactly chapter 7's reasons and that each group is the one `siteGroup`
gives. A row or guard that gives a reason of its own (`Row.outside`) with one
of the other texts is in the group of rows all the same. -/
def stopSites : List StopEntry :=
  [⟨.row, "a read of a place that does not exist, holds no value or does not admit it", .rows,
      .rules ["OWN-17", "REF-2", "WIN-1"]⟩,
   ⟨.row, "a consumption of a place that does not exist, holds no value or does not admit it", .rows,
      .rules ["OWN-1", "OWN-17", "REF-2", "WIN-1"]⟩,
   ⟨.row, whyWriteUndefined, .rows, .rules ["SET-1", "OWN-17", "REF-2", "REF-3"]⟩,
   ⟨.row, whyReturnRef, .rows, .rules ["REF-3"]⟩,
   ⟨.row, "a claim of a place that names no part", .rows, .rules ["EXEC-2"]⟩,
   ⟨.row, "a claim of a place that does not exist, holds no value or does not admit it", .rows,
      .rules ["EXEC-2"]⟩,
   ⟨.guard, "a guard reads a place that does not exist, holds no value or does not admit it", .rows,
      .rules ["SHARE-2", "OWN-17", "REF-2"]⟩,
   ⟨.share, "a share of an object every handle of which has ended", .handles, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.share, "a share of no object", .handles, .rules ["EXEC-2"]⟩,
   ⟨.release, "the end of a handle of no object", .handles, .rules ["EXEC-2", "EXEC-6"]⟩,
   ⟨.atomicEnd, "the end of a handle of no object", .handles, .rules ["EXEC-2", "SHARE-2"]⟩,
   ⟨.release, "the end of a handle of an object that has none", .handles, .rules ["EXEC-2", "STOR-3"]⟩,
   ⟨.atomicEnd, "the end of a handle of an object that has none", .handles, .rules ["EXEC-2", "SHARE-2"]⟩,
   ⟨.close, "the end of a handle of no object", .handles, .rules ["EXEC-2"]⟩,
   ⟨.close, "the end of a handle of an object that has none", .handles, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.ret, whyReturnReleaseWork, .releases, .rules ["STOR-3"]⟩,
   ⟨.ret, whyResultReleaseWork, .releases, .rules ["WAIT-3", "STOR-3"]⟩,
   ⟨.ret, whyWriteUndefined, .releases, .rules ["OWN-17", "OP-12"]⟩,
   ⟨.scopeExit, "a release of a place whose root does not admit its consumption", .releases,
      .rules ["STOR-3"]⟩,
   ⟨.tail, "a release of a place whose root does not admit its consumption", .releases,
      .rules ["FN-10", "STOR-3"]⟩,
   ⟨.tailDrop, whyTailRelease, .releases, .rules ["FN-10", "STOR-3"]⟩,
   ⟨.release, "a release of a place that holds no value", .releases, .rules ["STOR-3", "LIV-1", "EXEC-6"]⟩,
   ⟨.create, whyWriteUndefined, .releases, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.share, whyWriteUndefined, .releases, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.joinedResult, whyWriteUndefined, .releases, .rules ["WAIT-3", "OWN-17"]⟩,
   ⟨.discardedDrop, whyTailRelease, .releases, .rules ["WAIT-3", "STOR-3"]⟩,
   ⟨.endOfLife, "the end of life of no object", .machine,
      .machine "an owed end of life is of an object the execution created"⟩,
   ⟨.endOfLife, "a second end of life of an object", .machine,
      .machine "an owed end of life is of an object whose life has not ended"⟩,
   ⟨.endOfLife, "the end of life of an object whose creation gave no walk", .machine,
      .machine "a creation records the object and its walk together"⟩,
   ⟨.endOfLife, "a close whose place does not exist", .handles, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.endOfLife, "a close whose place names no part", .handles, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.endOfLife, "the end of life of an object whose root holds no value", .handles,
      .rules ["EXEC-2", "SHARE-2", "SHARE-3"]⟩,
   ⟨.close, "a close whose place does not admit the state's write", .handles, .rules ["EXEC-2", "OWN-17"]⟩,
   ⟨.close, "a close of a place that holds no handle", .handles, .rules ["OWN-1", "OWN-17", "PRE-1"]⟩,
   ⟨.hostCall, whyWriteUndefined, .hosts, .rules ["HOST-2", "OWN-17", "OP-12", "REF-2"]⟩,
   ⟨.hostResume, whyWriteUndefined, .hosts, .rules ["HOST-2", "WAIT-3", "OWN-17", "OP-12"]⟩,
   ⟨.input, whyWriteUndefined, .hosts, .rules ["EXEC-7", "OWN-17"]⟩,
   ⟨.reduction, whyWriteUndefined, .unadmitted,
      .notTaken "at NoneTaken machines no launch has started a reduction to join (#2118 after a taken launch)"⟩]

/-! ## What the entry permits the program to write -/

/-- The places a control of a completed row writes, in its own step or, for a
host call that waits, when the host produces its outcome and the strand
resumes. A return writes the destinations of its frame. -/
def Control.written {P : Type} : Control P → List Place
  | .create _ _ _ dest _ => [dest]
  | .share _ dest _ => [dest]
  | .close _ dest _ => [dest]
  | .input dest _ => [dest]
  | .host _ _ _ dest writes _ => dest :: writes
  | _ => []

/-- What a step of the row `row` at frame `f` of strand `st` writes in the
store `store`, whether or not the machine admits it, is at no constant and in
no frozen value: a place the row attempts to write or to take, a place its
control writes, and a destination a return writes [CONST-2, SHARE-1]. -/
structure StepWritesOrdinary {P : Type} (row : Row P) (st : Strand P) (f : Frame P) (store : Store) : Prop where
  attempt : ∀ next u acc a value, RowPrefix st.reach row store next u acc →
    next.attempt st.reach = .access a value → a.kind ≠ .read → a.place.root.immutableB = false
  control : ∀ u evs ctl, execRow st.reach row store [] = .ok u evs ctl →
    ∀ p ∈ ctl.written, (st.reached p).root.immutableB = false
  result : ∀ u evs vs, execRow st.reach row store [] = .ok u evs (.ret vs) →
    ∀ p ∈ f.dests, (st.reached p).root.immutableB = false

/-- The same of the places an outstanding host call writes after its row. -/
def HostWritesOrdinary {P : Type} (m : Machine P) : Prop :=
  m.ended = none → ∀ s st k dest writes next produced, m.strand? s = some st →
    st.mode = .host k dest writes next produced → ∀ p ∈ dest :: writes, (st.reached p).root.immutableB = false

/-- The entry permits each write an ordered execution attempts: none is at a
constant or in a frozen value. Chapter 7 keeps `writes(rows)` of
`writes(rows[lo..hi])`, so its row covers a frozen window whose writing
interval is empty; that no such write is attempted follows from the entry's
own row and not from the cover. A premise of the statements that exclude an
undefined write, proved where the entry condition is available. Stops after a
taken launch are outside it (#2118). -/
def WritesPermitted {C P Ty : Type} [Code C P] (R : Realized C P Ty) : Prop :=
  (∀ m s st f, OrderedFrame R.code R.env m s st f →
    StepWritesOrdinary (Code.rowAt R.code f.point f.act) st f m.store) ∧
  ∀ m : Machine P, OrderedAt R.code R.env m → HostWritesOrdinary m

/-! ## The statements -/

/-- Strand `s` is stuck in `m` for the reason `why` of chapter 7's, at a site
that puts the reason in group `g`. -/
def StopsAt {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (why : String)
    (g : StopGroup) : Prop :=
  stepStrand c env m s = .stop (.stuck why) ∧ stuckOwner why = some .ownership ∧
    ∃ site, siteAt c m s = some site ∧ siteGroup site why = g

/-- OWN-1, OWN-17, REF-2, REF-3, WIN-1 and SHARE-2: in a realized run whose
rows and guards attempt what their nodes and statements do, each access of a
row and each read of a guard is of a place that exists, holds a value where
it is read or consumed, and admits it, and no row gives a reason of chapter
7's itself. The analysis judges a place by its root and not its
captured subscripts (`programPlacesNamed`), and no write under a read-only
handle (`readOnlyStatesKept`), which the machine does not admit. -/
def RowStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (why : String),
    R.premises m → RowsAttemptTheirNode R → HeadersMatchTheirStatements R →
    programPlacesNamed R.tc R.pr R.prog = true → readOnlyStatesKept R.tc R.pr R.prog = true →
    ¬ StopsAt R.code R.env m s why .rows

/-- EXEC-2: in a realized run each step that shares an object or ends a
handle of one, by a release, by a close or by the completion of an atomic
statement, names an object with a handle that has not ended; and where the
handle a close consumes was the last, the object holds a whole state, and the
close's result is a place that receives it. A row that stores a handle
no value gave it (`RowsKeepHandles`), a handle the host keeps or makes
(`HostValuesHoldNoHandle`), or a walk that ends one twice, of a
scope exit's release (`ExitsWalkTheirType`) or of a result no binding receives
(`StartsWalkTheirType`), would break it. It takes no premise on what a stuck
row attempts, since each of these steps is a control of a completed row or a
release a strand owes. -/
def HandleStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (why : String),
    R.premises m → RowsKeepHandles R → HostValuesHoldNoHandle R → ExitsWalkTheirType R →
    StartsWalkTheirType R → ¬ StopsAt R.code R.env m s why .handles

/-- STOR-3, FN-10, LIV-1, OP-12 and WAIT-3: in a realized run each release a
step owes is of a place that admits its consumption and holds a value; neither
a return nor the end of an activation a self-tail transfer replaced leaves a
value whose release does work, in the activation or, for a return, among
results no destination receives; and each place a result, a creation or a share is
written to exists and admits the write. A result no destination receives owns
nothing by the callee's signature (`resultsReceived`), and an update's result
lands in the state of no statement on a read-only handle
(`HeadersMatchTheirStatements`, `readOnlyStatesKept`). -/
def ReleaseStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (why : String),
    R.premises m → RowsAttemptTheirNode R → HeadersMatchTheirStatements R →
    readOnlyStatesKept R.tc R.pr R.prog = true → resultsReceived R.tc R.prog = true → RowsKeepHandles R →
    HostValuesHoldNoHandle R → ExitsWalkTheirType R → StartsWalkTheirType R → EdgeInputs R →
    programReleasesOwners R.tc R.pr R.prog = true → ReturnedCopiesOwnNothing R →
    ¬ StopsAt R.code R.env m s why .releases

/-- EXEC-2: in an execution of any code, an owed end of life is of an object
that was created, whose creation gave its walk, and whose life has not
ended. -/
def MachineStopsExcluded : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (why : String),
    Reaches c env (Machine.start c) m → ¬ StopsAt c env m s why .machine

/-- HOST-2, EXEC-7, OP-12 and OWN-17: in a realized run each place the host's
values land in exists and admits the write: an input's binding, the places a
host call that does not wait writes and then its destination, and a waiting
call's destination at its resume. An undefined write of the host's production
gives no step and leaves its strand waiting (`produceStep`), so the statement
says of an outstanding call that its production is defined. A host function
that updates a place in the state of a statement on a read-only handle would
break it (`HeadersMatchTheirStatements`, `readOnlyStatesKept`). -/
def HostStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId),
    R.premises m → HeadersMatchTheirStatements R → readOnlyStatesKept R.tc R.pr R.prog = true →
    (∀ why, ¬ StopsAt R.code R.env m s why .hosts) ∧
      ∀ (st : Strand P) (k : Nat) (dest : Place) (writes : List Place) (n : P),
        m.ended = none → m.strand? s = some st → st.mode = .host k dest writes n none →
        ∃ m', produce m s st.writes k (R.env.inputs.hostOutcome st.origin k)
          ((writes.map st.reached).zip (R.env.inputs.hostWrites st.origin k)) = .ok m'

/-- No step of a realized run performs an undefined write by a reduction. -/
def UnadmittedStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) (s : StrandId)
    (why : String), R.premises m → ¬ StopsAt R.code R.env m s why .unadmitted

/-- At every machine an execution of the code reaches, the states of the
shared objects fit their statements' types where a guard is about to read them
or a row hands them back, and the type a close's result is an option of where a
close is about to receive them (`StatesFit`) [SHARE-2, SHARE-3, EXEC-2]. A premise of every
theorem about whole runs until it is proved (#1953). That a begin names its
object at the type it was created with is proved (`reached_of_realizes`). -/
def StateContentsFit {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) : Prop :=
  ∀ m : Machine P, OrderedAt R.code R.env m →
    StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m

/-- Through the first taken launch, every typed frozen occurrence fits,
including ordered terminal machines and successful cuts of stopped rows. -/
def FrozenValuesFit {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) : Prop :=
  ∀ m, OrderedAt R.code R.env m →
    FrozenContentsFit R.code R.env R.tc R.prog R.nodeOf m

/-- The row and entry obligations suffice to establish frozen value fit
at ordered machines [SHARE-1, SHARE-3]. #2279 proves it. It is the one
statement that takes `PrefixHandleOrigins`, which #1225 gives row by row. -/
def FrozenContentsFitOfRealization : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty),
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val →
    ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val →
    constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true →
    RowsKeepHandles R → HostValuesHoldNoHandle R → ExitsWalkTheirType R → StartsWalkTheirType R →
    (∃ waits, WaitsFormed waits R.prog) → StateContentsFit R →
    RowsKeepHandleTypes R → (∀ m, PrefixHandleOrigins R m) → literalsWithoutHandles R.prog = true →
    FrozenValuesFit R

/-- In a realization with no race through the first launch that takes a site's
permission, chapter 7 excludes its own stuck steps at each machine up to it.
Part L14 takes the remaining steps separately from #2118. -/
def OwnershipStepsProgress : Prop :=
  ∀ (C P Ty : Type) [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty),
    RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val →
    ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val →
    constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true →
    (∀ m : Machine P, OrderedAt R.code R.env m → ¬ Race m.trace) →
    RowsAttemptTheirNode R → HeadersMatchTheirStatements R →
    programPlacesNamed R.tc R.pr R.prog = true → readOnlyStatesKept R.tc R.pr R.prog = true →
    resultsReceived R.tc R.prog = true → RowsKeepHandles R → HostValuesHoldNoHandle R →
    ExitsWalkTheirType R → StartsWalkTheirType R → EdgeInputs R →
    programReleasesOwners R.tc R.pr R.prog = true → ReturnedCopiesOwnNothing R →
    (∃ waits, WaitsFormed waits R.prog) → StateContentsFit R → FrozenValuesFit R →
    RowsKeepHandleTypes R → literalsWithoutHandles R.prog = true →
    OwnershipStopsIn R.code R.env NoneTaken

end Kernel
