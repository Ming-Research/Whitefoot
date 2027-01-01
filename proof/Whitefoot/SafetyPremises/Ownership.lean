module

public import Whitefoot.OperandsFollow
public import Whitefoot.Unlaunched
public import Whitefoot.SafetyPremises.Common

@[expose] public section


namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-! ## Chapter 7 -/

/-- The steps of each certified loop that acceptance judges are those of a
separation certificate the source writes, as the symbolic code reads it
[PAR-3]. A reader gives the loops apart from its source, so without this it
could judge a step whose reads no body lists. Which of the source's loops it is
stays open, since a certified loop names its place by a text alone. -/
def CertifiedStepsWritten {Q : Type} {σ : StateSetting} (sp : SourceStateParams σ) (fns : List SourceFn)
    (loops : List (CertifiedLoop Q)) : Prop :=
  ∀ l ∈ loops, ∃ f ∈ fns, ∃ x ∈ statementsOf f, ∃ c, sp.separation f x.1 = some c ∧ l.steps = c.steps

/-- Local obligations at the end of this execution. A guard is not an
instruction of the running row. Machine reasons are discharged separately. -/
def OtherOwnershipSites (c : Started SiteCode) (e : Env) (m : Machine SourcePt) : Prop :=
  ∀ s why site, siteAt c m s = some site → site ≠ .row → siteGroup site why ≠ .machine →
    stepStrand c e m s = .stop (.stuck why) → stuckOwner why ≠ some .ownership

structure OrderedChecks (c : Started SiteCode) (e : Env) (m : Machine SourcePt) : Prop where
  row : ∀ s st f, RunningFrame c e m s st f → ∀ why,
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why →
    stuckOwner why ≠ some .ownership
  other : OtherOwnershipSites c e m

/-- A guard is read at the header of the frame that is actually waiting. -/
def OrderedHeader (m : Machine SourcePt) : Prop :=
  ∀ s (st : Strand SourcePt) f fs o hd seen next,
    m.ended = none → m.strand? s = some st → st.completed = false → st.pending = [] →
    st.frames = f :: fs → st.mode = .atomic o hd seen next → hd.words[seen.length]? = none →
    (hd.held o).any (fun j => m.strands.any fun y => y.id != st.id && y.holding.contains j) = false →
    ∃ fn j c a node, w.nodeOf f.point = some (fn, j) ∧
      nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn j = some (c, a, node) ∧
      node.beginsAtomic = true

/-- A return keeps the lower frame and the actual store at the end point.
Even a skipped write reads a binding. The steps record all those reads. -/
def OrderedReturn {T : Type} (nodes : NodeMap SourcePt T) (code : Started SiteCode)
    (m : Machine SourcePt) (st : Strand SourcePt) (f below : Frame SourcePt) : Prop :=
  let row := Code.rowAt code f.point f.act
  (row = .finish (.ret []) ∧ MemberControl.ends nodes f below row = true) ∨
    ∃ w : MemberAt, f.point.caller = some (.member w) ∧ code.code.hasMember w = true ∧
      f.point.phase = memberReturnPhase ∧ MemberControl.resumes nodes f below = true ∧
      st.reach.redirect = [] ∧
      ∃ n ns u es, (w.bound.filter fun x => (Place.binding f.act x).outsideCopies) = n :: ns ∧
        HandBack.Steps f.act (w.owner f.act) st.reach (n :: ns) m.store [] u es

/-- The row's actual node, or both chapters' marks of the return.
The ownership stop exclusion alone would lose this distinction. -/
structure OrderedOrigins (m : Machine SourcePt) : Prop where
  row : ∀ s st f fs, RunningFrame (R.started src start received) env m s st f → st.frames = f :: fs →
    (∃ fn j c a node, w.nodeOf f.point = some (fn, j) ∧
      nodeAt? (R.cells src) (R.bodies src) (R.answers src) fn j = some (c, a, node)) ∨
    ∃ below tail name, fs = below :: tail ∧
      OrderedReturn w.nodeOf (R.started src start received) m st f below ∧
      w.memberEnd f.point = some name
  header : OrderedHeader w src m

/-- What chapter 7's statements take (part L4).

- `views`: chapter 7's bodies and chapter 9's functions describe one program,
  read as typing judged it, within the limit of what is proved
  (`ViewPremises`, whose fields name the items that owe them).
- `ordered` uses the original execution even when members rename bindings.
  Only executions without launches use `realizes` and `holds`.
- `realizes`: the code realizes what no judgment of the two views gives,
  `RealizesRest`. The construct table's rows owe its steps for every program
  (part L2, #1225). They meet the whole `RealizesProgram` for the first
  concurrent case (`firstCase_realizes`, `FirstCaseRealizes.lean`). That the
  objects atomic statements hold live, and that a statement begins where its
  strand holds nothing and names no state, are no fields:
  `reached_of_realizes` proves them with the count of handles, from the
  rebuilt `RealizesProgram`, `holds`, `constants`, `handles`, `quiet`,
  `walks`, `starts`, `waits`, `types` and `literals`, and with it
  that a begin names its object at the type it was created with. In
  `CutEntriesApart`, #814 owes that the compared paths' places
  do not overlap, and #2018 that both select and neither covers the other's
  range base. Chapter 7 covers the prefix through the first launch that
  takes a site's permission. `RealizesProgram` follows from the
  two fields and acceptance (`viewsRealize`). Of `CapturesKept`,
  `HeadDescriptionSelects` and `HeadIdentitiesKept` prove what it asks of the
  identities of loop heads, read from the state (`identityVal`), where chapter
  7's descriptions and the state's summaries have the same targets (#2088)
  and the holder holds one place. It is still owed for the symbols a formation
  captures (`Sym.at`), which need that the lowering gives each formation its
  own (#1225); for the paths a summary holds no separate offsets of, a run's
  two ends, a cover's anchor and those below a captured range, a captured
  element or a whole parameter (#2088); and as a function of the machine and
  the frame, where those statements speak of a run (#2088). #762 reads both
  views from one source.
- `holds`: the node's answers hold at each machine up to the first launch that
  takes a permission (`ProvesHolds`). `ProvesHoldsOfCover` treats the
  state's answers, which #762 reads. Its premises belong to #2088, including
  `RunningCovered`, which asks for coverage of every running frame at a node.
  `CallProof.rowAnswer` treats a pair of roots kept by `RootsKept` at a valuation
  for which `RowApartOn` holds.
- `counted`: each range a machine holds has a count that is a `u64`, whether
  or not a frame runs there (`RangesCounted`; part L4, #814).
- `constants`: the code gives each named constant a value of its declared
  type (part L3, #762) [CONST-2].
- `attempts`: each access a row attempts, whether or not it completes, is its
  node's next, and the row of a node that prepares references ends at a point
  that saves exactly those, each with the value its variable holds
  (`savesPrepared`); both are `RowsAttemptTheirNode`. `RealizesProgram` says the
  first of the rows that complete (`attempts_of_realized`) and nothing of a stuck
  one, and does not say the second. The construct table's rows owe it as they owe `realizes` (part L2, #1225).
- `exchanges`: a row that exchanges two places does so at its node's exchange
  event (`ExchangesAtTheirEvents`), so that OP-11's judgment of the event, that
  the two are equal or disjoint, is of the places the row writes [OP-11]. The
  construct table's rows owe it beside `attempts` (part L2,
  #1225).
- `keys`: the ordered key captures of the body reading and their ranges at
  each reached prefix agree with the source operands, including empty ranges
  (part L2, #1225). The separate event proof types each answer.
- `borrows`: each direct borrow a row has evaluated among a call's or an
  update's arguments, or holds in the first row of a part move, is the one its
  node has at that position, counted from the last argument
  (`BorrowsFollowTheirNode`). A borrow may make no access, so neither
  `realizes` nor `attempts` says which place it names. It does not say that the
  place exists. The construct table's rows owe it, and that a start and an
  operation carried out in the row have no such argument (part L2, #1225).
- `headers`: an atomic statement's header is read-only as its handle is, and
  each read its guard attempts is its statement's next
  (`HeadersMatchTheirStatements`; part L2, #1225).
- `named`, `states`, `results`, `owners` and `literals`: the bodies'
  places and their guards' name bindings the state holds, their statements on
  a read-only handle write nothing of its state, a result no binding receives
  owns nothing, their edges leave no owner to a return or a scope's end, and
  no literal they write holds a handle (`literalsWithoutHandles`). Each is
  decided on the bodies and is of the form the construct table gives them (part L2,
  #762), but for two: `states` also needs chapter 12's judgment of those
  statements read on these bodies (#762), and `results` needs the releases
  of a call statement's results: the table's `expr_stmt` row gives them
  bindings and releases only where its parameters give the releases
  (`RowParams.discarded`; #762 supplies the walks from the result types).
- `quiet`: no value that passes between the program and the host holds a
  handle (`HostValuesHoldNoHandle`; #1225, from the declared types of the
  host functions, none of which holds one).
- `invariantReads`: the bodies list what the loops' invariants and the local
  invariants read, their certificates' steps and those of the loops'
  separation certificates included, which chapter 7 judges there
  (`InvariantReadsListed`; #2169).
- `certifiedSteps`: the steps of the certified loops acceptance judges are
  steps the source writes, whose reads `invariantReads` lists
  (`CertifiedStepsWritten`; #762, for whose loops `certifiedOf_written` says
  also which loop of the source each is).
- `copies`: what a return leaves in a binding of a copied type owns nothing
  (`ReturnedCopiesOwnNothing`; part L2, #1225). `owners` lets such a binding be
  live at a return, since a returned copy is read and not moved.
- `handles`, `walks`, `starts` and `edges`: a row neither makes nor drops a
  handle, a scope exit and a start carry the derived walks, and a node's moves
  out of a part leave what its releases need (`RowsKeepHandles`,
  `ExitsWalkTheirType`, `StartsWalkTheirType`, `EdgeInputs`; part L2, #1225).
- `types`: a row writes and hands on a handle only at a type it found it at
  (`RowsKeepHandleTypes`; part L2, #1225). No realization says it, since a
  step's realization judges the shapes of the values it moves, and every
  handle has one shape.
- `waits`: the source says which of its functions wait, and its bodies begin
  statements and call such functions only where WAIT-1 and SHARE-2 let them
  (`WaitsFormed`). The source reading owes it (#762), from the declarations
  and the judgments of those rules (`wait1Check`, `atomicInWaitingFunction`).

- `afterOverlap`: #2118 owes the ownership stops after the first taken
  launch, including an undefined write by a reduction at the join.
  `OwnershipStepsProgress` excludes the stops up to and including the
  launch itself. -/
structure OwnershipPremises : Prop where
  views : letI := R.bodyTypes src; ViewPremises (R.cells src) (R.answers src) (R.bodies src) (R.functions src)
    (R.nodeStates src) w.views
  ordered : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
    OrderedChecks (R.started src start received) env m
  origins : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
    OrderedOrigins w src env start received m
  realizes : RaceFreeRuns (R.started src start received) env → LaunchesNone (R.started src start received) env →
    RealizesRest (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal
  holds : RaceFreeRuns (R.started src start received) env → LaunchesNone (R.started src start received) env →
    ProvesHolds (R.started src start received) env (R.cells src) (R.answers src) w.nodeOf w.ownVal
  afterOverlap : RaceFreeRuns (R.started src start received) env →
    OwnershipStopsIn (R.started src start received) env MembersOverlapped
  counted : RaceFreeRuns (R.started src start received) env →
    RangesCounted (P := SourcePt) (R.started src start received) env
  constants : constantsHeld (R.cells src) (R.bodies src)
    (Machine.start (R.started src start received) : Machine SourcePt).store = true
  attempts : RaceFreeRuns (R.started src start received) env → RowsAttemptTheirNode (w.realized src env start received)
  exchanges : RaceFreeRuns (R.started src start received) env → ExchangesAtTheirEvents (w.realized src env start received)
  keys : RaceFreeRuns (R.started src start received) env →
    CapturesFollowTheirNode (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
      w.nodeOf w.types w.ownVal w.keyOrigins
  borrows : RaceFreeRuns (R.started src start received) env →
    BorrowsFollowTheirNode src (w.realized src env start received)
  headers : RaceFreeRuns (R.started src start received) env → HeadersMatchTheirStatements (w.realized src env start received)
  named : programPlacesNamed (R.cells src) (R.answers src) (R.bodies src) = true
  invariantReads : InvariantReadsListed (R.symbolic src) (R.stateAt src) (R.source src).fns w.nodeOf (R.bodies src)
  certifiedSteps : CertifiedStepsWritten (R.stateParams src) (R.source src).fns (R.certified src)
  states : readOnlyStatesKept (R.cells src) (R.answers src) (R.bodies src) = true
  results : resultsReceived (R.cells src) (R.bodies src) = true
  owners : programReleasesOwners (R.cells src) (R.answers src) (R.bodies src) = true
  copies : RaceFreeRuns (R.started src start received) env → ReturnedCopiesOwnNothing (w.realized src env start received)
  handles : RaceFreeRuns (R.started src start received) env → RowsKeepHandles (w.realized src env start received)
  quiet : RaceFreeRuns (R.started src start received) env → HostValuesHoldNoHandle (w.realized src env start received)
  walks : RaceFreeRuns (R.started src start received) env → ExitsWalkTheirType (w.realized src env start received)
  starts : RaceFreeRuns (R.started src start received) env → StartsWalkTheirType (w.realized src env start received)
  edges : RaceFreeRuns (R.started src start received) env → EdgeInputs (w.realized src env start received)
  waits : ∃ waits, WaitsFormed waits (R.bodies src)
  types : RaceFreeRuns (R.started src start received) env → RowsKeepHandleTypes (w.realized src env start received)
  literals : literalsWithoutHandles (R.bodies src) = true

end Kernel
