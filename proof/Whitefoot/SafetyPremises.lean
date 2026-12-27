import Whitefoot.Safety
import Whitefoot.InvariantReads
import Whitefoot.LaunchPlaces
import Whitefoot.SourceCopies
import Whitefoot.RowReasons
import Whitefoot.SourceSitesFollow
import Whitefoot.StuckOwners
import Whitefoot.CallStatements
import Whitefoot.StopStatements
import Whitefoot.TypingStatements
import Whitefoot.EventReads
import Whitefoot.StateStatements
import Whitefoot.StateTypes
import Whitefoot.ViewsStatements

/-!
# What the safety statement still takes (part L14)

`Safety.lean` states the three theorems over a reader and names no proof
device. Their proof composes the chapters' statements, and each of those
speaks through a map between two views of the program, a valuation of a run
or a relation between the code and a view. A `Witness` holds the maps and
valuations; one structure per chapter holds what its statements take of the
code, the reader and the witness, and says for each field which part owes
it. `ChaptersGiveSafety` (`SafetyProof.lean`) concludes the three theorems
from them for one program.

Each field also names the item that owes it.
`research/investigations/spec-redesign/S5-PREMISES.md` lists them conjunct by
conjunct, with the statement that gives each where there is one. Beside it,
`S5-PREMISES/1882.md` and `S5-PREMISES/1923.md` list those of
`ContextPremises`, `S5-PREMISES/2067.md` those about what its judges separate,
`S5-PREMISES/1205.md` the rows #1205 changed, `S5-PREMISES/1915.md` those of
`StatePremises` that parallel groups concern, and `S5-PREMISES/1824.md` those
of what the entry receives; each holds where it differs from the list. #762
owes every view the reader gives.

These are conditions of the proof and none of acceptance: a program that
meets no premise here is accepted all the same, and its safety is then not
yet proved.

A premise about runs takes that no machine of an execution has a race
(`RaceFreeRuns`), since what a value or a fact is after a race no chapter
says. `racesExcluded` proves it from chapter 12's premises first, which take
it only of the machine before each step.
-/

namespace Kernel

/-! ## The maps between the views -/

/-- What a proof about one program under one environment chooses: where the
points of the code stand in chapter 7's bodies, whose nodes are numbered
apart from chapter 9's (`PointLayout`); which of chapter 9's functions and
nodes each of chapter 7's is (`ViewMap`); the function whose overlapped
members execute at each point and the one whose member ends there [WAIT-2];
the values of the symbols each of the two judgments captured, at each frame;
what the target of each loop-header summary is at each frame, in both views
(`Loc.cover`); how a value of a type shows its variant; the types typing gives
what the rows form of their own, a literal, an operation's result and a
construction (`SourceTypes`); and, at each point a site is launched from, the
state of OWN-7's judgment there and the location each place of the site's view
names there, if it resolves to one. What a view's place stands for is not
chosen: `launchDenotes` reads it from these (`launchReading`). The reading of a
program gives the last two (#762). -/
structure Witness (R : Reader) where
  nodeOf : NodeMap SourcePt R.BodyTy
  views : ViewMap
  inMember : SourcePt → Option String
  memberEnd : SourcePt → Option String
  ownVal : Machine SourcePt → Frame SourcePt → Valuation
  callVal : Machine SourcePt → Frame SourcePt → Valuation
  targets : Machine SourcePt → Frame SourcePt → Nat × String → Option Sel
  variantOf : R.BodyTy → Owned → Option String
  okTag : Nat
  errTag : Nat
  types : SourceTypes R.BodyTy
  launchStates : SourcePt → OverlapAt R.BodyTy
  overlapLoc : SourcePt → R.OverlapPlace → Option (Loc R.BodyTy)

/-- Chapter 9's realization of the reader's layout under a witness. The
operand a node dispatches on is the one the source's own rows evaluate. -/
def Witness.realization {R : Reader} (w : Witness R) (src : SourceProgram) : Realization R.BodyTy SourcePt where
  site := (R.layout src).site
  entry := (R.layout src).entry
  supplied := (R.layout src).supplied
  inMember := w.inMember
  memberEnd := w.memberEnd
  operand := sourceOperand (R.code src)
  states := R.nodeStates src
  val := w.callVal
  targets := w.targets
  variantOf := w.variantOf
  okTag := w.okTag
  errTag := w.errTag

/-- The code of a program whose entry receives `start`: the runs from its
start are the program's from `start` (`startWith_started`). -/
def Reader.started (R : Reader) (src : SourceProgram) (start : EntryStart) (received : start.Formed) :
    Started SiteCode := ⟨R.code src, start, received⟩

/-- How a witness reads the views of the program's sites at their launches,
with chapter 9's values and targets. -/
def Witness.launchReading {R : Reader} (w : Witness R) (src : SourceProgram) :
    LaunchReading SourcePt R.OverlapPlace R.BodyTy where
  views := R.views src
  states := w.launchStates
  loc := w.overlapLoc
  val := w.callVal
  targets := w.targets

/-- Chapter 7's view of the program and its execution under a witness, as
part L4's statements take it. -/
def Witness.realized {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Realized (Started SiteCode) SourcePt R.BodyTy where
  code := R.started src start received
  env := env
  tc := R.cells src
  pr := R.answers src
  prog := R.bodies src
  nodeOf := w.nodeOf
  val := w.ownVal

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

/-- What chapter 7's statements take (part L4).

- `views`: chapter 7's bodies and chapter 9's functions describe one program,
  read as typing judged it, within the limit of what is proved
  (`ViewPremises`, whose fields name the items that owe them).
- `realizes`: the code realizes what no judgment of the two views gives,
  `RealizesRest`. The construct table's rows owe its steps for every program
  (part L2, #1225). They meet the whole `RealizesProgram` for the first
  concurrent case (`firstCase_realizes`, `FirstCaseRealizes.lean`). That the
  objects atomic statements hold live, and that a statement begins where its
  strand holds nothing and names no state, are no fields:
  `reached_of_realizes` proves them with the count of handles, from the
  rebuilt `RealizesProgram`, `holds`, `constants`, `handles`, `quiet`,
  `walks`, `starts`, `waits`, `contents`, `types` and `literals`, and with it
  that a begin names its object at the type it was created with. In
  `CutEntriesApart`, #814 owes that the compared paths' places
  do not overlap, and #2018 that both select and neither covers the other's
  range base. The relation admits no overlapped run (#1890) or self-tail transfer
  (#1889), no closing of a shared handle, no creation of a frozen object or a
  one-word cell (#1899) and no atomic statement that names a state beside its
  target (#2125), so it is false of a program that reaches one.
  `RealizesProgram` follows from the
  two fields and acceptance (`viewsRealize`). Of `CapturesKept`,
  `HeadDescriptionSelects` and `HeadIdentitiesKept` prove what it asks of the
  identities of loop heads, read from the state (`identityVal`), where chapter
  7's descriptions and the state's summaries have the same targets (#2088),
  the state at each head covers its arrivals (`StepStaysCovered`, open, #893)
  and the holder holds one place. It is still owed for the symbols a formation
  captures (`Sym.at`), which need that the lowering gives each formation its
  own (#1225); for the paths a summary holds no separate offsets of, a run's
  two ends, a cover's anchor and those below a captured range, a captured
  element or a whole parameter (#2088); and as a function of the machine and
  the frame, where those statements speak of a run (#2088). #762 reads both
  views from one source.
- `holds`: what the state answers of a body's paths is true (parts L8 and
  L9). For an execution that takes no parallel group's permission,
  `ProvesHoldsOfCover` gives it where the answers are the states', which #762
  reads; #2088 owes its premises, and one of them, `RunningCovered`, asks that
  the states cover every running frame at a node. The states need not cover a member of an
  overlapped execution, so there `holds` needs another ground, which #2118
  owes.
- `counted`: each range a machine holds has a count that is a `u64`, whether
  or not a frame runs there (`RangesCounted`; part L4, #814).
- `constants`: the code gives each named constant a value of its declared
  type (part L3, #762) [CONST-2].
- `attempts`: each access a row attempts, whether or not it completes, is its
  node's next (`RowsAttemptTheirNode`). `RealizesProgram` says so of the rows
  that complete (`attempts_of_realized`) and nothing of a stuck one. The
  construct table's rows owe it as they owe `realizes` (part L2, #1225).
- `headers`: an atomic statement's header is read-only as its handle is, and
  each read its guard attempts is its statement's next
  (`HeadersMatchTheirStatements`; part L2, #1225).
- `transfers`, `named`, `states`, `results`, `owners` and `literals`: the bodies'
  transfers follow self-tail calls, their places and their guards' name
  bindings the state holds, their statements on a read-only handle write
  nothing of its state, a result no binding receives owns nothing, their
  edges leave no owner to a return or a scope's end, and no literal they write
  holds a handle (`literalsWithoutHandles`). Each is decided on
  the bodies and is of the form the construct table gives them (part L2,
  #762), but for two: `states` also needs chapter 12's judgment of those
  statements read on these bodies (#762), and `results` needs the releases
  of a call statement's results: the table's `expr_stmt` row gives them
  bindings and releases only where its parameters give the releases
  (`RowParams.discarded`; #1872 for releases that do work).
- `quiet`: no value that passes between the program and the host holds a
  handle (`HostValuesHoldNoHandle`; #1225, from the declared types of the
  host functions, none of which holds one).
- `invariantReads`: the bodies list what the loops' invariants and the local
  invariants read, their certificates' steps and those of the loops'
  separation certificates included, which chapter 7 judges there
  (`InvariantReadsListed`; #2169).
- `certifiedSteps`: the steps of the certified loops acceptance judges are
  steps the source writes, whose reads `invariantReads` lists
  (`CertifiedStepsWritten`; #762, and #2108 for which loop each is).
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
- `contents`: the states of the shared objects fit their statements' types
  where a guard reads them and where a row leaves them (`StatesFit`:
  `guardFit` and `openFit`, #1953).

`OwnershipStepsProgress` gives from these that no row is stuck for a reason
of chapter 7's. -/
structure OwnershipPremises : Prop where
  views : letI := R.bodyTypes src; ViewPremises (R.cells src) (R.answers src) (R.bodies src) (R.functions src)
    (R.nodeStates src) w.views
  realizes : RaceFreeRuns (R.started src start received) env →
    RealizesRest (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal
  holds : RaceFreeRuns (R.started src start received) env →
    ProvesHolds (R.started src start received) env (R.cells src) (R.answers src) w.nodeOf w.ownVal
  counted : RaceFreeRuns (R.started src start received) env →
    RangesCounted (P := SourcePt) (R.started src start received) env
  constants : constantsHeld (R.cells src) (R.bodies src)
    (Machine.start (R.started src start received) : Machine SourcePt).store = true
  attempts : RaceFreeRuns (R.started src start received) env → RowsAttemptTheirNode (w.realized src env start received)
  headers : RaceFreeRuns (R.started src start received) env → HeadersMatchTheirStatements (w.realized src env start received)
  transfers : transfersFollowTailCalls (R.bodies src) = true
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
  contents : RaceFreeRuns (R.started src start received) env → StateContentsFit (w.realized src env start received)
  types : RaceFreeRuns (R.started src start received) env → RowsKeepHandleTypes (w.realized src env start received)
  literals : literalsWithoutHandles (R.bodies src) = true

/-! ## Chapter 9 -/

/-- What `CallStepsProgress` takes beside what acceptance, the trusted base
and the other chapters give (part L6).

- `realizes`: the code realizes the calls, `RealizesCalls` (part L2, #1225;
  the map between the two views' nodes, #762).
- `structural`: the code's control follows the bodies' graphs (part L2,
  #1225).
- `members`: each overlapped member stays at its run's points and ends where
  the witness says (part L2, #1225). The witness reads both classes from a
  point of the code (#762): a point where a member executes carries its
  caller (`SourcePt.caller`), and the phase says where a member ends
  (`SourcePt.returnsMember`).
- `cells`: the type cells, the types' integers, variants and results, and the
  witness's reading of a variant and of the two tags agree
  (`CellsMatchTypes`; #762). `actualCellsMatch` proves it of the cells read
  from a program's declarations. -/
structure CallPremises : Prop where
  realizes : RaceFreeRuns (R.started src start received) env →
    RealizesCalls (R.started src start received) env (R.functions src) (w.realization src)
  structural : ControlCellsStructural (R.started src start received) (R.functions src) (w.realization src)
  members : MembersRealized (R.started src start received) (R.functions src) (w.realization src)
  cells : letI := R.bodyTypes src; CellsMatchTypes (R.cells src) w.variantOf w.okTag w.errTag

/-! ## Chapters 8, 10 and 11 -/

/-- An execution up to the machine took a group's permission, whose members
are strands of their own. A machine keeps every member its execution began, so
this and `NoneTaken` speak of the whole execution so far. -/
def MembersOverlapped {P : Type} (m : Machine P) : Prop := ∃ x ∈ m.members, x.2.taken = true

/-- Each machine is of one of the two kinds. -/
theorem memberKinds {P : Type} (m : Machine P) : NoneTaken m ∨ MembersOverlapped m := by
  by_cases taken : ∃ x ∈ m.members, x.2.taken = true
  · exact .inr taken
  · refine .inl fun x hx => ?_
    cases h : x.2.taken with
    | false => rfl
    | true => exact absurd ⟨x, hx, h⟩ taken

/-- The running frame of strand `s`, where it has one, stands in a function of
the source. -/
def RunsSource (m : Machine SourcePt) (s : StrandId) : Prop :=
  ∀ st f rest, m.strand? s = some st → st.frames = f :: rest → R.InSource src f.point

/-- What the states give of the executions that overlap no members, whose
newest machine is `NoneTaken`.

- `describes`: every strand that executes a row of the source next is reached by
  a symbolic run of its activation (`ArrivalsDescribedIn`).
- `stops`: where the states cover those strands, no strand of the newest
  machine whose running frame, where it has one, is in the source is stuck for a
  reason of an operation's, a subscript's or a run's, since acceptance derived
  its obligation. Of a strand in a definition the build supplies it says nothing
  (`SuppliedEntered`). A strand that waits at a guard is among them: it executes
  no row next, so `describes` does not speak of it. -/
structure DescribedInOrder : Prop where
  describes : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m →
    ArrivalsDescribedIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      (m :: prior)
  stops : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m →
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      (m :: prior) →
    ∀ (s : StrandId) (why : String), RunsSource (R := R) src m s →
      stepStrand (R.started src start received) env m s = .stop (.stuck why) → stuckOwner why ≠ some .operations

/-- What the trusted base's condition on the supplied definitions
(`SuppliedMeets`) speaks of: strand `s` runs, in the frame `f` of the machine
`m`, the definition of the function `fn`, in the activation that frame `f₀` of
strand `s₀` had at the definition's entry in the machine `m₀`, and what the
declaration of `fn` asks at its entry held there. -/
structure SuppliedRuns (m₀ : Machine SourcePt) (s₀ : StrandId) (st₀ : Strand SourcePt) (f₀ : Frame SourcePt)
    (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn : String)
    (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty)
    (written : List (R.setting src).Ty) : Prop where
  began : RunningFrom (R.code src) env (R.startOf src start) m₀ s₀ st₀ f₀
  entry : (R.layout src).entry fn = some f₀.point
  first : (R.layout src).supplied f₀.point = some fn
  since : Reaches (R.code src) env m₀ m
  runs : RunningFrom (R.code src) env (R.startOf src start) m s st f
  act : f.act = f₀.act
  point : (R.layout src).supplied f.point = some fn
  declared : R.declaration src fn = some (sig, ty, written)
  meets : EntryMeets (R.setting src) sig
    (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ m₀)

/-- What the calls of the source give the definitions the build supplies, in
one machine of an execution that overlaps no members. No state describes a
frame in such a definition, so that no strand is stuck there follows from the
trusted base (`SuppliedMeets`), which asks these of the caller.

- `entries`: a frame that executes a row of no function of the source runs a
  supplied definition, entered with its declaration's conditions met.
- `runs`: a strand in such a frame that is stuck for a reason of an
  operation's is at a row. A definition begins no atomic statement, so none
  waits at a guard, and what a strand owes after a row is stuck for reasons of
  other parts.

`SuppliedEntriesMeet` (`EntryReturnStatements.lean`, #2176) gives it. -/
structure SuppliedEntered (m : Machine SourcePt) : Prop where
  entries : ∀ s st f, RunningFrom (R.code src) env (R.startOf src start) m s st f → ¬ R.InSource src f.point →
    ∃ m₀ s₀ st₀ f₀ fn sig ty written, SuppliedRuns (R := R) src env start m₀ s₀ st₀ f₀ m s st f fn sig ty written
  runs : ∀ s why, ¬ RunsSource (R := R) src m s → stepStrand (R.code src) env m s = .stop (.stuck why) →
    stuckOwner why = some .operations →
      ∃ st f, RunningFrom (R.code src) env (R.startOf src start) m s st f ∧ ¬ R.InSource src f.point

/-- What `StepStaysCovered` and `DescribedRunsCovered` take beside
acceptance (part L8), and what chapter 8 concludes from covered states.

- `laws`: the operation table, the theory step and the type properties meet
  the laws the states read (parts L3 and L5). `ChapterInput.stateLaws` gives
  them of the chapters' setting, from the laws of rows (#2085) and of types and
  parts (#2084) still open. `theoryFieldsSound`
  gives the theory's laws of a setting whose theory step and least bound are
  `ObligationProblem.contra` and `ObligationProblem.sup`.
- `sound`: the one derivation is sound. `stateDerivationSound` gives it from
  `laws` where the reading's derivation is `ObligationProblem.derives` (#1881).
  Soundness takes two things of an arrival. The stores hold the named
  constants as the setting folds them: `storesFold_of_run` gives it along a
  run. Each reference an obligation reads through points where the state
  records (`FrameSources`): #2088 owes it at the frames of a run, and
  `inOrder` says who owes it elsewhere.
- `ordered`: the symbolic code read from the source lists its points in an
  order (part L8, #1881 from the statements of its pieces, #1910 to #1912,
  #2020, #2021, #2011 and #2024). That each of its steps is formed is a condition
  of acceptance (`unformedSteps`).
- `inOrder`: the executions that take no parallel group's permission, whose
  members, if any, are read as the statements they are of the activation that
  reached them (`PointReading`; #1881, from the same statements). What a sound
  derivation asks of an arrival is among them: that each reference the clauses
  of a loop's header or of an invariant statement read through points where the
  state records (`ReadSources`, `ClauseReadsAvailable`, #2029), and each that an
  exit's clauses read through (`ExitSources`, #2189); that each write leaves a
  value (`WriteGives`, #2182, #2154 and #2025 for a row's writes, #2187 and #2192
  about a call); and that each value whose measure a relation of the state reads has
  its type (`MeasuresTyped`, #1967).
- `supplied`: in the same executions, each frame that runs a definition the
  build supplies was entered as its declaration asks (`SuppliedEntered`). With
  the trusted base (`SuppliedMeets`) no strand is stuck there (#2176).
- `overlapped`: of an execution that takes a permission, only that no strand is
  stuck for a reason of an operation's, a subscript's or a run's [SAFE-1], since
  PAR-1 derives each member's obligations with no fact an earlier member
  establishes (#893). It asks nothing of the members' arrivals: a member may
  arrive before an earlier one has written what the state records, so the states
  need not cover them, and SAFE-2 does not speak of them. It speaks of a strand
  in a supplied definition too. -/
structure StatePremises : Prop where
  laws : StateLaws (R.setting src)
  sound : DerivesSound (R.setting src) (R.derives src)
  ordered : SymCode.Ordered (R.symbolic src)
  inOrder : DescribedInOrder (R := R) src env start received
  supplied : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m → SuppliedEntered (R := R) src env start m
  overlapped : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → MembersOverlapped m →
    ∀ (s : StrandId) (why : String), stepStrand (R.started src start received) env m s = .stop (.stuck why) →
      stuckOwner why ≠ some .operations

/-! ## Chapter 12 -/

/-- What `ChapterTwelveRaceFree` takes beside the trusted base, part by part
(`ContextParts.lean`, part L12).

- `own7`, `facts` and `apart`: what the judges separate, OWN-7's judgment
  separates at the launch (#762); there the cells are lawful, the state's
  answers true and the references well formed (`LaunchFactsHold`: #762 for the
  state, #2088 and #1881 for its answers, #2118 for them at a launch in an
  execution that has already overlapped members, whose states need not cover it,
  #814 for the references, #1967 for the induction that gives them of each
  launching machine); and two places of
  different roots the state answers apart are apart as the calls reach them
  (`WidenedApartHolds`, #2018). `launchesSeparate` proves from the three that
  what the judges separate is apart.
- `spared`: no place a view writes is a word that says where a place of the
  view is, a `head`, `cap` or boundary, which no program writes [TYPE-2]
  (`WritesSpareWords`, #762). `launchWordsApart` proves from it and the three
  above that no member writes what another reads to find a place.
- `covered`: the views cover what their members access: an access lies under a
  listed place, or reads a word that says where one is (`FootAccess.Covers`),
  both read by `launchDenotes`, as in `launchesSeparate`. `rowCoveredFromStart`
  proves what a call accesses to lie under its callee's row, in the store in which
  the callee first runs. The rest, up to the places of the launch, is #2184's;
  `S5-PREMISES/2158.md` has the premises.
- `places`: rows name places of their frames (#1921).
- `waits`: a member waits, or reads a one-word cell of others, only where its
  view says so (#1922).
- `counted`: the count of handles on the store, which part L4 gives
  (`reached_of_realizes`) where the frames agree (#814), the rows keep handles
  and their types (#1225), the source says which functions wait (`WaitsFormed`,
  #762), no literal of the bodies holds a handle (#762) and the states'
  contents fit (`StateContentsFit`, #1953); #827 proves the liveness of held
  objects from that count.
- `sites` and `views`: the reader's sites are of call statements, and the view
  it gives of each has their members (#762). With them the launches fit their
  views (`siteCode_launchesFit`), and no member's first frame makes a
  self-tail transfer (`firstFramesMakeNoTail`); and no join stands between two
  members of a site (`sitesFollow_of_formed`).
- `names`: no name of the source, and none of a parameter of an instance the
  reader gives of a function with no source body, is one the machine keeps for
  a member's copy of a cell, and the reader releases no such place (#762).
  With it, with `places`, by which the host supplies values, and with the
  names of the caller's bindings the trusted base gives (`StartTyped`), no step
  names a copy (`siteCode_copiesUnnamed`).

No premise is of a reason of chapter 12's. In an accepted source contexts are
joined, joins have results and no statement starts a host function
(`siteCode_joinsDefined`); acceptance and the ownership premises give that
statements begin on live objects outside every other, name at most one that
may change more than once and hold no self-tail call, and that guards only read (`statementStops_never`,
`guardStops_never`). No execution gives another, where the reader's parameters
give none (`RowPremises.texts`, `siteCode_contextStops`) and no member waits
(`noMemberWaits`).

That every start passes only values is proved of the code itself
(`siteCode_startArgsAreValues`), so it is no premise. -/
structure ContextPremises : Prop where
  own7 : SeparatesAsOwn7 (R.code src) (R.judges src) (w.launchReading src)
  facts : LaunchFactsHold (R.started src start received) env (R.judges src) (w.launchReading src)
  apart : WidenedApartHolds (R.started src start received) env (R.judges src) (w.launchReading src)
  spared : WritesSpareWords (R.started src start received) env (w.launchReading src)
  covered : MemberAccessesCovered (R.started src start received) env (R.views src) (launchDenotes (w.launchReading src))
  places : RowsNameTheirPlaces (P := SourcePt) (R.started src start received) env
  waits : WaitsAreInTheView (R.started src start received) env (R.judges src) (R.views src)
  counted : HandlesAreCounted (P := SourcePt) (R.started src start received) env
  sites : SitesFormed (R.code src)
  views : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src)
  names : ReaderNames (R.code src).base.params (R.code src).base.source

/-! ## The other reasons a row gives -/

/-- What excludes the reasons that no statement about runs speaks of.

- `formed`: the source is one the grammar derives and chapter 4 places
  (`SourceFormed`; parts L2 and L13, #762). `FormedRowsEnd` excludes the
  reasons of a row's form from it.
- `typed`: typing accepts each row over the kinds chapter 7's view gives its
  accesses (`SourceTyped`; part L3, #762 of the source and #1225 of the
  rows' parameters).
- `references`: a reference variable holds a run of elements exactly where it
  is declared to, and a map's selected entries exactly where it is declared to
  hold these (`ReferencesKinded`; part L4, #1925). `EventReadsTyped` and
  the ownership premises then give each read a value of such a kind
  (`readsTyped_of`), and `TypedRowsEnd` excludes chapter 6's reasons.
- `modeled`: the program reaches no row the construct table's code leaves
  out (`StopOwner.unmodeled`). It is false of an accepted program that uses
  one of those forms, and goes away as each row is written; no part excludes
  such a reason. `stopTable` lists them, each with the item that owes its
  row.
- `texts`: the operation table, name resolution and forwarding outcome the
  reader supplies give only reasons that have an owner, and none of chapter
  12's (#762); the entry it gives for a supplied definition is the first point
  of no function of the source and no member's at a site; and a host function
  it gives that waits takes a reference, as each one PRE-2 declares does, so no
  start calls one (#2169 owes these two). The machine's and the rows' own
  reasons all have an owner, so no strand is stuck for a reason of no part
  (`siteCode_stops`).
- `once`: the rows and the judgment of SHARE-2 read one answer to whether the
  state a handle names settles once (part L3, #1879). -/
structure RowPremises : Prop where
  formed : SourceFormed (R.code src).base.params (R.code src).base.source
  typed : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
    (R.functions src) (R.layout src).site
  references : RaceFreeRuns (R.started src start received) env →
    ReferencesKinded (w.realized src env start received) w.types.runs
  modeled : StopsExcluded (R.started src start received) env .unmodeled
  texts : ReaderTexts (R.code src).base.params (R.code src).base.source
  once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source

/-- What each chapter's statements take of one program under one
environment, from one start of its entry. -/
structure ChapterPremises : Prop where
  ownership : OwnershipPremises w src env start received
  calls : CallPremises w src env start received
  states : StatePremises (R := R) src env start received
  contexts : ContextPremises w src env start received
  rows : RowPremises w src env start received

end Kernel
