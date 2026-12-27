import Whitefoot.DescribeStatements.Common

/-!
`DescribePremises.ownership` supplies the chapter 7 answers.
Description and those answers are proved together by induction over machines
(#1967). A piece can use the answers through the newest machine it describes.
-/

namespace Kernel

variable {R : Reader}

/-- The typing of the objects brought at entry agrees with the witness
on every object present at entry, and the values meet that typing. -/
def StartedStatesMeet {σ : StateSetting} {T : Type} (ownType : σ.Ty → Option T) (history : σ.History)
    (store : Store) (start : EntryStart) (object : Nat → Option T) : Prop :=
  ∃ objectTy : Nat → T, (∀ i x, start.objects[i]? = some x → object i = some (objectTy i)) ∧
    StatesMeet (σ := σ) ownType history store start objectTy

/-- The state types the value a row hands to the creation event. Even
when the destination is a hidden slot, the event gives the content type. -/
def CreationTypesAgree {σ : StateSetting} {T : Type} (ownType : σ.Ty → Option T)
    (st : State σ) (x : String) (node : Node T) : Prop :=
  ∀ ty y from_ own, st.tyOf (st.canon x) = some ty → node.evs.getLast? = some (.share y from_ own) →
    ownType ty = some own

/-- No binding in scope hides a named constant used by a type invariant [TYPE-6]. -/
def ConstantsVisible {σ : StateSetting} (st : State σ) : Prop :=
  ∀ x, (σ.constant x).isSome = true → st.names.lookup x = none

/-- Chapter 7's callees are the functions the symbolic code names. Each node a
point of the code stands at is of the point's function, which the source
declares, by the name chapter 9's view gives it (`functions`); and where the
node of a point ends with a call, the call the symbolic code makes there is of
that callee (`calls`), as `sameNode` has it of chapter 9's node. -/
structure CalleesNamed (w : Witness R) (src : SourceProgram) : Prop where
  functions : ∀ (p : SourcePt) (k n : Nat), w.nodeOf.node p = some (k, n) →
    ∃ f ∈ (R.source src).fns, f.name = w.views.name k ∧ p.fn = f.name
  calls : ∀ (p : SourcePt) (k j : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy) (e : Ev R.BodyTy) (callee : Nat)
    (writes : List (RPlace R.BodyTy)), w.nodeOf.node p = some (k, j) → (R.bodies src)[k]? = some b →
    b.nodes[j]? = some node → node.evs.getLast? = some e → e.callee = some (callee, writes) →
    ∀ q before (info : CallInfo (R.setting src)) after,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after → info.callee = w.views.name callee

/-- Each value of the type `ty` a reference names in a store, or of its element
type where it is a range, is `proper` where it has its type's shape. A value
with a part moved out has not. -/
def ReferentProper (w : Witness R) (src : SourceProgram) (s : Store) (ty : (R.setting src).Ty) (h : Held) : Prop :=
  (∀ p ks, h = .ref p ks → ∀ u t, ownedAt s p = some u → R.ownType src ty = some t →
    fitsTy (R.cells src) t u = true → w.proper src ty u = true) ∧
  ∀ b es ks, h = .range b es ks → ∀ el, (R.setting src).element ty = some el → ∀ p ∈ es, ∀ u t,
    ownedAt s p = some u → R.ownType src el = some t → fitsTy (R.cells src) t u = true → w.proper src el u = true

/-- What each reference a call passes names is `proper` where the call's row
ends, and again where the callee ends if the reference is still valid there. It
says nothing of the machines between, at which a write may stand between two
that keep a value proper together. -/
def PassedProper (w : Witness R) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events entry passed dests resume,
    CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume) →
    ∀ q before (info : CallInfo (R.setting src)) after,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after →
    ∀ x ty rty v, (x, ty) ∈ info.ctx.params → (R.setting src).referent ty = some rty → (x, v) ∈ passed →
      ReferentProper w src store rty v ∧
        ∀ h rs atEnd, CalleeEnds R src prior s g.act earlier h rs atEnd →
          refValid atEnd.trace (.binding h.act (entryName x)) = true → ReferentProper w src atEnd.store rty v

/-- What an activation of `b` receives in `args` keeps what the contract of
`callee`, its boundary, reads apart from what the body's row writes, as EFF-5
has it of a call: no place the row writes lies strictly above what a passed
reference the contract reads through selects, or at or above its range's base
or a key set it depends on. -/
def ReadsKeptApart {T K : Type} [TypeSys T] [ContractReads K] (callee : Boundary T K) (b : Body T)
    (args : List (String × Held)) (store : Store) (act : ActId) : Prop :=
  ∀ rd ∈ callee.contractReads, ∀ v ts,
    (entryName rd.read.param, v) ∈ args → v.targets = some ts → ∀ c ∈ writeEntryPlaces store b act,
      (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false

/-- What the implementation passes the entry function keeps the entry's contract
reads apart from its writes (`ReadsKeptApart`). The row is chapter 7's, each
path cut before its first position or window part, as the calls' are
(`cutCallOk`). -/
def EntryReadsApart (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed) : Prop :=
  letI := R.bodyTypes src
  ∀ b, (R.bodies src)[0]? = some b → ∀ callee, boundaryOf (R.functions src) (w.views.name 0) = some callee →
    ReadsKeptApart callee b start.args (Machine.start (R.started src start received)).store start.act

/-- What each piece takes of a program, and the composition with them: that
it is accepted, by a reading that is true of its records and under a trusted
base that is correct; the laws of the setting and the soundness of the
derivation; that the setting reads the validity of references of the trace
(`validity`); and what the other chapters' statements take. `callsRead` says
that chapter 9's boundaries are those of the source, one map giving each of its
types the setting's: without it EFF-5's judgment says nothing of the calls the
symbolic code compares. `compared` is EFF-5's judgment in the store of each
call (`ComparedCallsApart`) of an execution that took no parallel group's
permission. `apart` says that the function's row and contract hold two places
apart in the store of each such machine (`RowApartHoldsAt`), and `ranges` that
they do for the elements a range still has where its window lost others
(`RowRangesApartHoldsAt`). `own` says it of the entries of one parameter that EFF-5
compares (`OwnEntriesApartHoldsAt`; #1967, as `apart` and `ranges`). `writes` says that
chapters 7 and 9 list each write the acts make through a reference (`WriteActsListed`;
#2170), without which the row's entry for the write says nothing of the act. No proof
takes it yet: #814 needs it for `ParametersReach.reached`. `callWrites` says that chapter 9
lists the writes a call makes through a reference (`CallWritesListed`, #2170),
which #814 needs for `ParametersReach.called`.
`regions` says that the regions a state reads of a parameter are the paths
chapter 9 compares (`RegionsListed`; #2170), and `ends` that none goes on after a
selection of many elements, below which a path selects nothing
(`AllSelectionsEnd`; #2090 takes the condition away). `entries` says what `regions`
does of the regions a caller compares at a function's entry (`EntryRegionsListed`;
#2170), and `entered` what an activation finds of them there (`EntriesRead`; #814).
`runs` says that a point is one node in the views of chapters 7 and 9, which read one
value for a symbol there (`RunsAgree`; #762 for the nodes and #2088 for the values).

`paths` and `summaries` say of chapter 9's view what the reading of a program
gives (#2170, #762): place resolution takes a path step by step
(`PathsResolveByStep`), and no path of a row or a contract names an unknown
descendant. With them EFF-5's judgment of a
contract's read says what no write of the call lies above (`ReturnsReadThere`).
`tails` is a limit, as `RowPremises.modeled` is: the construct table has no row
for `return musttail f(..)`, so the bodies hand over to no activation in place.
#1848 writes the row; #1889 makes chapter 7 accept the calls and removes the
limit.

`callees` says that the views name one callee at each call (`CalleesNamed`), so
what the callee's clauses read is what EFF-5 compared; the reading of a program
gives it (#2170). `typed` is the definition of the setting's judgment of a
value: chapter 7's shape and `Witness.proper` (#2087). `proper` takes the second
only of what a call's references name, at the call and at the callee's end
(#2130). `entryReads` is EFF-5's comparison of the entry's own arguments
(`EntryReadsApart`), which no call in the program makes; it has the limit the
calls have (#2018).

`types` and `bindings` say that chapter 7's view of the program gives its
types and bindings the types this part's view does (`Reader.ownType`). The
body of a function is the one the witness maps the function's points to. An
object the execution starts with has a type in chapter 7's view alone, and
its handles reach the atomic statements through the bindings of both.
`started` says that the state of each such object is a value of the type the
witness gives it: the trusted base says so under some typing of the start
(`StartFormed.typed`), and the handle a statement begins on is typed by the
witness's (`CreatedAs`). `created` says that the value a row makes an object
with has the type of the event that makes it in chapter 7's body.
`constantsSeen` says that no state has a binding in scope under the spelling of
a named constant, which TYPE-6 forbids: a type invariant names the constants it
reads by their spellings, and a state in which a binding hides one judges the
invariant of the binding. -/
structure DescribePremises (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  types : TypesMatch (R.stateParams src) (R.cells src) (R.ownType src)
  bindings : ∀ f ∈ (R.source src).fns, ∀ (p : SourcePt) (k n : Nat) (b : Body R.BodyTy),
    p.fn = f.name → w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b →
      BindingsMatch (R.params src) (R.stateParams src) (R.source src) (R.ownType src) f b
  started : StartedStatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
    (R.startOf src start).store start w.nodeOf.object
  created : ∀ (p : SourcePt) (acts : List (Act (R.setting src))) (x : String) (st : State (R.setting src))
    (k n : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy),
    (SPt.of p, acts, x) ∈ (R.symbolic src).objects → R.stateAt src (SPt.of p) = some st →
      w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b → b.nodes[n]? = some node →
      CreationTypesAgree (R.ownType src) (st.applyAll acts) x node
  constantsSeen : ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    acts = pre ++ post → ConstantsVisible (st.applyAll pre)
  base : R.TrustedBase permits src env start
  laws : StateLaws (R.setting src)
  sound : DerivesSound (R.setting src) (R.derives src)
  validity : ReadsTrace (R.setting src) (R.history src)
  ownership : OwnershipPremises w src env start received
  calls : CallPremises w src env start received
  contexts : ContextPremises w src env start received
  rows : RowPremises w src env start received
  callsRead : letI := R.bodyTypes src; ∃ tyOf : R.BodyTy → (R.setting src).Ty,
    CallReading (R.source src) (R.stateParams src) tyOf (R.functions src)
  compared : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    ComparedCallsApart w src env start received m
  paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src)
  summaries : letI := R.bodyTypes src; ∀ f ∈ R.functions src, f.boundary.NamesNoSummary
  tails : ∀ b ∈ R.bodies src, ∀ node ∈ b.nodes, node.transfers = false
  callees : CalleesNamed w src
  typed : ∀ (t : (R.setting src).Ty) (s : R.BodyTy), R.ownType src t = some s →
    ∀ u, (R.setting src).typed u t = (fitsTy (R.cells src) s u && w.proper src t u)
  proper : RaceFreeRuns (R.started src start received) env → ∀ m prior,
    Execution (R.started src start received) env (m :: prior) → PassedProper w src prior
  entryReads : EntryReadsApart w src start received
  apart : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; RowApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  ranges : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  own : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; OwnEntriesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  writes : WriteActsListed ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node (R.bodies src)
    (writtenPaths (R.functions src) (R.nodeStates src) w.views)
  callWrites : CallWritesListed ((R.symbolic src).calls (R.derives src)) w.nodeOf.node
    (contributedPaths (R.functions src) (R.nodeStates src) w.views)
  regions : letI := R.bodyTypes src
    RegionReads.RegionsListed (R.setting src) (R.cells src) ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node
      (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src))
  entries : letI := R.bodyTypes src
    RegionReads.EntryRegionsListed (R.setting src) (R.cells src)
      ((R.source src).fns.filterMap fun g => ((R.stateParams src).entry g).map fun sig => (entryOf g, sig))
      w.nodeOf.node (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  entered : RaceFreeRuns (R.started src start received) env → EntriesRead w src env start received
  runs : RunsAgree w.views w.nodeOf.node (w.realization src) w.ownVal

/-- What a piece takes of one execution in which no overlap site's permission is
taken: every machine before the newest is described. -/
structure DescribedSoFar (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  execution : Execution (R.started src start received) env (m :: prior)
  inOrder : NoneTaken m
  before : R.DescribedBefore src env start prior

/-- A statement of every program a piece takes, where no execution has a race,
and of every execution of it in which no overlap site's permission is taken. -/
def EveryDescribed (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
        DescribedSoFar (R := R) src env start received m prior → S R src env start m prior

end Kernel
