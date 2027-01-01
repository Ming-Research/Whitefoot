module

public import Whitefoot.DescribeStatements.Headers

/-!
The site step begins the members from the activation that
reached the site and carries the member return to its next point.
`DescribeProof/SiteReturns.lean` uses `HeaderPartsFollow` where a site
precedes a loop header. `DescribeProof/HeaderParts.lean` proves that a
partially written referent's version follows the store at the header.
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Piece 6: the steps of an overlap site (#2024) -/

/-- The last step of an execution, to `m` from the machine before it, left the
activation of strand `s`, now in frame `f`, at the statement it was at: what the
state there reads, the edges the joins took and what the hidden slots hold are as
they were, no reference of the state's roots becomes valid (`ValidFrom`), and the
step starts no call, so the arguments of those started before are kept. -/
def StepKeepsArrival (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) : Prop :=
  ∃ m0 before f0, prior = m0 :: before ∧ Ready m0 s f0 ∧ f0.readAct = f.readAct ∧
    SPt.of f0.point = SPt.of f.point ∧
    ∀ inputs, R.Traced src s f0.readAct (m0 :: before) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
      Settles (R.symbolic src) (R.derives src) (SPt.of f0.point) inputs (R.reading src m0 before s f0)
          (R.reading src m prior s f) ∧
        R.ValidFrom src f0.readAct (SPt.of f0.point) (R.reading src m0 before s f0) (R.reading src m prior s f) ∧
        (R.reading src m prior s f).took = (R.reading src m0 before s f0).took ∧
        (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m0 before s f0) inputs →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f0.point) (R.reading src m prior s f) inputs) ∧
        (R.SlotsHold src f0 (R.reading src m0 before s f0) inputs →
          R.SlotsHold src f (R.reading src m prior s f) inputs) ∧
        (R.StartedHold src (m0 :: before) s f0 inputs → R.StartedHold src (m :: prior) s f inputs)

/-- What the steps that begin and end an overlap site's members are of the
activation that reached it, where its members run in order.

- `launches`: the step that begins the members leaves that activation at the
  statement it was at, now its first member's.
- `returns`: a member's return leads from the point after its statement's call
  to the next member's statement, or, after the last, to the one the site goes
  on at, by what the statement's edge passes: the invariants, a loop's header
  and a join. -/
structure SiteMembersTake (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  launches : ∀ s f, Ready m s f → Reader.Launches (m :: prior) s f → StepKeepsArrival R src m prior s f
  returns : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ p, R.lastPoint src prior s f = some p →
    p.returnsMember = true → R.ReachedFrom src m prior s f (SPt.of p)

/-- `SiteMembersTake`, and of the step that reads the values the members are
given (`prepares`) that it leaves the activation at the statement it was at too. -/
structure SiteStepsTake (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop extends SiteMembersTake R src env start m prior where
  prepares : ∀ s f, Ready m s f → Reader.Prepares (m :: prior) s f → StepKeepsArrival R src m prior s f

/-- An overlap site's own steps, where the code is formed. A loop's back edge
can leave the return of a site's last member, so the versions over it take
`HeaderPartsFollow`. The step that reads outer reference variables before a
launch is not asked here: `prepares` is proved of executions that launch no
site, and #2253 owes it of the others, with the members given such variables. -/
def SiteStepsTaken : Prop :=
  AcceptedCodeFormed → HeaderPartsFollow → EverySited SiteMembersTake

/-! ## Prefixes containing a machine outside `CallsOnly`

These include a member running statements in an activation of its own
[PAR-1, PAR-2] and a preparatory reference read even for a run of calls.
After such a read, calls and returns stay under `MemberInnerSteps`. What these
executions are described by is what the source's statements read of them
(`Machine.asStatements`), at the strands that execute a row of the source next.
The pieces above are not used of them. The arrivals there are of three kinds,
each with a statement of its own: at a run's launch (`RunLaunchesTaken`,
#2117), at a step of a counted loop that is a site (`LoopStepsTaken`, #2253), and every
other (`MemberInnerSteps`, #2353). What the first takes of the steps before the
launch is `LaunchNamesKept` (#2351). -/

namespace Reader

variable (R : Reader)

/-- `Described` of an execution as the source's statements have it. An object's
state is no activation's, so it is spoken of as the machine has it. -/
def DescribedAsSource (src : SourceProgram) (env : Env) (start : EntryStart) : List (Machine SourcePt) → Prop
  | [] => True
  | m :: prior =>
    (∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
      R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f) ∧
    R.ObjectStatesHold src env start (m :: prior)

/-- The last step before the newest machine was one of strand `s`, by the row at
a point of which `at_` holds. -/
def StepFrom (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (at_ : SourcePt → Bool) :
    Prop :=
  ∃ m0 before g, prior = m0 :: before ∧ Ready m0 s g ∧ m.strand? s ≠ m0.strand? s ∧ at_ g.point = true

end Reader

/-- What is taken of one execution in which no overlap site's permission is
taken and some machine fails `CallsOnly`: every machine before the newest is
described as the source's statements have it. -/
structure ViewedSoFar (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  execution : Execution (R.started src start received) env (m :: prior)
  inOrder : NoneTaken m
  members : ∃ n ∈ m :: prior, ¬ n.CallsOnly (R.code src)
  before : ∀ ms, ms <:+ prior → R.DescribedAsSource src env start ms

/-- `EveryDescribed`, for prefixes with a machine outside `CallsOnly`. -/
def EveryViewed (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
        ViewedSoFar (R := R) src env start received m prior → S R src env start m prior

namespace Reader

variable (R : Reader)

/-- The root of a place that a root of the state at a frame's point has in the
frame's arrival. -/
def ReadsRoot (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId)
    (f : Frame SourcePt) (r : Root) : Prop :=
  ∃ st, R.stateAt src (SPt.of f.point) = some st ∧
    ∃ x ∈ st.roots, ∃ p, (R.reading src m prior s f).place x.1 = some p ∧ p.root = r

/-- What the state at frame `f`'s point reads of a machine `m0` is read of the
later machine `m` under the same names. The two are given as the source's
statements have them, each under the names its own members give.

- `roots`, `acts`: the store holds the same at the roots read, and has their
  activations.
- `history`: up to `m0` the history has no reference of the state's roots valid
  under the later names that it has not under the earlier ones.
- `later`: no event after `m0` binds a reference of those roots. -/
structure NamesKept (src : SourceProgram) (m m0 : Machine SourcePt) (before : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) : Prop where
  roots : ∀ r, R.ReadsRoot src m0 before s f r → m.store.root? r = m0.store.root? r
  acts : ∀ a n, R.ReadsRoot src m0 before s f (.binding a n) → (a ∈ m.store.acts ↔ a ∈ m0.store.acts)
  history : ∀ st, R.stateAt src (SPt.of f.point) = some st → ∀ x ∈ st.roots,
    refValid (m.trace.toList.take m0.trace.size).toArray (.binding f.readAct x.1) = true →
      refValid m0.trace (.binding f.readAct x.1) = true
  later : ∀ st, R.stateAt src (SPt.of f.point) = some st → ∀ x ∈ st.roots,
    ∀ e ∈ m.trace.toList.drop m0.trace.size, ∀ q ts b, e.kind = .refBind q ts b → q ≠ .binding f.readAct x.1

end Reader

/-- At a step of a run's launch, what the state at the run's first statement
reads is under the names of the members that run after the step what it was
under those of the members before it (`Reader.NamesKept`).

#2351 must compare the copies and the roots read here. A private input
`%arg.r` can point to the reference variable `r` itself. Its owner must be
tracked separately when establishing `MemberAt.sourceRow_asSource`'s condition
on held values. -/
def LaunchNamesKept : Prop :=
  AcceptedCodeFormed → EveryViewed fun R src _ _ m prior => ∀ m0 before s f, prior = m0 :: before →
    Ready (m0.asStatements (R.code src)) s f → (R.code src).launchesRun f.point = true →
    m.strand? s ≠ m0.strand? s →
      R.NamesKept src (m.asStatements (R.code src)) (m0.asStatements (R.code src))
        (before.map (Machine.asStatements (R.code src))) s f

/-- The launch of a run leaves the activation that reached it where it was: the
strand goes on at the run's first statement, and what the state there reads is
as it was before. The step before the launch that reads what the members are
given is one of its launch. Proved in `DescribeProof/RunLaunches.lean`. -/
def RunLaunchesTaken : Prop :=
  LaunchNamesKept → AcceptedCodeFormed → EveryViewed fun R src _ _ m prior =>
    ∀ s f, Ready (m.asStatements (R.code src)) s f → Reader.StepFrom m prior s (R.code src).launchesRun →
      R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f

/-- A counted loop that is a site goes through its header as the source's does:
into its first iteration, from the end of one into the next, and out after the
last [ITER-1]. The run over those edges goes on where the edges of this machine
and of those before it keep what a run keeps (`EdgesSeen`), which
`piecesDescribe` has from `MemberEdgesGiven`. -/
def LoopStepsTaken : Prop :=
  AcceptedCodeFormed → HeaderPartsFollow → EveryViewed fun R src _ _ m prior =>
    EdgesSeen R src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) →
    ∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
      Reader.StepFrom m prior s (R.code src).loopStep →
      R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f

/-- What every other step of a prefix outside `CallsOnly`
keeps and takes: what the pieces 2 to 6 say of the executions they speak of.

- `strands`: a strand that executes a row of the source next is described, but
  at a run's launch and at a counted loop's steps.
- `objects`: the unheld objects' states satisfy their invariants.
- `stops`: a strand stuck for a reason of an operation's reached a site that is
  undefined. -/
structure InnerSteps (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  strands : ∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
    ¬ Reader.StepFrom m prior s (R.code src).launchesRun → ¬ Reader.StepFrom m prior s (R.code src).loopStep →
      R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f
  objects : R.ObjectStatesHold src env start (m :: prior)
  stops : R.DescribedAsSource src env start (m :: prior) → ∀ s why, RunsSource (R := R) src m s →
    stepStrand (R.code src) env m s = .stop (.stuck why) →
    stuckOwner why = some .operations → R.SiteReached src

/-- The remaining steps of `EveryViewed` (#2353), including those after
the preparatory read of a run consisting entirely of calls. As in
`LoopStepsTaken`, the edges keep what a run keeps. -/
def MemberInnerSteps : Prop :=
  AcceptedCodeFormed → HeaderPartsFollow → EveryViewed fun R src env start m prior =>
    EdgesSeen R src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) →
      InnerSteps R src env start m prior

end Kernel
