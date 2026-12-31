module

public import Whitefoot.DescribeStatements.Formed
public import Whitefoot.DescribeStatements.Premises

/-!
Other sources preserve what the state reads, including hidden slots.
`DescribeProof/Others/Proved.lean` proves `OthersAndAtomic`. For
members run in order, `SiteFramesStand` records whose frames a strand reads.
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## Piece 5: other sources and atomic statements (#2021, #2011) -/

/-- What the steps of other sources and the atomic statements keep.

- `others`: a step that leaves a ready strand's record as it was leaves what
  the state at its point reads as it was, the condition of `SymRun.others`,
  makes no reference of its roots valid (`ValidFrom`), the versions still follow
  the store, and the hidden slots still hold what the run names.
- `waits`: so do the steps while a strand waits at the guard of an atomic
  statement, since the machine at which its row began. Its next row is in the
  block, so nothing is said of hidden slots.
- `apart`: no root of a state reads under the state of an object that a
  strand executing or waiting there does not hold, so an atomic statement's
  state gets a store root no root of the state before the statement reads under
  (`AtomicPlacement`).
- `placed`: a root of the state at a ready strand's point that is placed in a
  binding of the activation the point is read in, or where the store holds a
  reference, is that whole binding, and has its name. So no two names of the
  state are of one place there, and a row that writes one of its bindings changes
  no other root. Of a reference parameter's referent and of an atomic
  statement's state it says that they are placed outside the activation, as the
  parameter's reference is the caller's, whatever the body assigns to the
  parameter later; and that they hold no reference, as no reference refers to
  one. -/
structure OthersKeep (R : Reader) (src : SourceProgram) (env : Env) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop where
  others : ∀ m0 before, prior = m0 :: before → ∀ s f, Ready m s f → m.strand? s = m0.strand? s →
    ∀ inputs, R.Traced src s f.readAct (m0 :: before) (SPt.of f.point) (R.reading src m0 before s f) inputs →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m0 before s f)
          (R.reading src m prior s f) ∧
        R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src m0 before s f) (R.reading src m prior s f) ∧
        (R.reading src m prior s f).took = (R.reading src m0 before s f).took ∧
        (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m0 before s f) inputs →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs) ∧
        (R.SlotsHold src f (R.reading src m0 before s f) inputs →
          R.SlotsHold src f (R.reading src m prior s f) inputs)
  waits : ∀ m0 before, (m0 :: before) <:+ prior → ∀ s f o header seen next st callers,
    Ready m0 s f → m.strand? s = some st → st.pending = [] → st.mode = .atomic o header seen next →
    st.frames = f :: callers → (∀ n later, (n :: later) <:+ (m :: prior) → before.length < later.length →
      ∀ g, ¬ Ready n s g) →
    ∀ inputs, R.Traced src s f.readAct (m0 :: before) (SPt.of f.point) (R.reading src m0 before s f) inputs →
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) inputs (R.reading src m0 before s f)
          (R.reading src m prior s f) ∧
        R.ValidFrom src f.readAct (SPt.of f.point) (R.reading src m0 before s f) (R.reading src m prior s f) ∧
        (R.reading src m prior s f).took = (R.reading src m0 before s f).took ∧
        (VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m0 before s f) inputs →
          VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs)
  apart : ∀ s f st callers o, m.strand? s = some st → st.frames = f :: callers → o ∉ st.holding →
    ∀ state, R.stateAt src (SPt.of f.point) = some state →
      storeRootApart state (R.reading src m prior s f) (.state o) = true
  placed : ∀ s f, Ready m s f → ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ r ∈ state.roots, ∀ p,
    (R.reading src m prior s f).place r.1 = some p →
      (∃ x, p.root = .binding f.readAct x) ∨ (∃ h, m.store.get? p = some h ∧ h.targets.isNone = false) →
      p = Place.binding f.readAct r.1

/-- Of every ready strand of an execution in which no overlap site's permission
is taken, one that ran a site's members in order among them. A member reads the
bindings of the activation that reached the site, which are not of its frame's
own activation; a proof takes `SiteFramesStand` for whose they are.

A row's acts are no premise: `RowTakesActs` takes this statement. -/
def OthersAndAtomic : Prop := StepStaysCovered → AcceptedCodeFormed → EveryDescribed fun R src env _ m prior =>
  OthersKeep R src env m prior

/-- The exclusion check made before the guard can read any target. -/
def TargetsAvailable (m : Machine SourcePt) (s : StrandId) (os : List ObjId) : Prop :=
  ∀ y ∈ m.strands, y.id ≠ s → ∀ i ∈ os, i ∉ y.holding

/-- When every target is available, each opening act gets the value and
invariants of the object its binding points to. Aliases share one holding. -/
def GuardedStates (R : Reader) (src : SourceProgram) (m : Machine SourcePt) : Prop :=
  ∀ s f st callers primary header seen next, m.strand? s = some st → st.pending = [] →
  st.mode = .atomic primary header seen next → st.frames = f :: callers →
  TargetsAvailable m s (header.held primary) →
  ∀ st0 acts root ver ty site, (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    Act.atomic root ver ty site ∈ acts →
    ∃ o ∈ header.held primary, Reader.BoundObject m.store f.act o root ∧
      ∃ w, m.store.get? { root := .state o, path := [] } = some (.owned w) ∧
      typedHeld (R.setting src) (.owned w) ty = true ∧
      ∀ k ∈ (R.setting src).carries ty,
        Holds (R.setting src).toRelSetting
          { entry := m.store, now := m.store, history := R.history src m.trace,
            roots := [{ name := ((R.setting src).carriedClause k).1, root := .state o, held := .owned w, ty }] }
          ((R.setting src).carriedClause k).2

/-- #2011. The state of an object no strand holds is of the object's type since
the last statement on it ended, by what acceptance derived there, or since the
object was made or brought. No row's acts are a premise: a statement that takes
them for the rows of atomic statements uses this one. -/
def GuardedStatesTyped : Prop :=
  StepStaysCovered → AcceptedCodeFormed → OthersAndAtomic → EveryDescribed fun R src _ _ m _ => GuardedStates R src m

/-- The origins whose activations a strand runs where its members run in order:
its own, and each member begun in order by one of them. A machine lists its
members in the order they began, so a member's own come after it. -/
def Machine.originsRun {P : Type} (m : Machine P) (s : StrandId) : List StrandId :=
  m.members.foldl (fun os x => if !x.2.taken && os.contains x.2.origin then x.1 :: os else os) [s]

/-- Below each frame of a stack at a member's point stands a frame of the
activation that reached the site. -/
def callersStand : List (Frame SourcePt) → Bool
  | [] => true
  | f :: below => (f.point.callAct?.all fun act => below.any (·.act == act)) && callersStand below

/-- What a machine that ran members in order holds of whose activations its
strands' frames are.

- Each frame's activation, and each a strand still has to drop, is of an
  origin the strand runs (`Machine.originsRun`).
- The activation a member's statement belongs to waits below the member's
  frame, on the same strand's stack (`callersStand`).
- No two strands run one origin.

So the activation a frame is read in (`Frame.readAct`) is of an origin its own
strand runs, and of none another strand does. -/
def SiteFrames (m : Machine SourcePt) : Prop :=
  (∀ st ∈ m.strands, (∀ f ∈ st.frames, f.act.1 ∈ m.originsRun st.id) ∧
      ∀ act ∈ st.pending.filterMap (fun | .drop act => some act | _ => none), act.1 ∈ m.originsRun st.id) ∧
    (∀ st ∈ m.strands, callersStand st.frames = true) ∧
    ∀ st ∈ m.strands, ∀ st' ∈ m.strands, ∀ o ∈ m.originsRun st.id, o ∈ m.originsRun st'.id → st.id = st'.id

instance (m : Machine SourcePt) : Decidable (SiteFrames m) := by
  unfold SiteFrames
  infer_instance

/-- Every machine of an execution in which no overlap site's permission is
taken is one, after its members have run too (#2024). It is what a site adds to
the proof of `OthersAndAtomic`. -/
def SiteFramesStand : Prop := EverySited fun _ _ _ _ m _ => SiteFrames m

end Kernel
