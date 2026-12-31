module

public import Whitefoot.StopStatements
public import Whitefoot.OwnProofs.Runs

/-!
# What the runs of part L4's proofs give of attempts and stops

The premises of `Attempts.lean` and the statements of `StopStatements.lean`,
asked at the machines of a run (`SeqRun`, `Runs.lean`) alone.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

@[expose] public section


namespace Kernel.SeqRun

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- `Kernel.RowsAttemptTheirNode` at the machines of the run. -/
def RowsAttemptTheirNode (R : SeqRun C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    R.Running m s st f → R.nodeOf f.point = some (fn, j) →
    nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    (Code.rowAt R.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c R.prog R.nodeOf st.reach st.frames (R.val m f) m.store f.act
        (rowStoreBefore R.code m st f) a node) m.store [] = true

/-- `Kernel.HeadersMatchTheirStatements` at the machines of the run. -/
def HeadersMatchTheirStatements (R : SeqRun C P Ty) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (o : ObjId)
    (h : Atomic) (seen : List (Held × Nat)) (next : P) (fn j : Nat) (c : Ctx Ty) (a : AState Ty)
    (node : Node Ty),
    R.At m → R.Calm m → m.ended = none → m.strand? s = some st →
    st.pending = [] → st.mode = .atomic o h seen next → h.words[seen.length]? = none →
    (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) = false →
    st.frames = f :: callers →
    R.nodeOf f.point = some (fn, j) → nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) →
    h.readOnly = readOnlyStatement c node ∧ (h.test (seen.map (·.1))).attemptsAll (h.held o)
      (guardRealizes c R.prog R.nodeOf st.frames (R.val m f) m.store f.act a node) m.store [] = true

omit [DecidableEq Ty] in
/-- `Kernel.WritesPermitted` at one machine of the run. -/
def WritesPermittedAt (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  (∀ s st f, R.Running m s st f → StepWritesOrdinary (Code.rowAt R.code f.point f.act) st f m.store) ∧
    HostWritesOrdinary m

omit [DecidableEq Ty] in
/-- `Kernel.WritesPermitted` at the machines of the run. -/
def WritesPermitted (R : SeqRun C P Ty) : Prop := ∀ m, R.At m → R.WritesPermittedAt m

end

/-- `Kernel.RowStopsExcluded` of the run's machines. -/
def RowStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (why : String),
    R.premises m → R.RowsAttemptTheirNode → R.HeadersMatchTheirStatements →
    programPlacesNamed R.tc R.pr R.prog = true → readOnlyStatesKept R.tc R.pr R.prog = true →
    ¬ StopsAt R.code R.env m s why .rows

/-- `Kernel.HandleStopsExcluded` of the run's machines. -/
def HandleStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (why : String),
    R.premises m → R.RowsKeepHandles → R.HostValuesHoldNoHandle → R.ExitsWalkTheirType →
    R.StartsWalkTheirType → ¬ StopsAt R.code R.env m s why .handles

/-- `Kernel.ReleaseStopsExcluded` of the run's machines. -/
def ReleaseStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (why : String),
    R.premises m → R.RowsAttemptTheirNode → R.HeadersMatchTheirStatements →
    readOnlyStatesKept R.tc R.pr R.prog = true → resultsReceived R.tc R.prog = true → R.RowsKeepHandles →
    R.HostValuesHoldNoHandle → R.ExitsWalkTheirType → R.StartsWalkTheirType → R.EdgeInputs →
    programReleasesOwners R.tc R.pr R.prog = true → R.ReturnedCopiesOwnNothing →
    ¬ StopsAt R.code R.env m s why .releases

/-- `Kernel.HostStopsExcluded` of the run's machines. -/
def HostStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId),
    R.premises m → R.HeadersMatchTheirStatements → readOnlyStatesKept R.tc R.pr R.prog = true →
    (∀ why, ¬ StopsAt R.code R.env m s why .hosts) ∧
      ∀ (st : Strand P) (k : Nat) (dest : Place) (writes : List Place) (n : P),
        m.ended = none → m.strand? s = some st → st.mode = .host k dest writes n none →
        ∃ m', produce m s st.writes k (R.env.inputs.hostOutcome st.origin k)
          ((writes.map st.reached).zip (R.env.inputs.hostWrites st.origin k)) = .ok m'

/-- `Kernel.UnadmittedStopsExcluded` of the run's machines. -/
def UnadmittedStopsExcluded : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P) (s : StrandId)
    (why : String), R.premises m → ¬ StopsAt R.code R.env m s why .unadmitted

/-- `Kernel.OwnershipStepsProgress` of the run's machines. -/
def OwnershipStepsProgress : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty),
    R.realizes → R.provesHolds → constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true →
    (∀ m, R.At m → ¬ Race m.trace) →
    R.RowsAttemptTheirNode → R.HeadersMatchTheirStatements →
    programPlacesNamed R.tc R.pr R.prog = true → readOnlyStatesKept R.tc R.pr R.prog = true →
    resultsReceived R.tc R.prog = true → R.RowsKeepHandles → R.HostValuesHoldNoHandle →
    R.ExitsWalkTheirType → R.StartsWalkTheirType → R.EdgeInputs →
    programReleasesOwners R.tc R.pr R.prog = true → R.ReturnedCopiesOwnNothing →
    (∃ waits, WaitsFormed waits R.prog) → R.StateContentsFit → R.FrozenValuesFit →
    R.RowsKeepHandleTypes → literalsWithoutHandles R.prog = true →
    ∀ (m : Machine P) (s : StrandId) (why : String), R.At m →
      stepStrand R.code R.env m s = .stop (.stuck why) → stuckOwner why ≠ some .ownership

end Kernel.SeqRun
