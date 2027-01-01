module

public import Whitefoot.QuerySites
public import Whitefoot.SafetyProof.PrefixInduction

/-! # State and row answers along the supplied prefix [SAFE-2] -/

@[expose] public section


namespace Kernel.ArrivalValues

open DescribeProof ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
  {heads : Nat → Nat → Option String} {val : Machine SourcePt → Frame SourcePt → Valuation}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- Static correspondence owed by the reader, separately from derivability.
There is no machine or execution in this part. -/
structure ReaderSites (R : Reader) (src : SourceProgram) (node : SourcePt → Option (Nat × Nat))
    (atNode : Nat → Nat → Option (State (R.setting src))) (heads : Nat → Nat → Option String) where
  same : ∀ p i j, node p = some (i, j) → atNode i j = R.stateAt src (SPt.of p)
  origin : ∀ i j q, q.isApart = false → R.answers src i j q = true →
    prOfStates (R.derives src) heads (R.bodies src) atNode i j q = true
  questions : ∀ p i j st, node p = some (i, j) → R.stateAt src (SPt.of p) = some st →
    Questions (R.cells src) (R.bodies src) (R.answers src) i j st

/-- The inputs and physical observations of one running frame. In particular
the valuation for the header is chosen before the question or key extension. -/
def Observed (sites : ReaderSites R src node atNode heads) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (val : Machine SourcePt → Frame SourcePt → Valuation)
    (s : StrandId) (f : Frame SourcePt) (i j : Nat) (point : node f.point = some (i, j)) : Prop :=
  let a := R.reading src m prior s f
  ∃ st, ∃ state : R.stateAt src (SPt.of f.point) = some st, ∃ inputs acts u,
    R.Standing src m prior s f.readAct (SPt.of f.point) a inputs ∧
    (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
    inputs u ∧ CoversUnder (R.setting src) st a u ∧ st.WellFormed = true ∧
    (∀ x, ((R.setting src).constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true) ∧
    ConstantsInStore (R.setting src).toRelSetting (a.frameOf st) ∧
    (∀ b h, RowReads ((sites.questions f.point i j st point state).sites b h) a f.act (val m f)) ∧
    HeaderInputs (R.cells src) (R.bodies src) heads (R.answers src) i j st a u f.act (val m f)

/-- The local premises passed by the prefix induction. No whole-execution
ownership or call answer is required. -/
structure PrefixReads (sites : ReaderSites R src node atNode heads) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (val : Machine SourcePt → Frame SourcePt → Valuation) : Prop where
  laws : StateLaws (R.setting src)
  counts : ∀ z : Int, inRange 64 false z = true →
    (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true
  sound : DerivesSound (R.setting src) (R.derives src)
  select : SelectsReferences R src env start m prior
  frames : NoneTaken m → ∀ s y f i j, RunningFrame (R.started src start received) env m s y f →
    ∀ point : node f.point = some (i, j), (R.stateAt src (SPt.of f.point)).isSome = true → Observed sites m prior val s f i j point

variable {sites : ReaderSites R src node atNode heads}

theorem ReaderSites.missing (h : ReaderSites R src node atNode heads)
    {p : SourcePt} {i j : Nat} (point : node p = some (i,j))
    (missing : R.stateAt src (SPt.of p) = none) {q : Query R.BodyTy} (ordinary : q.isApart = false) :
    R.answers src i j q = false := by
  cases eq : R.answers src i j q with
  | false => rfl
  | true =>
    have pos := h.origin i j q ordinary eq
    simp [prOfStates, h.same _ _ _ point, missing] at pos

theorem PrefixReads.answers (reads : PrefixReads sites env start received m prior val)
    (ex : Execution (R.started src start received) env (m :: prior)) (ordered : NoneTaken m) :
    StateAnswersAt (R.started src start received) env (R.cells src) (R.answers src) node val m := by
  apply startedAnswers ex ordered sites.same sites.origin
  intro before s y f i j run point present
  obtain ⟨st, state, inputs, acts, u, standing, transfer, admitted, cover, wf, stand, folds, rows, header⟩ :=
    reads.frames before s y f i j run point present
  have selecting := selectingAt reads.select standing transfer state admitted cover
  have pt : AtPoint st (R.reading src m prior s f) u :=
    ⟨reads.laws, reads.counts, wf, cover, stand, folds, selecting⟩
  exact ⟨st, u, state, cover, lawsAt rfl pt reads.sound (sites.questions _ _ _ _ point state) rows header⟩

/-- The row induction supplies answers about apartness at the same turn.
Its earlier call judgments concern steps leading to this machine.
Like `CallProof.everyAnswer`, this reads the frame's own activation.
Using the result for a member's source reading still needs #2253. -/
theorem PrefixReads.withRows {K : Type} [TypeSys R.BodyTy] [ContractReads K]
    {prog : Prog R.BodyTy K} {r : Realization R.BodyTy SourcePt} {e : EntryCall R.BodyTy}
    {ms : Nat → Machine SourcePt} {n : Nat} {vm : ViewMap}
    (reads : PrefixReads sites env start received (ms n) (PrefixInduction.prior ms n) val)
    (rows : CallProof.Setting prog (R.started src start received) r env e ms n)
    (plain : CoversUnkeyed prog r) (ordered : NoneTaken (ms n))
    (alike : NodesAlike (R.cells src) (R.answers src) prog r vm node val) :
    @ProvesHoldsAt R.BodyTy (Started SiteCode) SourcePt _ (PointReading.own SourcePt)
      (R.started src start received) env (R.cells src) (R.answers src) node val (ms n) :=
  CallProof.everyAnswer rows plain ordered alike (reads.answers (PrefixInduction.actual rows.run) ordered)

end Kernel.ArrivalValues
