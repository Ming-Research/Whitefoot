module

public import Whitefoot.DescribeProof.SiteBegins
public import Whitefoot.DescribeProof.ClauseReads.PassedReferences
public import Whitefoot.CallProof.KeyAnswers
public import Whitefoot.StateAnswers

/-! # Ownership answers on one execution prefix [STATE-1, OWN-7, SAFE-2] -/

@[expose] public section


namespace Kernel.ArrivalValues

open ReadyArrivalsProof DescribeProof

def reading (R : Reader) (src : SourceProgram) : ArrivalReading (R.setting src) SourcePt :=
  ⟨R.history src, (R.symbolic src).joinOf, (R.symbolic src).preds, (R.symbolic src).opens, referentBinding⟩

/-- A running frame uses its actual activation record, even at a node
where no question was asked. -/
theorem alignedAt {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {y : Strand SourcePt} {f : Frame SourcePt}
    {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
    {i j : Nat} (ex : Execution (R.started src start received) env (m :: prior))
    (run : RunningFrame (R.started src start received) env m s y f)
    (point : node f.point = some (i, j))
    (same : atNode i j = R.stateAt src (SPt.of f.point))
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of f.point) = some st) :
    (reading R src).aligned node atNode m s f prior = some (i, j, st, R.reading src m prior s f) := by
  have ready := ClauseReads.ready_of_running run
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.mp (Others.ready_recorded ex ready)
  have last := SiteSteps.newest_last ex ready record
  unfold Others.recordOf at record
  cases hw : R.recordsOf src (m :: prior) with
  | none => rw [hw] at record; cases record
  | some w =>
    rw [hw] at record
    change w.get (s, f.readAct) = some r at record
    have rd : (reading R src).readAt w s f m = some (R.reading src m prior s f) := by
      simp [ArrivalReading.readAt, Reader.reading, hw, recordKey, record, last, reading, guard]
    change (arrivalRecords (reading R src).joinOf (reading R src).preds (reading R src).opens
      (fromStart (m :: prior)))[prior.length]? = some w at hw
    simp [ArrivalReading.aligned, point, same, state, hw, rd]

theorem running {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {y : Strand SourcePt} {f : Frame SourcePt}
    (run : RunningFrame (R.started src start received) env m s y f)
    (source : R.InSource src f.point)
    (cov : ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      (R.InSource src) (m :: prior)) :
    ∃ st, R.stateAt src (SPt.of f.point) = some st ∧ Covers (R.setting src) st (R.reading src m prior s f) := by
  have mem := (readyOf_iff (strandIds_nodup run.1)).mpr (ClauseReads.ready_of_running run)
  exact cov _ (mem_readyArrivals (fromStart_last m prior) mem) source

/-- Projection for clients that only need existential coverage. No
question or affirmative answer is necessary to identify the frame. -/
theorem aligned {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {y : Strand SourcePt} {f : Frame SourcePt}
    {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
    {i j : Nat} (ex : Execution (R.started src start received) env (m :: prior))
    (run : RunningFrame (R.started src start received) env m s y f)
    (point : node f.point = some (i, j))
    (same : atNode i j = R.stateAt src (SPt.of f.point))
    (source : R.InSource src f.point)
    (cov : ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of
      (R.InSource src) (m :: prior)) :
    ∃ st, (reading R src).aligned node atNode m s f prior = some (i, j, st, R.reading src m prior s f) ∧
      Covers (R.setting src) st (R.reading src m prior s f) := by
  obtain ⟨st, state, cover⟩ := running (prior := prior) run source cov
  exact ⟨st, alignedAt ex run point same state, cover⟩

variable {σ : StateSetting} {P T : Type}

/-- The remaining semantic premises for this frame. Both translations
use the valuation supplied before any question is considered. -/
structure AnswerLaws (tc : TypeCells T) (prog : OwnProgram T) (derives : State σ → Obligation → Bool)
    (heads : Nat → Nat → Option String) (pr : Nat → Nat → Query T → Bool)
    (m : Machine P) (f : Frame P) (fn j : Nat) (st : State σ) (a : ArrivalAt σ)
    (u : SValuation) (val : Valuation) : Prop where
  sound : ∀ b q o, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = some o →
    derives st o = true → ModelsUnder σ st (a.frameOf st) u → ObligationHolds σ.toRelSetting (a.frameOf st) o
  agree : ∀ b q o, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = some o →
    ObligationHolds σ.toRelSetting (a.frameOf st) o →
      ∀ v, KeyVals val v → q.holds tc v m.store f.act = true
  values : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
    q.toValues (heads fn) b j st = some clause → ObligationProblem.derivesValues st [] [] clause = true →
    CoversUnder σ st a u → Holds σ.toRelSetting (frameOf σ st (evalAll σ u st) a.entry a.store a.history) clause
  headers : ∀ b q clause, prog[fn]? = some b → pr fn j q = true → q.toObligation b j st = none →
    q.toValues (heads fn) b j st = some clause →
    Holds σ.toRelSetting (frameOf σ st (evalAll σ u st) a.entry a.store a.history) clause →
      ∀ v, KeyVals val v → q.holds tc v m.store f.act = true

variable {tc : TypeCells T} {prog : OwnProgram T} {derives : State σ → Obligation → Bool}
  {heads : Nat → Nat → Option String} {pr : Nat → Nat → Query T → Bool}
  {atNode : Nat → Nat → Option (State σ)} {node : P → Option (Nat × Nat)}

/-- Use the supplied cover in either branch of the state's decision. -/
theorem AnswerLaws.answer {m : Machine P} {f : Frame P} {fn j : Nat} {st : State σ}
    {a : ArrivalAt σ} {u : SValuation} {val : Valuation}
    (laws : AnswerLaws tc prog derives heads pr m f fn j st a u val)
    (state : atNode fn j = some st) (cover : CoversUnder σ st a u)
    {q : Query T} (yes : pr fn j q = true) (derived : prOfStates derives heads prog atNode fn j q = true) :
    ∀ v, KeyVals val v → q.holds tc v m.store f.act = true := by
  obtain ⟨b, hb, branch⟩ := prOfStates_yes state derived
  rcases branch with ⟨o, ho, hd⟩ | ⟨ho, clause, hq, hd⟩
  · exact laws.agree b q o hb yes ho
      (laws.sound b q o hb yes ho hd (ArrivalAt.modelsUnder_of_coversUnder cover))
  · exact laws.headers b q clause hb yes ho hq (laws.values b q clause hb yes ho hq hd cover)

/-- A successful alignment reads exactly the mapped node's state. -/
theorem alignedState [BEq P] [PointReading P] {r : ArrivalReading σ P}
    {m : Machine P} {s : StrandId} {f : Frame P} {prior : List (Machine P)}
    {i j : Nat} {st : State σ} {a : ArrivalAt σ}
    (point : node f.point = some (i, j))
    (aligned : r.aligned node atNode m s f prior = some (i, j, st, a)) :
    atNode i j = some st := by
  cases hs : atNode i j with
  | none => simp [ArrivalReading.aligned, point, hs] at aligned
  | some other =>
    cases hw : (arrivalRecords r.joinOf r.preds r.opens (fromStart (m :: prior)))[prior.length]? with
    | none => simp [ArrivalReading.aligned, point, hw] at aligned
    | some w =>
      cases hr : r.readAt w s f m with
      | none => simp [ArrivalReading.aligned, point, hw, hr] at aligned
      | some arrival =>
        simp [ArrivalReading.aligned, point, hs, hw, hr] at aligned
        exact congrArg some aligned.1

variable [DecidableEq T]

/-- The records and semantic evidence are required even where the
filter answers no to every question. The row supplies apart answers. -/
theorem answersAt {C : Type} [Code C P] [BEq P] [PointReading P] {c : C} {env : Env}
    {m : Machine P} {val : Machine P → Frame P → Valuation}
    (r : ArrivalReading σ P) (prior : List (Machine P))
    (origin : ∀ i j (q : Query T), q.isApart = false → pr i j q = true → prOfStates derives heads prog atNode i j q = true)
    (frames : ∀ s y f i j, RunningFrame c env m s y f → node f.point = some (i, j) →
      (atNode i j).isSome = true → ∃ st a u, r.aligned node atNode m s f prior = some (i, j, st, a) ∧
        CoversUnder σ st a u ∧ AnswerLaws tc prog derives heads pr m f i j st a u (val m f)) :
    StateAnswersAt c env tc pr node val m := by
  intro s y f i j run point
  intro v keys q ordinary yes
  have positive := origin i j q ordinary yes
  have present : (atNode i j).isSome = true := by
    cases h : atNode i j with
    | some => rfl
    | none => simp [prOfStates, h] at positive
  obtain ⟨st, a, u, aligned, cover, laws⟩ := frames s y f i j run point present
  have state := alignedState point aligned
  exact laws.answer state cover yes positive v keys

/-- At a turn before any permission has been taken, including the launch
itself, use just this execution's covers and the reader's static node map. -/
theorem startedAnswers {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
    {val : Machine SourcePt → Frame SourcePt → Valuation}
    (ex : Execution (R.started src start received) env (m :: prior)) (ordered : NoneTaken m)
    (same : ∀ p i j, node p = some (i, j) → atNode i j = R.stateAt src (SPt.of p))
    (origin : ∀ i j (q : Query T), q.isApart = false → pr i j q = true →
      prOfStates (R.derives src) heads prog atNode i j q = true)
    (frames : NoneTaken m → ∀ s y f i j, RunningFrame (R.started src start received) env m s y f →
      node f.point = some (i, j) → (R.stateAt src (SPt.of f.point)).isSome = true → ∃ st u, R.stateAt src (SPt.of f.point) = some st ∧
        CoversUnder (R.setting src) st (R.reading src m prior s f) u ∧
        AnswerLaws tc prog (R.derives src) heads pr m f i j st (R.reading src m prior s f) u (val m f)) :
    StateAnswersAt (R.started src start received) env tc pr node val m := by
  apply answersAt (reading R src) prior origin
  intro s y f i j run point present
  rw [same _ _ _ point] at present
  obtain ⟨st, u, state, cover, laws⟩ := frames ordered s y f i j run point present
  exact ⟨st, _, u, alignedAt ex run point (same _ _ _ point) state, cover, laws⟩

end Kernel.ArrivalValues
