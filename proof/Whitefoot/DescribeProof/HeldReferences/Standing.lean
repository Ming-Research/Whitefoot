module

public import Whitefoot.DescribeProof.HeldReferences.Steps

/-!
# References at a standing point

An activation keeps its entry store. Thus the separation of incoming
references applies along the entire trace, even when an earlier machine
was the one that supplied them. The two conclusions at the point use
the same run induction.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {env : Env} {start : EntryStart} {received : start.Formed} {P : Prop}

/-- The remaining point obligation at a call, with its actual argument
evaluation and the machine in which it returned. -/
def ReturnPoints (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (P : Prop) : Prop :=
  ∀ s act p q (a b a1 a2 : ArrivalAt (R.setting src)) before args after,
    R.Traced src s act ms p a before →
    SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
    R.CallEnded src s act ms p q a a1 args a2 →
    HoldsInState R src (AtPoint P) p a before → HoldsInState R src (AtPoint P) q b after

def AtActivation {σ : StateSetting} (act : ActId) (P : Prop) (S : State σ) (v : SValuation)
    (a : ArrivalAt σ) : Prop :=
  EntryRecords.OutsideRefs a.entry act ∧ AtPoint P S v a

theorem Ordinary.run_points {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src) (enters : EntersLed R src (m :: prior))
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (types : P → TypesStep R src)
    (returns : ReturnPoints R src (m :: prior) P) (s : StrandId) (act : ActId) :
    RunKeeps R src s act (m :: prior) (fun _ => AtActivation act P) := by
  constructor
  · intro p sig a into arrival begins S state v hv cv
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
    exact ⟨(begins_outside h free ex begins).2,
      entry_points h free ex know ways into arrival begins S state v hv cv⟩
=======
    exact ⟨(begins_outside h free noTail ex begins).2,
      entry_points h free noTail ex know enters into arrival begins S state v hv cv⟩
>>>>>>> de7dcff8b2
  · intro p q a b before after trace step _ ih S state v hv cv
    obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a before (traced_run trace)
    have outside := (ih T at_ u hu cu).1
    have same := (step_entry step ⟨v, hv⟩).2
    exact ⟨by rw [same]; exact outside,
      Ordinary.step_points know h.accepts plain types step (FormalsApart.traced_apart know trace outside)
        (fun st hs x hx cx => (ih st hs x hx cx).2) S state v hv cv⟩
  · intro p q a b a1 a2 before args after trace back ended ih S state v hv cv
    obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a before (traced_run trace)
    have same := (return_entry back ⟨v, hv⟩).2
    exact ⟨by rw [same]; exact (ih T at_ u hu cu).1,
      returns s act p q a b a1 a2 before args after trace back ended
        (fun st hs x hx cx => (ih st hs x hx cx).2) S state v hv cv⟩
  · intro p a b inputs trace settled valid took read ih S state v hv cv
    obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a inputs (traced_run trace)
    exact ⟨by rw [settled.1]; exact (ih T at_ u hu cu).1,
      settled_points know trace settled valid took read.read (fun st hs x hx cx => (ih st hs x hx cx).2)
        S state v hv cv⟩

<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem standing_points {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
=======
theorem Ordinary.standing_points {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
>>>>>>> de7dcff8b2
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (know : FormalsApart.RunsKnown R src) (ways : KeepsWays R src env start m prior)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (types : P → TypesStep R src)
    (returns : ReturnPoints R src (m :: prior) P)
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (standing : R.Standing src m prior s act p a inputs) : HoldsInState R src (AtPoint P) p a inputs := by
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  have keeps := run_points h free so.execution
    know ways plain types returns s act
=======
  have keeps := Ordinary.run_points h free (EntryRows.noTransfer_before (h.lands free so.execution) covered so) so.execution
    know ways.enters plain types returns s act
>>>>>>> de7dcff8b2
  exact fun S state v hv cv => (standing_keeps_state keeps standing S state v hv cv).2

/-- Selection uses the run without asking for the type of any written
value. The continuation case recovers its origin from the same point. -/
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
theorem edge_selection {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
=======
theorem Ordinary.edge_selection {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
>>>>>>> de7dcff8b2
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (know : FormalsApart.RunsKnown R src) (ways : KeepsWays R src env start m prior)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (returns : ReturnPoints R src (m :: prior) False) :
    SelectsReferencesOnEdge R src env start m prior := by
  apply Ordinary.selects_on_edge so.execution know h.accepts plain h.validity
  intro s f inputs standing S state v hv cv
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  exact (standing_points h free so know ways plain (fun no => False.elim no)
=======
  exact (Ordinary.standing_points h covered free so know ways plain (fun no => False.elim no)
>>>>>>> de7dcff8b2
    returns standing S state v hv cv).1

end Kernel.DescribeProof.HeldReferences
