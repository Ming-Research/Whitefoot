module

public import Whitefoot.DescribeProof.Forms.EdgeRoots
public import Whitefoot.DescribeProof.HeldReferences.HeaderRoots

/-!
# What an incoming edge supplies to a point

Selection holds without a typing premise. Under the additional premise
P, the same induction carries referent types. Both use the valuation
of the input taken, including when taking a loop back edge.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {P : Prop}

def AtPoint (P : Prop) (S : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  (∃ A, Alive σ S v a A) ∧ (P → TypedAt S v a)

theorem AtPoint.lasts {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (h : AtPoint P S v a) : Lasts σ S v a [] := by
  obtain ⟨A, al⟩ := h.1
  exact ⟨A, al, fun _ mem => nomatch mem⟩

theorem AtPoint.quiet {S T : State σ} (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (quiet : Quiet S T) {v w : SValuation} (keeps : KeepsInputs S v w) {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T a w)
    (h : AtPoint P S v a) : AtPoint P T w a := by
  obtain ⟨A, al, _⟩ := lasts_quiet wf well quiet keeps cover after h.lasts
  exact ⟨⟨A, al⟩, fun hp => typed_quiet_state wf well quiet keeps (h.2 hp)⟩

variable {R : Reader} {src : SourceProgram}

/-- A call continuation may supply a result name. Its target is unknown,
so the typing clause for temporaries starts vacuously in that case. -/
theorem Ordinary.transfer_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (step : P → TypesStep R src) {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S acts a b prior out)
    (start : ∀ v, prior v → CoversUnder (R.setting src) S a v → AtPoint P S v a) :
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll acts) b w → AtPoint P (S.applyAll acts) w b := by
  obtain ⟨made, kept, unknown, init⟩ := Ordinary.transfer_kept know accepts plain mem
  have each : ∀ pre act post, acts = pre ++ act :: post →
      StepAt (fun T u c xs => P → TypedWith T u c xs) (S.applyAll pre) act := by
    intro pre act post eq xs well formed coded ok c d v w cover lasts was from_ after hp
    subst acts
    exact step hp p S pre act post mem xs well formed coded ok c d v w cover lasts (was hp) from_ after
  have begin_ : ∀ v, prior v → CoversUnder (R.setting src) S a v →
      Lasts (R.setting src) S v a made ∧ (P → TypedWith S v a made) := by
    intro v hv cv
    obtain ⟨⟨A, al⟩, typed⟩ := start v hv cv
    refine ⟨init v a A al, fun hp => ⟨typed hp, ?_⟩⟩
    intro x hx _ _ _ _ _ _ known
    rw [unknown x hx] at known
    cases known
  intro w hw cw
  obtain ⟨⟨A, al, _⟩, typed⟩ := acts_with know.laws (fun T u c xs => P → TypedWith T u c xs)
    taken wf kept each begin_ w hw cw
  exact ⟨⟨A, al⟩, fun hp => (typed hp).1⟩

theorem Ordinary.incoming_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (step : P → TypesStep R src) {p q : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (into : Formed.TransfersInto (R.symbolic src) p acts q) (state : R.stateAt src p = some S)
    {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S acts a b prior out)
    (start : HoldsInState R src (AtPoint P) p a prior) :
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll acts) b w → AtPoint P (S.applyAll acts) w b := by
  rcases Formed.enters_transfer (R.derives src) into with ⟨_, rfl⟩ | mem
  · cases taken
    exact start S state
  change (p, R.stateAt src p, acts) ∈ _ at mem
  rw [state] at mem
  exact Ordinary.transfer_points know accepts plain step mem (know.states p S state) taken (start S state)

theorem entry_points {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src) (enters : EntersLed R src (m :: prior))
    {s : StrandId} {act : ActId} {p : SPt} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrival : EntryArrival (R.setting src) sig a)
    (begins : R.BeginsAt src s act (m :: prior) p a) :
    HoldsInState R src (AtPoint P) p a (fun _ => True) := by
  intro S state v hv cover
<<<<<<< 6c9d83c1c266a7e79d2bc069bc311f24b2409bf9
  obtain ⟨A, al, _⟩ := entry_holds h free ex know ways into arrival begins S state v hv cover
=======
  obtain ⟨A, al, _⟩ := entry_holds h free noTail ex know enters into arrival begins S state v hv cover
>>>>>>> de7dcff8b2
  exact ⟨⟨A, al⟩, fun _ => typed_entry_holds know into arrival S state v hv cover⟩

theorem settled_points (know : FormalsApart.RunsKnown R src)
    {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f)
    (was : HoldsInState R src (AtPoint P) p a inputs) : HoldsInState R src (AtPoint P) p b inputs := by
  intro S state v hv cover
  obtain ⟨A, al, _⟩ := lasts_settled know trace settled valid took read
    (fun T h u hu cv => (was T h u hu cv).lasts) S state v hv cover
  exact ⟨⟨A, al⟩, fun hp => typed_settled know trace settled valid took read
    (fun T h u hu cv => (was T h u hu cv).1) (fun T h u hu cv => (was T h u hu cv).2 hp) S state v hv cover⟩

end Kernel.DescribeProof.HeldReferences
