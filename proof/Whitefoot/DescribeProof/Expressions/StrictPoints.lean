module

public import Whitefoot.DescribeProof.Expressions.RunStrict
public import Whitefoot.DescribeProof.HeldReferences.Returns

/-! # Strict range elements at a frame's point (#2272)

Every known version of a reference variable keeps the elements of its
range strictly below the base. Follow this along the trace of one
activation. Its entry supplies the evidence for the arguments, and a
join or loop header takes it from the input that arrived.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Extend StateProof.Growing HeldReferences ReferentVersions

section
variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {g : SourceFn} {ms : List (Machine SourcePt)}
  {p q : SPt} {a b : ArrivalAt (R.setting src)} {prior after : SValuation → Prop}

/-- One symbolic step carries strict bindings to the state at its end. -/
theorem strict_step (h : StaticPremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src)
    (step : SymStep (R.symbolic src) (R.derives src) p a prior q b after)
    (plain : ∀ S, R.stateAt src p = some S → OperandsAt S a prior)
    (was : ∀ S, R.stateAt src p = some S → StrictAt S a prior) :
    ∀ T, R.stateAt src q = some T → StrictAt T b after := by
  intro T state v from_ covers
  have laws := know.laws
  have wf : ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → st.WellFormed = true := know.states
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  obtain ⟨back, _⟩ := FormsProof.formed_into know.formed state
  obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts know.formed state
  subst eq
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn).2
    exact ((was st at_).incoming h (q := q) (.step into) at_ (plain st at_) taken).measured laws
      (wellFormed_iff.mp grown) v from_ covers
  | join _ j fork inputs i _ acts st _ a' _ out into input at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join _ j fs sts))) = true := joined
      replace joined : joinFormed j fs sts = true :=
        (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 joined).1).1
      rw [Option.some.injEq] at made
      subst made
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        have one := List.all_eq_true.1 each y hy
        change ((stateAt (R.symbolic src) (R.derives src) y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [h0] at one
        exact (Identities.acts_ok laws y.2 s0 (wf _ _ h0) one).2
      obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
      replace eq : (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      obtain ⟨u, hu, prev, rfl⟩ := from_
      have acted := (was st at_).incoming h (q := q) (.join j fork inputs i into input) at_ (plain st at_) taken
      exact (acted u hu prev).atJoin laws joined wfs place covers.2.2.1
  | headerEnter _ _ acts info st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, _, describes⟩, _⟩ := formedIn
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) ok).2
    have acted := (was st at_).incoming h (q := q) (.headerEnter info into) at_ (plain st at_) taken
    obtain ⟨u, hu, cover, keeps, summary, _⟩ := from_
    exact (acted u hu cover).atHeader laws (R.derives src) (ClauseReads.Arrived.self grown info) formedH own
      (List.all_eq_true.1 describes _ List.mem_cons_self) (.inl rfl) cover keeps summary.1
  | headerNext _ _ e acts eacts info st est _ _ _ out into next entering at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, kept, describes⟩, stay⟩ := formedIn
    have mem := among p acts st next at_
    have entered := (Identities.acts_ok laws eacts est (wf _ _ entering) ok).2
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) (back _ _ next st at_)).2
    have same := List.all_eq_true.1 kept _ mem
    have acted := (was st at_).incoming h (q := q) (.headerNext e eacts info into next) at_ (plain st at_) taken
    obtain ⟨u, hu, cover, keeps, summary, _⟩ := from_
    exact (acted u hu cover).atHeader laws (R.derives src)
      (ClauseReads.Arrived.next laws entered grown formedH mem same stay) formedH own
      (List.all_eq_true.1 describes _ (List.mem_cons_of_mem _ mem)) (.inr same) cover keeps summary.1
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, prev, kept⟩ := from_
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn.1.1).2
    obtain ⟨quiet, well⟩ := FormsProof.invariant_quiet laws (R.derives src) _ inv site grown
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    have acted := (was st at_).incoming h (q := q) (.invariant inv site into) at_ (plain st at_) taken
    exact (acted u hu prev).quiet (wellFormed_iff.mp grown) more.wf (quiet.trans more.quiet) kept

/-- The run of one activation keeps its bindings strict. The point's
function identifies the source whose generated transfers are followed. -/
theorem strict_runs (h : StaticPremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (hg : g ∈ (R.source src).fns)
    (enters : EntersLed R src ms) (s : StrandId) (act : ActId) :
    RunKeeps R src s act ms (fun p S v _ => p.fn = g.name → StrictBindings S v) := by
  have laws := know.laws
  constructor
  · intro p sig a into arrival begins S state v _ cover _
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
    rw [into] at made
    simp only [transferRule, Option.some.injEq] at made
    subst made
    subst eq
    exact StrictBindings.at_entry laws arrival (enters s act p sig a into arrival begins) cover
  · intro p q a b before after trace step _ was T state v hv cv name
    have same := (ReferencesSelect.step_fn know.reads step).trans name
    exact strict_step h know step
      (ReferentVersions.run_operands h hg (traced_run trace) same)
      (fun S at_ u hu cu => was S at_ u hu cu same) T state v hv cv
  · intro p q a b a1 a2 before args after trace back ended was T state v hv cv name
    have same := (ReferencesSelect.return_fn know.reads back).trans name
    have plain := ReferentVersions.run_operands h hg (traced_run trace) same
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
    obtain ⟨_, _, formed⟩ := FormsProof.formed_nexts know.formed state
    subst eq
    cases back with
    | mk _ _ pre post info S _ _ _ _ _ _ _ params result view into at_ taken returned entry _ _ rest =>
      rw [into] at made formed
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
      subst made
      obtain ⟨⟨ok, call⟩, last⟩ := formed
      have wf := know.states p S at_
      have grown := (Identities.acts_ok laws pre S wf ok).2
      have called := ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 _ info grown call).2
      have well := (Identities.acts_ok laws post _ called last).2
      have edge := (call_transfer h.accepts know.reads into at_).1
      have ready := plain S at_
      have first : StrictAt (S.applyAll pre) a1 args :=
        StrictAt.transfer (p := p) (fun u hu cu => was S at_ u hu cu same) h (wellFormed_iff.mp wf) ready edge taken
      have begins : StrictAt (callContinuation (R.setting src) (S.applyAll pre) info) a2
          (FromCall (S.applyAll pre) info a1 a2 result.held args) := by
        intro u hu _
        obtain ⟨x, hx, cx, keeps⟩ := hu.1
        exact (first x hx cx).returned laws (wellFormed_iff.mp grown) call keeps
      have operands : OperandsAt (callContinuation (R.setting src) (S.applyAll pre) info) a2
          (FromCall (S.applyAll pre) info a1 a2 result.held args) := by
        intro u hu took place _
        obtain ⟨x, hx, cx, keeps⟩ := hu.1
        have cut := (returned x hx cx).1.1
        have old := (ReferentVersions.transfer_operands h hg same edge taken ready x hx cx.1 cx.2.1 cx.2.2.1).1
        exact (old.returned laws (wellFormed_iff.mp grown) call keeps
          (took.trans (cut.2.2.1.trans cx.1.symm)) (place.trans (cut.2.1.trans cx.2.1.symm))).restart
      exact (begins.transfer (p := p) h (wellFormed_iff.mp called) operands
        (HeldReferences.continuation_listed into at_) rest).measured laws (wellFormed_iff.mp well) v hv cv
  · intro p a b inputs trace settled valid took read was S state v hv cv name
    exact was S state v hv (settled_from know trace settled valid took read.read state cv).1 name

end

section
variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- The evaluating frame stands at the end of such a run. The entry of
its activation is described by the ways kept so far. -/
theorem OperandPremises.strict_point (given : OperandPremises env start received m prior s f K fn rd q written) :
    StrictPoint R src m prior s f := by
  obtain ⟨_, _, prem⟩ := given.premises
  have know := FormalsApart.runsKnown given.covered given.formed prem
  have hg : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.fn_
  intro S inputs state stands v hv cv
  exact standing_keeps (strict_runs prem know hg given.ways.enters s f.readAct) stands S state v hv cv
    (RootTypes.named_fn given.fn_).symm

end

#print axioms OperandPremises.strict_point

end Kernel.DescribeProof
