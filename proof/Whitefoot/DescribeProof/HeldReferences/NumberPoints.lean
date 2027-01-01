module

public import Whitefoot.DescribeProof.HeldReferences.NumberHeaders
public import Whitefoot.DescribeProof.HeldReferences.NumberTypedSteps
public import Whitefoot.DescribeProof.HeldReferences.NumberArguments
public import Whitefoot.DescribeProof.HeldReferences.NumberEntry

/-! # Selection and type at the end of an edge -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads JoinStages JoinCovered

variable {σ : StateSetting} {P : Prop}

theorem number_acts (laws : StateLaws σ) (P : State σ → SValuation → ArrivalAt σ → List String → Prop)
    {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out) {made : List String}
    (wf : S.WellFormed = true) (kept : NumberList S made acts)
    (each : ∀ pre act post, acts = pre ++ act :: post → NumberStepAt P (S.applyAll pre) act)
    (start : ∀ v, prior v → CoversUnder σ S a v → NumberLasts S v a made ∧ P S v a made) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w →
      NumberLasts (S.applyAll acts) w b (madeAfter S made acts) ∧ P (S.applyAll acts) w b (madeAfter S made acts) := by
  intro w hw cw
  obtain ⟨⟨A, al, follows, _⟩, result⟩ := numbers_carry laws P taken wf kept
    (fun _ act _ _ => number_act laws act) each (fun _ _ _ => False) (by
      intro v hv cv
      obtain ⟨⟨A, al, tracked⟩, prop⟩ := start v hv cv
      exact ⟨⟨A, al, tracked, fun _ _ no => no.elim⟩, prop⟩) w hw cw
  exact ⟨⟨A, al, follows⟩, result⟩

theorem numbers_unchanged {S T : State σ} (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (quiet : Quiet S T) {v w : SValuation} (keeps : KeepsInputs S v w) {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T a w)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) : AliveNumbers T w a A := by
  have took := after.1.trans cover.1.symm
  have place := after.2.1.trans cover.2.1.symm
  exact aliveWith_same wf well quiet.adds.nodes quiet.roots quiet.formal? keeps took place cover al
    (fun _ => Inactive.either) (fun _ has was =>
      was.same (a := a) wf well quiet.adds.nodes quiet.roots quiet.formal? keeps took place has)

theorem NumberPoint.quiet {S T : State σ} (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (quiet : Quiet S T) {v w : SValuation} (keeps : KeepsInputs S v w) {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T a w)
    (h : NumberPoint P S v a) : NumberPoint P T w a := by
  obtain ⟨A, al⟩ := h.1
  exact ⟨⟨A, numbers_unchanged wf well quiet keeps cover after al⟩, fun hp =>
    typed_quiet_state wf well quiet keeps (h.2 hp)⟩

namespace WithNumbers

theorem lasts_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    {i : Nat} {S : State σ} (input : inputs[i]? = some S)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    {a : ArrivalAt σ} {v : SValuation} {made : List String}
    (cover : CoversUnder σ S a v) (was : NumberLasts S v a made)
    (after : CoversUnder σ (join σ j fork inputs).readMeasures
      { a with took := fun z => if z == j then some i else a.took z } (v.atJoin S a j i)) :
    NumberLasts (join σ j fork inputs).readMeasures (v.atJoin S a j i)
      { a with took := fun z => if z == j then some i else a.took z } [] := by
  have fresh := join_fresh_input formed input
  obtain ⟨_, _, take, _⟩ :=
    FormsProof.join_taken laws formed wfs input (by rw [after.1]; simp) after.2.2.1
  have quiet := join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (wellFormed_iff.1 take.jwf)
  have kept : Kept (joinWhole σ j fork inputs) (join σ j fork inputs) :=
    foldl_kept (Parts.verParts_kept fork (joinRemaining σ inputs)) _ _
  have whole := FormsProof.covers_of_kept take.jwf quiet.2.wellFormed quiet.1.adds.extends kept
    (FormsProof.covers_down laws quiet.2.wellFormed after)
  obtain ⟨A, al, _⟩ := was
  have more := readMeasures_more laws quiet.2
  exact ⟨A, numbers_unchanged take.jwf more.wf.wellFormed (quiet.1.trans more.quiet) (fun _ _ => rfl) whole after
    (aliveNumbers_join take fresh common cover al), by simp⟩

variable {R : Reader} {src : SourceProgram}

/-- A call continuation may supply a result name. Its target is unknown,
so the typing clause for temporaries starts vacuously in that case. -/
theorem transfer_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (step : P → TypesStep R src) {p : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S acts a b prior out)
    (start : ∀ v, prior v → CoversUnder (R.setting src) S a v → NumberPoint P S v a) :
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll acts) b w → NumberPoint P (S.applyAll acts) w b := by
  obtain ⟨made, kept, unknown, init⟩ := number_transfer know accepts plain mem
  have each : ∀ pre act post, acts = pre ++ act :: post →
      NumberStepAt (fun T u c xs => P → TypedWith T u c xs) (S.applyAll pre) act := by
    intro pre act post eq xs well formed coded ok c d v w cover lasts was from_ after hp
    subst acts
    exact step hp p S pre act post mem xs well formed coded ok c d v w cover lasts (was hp) from_ after
  have begin_ : ∀ v, prior v → CoversUnder (R.setting src) S a v →
      NumberLasts S v a made ∧ (P → TypedWith S v a made) := by
    intro v hv cv
    obtain ⟨⟨A, al⟩, typed⟩ := start v hv cv
    refine ⟨init v a A al, fun hp => ⟨typed hp, ?_⟩⟩
    intro x hx _ _ _ _ _ _ known
    rw [unknown x hx] at known
    cases known
  intro w hw cw
  obtain ⟨⟨A, al, _⟩, typed⟩ := number_acts know.laws (fun T u c xs => P → TypedWith T u c xs)
    taken wf kept each begin_ w hw cw
  exact ⟨⟨A, al⟩, fun hp => (typed hp).1⟩

theorem incoming_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (step : P → TypesStep R src) {p q : SPt} {S : State (R.setting src)} {acts : List (Act (R.setting src))}
    (into : Formed.TransfersInto (R.symbolic src) p acts q) (state : R.stateAt src p = some S)
    {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S acts a b prior out)
    (start : HoldsInState R src (NumberPoint P) p a prior) :
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll acts) b w → NumberPoint P (S.applyAll acts) w b := by
  rcases Formed.enters_transfer (R.derives src) into with ⟨_, rfl⟩ | mem
  · cases taken
    exact start S state
  change (p, R.stateAt src p, acts) ∈ _ at mem
  rw [state] at mem
  exact transfer_points know accepts plain step mem (know.states p S state) taken (start S state)

theorem entry_points {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src)
    {s : StrandId} {act : ActId} {p : SPt} {sig : EntrySig (R.setting src)} {a : ArrivalAt (R.setting src)}
    (into : SymCode.into (R.symbolic src) p = .entry sig) (arrival : EntryArrival (R.setting src) sig a)
    (begins : R.BeginsAt src s act (m :: prior) p a) :
    HoldsInState R src (NumberPoint P) p a (fun _ => True) := by
  intro S state v hv cover
  obtain ⟨A, al, _⟩ := numberEntry_holds h free ex know into arrival begins S state v hv cover
  exact ⟨⟨A, al⟩, fun _ => typed_entry_holds know into arrival S state v hv cover⟩

theorem step_points {P : Prop} (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (types : P → TypesStep R src)
    {p q : SPt} {a b : ArrivalAt (R.setting src)} {prior after : SValuation → Prop}
    (step : SymStep (R.symbolic src) (R.derives src) p a prior q b after)
    (apart : ∀ st, R.stateAt src p = some st → FormalsApart.Separate st a)
    (start : HoldsInState R src (NumberPoint P) p a prior) : HoldsInState R src (NumberPoint P) q b after := by
  intro T state w from_ covers
  have laws := know.laws
  have formed := know.formed
  have wf : ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → st.WellFormed = true := know.states
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made formed.1 state)
  obtain ⟨back, _⟩ := FormsProof.formed_into formed state
  obtain ⟨nexts, among, formedIn⟩ := FormsProof.formed_nexts formed state
  subst eq
  cases step with
  | step _ _ acts st _ _ _ _ into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at formedIn
    subst made
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn).2
    have more := readMeasures_more laws (wellFormed_iff.1 grown)
    have before := FormsProof.covers_down laws grown covers
    exact NumberPoint.quiet grown more.wf.wellFormed more.quiet (fun _ _ => rfl) before covers
      (incoming_points know accepts plain types (q := q) (.step into) at_ taken start w from_ before)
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
      obtain ⟨joined, same⟩ := Bool.and_eq_true_iff.1 joined
      replace joined : joinFormed j fs sts = true := (Bool.and_eq_true_iff.1 joined).1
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
      have old := incoming_points know accepts plain types (q := q) (.join j fork inputs i into input) at_ taken start u hu prev
      have roots : ∀ r ver, (r, ver) ∈ (st.applyAll acts).roots →
          ∀ t ∈ liveInputs (R.setting src) sts, (t.2.rootVer r).isSome = true := by
        intro r ver mem t live
        have each := List.all_eq_true.1 same
        have here := (Bool.and_eq_true_iff.1 (each _ (List.mem_of_getElem? place))).2
        obtain ⟨x, at_⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 here (r, ver) mem)
        exact List.all_eq_true.1 (Bool.and_eq_true_iff.1
          (each _ (List.mem_of_getElem? (JoinStages.mem_liveInputs live)))).1 (r, x) (mem_of_lookup _ at_)
      obtain ⟨A, al, _⟩ := lasts_join laws joined wfs place roots prev (made := []) (by obtain ⟨A, al⟩ := old.1; exact ⟨A, al, by simp⟩) covers
      exact ⟨⟨A, al⟩, fun hp => typed_join laws joined wfs place (old.2 hp) covers⟩
  | headerEnter _ _ acts info st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, _, describes⟩, stay⟩ := formedIn
    have some_ : ∃ u, out u := by
      obtain ⟨u, hu, _⟩ := from_
      exact ⟨u, hu⟩
    have sep := (FormalsApart.acts_apart laws taken (wf _ _ at_) ok some_).2 (apart st at_)
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) ok).2
    exact entering_header laws (R.derives src) grown formedH own (List.all_eq_true.1 describes _ List.mem_cons_self)
      stay sep (incoming_points know accepts plain types (q := q) (.headerEnter info into) at_ taken start) from_ covers
  | headerNext _ _ e acts eacts info st est _ _ _ out into next entering at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨⟨⟨ok, formedH⟩, _⟩, ⟨_, own, kept, describes⟩, stay⟩ := formedIn
    have mem := among p acts st next at_
    have some_ : ∃ u, out u := by
      obtain ⟨u, hu, _⟩ := from_
      exact ⟨u, hu⟩
    have good := back _ _ next st at_
    have sep := (FormalsApart.acts_apart laws taken (wf _ _ at_) good some_).2 (apart st at_)
    have origin := (point_entry know e est entering).acts laws ok
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) good).2
    exact returning_header laws (R.derives src) origin grown formedH own mem (List.all_eq_true.1 kept _ mem)
      (List.all_eq_true.1 describes _ (List.mem_cons_of_mem _ mem)) stay
      sep (incoming_points know accepts plain types (q := q) (.headerNext e eacts info into next) at_ taken start) from_ covers
  | invariant _ _ acts inv site st _ _ _ out into at_ taken =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    obtain ⟨u, hu, prev, kept⟩ := from_
    have grown := (Identities.acts_ok laws acts st (wf _ _ at_) formedIn.1.1).2
    obtain ⟨quiet, well⟩ := FormsProof.invariant_quiet laws (R.derives src) _ inv site grown
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    exact NumberPoint.quiet grown more.wf.wellFormed (quiet.trans more.quiet) kept prev covers
      (incoming_points know accepts plain types (q := q) (.invariant inv site into) at_ taken start u hu prev)

def ReturnPoints (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (P : Prop) : Prop :=
  ∀ s act p q (a b a1 a2 : ArrivalAt (R.setting src)) before args after,
    R.Traced src s act ms p a before →
    SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 q b after →
    R.CallEnded src s act ms p q a a1 args a2 →
    HoldsInState R src (NumberPoint P) p a before → HoldsInState R src (NumberPoint P) q b after


variable {m : Machine SourcePt} {prior : List (Machine SourcePt)} {env : Env} {start : EntryStart}

theorem survives_typed {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (kept : NumberSurvives P S v a b) (cover : CoversUnder σ S a v) (al : AliveNumbers S v a A) (place : b.place = a.place)
    (prior : ValidBefore S a b) (hp : P) : TypedAt S v b := by
  intro r ver p g t ty mem at_ valid content typed ref known
  rw [place] at at_
  cases own : referentBinding r with
  | some x =>
    rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have before := prior.known cover al mem own at_ content typed ref known valid
    exact (kept r ver p g t ty mem at_ before valid content typed ref known).2.1 hp

/-- Restore the caller's references before any continuation act runs. -/
theorem continuation_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src) (types : P → TypesStep R src)
    (keep : NumberReturns R src (m :: prior)) (sources : ArgumentsHeld R src (m :: prior))
    (validity : ReturningValidity R src (m :: prior)) (resume : ReturningEmptyTags R src (m :: prior))
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (trace : R.Traced src s act (m :: prior) p a inputs)
    (ended : R.CallEnded src s act (m :: prior) p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (at_ : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a a1 inputs args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
      CallReturned (R.setting src) (S.applyAll pre) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (S.applyAll pre) info v params)
    (entry : ResultEntry (R.setting src) info result)
    (ih : HoldsInState R src (NumberPoint P) p a inputs) :
    ∀ u, FromCall (S.applyAll pre) info a1 a2 result.held args u →
      CoversUnder (R.setting src) (callContinuation (R.setting src) (S.applyAll pre) info) a2 u →
      NumberPoint P (callContinuation (R.setting src) (S.applyAll pre) info) u a2 := by
  have laws := know.laws
  have wf := know.states p S at_
  obtain ⟨_, ok, call⟩ := call_transfer accepts know.reads into at_
  have grown := (Identities.acts_ok laws pre S wf ok).2
  intro u hu cu
  obtain ⟨v, hv, cv, keeps⟩ := hu.1
  have startAt := transfer_points know accepts plain types (call_transfer accepts know.reads into at_).1 wf taken
    (ih S at_) v hv cv
  have binding : ∀ r, referentBinding r = none → a1.place r = some (Place.binding act r) :=
    fun _ own => call_binding know.reads ended into taken ⟨v, hv, cv⟩ own
  obtain ⟨callBack, given⟩ := returned v hv cv
  obtain ⟨A, al, written⟩ := number_call_written know accepts plain into at_ taken (fun _ act _ _ => number_act laws act) (fun u hu cu => (ih S at_ u hu cu).1) hv cv
    callBack (sources s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv)
  have kept := numbers_survive keep trace ended into at_ taken returned hv cv binding al written startAt.2
  have valid := validity s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv
  refine ⟨?_, fun hp => typed_call laws grown call keeps (survives_typed kept cv al callBack.1.2.1 valid hp)⟩
  have empty := resume s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken
    params result view v u A hv callBack given entry cv al keeps hu cu
  have restored := restore_numbers (b := a2) grown cv al callBack.1.1 callBack.1.2.1 valid kept empty
    (fun r x z g root formal own place before still content => by
      obtain rfl := Option.some.inj (place.symm.trans (binding r own))
      exact (keep s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken params result view returned
        v A hv cv al written r x g root place ((ordinary_held cv root formal place).1.trans content)
        before still content).2)
  exact ⟨_, aliveNumbers_call laws grown call keeps (cu.1.trans (callBack.1.2.2.1.trans cv.1.symm))
    (cu.2.1.trans (callBack.1.2.1.trans cv.2.1.symm)) restored⟩

theorem return_points {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (keep : NumberReturns R src (m :: prior)) (sources : ArgumentsHeld R src (m :: prior))
    (plain : R.NoEntrySelections src) (types : P → TypesStep R src)
    (validity : ReturningValidity R src (m :: prior)) : ReturnPoints R src (m :: prior) P := by
  have know := FormalsApart.runsKnown covered formed h.static
  have accepts := h.accepts
  have resume := returning_empty_tags h covered formed free ex
  intro s act p q a b a1 a2 inputs args out trace back ended ih T state w hw cw
  have laws := know.laws
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  have formed := FormalsApart.formed_nexts know.formed state
  subst eq
  cases back with
  | mk _ _ pre post info S _ _ _ _ _ _ _ params result view into at_ taken returned entry _ _ rest =>
    rw [into] at made formed
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    subst made
    obtain ⟨⟨ok, call⟩, after⟩ := formed
    have wf := know.states p S at_
    have grown := (Identities.acts_ok laws pre S wf ok).2
    have called := ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 _ info grown call).2
    have well := (Identities.acts_ok laws post _ called after).2
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    have before := FormsProof.covers_down laws well cw
    refine NumberPoint.quiet well more.wf.wellFormed more.quiet (fun _ _ => rfl) before cw
      (transfer_points know accepts plain types (continuation_listed into at_) called rest ?_ w hw before)
    exact continuation_points know accepts plain types keep sources validity resume trace ended into at_ taken
      returned entry ih

end WithNumbers
end Kernel.DescribeProof.HeldReferences
