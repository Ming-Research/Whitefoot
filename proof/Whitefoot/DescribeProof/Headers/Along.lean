module

public import Whitefoot.DescribeProof.HeaderCounters
public import Whitefoot.DescribeProof.Headers.Nested
public import Whitefoot.DescribeProof.Headers.Returned
public import Whitefoot.DescribeProof.Headers.Back

/-!
# Presence along the edges of an iteration (part L8, #2265)

Use the input the run took at a join. At an inner back edge, take the
valuation back to the visit recorded by the induction on the outer stretch.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.HeaderPlaces FormsProof _root_.Kernel.DescribeProof.Formed
open StateProof.Extend (wellFormed_iff)

variable {σ : StateSetting} {r old : String} {pj : Option String} {cs : List ChangedPlace} {plain : Prop}

theorem has_grown {S T : State σ} (g : Grows S T) (hold : S.has old = true) : T.has old = true :=
  (nodes_kept (wellFormed_iff.1 g.two) g.nodes).has hold

theorem measured_good (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    {a : ArrivalAt σ} {inputs : SValuation → Prop} (hold : st.has old = true)
    (good : Good r pj cs old plain st a inputs) : Good r pj cs old plain st.readMeasures a inputs := by
  have more := Extend.readMeasures_more laws (wellFormed_iff.1 wf)
  exact grown_good (wellFormed_iff.1 wf) more.wf hold more.quiet.adds.nodes
    (fun _ h => (more.quiet.rootVer r).symm.trans h)
    (fun w h ht hp => ⟨w, h, ht, hp, fun _ _ => rfl⟩) good

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {act : ActId} {q e p y : SPt}
  {eacts : List (Act (R.setting src))} {i : HeaderInfo} {est : State (R.setting src)}
  {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}

/-- The property at a point of a stretch, for the state the code gives it. -/
def GoodAt (R : Reader) (src : SourceProgram) (r : String) (pj : Option String) (cs : List ChangedPlace)
    (old : String) (plain : Prop) (p : SPt) (a : ArrivalAt (R.setting src)) (before : SValuation → Prop) : Prop :=
  ∀ st, R.stateAt src p = some st → Good r pj cs old plain st a before

theorem edge_good (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (outer : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (parts : PartsOnly cs) (hold : (est.applyAll eacts).has old = true)
    (here : p = q ∨ InBody R src q p) (within : InBody R src q y)
    (step : SymStep (R.symbolic src) (R.derives src) p a before y b after) (run : R.Run src y b after)
    (good : GoodAt R src r pj cs old plain p a before) {ms : List (Machine SourcePt)}
    (nested : Nested R src s act q (GoodAt R src r pj cs old plain) ms p a before) :
    GoodAt R src r pj cs old plain y b after := by
  intro T stateT
  have code := acceptedCodeFormed R src h.accepts h.reads
  have forms := acceptedTransfersFormed R src h.accepts h.reads h.laws
  have wf := accepted_wellFormed R src h.accepts h.reads h.laws
  have strong : ∀ st, R.stateAt src p = some st → st.has old = true := fun _ state =>
    has_grown (body_grows h.accepts h.reads h.laws outer stateE state here) hold
  have atY : stateAt (R.symbolic src) (R.derives src) y = some T := stateT
  cases step with
  | step _ _ acts st _ _ _ _ into state taken =>
    have ok := forms.step _ _ _ _ into state
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 atY)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    subst eq
    have g := Grows.acts h.laws (wf _ _ state) ok
    refine measured_good h.laws g.two (has_grown g (strong _ state))
      (acts_good h.laws parts taken (wellFormed_iff.1 g.one) ok (strong _ state) ?_ (good _ state))
    by_cases deflt : (Into.step p acts : Into (R.setting src) SPt) = .step y []
    · cases deflt
      simp
    have mem := HeaderCounters.into_mem into deflt
    apply no_effect h.accepts h.reads h.laws (p := p) (st := stateAt (R.symbolic src) (R.derives src) p)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, List.mem_singleton.2 rfl⟩))
  | join _ j fork ins k _ acts st _ a' _ out into input state taken =>
    obtain ⟨ok, fresh⟩ := forms.join _ _ _ _ _ _ _ into (List.mem_of_getElem? input) state
    have mem := into_mem into (by intro _ _ eq; cases eq)
    have transfer : (p, stateAt (R.symbolic src) (R.derives src) p, acts) ∈ (R.symbolic src).transfers (R.derives src) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem,
        List.mem_map.2 ⟨_, List.mem_of_getElem? input, rfl⟩⟩))
    have acted := acts_good h.laws parts taken (wellFormed_iff.1 (wf _ _ state)) ok (strong _ state)
      (no_effect h.accepts h.reads h.laws transfer) (good _ state)
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 atY)
    obtain ⟨_, _, formedIn⟩ := formed_into code atY
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨_, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join (R.setting src) j fs sts))) = true := joined
      have formed := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 joined).1).1
      rw [Option.some.injEq] at made
      subst made
      subst eq
      have wfs : ∀ t ∈ sts, t.WellFormed = true := by
        intro t ht
        obtain ⟨⟨z, xs⟩, hz, eq⟩ := mapM_from ins sts hs t ht
        obtain ⟨base, atZ, rfl⟩ := Option.map_eq_some_iff.1 eq
        exact (Grows.acts h.laws (wf _ _ atZ) (forms.join _ _ _ _ _ _ _ into hz atZ).1).two
      obtain ⟨t, eq, place⟩ := mapM_get ins sts hs k _ input
      replace eq : (stateAt (R.symbolic src) (R.derives src) p).map (·.applyAll acts) = some t := eq
      rw [state, Option.map_some, Option.some.injEq] at eq
      subst eq
      refine join_good h.laws formed wfs place (by simp) ?_
        (has_grown (Grows.acts h.laws (wf _ _ state) ok) (strong _ state)) ?_ acted
      · obtain ⟨U, v, stateU, _, cov, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) y _ _ h.laws h.sound h.accepts.headers code run
        rw [atY] at stateU
        cases stateU
        intro u ht
        have same := ht.trans cov.1.symm
        have chooses := cov.2.2.1
        unfold SValuation.choosesIn SValuation.holds at chooses ⊢
        rw [same]
        exact chooses
      · rintro _ ⟨v, hv, cov, rfl⟩ _ _
        exact ⟨v, hv, cov.1, cov.2.1, Identities.keeps_atJoin fresh v a' k⟩
  | headerEnter _ _ acts j st _ _ _ out into state taken =>
    obtain ⟨_, _, _, formed, _⟩ := RootsLive.header_formed h into state
    have ok := forms.header _ _ _ _ _ into state
    have g := Grows.acts h.laws (wf _ _ state) ok
    rw [header_state h into state stateT]
    have transfer := transfer_into (derives := R.derives src) (into_mem into (by intro _ _ eq; cases eq))
      (.inl ⟨j, rfl⟩)
    exact enter_good h.laws _ parts g.two formed (has_grown g (strong _ state))
      (acts_good h.laws parts taken (wellFormed_iff.1 g.one) ok (strong _ state)
        (no_effect h.accepts h.reads h.laws transfer) (good _ state))
  | headerNext _ _ z acts zs j st Z _ _ _ out into next entering state taken =>
    obtain ⟨seen, prev, last, past, was⟩ := nested into within (next_edge h.reads into next)
    obtain ⟨_, _, _, formed, _⟩ := RootsLive.header_formed h into entering
    have g := body_entering h.accepts h.reads h.laws outer stateE into entering within
    have made := header_state h into entering stateT
    subst T
    refine next_good h.laws _ parts g.two formed (has_grown g hold) ?_ (was _ stateT)
    intro v hv cv
    obtain ⟨u, hu, cu, kept, _⟩ := next_back covered h into next entering state taken past hv cv
    exact ⟨u, hu, cu.1, cu.2.1, kept⟩
  | invariant _ _ acts inv site st _ _ _ out into state taken =>
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 atY)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    subst eq
    have ok := forms.invariant _ _ _ _ _ _ into state
    have g := Grows.acts h.laws (wf _ _ state) ok
    have quiet := RootTypes.invariant_quiet h.laws (R.derives src) (wellFormed_iff.1 g.two) inv site
    have transfer := transfer_into (derives := R.derives src) (into_mem into (by intro _ _ eq; cases eq))
      (.inr ⟨inv, site, rfl⟩)
    have acted := acts_good h.laws parts taken (wellFormed_iff.1 g.one) ok (strong _ state)
      (no_effect h.accepts h.reads h.laws transfer) (good _ state)
    have held := has_grown g (strong _ state)
    refine measured_good h.laws quiet.2.wellFormed (quiet.1.adds.kept.has held)
      (grown_good (wellFormed_iff.1 g.two) quiet.2 held quiet.1.adds.nodes
        (fun _ h => (quiet.1.rootVer r).symm.trans h) ?_ acted)
    rintro _ ⟨v, hv, cv, keeps⟩ _ _
    exact ⟨v, hv, cv.1, cv.2.1, keeps⟩

end Kernel.DescribeProof.Headers
