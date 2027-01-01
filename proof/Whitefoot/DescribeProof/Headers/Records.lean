module

public import Whitefoot.DescribeProof.Forms.Held
public import Whitefoot.DescribeProof.Headers.Stays
public import Whitefoot.DescribeProof.ReferencesSelect.JoinRecords

/-!
# An iteration takes no join the entering state names (part L8, #2183)

Every state of a loop's body has the facts and the join records of the state
entering the loop (`body_records`): no transfer drops one, and a join keeps as
it is what each of its inputs has. With the nodes (`body_grows`) they are all that
names a join, and a join is formed only where no input names it. So the joins of
the body are others than those the entering state names, whose inputs are at each
further iteration what they were at the one before (`next_took`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof FormsProof _root_.Kernel.DescribeProof.Formed

/-! ## What the states of the body record -/

section Records

variable {σ : StateSetting}

/-- `T` has the facts and the join records of `S`. -/
structure Records (S T : State σ) : Prop where
  facts : ∀ f ∈ S.facts, f ∈ T.facts
  joins : ∀ e ∈ S.joins, e ∈ T.joins

theorem Records.refl (S : State σ) : Records S S := ⟨fun _ h => h, fun _ h => h⟩

theorem Records.adds {S T U : State σ} (h : Records S T) (more : Extend.Adds T U) : Records S U :=
  ⟨fun f hf => more.facts f (h.facts f hf), fun e he => by rw [more.joins]; exact h.joins e he⟩

theorem acts_adds (laws : StateLaws σ) : ∀ (acts : List (Act σ)) (st : State σ), st.WellFormed = true →
    st.actsFormed acts = true → Extend.Adds st (st.applyAll acts)
  | [], st, _, _ => Extend.Adds.refl st
  | act :: acts, st, wf, formed => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have one := Extend.perform_addsWF laws (Extend.wellFormed_iff.1 wf) act formed.1
    exact one.1.trans (acts_adds laws acts (st.perform act) one.2.wellFormed formed.2)

private theorem same_fact (f : Fact) : f.same f = true := by
  have rel : ∀ r : Rel, r.same r = true := by
    intro r
    induction r <;> simp_all [Rel.same, term_beq_refl]
  have stated : f.stated.same f.stated = true := by
    cases f.stated with
    | rel r => exact rel r
    | range c =>
      have bs := Extend.listSame_refl (eq := fun (x y : Binder) =>
        x.var == y.var && x.lo.beq y.lo && x.hi.beq y.hi) (fun b => by simp [term_beq_refl]) c.binders
      simp [Stated.same, bs, Extend.listSame_refl rel]
  simp [Fact.same, stated]

/-- A join has the facts and records every one of its inputs has. -/
theorem join_records {S fork : State σ} {j : String} {inputs : List (State σ)} (some_ : inputs ≠ [])
    (each : ∀ s ∈ inputs, Records S s) : Records S (join σ j fork inputs) := by
  obtain ⟨k, first, live, _, grows, _⟩ := JoinStages.join_grows (j := j) (fork := fork) some_
  have made := JoinStages.joinVersions_made j inputs (joinedRoots (liveInputs σ inputs) first)
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  have whole := JoinStages.join_whole_grows j fork inputs
  have of_live : ∀ x ∈ liveInputs σ inputs, Records S x.2 := fun x mem =>
    each x.2 (List.mem_of_getElem? (JoinStages.mem_liveInputs mem))
  constructor
  · intro f hf
    refine whole.facts.subset (grows.facts.subset ?_)
    show f ∈ (joinVersions j inputs _ _).facts
    rw [made.facts]
    unfold joinBase
    dsimp only
    refine List.mem_append_left _ (List.mem_filter.2 ⟨(of_live _ live).facts f hf, List.all_eq_true.2 fun x mem => ?_⟩)
    exact List.any_eq_true.2 ⟨f, (of_live x mem).facts f hf, same_fact f⟩
  · intro e he
    rw [whole.joins, grows.joins]
    show e ∈ (joinVersions j inputs _ _).joins
    rw [made.joins]
    unfold joinBase
    dsimp only
    refine List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_filter.2 ⟨(of_live _ live).joins e he, List.all_eq_true.2 fun x mem => ?_⟩))
    exact List.contains_iff_mem.2 ((of_live x mem).joins e he)

/-- A state names each join a state names whose nodes, facts and records it has. -/
theorem names_join {S T : State σ} {j : String} (nodes : ∀ n ∈ S.nodes, n ∈ T.nodes) (records : Records S T)
    (named : S.namesJoin j = true) : T.namesJoin j = true := by
  cases other : T.namesJoin j with
  | true => rfl
  | false =>
    obtain ⟨joins, facts, ns⟩ := namesJoin_parts other
    simp only [State.namesJoin, Bool.or_eq_true, List.any_eq_true] at named
    rcases named with (⟨e, he, named⟩ | ⟨f, hf, named⟩) | ⟨n, hn, named⟩
    · obtain ⟨one, two⟩ := joins e (records.joins e he)
      rw [one, two] at named
      rcases named with h | h <;> cases h
    · rw [facts f (records.facts f hf)] at named
      cases named
    · rw [ns n (nodes n hn)] at named
      cases named

end Records

/-! ## The program's code -/

variable {R : Reader} {src : SourceProgram}

/-- The state at the header and at each point of the body has the facts and the
join records of the state entering the loop. -/
theorem body_records (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) (stateE : R.stateAt src e = some est) :
    ∀ (x : SPt) (st : State (R.setting src)), R.stateAt src x = some st → x = q ∨ InBody R src q x →
      Records (est.applyAll eacts) st := by
  have wf := accepted_wellFormed R src accepts reads laws
  have edge : ∀ (x z : SPt) (acts : List (Act (R.setting src))) (s : State (R.setting src)), x = q ∨ InBody R src q x →
      (z, acts) ∈ DescribeProof.Formed.takes (SymCode.into (R.symbolic src) x) → R.stateAt src z = some s →
        (z = q ∨ InBody R src q z → Records (est.applyAll eacts) s) → s.actsFormed acts = true →
          Records (est.applyAll eacts) (s.applyAll acts) := by
    intro x z acts s here taken state has formed
    rcases here with rfl | within
    · rw [into] at taken
      cases List.mem_singleton.1 taken
      obtain rfl : est = s := Option.some.inj (stateE.symm.trans state)
      exact Records.refl _
    · exact (has (body_edge reads into (.inl (taken_incoming taken)) within)).adds
        (acts_adds laws acts s (wf _ _ state) formed)
  suffices all : ∀ (x : SPt) (st : State (R.setting src)), R.stateAt src x = some st → x = q ∨ InBody R src q x →
      Records (est.applyAll eacts) st ∧ st.WellFormed = true from fun x st state at_ => (all x st state at_).1
  refine states_induction (acceptedCodeFormed R src accepts reads)
    (fun x st => x = q ∨ InBody R src q x → Records (est.applyAll eacts) st ∧ st.WellFormed = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x st has at_
    obtain ⟨records, ok⟩ := has at_
    have more := Extend.readMeasures_more laws (Extend.wellFormed_iff.1 ok)
    exact ⟨records.adds more.quiet.adds, more.wf.wellFormed⟩
  · intro x _ sig enters _ at_
    rcases at_ with rfl | within
    · rw [into] at enters
      cases enters
    · exact absurd within (entry_outside reads into enters)
  · intro x _ z acts s at_x state has formed here
    exact ⟨edge x z acts s here (by rw [at_x]; exact List.mem_singleton.2 rfl) state (fun at_ => (has at_).1) formed,
      (Identities.acts_ok laws acts s (wf _ _ state) formed).2⟩
  · intro x _ j fork ins fs sts at_x _ _ joined inputs here
    have some_ := (JoinStages.joinFormed_parts joined).nonempty
    refine ⟨join_records some_ fun s mem => ?_, ?_⟩
    · obtain ⟨y, hy, t, state, has, formed, rfl⟩ := inputs s mem
      exact edge x y.1 y.2 t here (by rw [at_x]; exact hy) state (fun at_ => (has at_).1) formed
    · refine ((transfersExtend (R.setting src) (R.derives src) laws).2.2.2.2.2.2 j fs sts joined fun s mem => ?_).1
      obtain ⟨y, _, t, state, _, formed, rfl⟩ := inputs s mem
      exact (Identities.acts_ok laws y.2 t (wf _ _ state) formed).2
  · intro x _ z acts i nexts s at_x state has formed headed here
    have ok := (Identities.acts_ok laws acts s (wf _ _ state) formed).2
    have w := Extend.wellFormed_iff.1 ok
    have fine := Extend.headerOk_of headed
    have summaries := (Extend.headerSummaries_made laws w fine).rooted.adds
    have values := Extend.headerValues_wf laws (R.derives src) w fine
    have whole := Extend.header_wf laws (R.derives src) values.2
    exact ⟨((edge x z acts s here (by rw [at_x]; exact List.mem_singleton.2 rfl) state (fun at_ => (has at_).1)
      formed).adds summaries).adds (values.1.trans whole.1.adds), whole.2.wellFormed⟩
  · intro x _ z before info after s at_x state has formed called afterFormed here
    have ok := (Identities.acts_ok laws before s (wf _ _ state) formed).2
    have goes := Extend.callContinuation_wf laws (Extend.wellFormed_iff.1 ok) called
    exact ⟨((edge x z before s here (by rw [at_x]; exact List.mem_singleton.2 rfl) state (fun at_ => (has at_).1)
      formed).adds goes.1).adds (acts_adds laws after _ goes.2.wellFormed afterFormed),
      (Identities.acts_ok laws after _ goes.2.wellFormed afterFormed).2⟩
  · intro x _ z acts inv site s at_x state has formed here
    have ok := (Identities.acts_ok laws acts s (wf _ _ state) formed).2
    have stated := FormsProof.invariant_quiet laws (R.derives src) (s.applyAll acts) inv site ok
    exact ⟨(edge x z acts s here (by rw [at_x]; exact List.mem_singleton.2 rfl) state (fun at_ => (has at_).1)
      formed).adds stated.1.adds, stated.2⟩

/-- No input of a join of the body names a join the entering state names, which is
another. -/
theorem body_join (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts h) (stateE : R.stateAt src e = some est) {r p fork : SPt}
    {j : String} {ins : List (SPt × List (Act (R.setting src)))} {acts : List (Act (R.setting src))}
    (joined : SymCode.into (R.symbolic src) r = .join j fork ins) (input : (p, acts) ∈ ins) (within : InBody R src q r)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) : (est.applyAll eacts).namesJoin j = false := by
  have from_ := body_edge reads into (p := p) (.inl (taken_incoming (by rw [joined]; exact input))) within
  obtain ⟨formed, unnamed⟩ := (acceptedTransfersFormed R src accepts reads laws).join _ _ _ _ _ _ _ joined input state
  cases named : (est.applyAll eacts).namesJoin j with
  | false => rfl
  | true =>
    have adds := acts_adds laws acts st (accepted_wellFormed R src accepts reads laws _ _ state) formed
    have still := names_join
      (fun n hn => adds.nodes n ((body_grows accepts reads laws into stateE state from_).nodes n hn))
      ((body_records accepts reads laws into stateE p st state from_).adds adds) named
    rw [unnamed] at still
    cases still

/-! ## The arrivals -/

variable {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {s : StrandId} {act : ActId} {q e p : SPt} {eacts : List (Act (R.setting src))} {i : HeaderInfo}
  {est : State (R.setting src)} {visited ms : List (Machine SourcePt)} {previous a : ArrivalAt (R.setting src)}
  {earlier inputs : SValuation → Prop}

/-- A call that returned leaves the joins as they were taken. -/
theorem return_took (h : StaticPremises w permits src env start received) {p r : SPt}
    {a a1 a2 b : ArrivalAt (R.setting src)} {before args after : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a before a1 args a2 r b after)
    (valued : Valued R src r b after) : b.took = a.took := by
  obtain ⟨T, v, stateT, holds, covers⟩ := valued
  have code := acceptedCodeFormed R src h.accepts h.reads
  have forms := acceptedTransfersFormed R src h.accepts h.reads h.laws
  cases back with
  | mk _ _ pre post info st _ _ _ _ _ _ _ params result _ into state taken returned _ _ _ rest =>
    obtain ⟨okPre, okCall, okPost⟩ := forms.call _ _ _ _ _ _ into state
    have wf := accepted_wellFormed R src h.accepts h.reads h.laws _ _ state
    have grown := (Identities.acts_ok h.laws pre _ wf okPre).2
    have called := (Extend.callContinuation_wf h.laws (Extend.wellFormed_iff.1 grown) okCall).2
    have whole := (Identities.acts_ok h.laws post _ called.wellFormed okPost).2
    obtain ⟨raw, made, eq⟩ := Option.map_eq_some_iff.1 (state_made code.1 stateT)
    rw [into] at made
    simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
    subst made
    obtain ⟨⟨u, ⟨⟨y, hy, coversY, _⟩, _⟩, _⟩, _, took2, _⟩ :=
      acts_back rest ⟨v, holds, covers_down h.laws whole (eq ▸ covers)⟩
    obtain ⟨_, _, took1, _⟩ := acts_back taken ⟨y, hy, coversY⟩
    exact took2.trans ((returned y hy coversY).1.1.2.2.1.trans took1)

/-- A stretch inside a loop keeps the input each join the entering state names
took. -/
theorem since_took (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    (since : R.Since src s act (InBody R src q) q visited previous earlier ms p a inputs) :
    TookKept (est.applyAll eacts) previous a := by
  intro j named
  induction since with
  | visit _ => rfl
  | along ms p r a b before after past step run within ih =>
    refine Eq.trans ?_ ih
    obtain ⟨⟨st, _, state, _⟩, took⟩ := step_back h step (run_valued covered h run)
    rcases took with ⟨same, _⟩ | ⟨j', fork, ins, k, acts, joined, input, same⟩
    · rw [same]
    · have other := body_join h.accepts h.reads h.laws into stateE joined (List.mem_of_getElem? input) within state
      rw [same]
      refine ite_eq_right fun eq => ?_
      rw [beq_iff_eq.1 eq, other] at named
      cases named
  | returned ms p r a b before after a1 args a2 past back ended holds ih =>
    rw [return_took h back (run_valued covered h
      (since_run (.returned ms p r a b before after a1 args a2 past back ended holds)))]
    exact ih
  | later _ _ _ _ _ _ ih => exact ih
  | settles _ _ _ _ _ _ _ _ _ _ took ih => exact (congrFun took j).trans ih

/-- What holds at the last arrival of a stretch holds with the acts of a further
iteration's edge: they leave the joins, the entry store and the constants. -/
theorem next_keeps (covered : StepStaysCovered) (h : StaticPremises w permits src env start received)
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est)
    {acts : List (Act (R.setting src))} (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q)
    {st : State (R.setting src)} (state : R.stateAt src p = some st) {a' : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (since : R.Since src s act (· ≠ q) q visited previous earlier ms p a inputs) :
    TookKept (est.applyAll eacts) previous a' ∧ a'.entry = previous.entry ∧
      ConstantsKept (R.setting src).toRelSetting previous.store a'.store ∧
        ∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) a' v := by
  have within := next_edge h.reads into next
  have inside := since_inside h.reads into since (.inr within)
  obtain ⟨T, v, state', holds, covers⟩ := run_valued covered h (since_run since)
  obtain rfl : st = T := Option.some.inj (state.symm.trans state')
  obtain ⟨Q, _, stateQ, _⟩ := run_valued covered h (traced_run (since_visit since))
  have formed := (formed_into (acceptedCodeFormed R src h.accepts h.reads) stateQ).1 p acts next st state
  have some_ := (acts_covered h.laws taken (accepted_wellFormed R src h.accepts h.reads h.laws _ _ state) formed
    ⟨v, holds, covers⟩).2
  obtain ⟨_, entry, took, _⟩ := acts_back taken some_
  obtain ⟨entry', constants⟩ := since_stays covered h since
  exact ⟨fun j named => (congrFun took j).trans (since_took covered h into stateE inside j named), entry.trans entry',
    constantsKept_trans constants (acts_constants taken some_), some_⟩

end Kernel.DescribeProof.Headers
