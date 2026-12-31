module

public import Whitefoot.DescribeProof.Forms.Chain

/-!
# The roots of a state after a transfer (part L8, #2026)

The state at a point the code enters by a transfer has no root that the acts of
the transfer do not leave, and the same reference parameters (`enters_narrows`).
An invariant statement keeps exactly the roots (`invariant_same`). A
join keeps roots that each input has, and a loop's header those of the entering
state, the counted binder's among them (`Into.formedIn`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Formed

open StateProof FormsProof

variable {σ : StateSetting}

/-- A state with the same roots and reference parameters is not narrower. -/
theorem narrows_same {S T : State σ} (hS : S.WellFormed = true) (hT : T.WellFormed = true) (roots : T.roots = S.roots)
    (known : T.known = S.known) : Narrows S T :=
  ⟨fun x mem => ⟨x.2, by rw [← roots]; exact mem⟩, JoinCovered.formal_same hS hT known⟩

/-! ## A join -/

open JoinStages JoinCovered in
/-- A join has the reference parameters its inputs share. -/
theorem join_known {j : String} {fork : State σ} {inputs : List (State σ)} (parts : InputsFormed j fork inputs) :
    (joinWhole σ j fork inputs).known = fork.known := by
  obtain ⟨_, first, _, _, grows, _⟩ := join_grows (σ := σ) (j := j) (fork := fork) parts.nonempty
  have made : VersionsMade (baseOf j fork inputs first) (versionsOf j fork inputs first) :=
    joinVersions_made j inputs _ _
  exact grows.known.trans (made.known.trans rfl)

theorem join_narrows (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    (roots : ∀ s ∈ inputs, s.sameRoots (join σ j fork inputs) = true) {st : State σ} (input : st ∈ inputs) :
    Narrows st (join σ j fork inputs).readMeasures := by
  have parts := JoinStages.joinFormed_parts formed
  obtain ⟨hJ, _⟩ := Extend.wholeExtends σ laws j fork inputs formed wfs
  have quiet := Extend.join_parts_wf laws (j := j) (fork := fork) (inputs := inputs) (Extend.wellFormed_iff.1 hJ)
  have more := StateProof.measuresCover laws quiet.2.wellFormed
  have kept := readMeasures_kept (join σ j fork inputs)
  refine ⟨fun x mem => ?_, JoinCovered.formal_same (wfs st input) more.1 ?_⟩
  · rw [kept.roots] at mem
    have each := (Bool.and_eq_true_iff.1 (roots st input)).1
    obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 each x mem)
    exact ⟨ver, StateProof.mem_of_lookup _ found⟩
  · exact kept.known.trans (quiet.1.known.trans ((join_known parts).trans (parts.known st input).symm))

/-! ## A loop's header -/

/-- A root whose version has a type is a root. -/
theorem root_of_versionType {st : State σ} {r : String} {path : SPath} (h : (st.versionType r path).isSome = true) :
    ∃ ver, (r, ver) ∈ st.roots := by
  unfold State.versionType at h
  cases found : st.rootVer r with
  | none => rw [found] at h; cases h
  | some ver => exact ⟨ver, StateProof.mem_of_lookup _ found⟩

open StateProof.Iterations StateProof.HeaderSummary in
/-- A header has the roots of the state on entering, where that state has the
counted binder's. -/
theorem header_roots (laws : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hE : entering.WellFormed = true)
    (formed : h.formedIn entering nexts = true)
    (binder : ∀ b, h.counted = some b → (entering.rootVer b.root).isSome = true) :
    ∀ x ∈ (header σ derives entering h).readMeasures.roots, ∃ ver, (x.1, ver) ∈ entering.roots := by
  rintro ⟨r, ver⟩ mem
  have w := Extend.wellFormed_iff.1 hE
  have ok := Extend.headerOk_of formed
  have summed := Extend.headerSummaries_made laws w ok
  have values := Extend.headerValues_wf laws derives w ok
  have quiet := FormsProof.header_quiet laws derives values.2
  rw [(readMeasures_kept (header σ derives entering h)).roots, quiet.roots] at mem
  by_cases counter : ∃ b, h.counted = some b ∧ r = b.root
  · obtain ⟨b, counted, eq⟩ := counter
    obtain ⟨ver', found⟩ := Option.isSome_iff_exists.1 (binder b counted)
    exact ⟨ver', eq ▸ StateProof.mem_of_lookup _ found⟩
  · have mem := ((headerValues_kept laws derives summed.wf (r := r) (other := True)
      fun _ b counted eq => counter ⟨b, counted, eq⟩).2 trivial ver).1 mem
    cases found : h.summaries.any (·.1 == r) with
    | true =>
      obtain ⟨⟨r', ls⟩, hm, eq⟩ := List.any_eq_true.1 found
      obtain rfl : r' = r := beq_iff_eq.1 eq
      unfold HeaderInfo.formedIn at formed
      simp only [Bool.and_eq_true] at formed
      obtain ⟨⟨⟨⟨⟨⟨⟨_, c8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
      have one := List.all_eq_true.1 c8 (r', ls) hm
      simp only [Bool.and_eq_true] at one
      refine root_of_versionType (path := []) ?_
      have typed := one.1.1.1
      cases ty : entering.versionType r' [] with
      | none => rw [ty] at typed; cases typed
      | some _ => rfl
    | false =>
      rcases root_cases hE (headerParts_of laws formed) mem found with ⟨here, _⟩ | ⟨_, ev, _, root, _⟩
      · exact ⟨ver, here⟩
      · exact ⟨ev, StateProof.mem_of_lookup _ root⟩

/-! ## Any transfer -/

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- The acts of a transfer from a point with a state are formed there, and
leave a well formed state. -/
theorem enters_wellFormed (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {acts : List (Act σ)}
    {st T : State σ} (at_ : stateAt c derives p = some st) (state : stateAt c derives q = some T)
    (enters : TransfersInto c p acts q) : st.actsFormed acts = true ∧ (st.applyAll acts).WellFormed = true := by
  suffices good : st.actsFormed acts = true from ⟨good, (FormsProof.Grows.acts laws (wf _ _ at_) good).two⟩
  obtain ⟨back, _, formedIn⟩ := formed_into formed state
  cases enters with
  | step into =>
    rw [into] at formedIn
    simpa only [Into.formedIn, at_, Option.map_some, Option.getD_some] using formedIn
  | join j fork inputs i into input =>
    rw [into] at formedIn
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    have one := List.all_eq_true.1 formedIn.1 _ (List.mem_of_getElem? input)
    change ((stateAt c derives p).map (·.actsFormed acts)).getD true = true at one
    rw [at_] at one
    exact one
  | headerEnter info into =>
    rw [into] at formedIn
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    exact formedIn.1.1.1
  | headerNext e eacts info into next => exact back _ _ next st at_
  | invariant inv site into =>
    rw [into] at formedIn
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    exact formedIn.1.1

/-- The state a transfer leads to has no root that its acts do not leave. -/
theorem enters_narrows (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {acts : List (Act σ)}
    {st T : State σ} (at_ : stateAt c derives p = some st) (state : stateAt c derives q = some T)
    (enters : TransfersInto c p acts q) : Narrows (st.applyAll acts) T := by
  have two := (enters_wellFormed laws formed wf at_ state enters).2
  have whole := wf q T state
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨nexts, among, formedIn⟩ := formed_nexts formed state
  subst eq
  cases enters with
  | step into =>
    rw [into] at made
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    subst made
    have kept := readMeasures_kept (st.applyAll acts)
    exact narrows_same two whole kept.roots kept.known
  | join j fork inputs i into input =>
    rw [into] at made formedIn
    simp only [transferRule] at made
    simp only [Into.formedIn, Bool.and_eq_true] at formedIn
    obtain ⟨each, joined⟩ := formedIn
    split at made
    case h_2 => cases made
    case h_1 fs sts hf hs =>
      rw [hf, hs] at joined
      replace joined : (joinFormed j fs sts && sts.all (·.knownRooted) &&
        sts.all (·.sameRoots (join σ j fs sts))) = true := joined
      obtain ⟨joined, roots⟩ := (Bool.and_eq_true _ _).mp joined
      rw [Option.some.injEq] at made
      subst made
      have wfs : ∀ s ∈ sts, s.WellFormed = true := by
        intro s hs'
        obtain ⟨y, hy, eq⟩ := FormsProof.mapM_from inputs sts hs s hs'
        obtain ⟨s0, h0, rfl⟩ := Option.map_eq_some_iff.1 eq
        have one := List.all_eq_true.1 each y hy
        change ((stateAt c derives y.1).map (·.actsFormed y.2)).getD true = true at one
        rw [h0] at one
        exact (FormsProof.Grows.acts laws (wf _ _ h0) one).two
      obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts hs i _ input
      replace eq : (stateAt c derives p).map (·.applyAll acts) = some t := eq
      rw [at_, Option.map_some, Option.some.injEq] at eq
      subst eq
      exact join_narrows laws ((Bool.and_eq_true _ _).mp joined).1 wfs (List.all_eq_true.1 roots)
        (List.mem_of_getElem? place)
  | headerEnter info into =>
    rw [into] at made formedIn
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
    subst made
    have entered := ((Bool.and_eq_true _ _).mp formedIn.2.2).1
    have binder := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp entered).2).1
    have headed := header_made laws derives two formedIn.1.1.2
    exact ⟨header_roots laws derives two formedIn.1.1.2 (option_all.1 binder),
      JoinCovered.formal_same two headed.wf headed.known⟩
  | headerNext e eacts info into next =>
    rw [into] at made formedIn
    cases entering : stateAt c derives e with
    | none => exact absurd made (by simp [transferRule, entering])
    | some est =>
      simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
      subst made
      have enters := (FormsProof.Grows.acts laws (wf _ _ entering) formedIn.1.1.1).two
      have entered := ((Bool.and_eq_true _ _).mp formedIn.2.2).1
      have binder := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp entered).2).1
      have headed := header_made laws derives enters formedIn.1.1.2
      have parts := StateProof.Iterations.headerParts_of laws formedIn.1.1.2
      have member := among p acts st next at_
      refine ⟨fun x mem => ?_, JoinCovered.formal_same two headed.wf (headed.known.trans (parts.known _ member).symm)⟩
      obtain ⟨ver, root⟩ := header_roots laws derives enters formedIn.1.1.2 (option_all.1 binder) x mem
      obtain ⟨ver', there, _⟩ := parts.roots _ member (x.1, ver) root
      exact ⟨ver', there⟩
  | invariant inv site into =>
    rw [into] at made
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    subst made
    obtain ⟨quiet, _⟩ := invariant_quiet laws derives (st.applyAll acts) inv site two
    have kept := readMeasures_kept ((st.applyAll acts).localInvariant derives inv site)
    exact narrows_same two whole (kept.roots.trans quiet.roots) (kept.known.trans quiet.known)

/-- The transfer by which an arrival comes to a point is one the code enters it
by. -/
theorem arriving_enters {p q : SPt} {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {out after : SValuation → Prop}
    (goes : Arriving c derives p acts st a out q b after) : TransfersInto c p acts q := by
  cases goes with
  | step into => exact .step into
  | join j fork inputs i into input => exact .join j fork inputs i into input
  | headerEnter h into => exact .headerEnter h into
  | headerNext e eacts h est into next _ => exact .headerNext e eacts h into next
  | invariant inv site into => exact .invariant inv site into

/-- After an invariant statement the state has the very roots and reference
parameters its transfer's acts leave, and their values. -/
theorem invariant_same (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) {p q : SPt} {acts : List (Act σ)}
    {st T : State σ} (at_ : stateAt c derives p = some st) (state : stateAt c derives q = some T)
    {inv : LocalInvariant} {site : String} (into : SymCode.into c q = .invariant p acts inv site) :
    T.roots = (st.applyAll acts).roots ∧ T.known = (st.applyAll acts).known ∧
      ∀ n ∈ (st.applyAll acts).nodes, n ∈ T.nodes := by
  have two := (enters_wellFormed laws formed wf at_ state (.invariant inv site into)).2
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  subst eq
  rw [into] at made
  simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
  subst made
  obtain ⟨quiet, three⟩ := invariant_quiet laws derives (st.applyAll acts) inv site two
  have kept := readMeasures_kept ((st.applyAll acts).localInvariant derives inv site)
  exact ⟨kept.roots.trans quiet.roots, kept.known.trans quiet.known, fun n mem =>
    (StateProof.measuresCover laws three).2.1.1.1 n (quiet.adds.nodes n mem)⟩

end DescribeProof.Formed

end Kernel
