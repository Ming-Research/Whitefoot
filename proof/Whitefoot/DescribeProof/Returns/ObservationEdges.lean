module

public import Whitefoot.DescribeProof.Headers.Chain
public import Whitefoot.DescribeProof.Returns.ObservationHeader
public import Whitefoot.DescribeProof.Returns.ObservationActs
public import Whitefoot.DescribeProof.RootsOnce

/-!
# The comparison at the selected loop edge

For a partial overlay on a back edge the formation check provides a
nonempty row. Coverage on both sides then determines presence. A root
with no listed changes keeps its exact version in the selected input.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderSummary StateProof.HeaderPlaces
  FormsProof DescribeProof.RootsMade

variable {cuts : CutFamily} {σ : StateSetting} {row : List RowEntry} {a prior : ArrivalAt σ}
  {entering input : State σ} {h : HeaderInfo} {nexts : List (State σ)} {v w initial : SValuation}

private theorem unchanged_member {r ver : String} {d : FormalReads}
    (formal : entering.formal? r = some d) (root : (r, ver) ∈ entering.roots)
    (empty : patterns h r = []) (kept : h.keptByNexts entering nexts = true)
    (edge : input = entering ∨ input ∈ nexts) : (r, ver) ∈ input.roots := by
  rcases edge with rfl | next
  · exact root
  have hold := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp kept).2 _ next)).1).1
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hold).2 (r, ver) root
  have known : entering.known.any (·.1 == r) = true :=
    List.any_eq_true.mpr ⟨(r, d), known_of_formal formal, by simp⟩
  have outside : r ∉ h.overlayRoots := by
    intro member
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_filter.mp member).1)
    have mem : c.2 ∈ patterns h r :=
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, beq_iff_eq.mpr eq⟩, rfl⟩
    rw [empty] at mem
    cases mem
  simpa [known, outside] using here

theorem observation_edges (derives : State σ → Obligation → Bool)
    (laws : StateLaws σ) (hE : entering.WellFormed = true) (wi : input.WellFormed = true)
    (one : OneEach input) (formed : h.formedIn entering nexts = true)
    (edge : input = entering ∨ input ∈ nexts) (kept : h.keptByNexts entering nexts = true)
    (entry : CoversUnder σ entering prior initial) (link : KeepsInputs entering initial v)
    (cover : CoversUnder σ input a v) (incoming : AtFormals input v (Observing cuts row a))
    (keeps : KeepsInputs entering v w) (own : ∀ x ∈ h.rootValues entering a, w.own x.1 = x.2)
    (after : CoversUnder σ (header σ derives entering h).readMeasures a w) :
    AtFormals (header σ derives entering h).readMeasures w (Observing cuts row a) := by
  have made := header_made laws derives hE formed
  have parts := headerParts_of laws formed
  have shares : SharesRoots entering input := by
    rcases edge with eq | next
    · subst input
      exact ⟨hE, rfl, fun rv mem => ⟨rv.2, mem, rfl⟩, fun _ _ _ _ => rfl⟩
    exact ⟨wi, parts.known _ next, parts.roots _ next, fun e he x hx => (parts.params e he x hx).2.2 _ next⟩
  have values : ∀ n ∈ entering.nodes, n ∈ input.nodes := by
    rcases edge with eq | next
    · rw [eq]
      exact fun _ h => h
    exact backedge_nodes laws kept next
  have rooted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp kept).1).1
  generalize dest : (header σ derives entering h).readMeasures = T at made after ⊢
  have same := JoinCovered.formal_same hE shares.wf shares.known
  have older : ∀ {y : String}, entering.has y = true →
      contentIn (evalAll σ w T) y = contentIn (evalAll σ v input) y := by
    intro y has
    rw [content_carried hE made.wf made.enters keeps has, content_cases v hE shares.wf values (.inl has)]
  have carries : FormsProof.Carries input T (evalAll σ v input) (evalAll σ w T) :=
    header_carries hE made rooted same (fun _ has => older has)
  intro r d formal
  rw [carries.formal r] at formal
  have formalE : entering.formal? r = some d := by rw [← same]; exact formal
  obtain ⟨prev, ty, c, prevRoot, entryTy, cap, before⟩ := incoming r d formal
  obtain ⟨_, mem⟩ := carries.rooted r prev (mem_of_lookup _ prevRoot) (by rw [formal]; rfl)
  have has : ∃ ver, T.rootVer r = some ver := by
    cases found : T.rootVer r with
    | none => exact absurd found (lookup_ne_none _ mem)
    | some ver => exact ⟨ver, rfl⟩
  obtain ⟨ver, found⟩ := has
  have ent := has_of_isVer (wf_known hE (r, d) (known_of_formal formalE)).1
  refine ⟨ver, ty, c, found, (tyOf_cases hE made.wf made.enters (.inl ent)).trans
    ((tyOf_cases hE shares.wf values (.inl ent)).symm.trans entryTy),
    (carries.capture r d formal).trans cap, ?_⟩
  have summed := (made.roots r d formalE ver).1 (mem_of_lookup _ found)
  have unsummarized : h.summaries.any (·.1 == r) = false := by
    cases found : h.summaries.any (·.1 == r) with
    | false => rfl
    | true =>
      obtain ⟨⟨r', ls⟩, hm, eq⟩ := List.any_eq_true.1 found
      have eq : r' = r := beq_iff_eq.1 eq
      subst eq
      unfold HeaderInfo.formedIn at formed
      simp only [Bool.and_eq_true] at formed
      obtain ⟨⟨⟨⟨⟨⟨⟨_, c8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
      have one := List.all_eq_true.1 c8 (r', ls) hm
      simp only [Bool.and_eq_true] at one
      rw [formalE] at one
      cases one.1.1.2
  rcases root_cases hE parts summed unsummarized with
    ⟨root, unchanged⟩ | ⟨written, ev, partTy, root, typed, named, node⟩
  · have eq := Option.some.inj ((one.listed_ver (unchanged_member formalE root unchanged kept edge)).symm.trans prevRoot)
    subst prev
    change CutsAgree cuts row a.store r d c (contentValue (evalAll σ w T) ver)
    unfold contentValue
    rw [older (has_of_isVer (wf_rootVer hE (r, ver) root))]
    exact before
  have first : entering.rootVer r = some ev := root
  have named : ver = versionName h r := named
  have value : w.own (versionName h r) = rootContent entering a r := by
    refine own (versionName h r, _) (List.mem_filterMap.2 ⟨r, written, ?_⟩)
    show (if (entering.rootVer r).isNone = true then none else _) = _
    rw [first]
    rfl
  have member : (r, prev) ∈ input.roots := mem_of_lookup _ prevRoot
  have read := value.trans (root_content laws parts hE shares cover formalE member cap)
  have node' := made.sub _ node
  have result : (r, ver) ∈ T.roots := mem_of_lookup _ found
  rw [named] at result ⊢
  cases whole : (patterns h r).any (·.whole) with
  | true =>
    rw [contentValue_map ((header_own made.wf w node' whole).trans read)]
    intro _ e _ _
    exact ⟨agrees_entry _ _ _, by rintro base ks rfl y _ _; rfl⟩
  | false =>
    have partial_ : ¬ (patterns h r).any (·.whole) = true := by simp [whole]
    obtain ⟨part, nonempty, _⟩ := partial_list formed formalE written (by
      intro b hb eq
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp whole b.2
        (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq⟩, rfl⟩)))
    have has := has_of_tyOf typed
    have entered : contentValue (evalAll σ w T) ev = contentValue (evalAll σ v entering) ev := by
      unfold contentValue
      rw [content_carried hE made.wf made.enters keeps has]
    have oldCap := (content_cases v hE wi values
      (.inl (has_of_isVal (wf_known hE (r, d) (known_of_formal formalE)).2))).symm.trans cap
    have presence : (contentValue (evalAll σ w T) (versionName h r)).isSome =
        (contentValue (evalAll σ v input) prev).isSome := by
      rcases edge with eq | next
      · subst input
        rw [Option.some.inj (prevRoot.symm.trans first), ← entered]
        cases old : contentValue (evalAll σ w T) ev with
        | none =>
          exact congrArg Option.isSome ((Writes.contentValue_eq _ _).trans
            ((congrArg ownedOf (header_entering made.wf w node' partial_ (.inl old))).trans
              ((Writes.contentValue_eq _ _).symm.trans old)))
        | some o =>
          cases actual : captureContents a.store c with
          | none =>
            rw [actual, Option.map_none] at read
            exact congrArg Option.isSome ((Writes.contentValue_eq _ _).trans
              ((congrArg ownedOf (header_entering made.wf w node' partial_ (.inr (by simp [read])))).trans
                ((Writes.contentValue_eq _ _).symm.trans old)))
          | some x =>
            rw [actual, Option.map_some] at read
            rw [contentValue_of (header_over made.wf w node' partial_ old
              ((tyOf_cases hE made.wf made.enters (.inl has)).trans typed) read)]
            rfl
      have observes := (backedge_listed kept next part first prevRoot).2.1 nonempty d formalE
      exact (covered_presence laws after ((carries.formal r).trans formal) observes result
        ((carries.capture r d formal).trans cap)).trans (covered_presence laws cover formal observes member cap).symm
    cases finish : contentValue (evalAll σ v input) prev with
    | none =>
      rw [finish] at presence before
      rw [Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp presence)]
      exact before
    | some y =>
      rw [finish] at presence before
      have active : (contentValue (evalAll σ w T) (versionName h r)).isSome = true := presence
      cases old : contentValue (evalAll σ w T) ev with
      | none =>
        unfold contentValue at active
        rw [header_entering made.wf w node' partial_ (.inl old)] at active
        exact absurd ((congrArg Option.isSome old).symm.trans active) Bool.false_ne_true
      | some o =>
        cases actual : captureContents a.store c with
        | none =>
          rw [actual, Option.map_none] at read
          unfold contentValue
          rw [header_entering made.wf w node' partial_ (.inr (by simp [read]))]
          rcases edge with eq | next
          · subst input
            rw [Option.some.inj (prevRoot.symm.trans first)] at finish
            change CutsAgree cuts row a.store r d c (contentValue (evalAll σ w T) ev)
            rw [entered, finish]
            exact before
          have observes := (backedge_listed kept next part first prevRoot).2.1 nonempty d formalE
          have atInput := covered_presence laws cover formal observes member cap
          rw [actual, finish] at atInput
          cases atInput
        | some x =>
          rw [actual, Option.map_some] at read
          rw [contentValue_of (header_over made.wf w node' partial_ old
            ((tyOf_cases hE made.wf made.enters (.inl has)).trans typed) read), projection_mode formalE]
          exact CutsAgree.header laws hE wi formed kept edge entry link cover formalE part first
            prevRoot typed oldCap (entered.symm.trans old) finish actual before


/-- Use the actual incoming valuation chosen by the header. Only a
back edge must recover an earlier passage through the entering edge. -/
theorem observations_at_header {code : SrcCode σ} {derives : State σ → Obligation → Bool}
    {good : SPt → ArrivalAt σ → (SValuation → Prop) → Prop}
    (covered : ∀ p a inputs, SymRun σ code derives good p a inputs → ∃ st v, stateAt code derives p = some st ∧ inputs v ∧
      CoversUnder σ st a v ∧ CarriedHold σ st v a.entry a.store a.history)
    (laws : StateLaws σ) (formed : CodeFormed σ code derives)
    (wf : ∀ p st, stateAt code derives p = some st → st.WellFormed = true)
    (once : ∀ p st, stateAt code derives p = some st → OneEach st)
    {p q e : SPt} {acts eacts : List (Act σ)} {st est : State σ} {out : SValuation → Prop}
    (state : stateAt code derives q = some (header σ derives (est.applyAll eacts) h).readMeasures)
    (into : SymCode.into code q = .header e eacts h)
    (at_ : stateAt code derives p = some st) (enter : stateAt code derives e = some est)
    (edge : (e, eacts) = (p, acts) ∨ (p, acts) ∈ SymCode.nextInputs code q)
    (incoming : ∀ v, out v → CoversUnder σ (st.applyAll acts) a v →
      AtFormals (st.applyAll acts) v (Observing cuts row a))
    (run : SymRun σ code derives good q a (FromHeader (est.applyAll eacts) (st.applyAll acts) h a out))
    (given : FromHeader (est.applyAll eacts) (st.applyAll acts) h a out w)
    (after : CoversUnder σ (header σ derives (est.applyAll eacts) h).readMeasures a w) :
    AtFormals (header σ derives (est.applyAll eacts) h).readMeasures w (Observing cuts row a) := by
  obtain ⟨nexts, among, ok⟩ := formed_nexts formed state
  rw [into] at ok
  simp only [Into.formedIn, enter, Option.map_some, Option.getD_some, Bool.and_eq_true] at ok
  have front := (Grows.acts laws (wf e est enter) ok.1.1.1).two
  have valid : st.actsFormed acts = true := by
    rcases edge with eq | next
    · cases eq
      cases enter.symm.trans at_
      exact ok.1.1.1
    exact (formed_into formed state).1 p acts next st at_
  have wi := (Grows.acts laws (wf p st at_) valid).two
  have one := acts_once laws (Extend.wellFormed_iff.mp (wf p st at_)) valid (once p st at_)
  obtain ⟨_, _, first, _⟩ := DescribeProof.Headers.runs_from_first covered laws into
    enter state front ok.1.1.2 run rfl w given
  obtain ⟨v, hv, raw, keeps, _, own⟩ := given
  refine observation_edges derives laws front wi one ok.1.1.2 ?_ ok.2.2 first.covers
    (fun n hn => (first.inputs n hn).trans (keeps n hn).symm) raw (incoming v hv raw) keeps own after
  rcases edge with eq | next
  · cases eq
    cases enter.symm.trans at_
    exact .inl rfl
  exact .inr (among _ _ _ next at_)

end Kernel.ReferentVersions
