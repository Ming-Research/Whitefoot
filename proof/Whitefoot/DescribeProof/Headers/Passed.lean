module

public import Whitefoot.DescribeProof.ClauseReads.HeaderReads
public import Whitefoot.DescribeProof.Headers.Present
public import Whitefoot.DescribeProof.VersionsKept

/-!
# A listed version at the states an edge makes (part L8, #2265)

`Good` passes from the state an edge leaves to the one its point has:

- `grown_good`: a state with the older one's roots.
- `join_good`: a join, where the version is the one the arrival's own input has,
  or a joined one of the same content, listed only if each input's is.
- `enter_good` and `next_good`: a loop's header, whose version takes places from
  the store that are not all of the root (`header_split`). Over a back edge the
  version on entering is the one the header's last visit had.
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof StateProof.Growing StateProof.HeaderPlaces FormsProof
open RootKeys (version_has)
open StateProof.Extend (NodesKept WF wellFormed_iff)

variable {σ : StateSetting} {r : String} {pj : Option String} {cs : List ChangedPlace} {old : String} {plain : Prop}
  {a b : ArrivalAt σ} {before after : SValuation → Prop} {st T : State σ}

theorem nodes_kept (wf : WF T) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes) : NodesKept st T := by
  intro x n found
  rw [← ValueActs.name_of_node? found]
  exact node?_of_mem wf.nodup (sub n (List.mem_of_find?_eq_some found))

theorem grown_good (wf : WF st) (wfT : WF T) (hold : st.has old = true) (sub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (roots : ∀ o, T.rootVer r = some o → st.rootVer r = some o)
    (back : ∀ w, after w → w.took = b.took → w.place = b.place →
      ∃ v, before v ∧ v.took = a.took ∧ v.place = a.place ∧ KeepsInputs st v w)
    (good : Good r pj cs old plain st a before) : Good r pj cs old plain T b after := by
  intro w admits took place F kept o at_ L
  obtain ⟨v, holds, took', place', keeps⟩ := back w admits took place
  have at0 := roots o at_
  rw [content_carried wf.wellFormed wfT.wellFormed sub keeps hold,
    content_carried wf.wellFormed wfT.wellFormed sub keeps (version_has wf at0)]
  exact good v holds took' place' F (fun x n found => kept x n (nodes_kept wfT sub x n found)) o at0 L

/-! ## A join -/

open JoinStages JoinCovered in
/-- A root's version at a join is the one the arrival's own input has, or a
joined version of it and the other inputs' with its content. -/
theorem take_version {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {first J : State σ}
    {v : SValuation} (h : Take j fork inputs i k st first J v) {o : String} (at_ : J.rootVer r = some o) :
    ∃ e, st.rootVer r = some e ∧ contentIn (evalAll σ v J) o = contentIn (evalAll σ v st) e ∧
      (o = e ∨ ∃ ins ty, (⟨o, .ver (.joined j ins), ty⟩ : SNode σ) ∈ J.nodes ∧ e ∈ ins) := by
  have hw := h.wf st h.mem
  have mem : (r, o) ∈ J.roots := mem_of_lookup _ at_
  rw [h.grows.roots] at mem
  rcases joinVersions_roots j inputs _ _ h.baseHas (r, o) mem with ⟨q, hq, eq⟩ | ⟨hm, hno⟩
  · obtain ⟨e, hr⟩ := h.rootJoined q hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    refine ⟨e, hr.root, ?_, .inr ?_⟩
    · rw [← content_cases v hw h.jwf h.sub (.inl hr.version)]
      exact hr.content
    · obtain ⟨ty, typed⟩ := tyOf_of_has (h.baseHas q hq)
      refine ⟨_, ty, h.grows.nodes.subset (joinVersions_nodes j inputs _ _ h.baseHas (fun q' _ => h.baseNew q'.1)
        h.rootsOnce q hq ty typed), ?_⟩
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_map, h.input]
      simp [hr.root]
  · have hver : st.rootVer r = some o := by
      cases hall : (liveInputs σ inputs).all fun (_, s) => s.rootVer r == some o with
      | true => exact beq_iff_eq.1 (List.all_eq_true.1 hall (i, st) h.taken)
      | false =>
        have hj : (r, o) ∈ joinedRoots (liveInputs σ inputs) first :=
          List.mem_filter.2 ⟨hm, by show (!_) = true; rw [hall]; rfl⟩
        exact absurd rfl (hno (r, o) hj)
    exact ⟨o, hver, content_cases v hw h.jwf h.sub (.inl (has_of_isVer (wf_rootVer hw _ (mem_of_lookup _ hver)))),
      .inl rfl⟩

/-- An arrival at a join, over the state of the input it took. -/
theorem join_good (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true) {i : Nat}
    (input : inputs[i]? = some st) (took : b.took j = some i)
    (chooses : ∀ w : SValuation, w.took = b.took → w.choosesIn (join σ j fork inputs).readMeasures)
    (hold : st.has old = true)
    (back : ∀ w, after w → w.took = b.took → w.place = b.place →
      ∃ v, before v ∧ v.took = a.took ∧ v.place = a.place ∧ KeepsInputs st v w)
    (good : Good r pj cs old plain st a before) :
    Good r pj cs old plain (join σ j fork inputs).readMeasures b after := by
  intro w admits took' place F kept o at_ L
  obtain ⟨v, holds, tookV, placeV, keeps⟩ := back w admits took' place
  obtain ⟨k, first, take, wfJ, sub, roots, _⟩ :=
    join_taken laws formed wfs input (by rw [took']; exact took) (chooses w took')
  have hst := wfs st (List.mem_of_getElem? input)
  have wfT := wellFormed_iff.1 wfJ
  have nodes : ∀ n ∈ st.nodes, n ∈ (join σ j fork inputs).readMeasures.nodes := fun n mem => sub n (take.sub n mem)
  have at' : (joinWhole σ j fork inputs).rootVer r = some o := by
    rw [← at_]
    unfold State.rootVer
    rw [roots]
  obtain ⟨e, root, content, from_⟩ := take_version take at'
  have has := version_has (wellFormed_iff.1 hst) root
  have listed : o = old ∨ Lists F r pj cs old e .listed := by
    rcases from_ with rfl | ⟨ins, ty, mem, mine⟩
    · exact .inr L
    · by_cases ne : o = old
      · exact .inl ne
      · obtain ⟨known, prev, ok⟩ := L.out (kept _ _ (node?_of_mem wfT.nodup (sub _ mem))) ne
        simp only [Ver.differing] at ok
        split at ok
        · next all => exact .inr (prev _ _ (beq_iff_eq.1 (List.all_eq_true.1 all e mine)))
        · cases ok
  rcases listed with rfl | listed
  · exact .refl _
  · rw [content_carried hst wfJ nodes keeps hold,
      content_cases w take.jwf wfJ sub (.inl (version_has (wellFormed_iff.1 take.jwf) at')), content,
      content_carried hst hst (fun _ h => h) keeps has]
    exact good v holds tookV placeV F (fun x n found => kept x n (nodes_kept wfT nodes x n found)) e root listed

/-! ## A loop's header -/

section Header

variable {E input : State σ} {h : HeaderInfo} {nexts : List (State σ)}

open Iterations HeaderSummary in
/-- A root's version at a header: the entering one, the header's of the listed
places, or one with a value of its own. -/
theorem header_version (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (wfE : E.WellFormed = true)
    (formed : h.formedIn E nexts = true) {o : String}
    (at_ : (header σ derives E h).readMeasures.rootVer r = some o) :
    E.rootVer r = some o ∨
      (∃ ev ty, E.rootVer r = some ev ∧ (⟨o, .ver (.header ev (patterns h r) (E.projectionOf r).isSome), ty⟩ : SNode σ) ∈
        (header σ derives E h).readMeasures.nodes) ∨
      ∃ x ty, (⟨o, .ver (.value x), ty⟩ : SNode σ) ∈ (header σ derives E h).readMeasures.nodes := by
  have made := header_made laws derives wfE formed
  have reads := ClauseReads.headerReads laws derives wfE formed
  have h2 := Extend.headerValues_wf laws derives (wellFormed_iff.1 wfE) (Extend.headerOk_of formed)
  have h3 := FormsProof.header_quiet laws derives h2.2
  have more := StateProof.measuresCover laws (Extend.header_wf laws derives h2.2).2.wellFormed
  have nodes : ∀ n ∈ (headerValues σ derives E h).nodes, n ∈ (header σ derives E h).readMeasures.nodes :=
    fun n mem => more.2.1.1.1 n (h3.adds.nodes n mem)
  have same : (header σ derives E h).readMeasures.rootVer r = (headerValues σ derives E h).rootVer r := by
    unfold State.rootVer
    rw [(readMeasures_kept (header σ derives E h)).roots, h3.roots]
  rw [same] at at_
  by_cases counter : ∃ b, h.counted = some b ∧ r = b.root
  · obtain ⟨b, counted, rfl⟩ := counter
    obtain ⟨tl, C, _⟩ := reads.counter b counted
    obtain rfl := Option.some.inj (at_.symm.trans C.root)
    exact .inr (.inr ⟨b.value, tl, nodes _ (node?_mem C.node).1⟩)
  rw [reads.roots r fun b counted eq => counter ⟨b, counted, eq⟩] at at_
  cases summed : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ls⟩, mem, eq⟩ := List.any_eq_true.1 summed
    have eq : r' = r := beq_iff_eq.1 eq
    subst eq
    obtain ⟨ty, _, S⟩ := (summariesShape (headerFormed_of formed)).done _ _ mem
    have named : o = versionName h r' := S.root (r', o) (mem_of_lookup _ at_) rfl
    rw [named]
    exact .inr (.inr ⟨_, ty, made.sub _ (List.mem_of_find?_eq_some S.version)⟩)
  | false =>
    by_cases written : ∀ w ∈ h.writes, w.1 ≠ r
    · rw [HeaderBinder.headerSummaries_rootVer summed written] at at_
      exact .inl at_
    · rcases root_cases wfE (headerParts_of laws formed) (mem_of_lookup _ at_) summed with
        ⟨_, none_⟩ | ⟨_, ev, ty, root, _, named, node⟩
      · refine absurd (fun w mem eq => ?_) written
        have mem : w.2 ∈ patterns h r := List.mem_map.2 ⟨w, List.mem_filter.2 ⟨mem, beq_iff_eq.2 eq⟩, rfl⟩
        rw [show patterns h r = [] from none_] at mem
        cases mem
      · have named : o = versionName h r := named
        rw [named]
        exact .inr (.inl ⟨ev, ty, root, made.sub _ node⟩)

open Iterations in
/-- A header's version whose listed places are parts has parts where the
entering one does. -/
theorem header_stay {S : State σ} (wf : S.WellFormed = true) (w : SValuation) {name ev : String}
    {pats : List ChangedPlace} {p : Bool} {ty : σ.Ty}
    (mem : (⟨name, .ver (.header ev pats p), ty⟩ : SNode σ) ∈ S.nodes) (part : ¬ pats.any (·.whole) = true) :
    Stay plain (contentIn (evalAll σ w S) ev) (contentIn (evalAll σ w S) name) := by
  rw [header_content wf w mem, ite_eq_right part]
  split
  · next o t x content _ _ =>
    rw [Writes.contentValue_eq] at content
    exact .owned (CallWrites.owned_of_some content) rfl
  · exact .refl _

/-- A listed version at a header is the entering state's, `old` itself, or one
with parts where the entering state's has them, which is listed too. -/
theorem header_split (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (parts : PartsOnly cs)
    (wfE : E.WellFormed = true) (formed : h.formedIn E nexts = true) {F : State σ}
    (kept : NodesKept (header σ derives E h).readMeasures F) {o : String}
    (at_ : (header σ derives E h).readMeasures.rootVer r = some o) (L : Lists F r pj cs old o .listed) :
    o = old ∨ ∃ ev, E.rootVer r = some ev ∧ Lists F r pj cs old ev .listed ∧
      ∀ w, Stay plain (contentIn (evalAll σ w (header σ derives E h).readMeasures) ev)
        (contentIn (evalAll σ w (header σ derives E h).readMeasures) o) := by
  have wfT := (header_made laws derives wfE formed).wf
  have nodup := (wellFormed_iff.1 wfT).nodup
  by_cases ne : o = old
  · exact .inl ne
  refine .inr ?_
  rcases header_version laws derives wfE formed at_ with same | ⟨ev, ty, root, mem⟩ | ⟨x, ty, mem⟩
  · exact ⟨o, same, L, fun _ => .refl _⟩
  · obtain ⟨known, prev, ok⟩ := L.out (kept _ _ (node?_of_mem nodup mem)) ne
    simp only [Ver.differing] at ok
    split at ok
    · next all =>
      obtain ⟨all, listed⟩ := Bool.and_eq_true_iff.1 all
      refine ⟨ev, root, prev _ _ (beq_iff_eq.1 (Bool.and_eq_true_iff.1 all).1), fun w => header_stay wfT w mem ?_⟩
      intro whole
      obtain ⟨c, hc, is⟩ := List.any_eq_true.1 whole
      refine parts.no_root listed ?_
      rw [← ChangedPlace.eq_of_whole is]
      exact hc
    · cases ok
  · obtain ⟨known, _, ok⟩ := L.out (kept _ _ (node?_of_mem nodup mem)) ne
    exact absurd ok plain_not_listed

/-- An arrival at a header from the state entering the loop. -/
theorem enter_good (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (parts : PartsOnly cs)
    (wfE : E.WellFormed = true) (formed : h.formedIn E nexts = true) (hold : E.has old = true)
    (good : Good r pj cs old plain E a before) :
    Good r pj cs old plain (header σ derives E h).readMeasures a (FromHeader E E h a before) := by
  rintro w ⟨v, holds, covers, keeps, _⟩ _ _ F kept o at_ L
  have made := header_made laws derives wfE formed
  rcases header_split laws derives parts wfE formed kept at_ L with rfl | ⟨ev, root, listed, stay⟩
  · exact .refl _
  · refine Stay.trans ?_ (stay w)
    rw [content_carried wfE made.wf made.enters keeps hold,
      content_carried wfE made.wf made.enters keeps (version_has (wellFormed_iff.1 wfE) root)]
    exact good v holds covers.1 covers.2.1 F
      (fun x n found => kept x n (nodes_kept (wellFormed_iff.1 made.wf) made.enters x n found)) ev root listed

/-- An arrival at a header over a back edge, from the header's last visit. -/
theorem next_good (laws : StateLaws σ) (derives : State σ → Obligation → Bool) (parts : PartsOnly cs)
    (wfE : E.WellFormed = true) (formed : h.formedIn E nexts = true) (hold : E.has old = true)
    {prev : ArrivalAt σ} {last : SValuation → Prop}
    (again : ∀ v, before v → CoversUnder σ input a v → ∃ u, last u ∧ u.took = prev.took ∧ u.place = prev.place ∧
      KeepsInputs E u v)
    (good : Good r pj cs old plain (header σ derives E h).readMeasures prev last) :
    Good r pj cs old plain (header σ derives E h).readMeasures a (FromHeader E input h a before) := by
  rintro w ⟨v, holds, covers, keeps, _⟩ _ _ F kept o at_ L
  have made := header_made laws derives wfE formed
  obtain ⟨u, admits, took, place, first⟩ := again v holds covers
  rcases header_split laws derives parts wfE formed kept at_ L with rfl | ⟨ev, root, _, stay⟩
  · exact .refl _
  · refine Stay.trans ?_ (stay w)
    have has := version_has (wellFormed_iff.1 wfE) root
    have both : KeepsInputs E u w := fun n mem => (first n mem).trans (keeps n mem)
    have entering : ∀ {y : String}, E.has y = true →
        contentIn (evalAll σ w (header σ derives E h).readMeasures) y =
          contentIn (evalAll σ u (header σ derives E h).readMeasures) y := fun has' => by
      rw [content_carried wfE made.wf made.enters both has',
        content_cases u wfE made.wf made.enters (.inl has')]
    rw [entering hold, entering has]
    exact (good u admits took place F kept o at_ L).trans (stay u).symm

end Header

end Kernel.DescribeProof.Headers
