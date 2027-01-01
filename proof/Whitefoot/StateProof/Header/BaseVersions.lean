module

public import Whitefoot.StateProof.Header.Iterations

/-! # Root versions before the header binds its counter [STATE-5] -/

@[expose] public section

namespace Kernel.StateProof.HeaderBinder

open Growing Extend HeaderSummary

variable {σ : StateSetting}

/-! ## The roots of the header's versions and summaries -/

/-- A root the loop neither writes nor summarizes keeps its version. -/
theorem headerSummaries_rootVer {entering : State σ} {h : HeaderInfo} {r : String}
    (hs : h.summaries.any (·.1 == r) = false) (hw : ∀ w ∈ h.writes, w.1 ≠ r) :
    (headerSummaries entering h).rootVer r = entering.rootVer r := by
  refine headerSummaries_inv (fun st => st.rootVer r = entering.rootVer r)
    (fun st name k ty h1 => (addNode_rootVer st name k ty r).trans h1)
    (fun st name sv ty h1 => (addValue_rootVer st name sv ty r).trans h1) (fun st r' ver hr h1 => ?_) rfl
  refine (setRoot_rootVer_ne st ver fun he => ?_).trans h1
  subst he
  rcases hr with hr | hr
  · unfold HeaderInfo.overlayRoots at hr
    obtain ⟨w, hm, he⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 hr).1)
    exact hw w hm he
  · rw [hs] at hr
    cases hr

theorem headerSummaries_hasRoot {entering : State σ} {h : HeaderInfo} {r : String}
    (h0 : (entering.rootVer r).isSome = true) : ((headerSummaries entering h).rootVer r).isSome = true := by
  refine headerSummaries_inv (fun st => (st.rootVer r).isSome = true)
    (fun st name k ty h1 => by rw [addNode_rootVer]; exact h1)
    (fun st name sv ty h1 => by rw [addValue_rootVer]; exact h1) (fun st r' ver _ h1 => ?_) h0
  by_cases he : r = r'
  · subst he
    rw [setRoot_rootVer_self]
    rfl
  · rw [setRoot_rootVer_ne st ver he]
    exact h1

/-- The type of a root's version is the one `versionType` gives the root. -/
theorem type_of_version {st : State σ} (w : WF st) {r ver : String} {ty : σ.Ty} (hv : st.rootVer r = some ver)
    (ht : st.tyOf ver = some ty) : st.versionType r [] = some ty := by
  obtain ⟨⟨nm, kind, t⟩, v, hn, hk⟩ := isVer_iff.1 (w.rootsVer (r, ver) (mem_of_lookup _ hv))
  have hk' : kind = .ver v := hk
  subst hk'
  have hn' : st.node? ver = some ⟨nm, .ver v, t⟩ := hn
  rw [tyOf_of_node? hn'] at ht
  unfold State.versionType
  rw [hv, Option.bind_some, hn']
  exact ht

/-- The header's versions and summaries give each root of the entering state
a version of the type it has there. -/
theorem summaries_typed (hl : StateLaws σ) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hw : entering.WellFormed = true) (hf : h.formedIn entering nexts = true) {r ev : String} {ty : σ.Ty}
    (hv : entering.rootVer r = some ev) (ht : entering.tyOf ev = some ty) :
    ∃ sv, (headerSummaries entering h).rootVer r = some sv ∧ (headerSummaries entering h).tyOf sv = some ty := by
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.1
    (headerSummaries_hasRoot (entering := entering) (h := h) (r := r) (by rw [hv]; rfl))
  refine ⟨sv, hsv, ?_⟩
  have hmem : (r, sv) ∈ (headerSummaries entering h).roots := mem_of_lookup _ hsv
  cases hs : h.summaries.any (·.1 == r) with
  | true =>
    obtain ⟨⟨r', ts⟩, hp, he⟩ := List.any_eq_true.1 hs
    have he' : r' = r := beq_iff_eq.1 he
    subst he'
    obtain ⟨ty', ht', hS⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of hf)).done _ _ hp
    obtain ⟨ev', hv', hty'⟩ := version_of_type ht'
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    obtain rfl := Option.some.inj (ht.symm.trans hty')
    have h5 : sv = HeaderSummary.versionName h r' := hS.root _ hmem rfl
    rw [h5]
    exact tyOf_of_node? hS.version
  | false =>
    rcases Iterations.root_cases hw (Iterations.headerParts_of hl hf) hmem hs with
      ⟨_, hp⟩ | ⟨_, ev', ty', h1, h2, h3, h4⟩
    · have hn : ∀ x ∈ h.writes, x.1 ≠ r := by
        intro x hx he
        have h6 : x ∈ h.writes.filter (·.1 == r) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 he⟩
        rw [List.map_eq_nil_iff.1 hp] at h6
        cases h6
      rw [headerSummaries_rootVer hs hn, hv] at hsv
      rw [← Option.some.inj hsv]
      exact hm.rooted.adds.kept.tyOf _ ht
    · have h6 : entering.tyOf ev = some ty' := by
        rw [Option.some.inj (hv.symm.trans h1)]
        exact h2
      obtain rfl := Option.some.inj (ht.symm.trans h6)
      have h5 : sv = HeaderSummary.versionName h r := h3
      rw [h5]
      exact tyOf_of_mem hm.wf.nodup h4

/-- The root used for a reference can have its own summary.
In that case use the base version preceding that summary. -/
theorem typed_base {E : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (laws : StateLaws σ) (wf : E.WellFormed = true) (formed : h.formedIn E nexts = true)
    {root ev : String} {ty : σ.Ty}
    (hr : E.rootVer root = some ev) (ht : E.tyOf ev = some ty) :
    ∃ bv, (headerBases E h).rootVer root = some bv ∧ (headerSummaries E h).tyOf bv = some ty ∧
      (h.summaries.any (·.1 == root) = false → (headerSummaries E h).rootVer root = some bv) := by
  have sh := summariesShape (headerFormed_of formed)
  cases hs : h.summaries.any (·.1 == root) with
  | true =>
    have hm : root ∈ h.summaries.map (·.1) := by
      obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hs
      exact List.mem_map.2 ⟨x, hx, beq_iff_eq.1 he⟩
    exact ⟨ev, (sh.summarized root hm).trans hr,
      (headerSummaries_made laws (wellFormed_iff.1 wf) (headerOk_of formed)).rooted.adds.kept.tyOf _ ht,
      fun h => by cases h⟩
  | false =>
    obtain ⟨sv, h1, h2⟩ := summaries_typed laws wf formed hr ht
    have hm : root ∉ h.summaries.map (·.1) := by
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
      exact List.any_eq_false.1 hs x hx (beq_iff_eq.2 he)
    exact ⟨sv, (sh.others root hm).symm.trans h1, h2, fun _ => h1⟩

end Kernel.StateProof.HeaderBinder

namespace Kernel.FormsProof

open StateProof StateProof.Growing

variable {σ : StateSetting}

/-- A larger state's contents under a valuation that keeps the smaller one's
inputs are the smaller one's. -/
theorem content_carried {S T : State σ} (hS : S.WellFormed = true) (hT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation} (keeps : KeepsInputs S v w) {y : String}
    (has : S.has y = true) : contentIn (evalAll σ w T) y = contentIn (evalAll σ v S) y := by
  obtain ⟨n, mem, rfl⟩ := node_of_has has
  rw [content_sub w hS hT sub n mem, keeps n mem]

end Kernel.FormsProof
