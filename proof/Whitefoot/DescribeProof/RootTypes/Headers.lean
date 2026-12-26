import Whitefoot.DescribeProof.RootTypes.Kept
import Whitefoot.StateProof.Header.Binder
import Whitefoot.StateProof.PointReads

/-!
# What a loop's header does to the types of a state's roots (#2031)

A header gives each root the loop writes or summarizes a version of its old
one's type (`rootTyOf_summaries`). Its counted binder has the type of the value
read for the lower endpoint, which is that of the root the endpoint names
(`valuesFor_typed`). `rootTyOf_header` puts the two together.
-/

namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-! ## The types of the names a map gives -/

/-- Each name a map gives is mapped to a value of the type of the name's root. -/
def NamesTyped (st0 : State σ) (r : State σ × ReadMap) : Prop :=
  ∀ y v, r.2.name y = some v → ∃ root ty, st0.names.lookup y = some root ∧ st0.rootTyOf root = some ty ∧
    r.1.tyOf v = some ty

/-- The value the read of a whole version is named by has the version's type. -/
theorem headName_typed (hl : StateLaws σ) {t : State σ} (w : WF t) {r ver : String} {ty : σ.Ty}
    (hs : PointReads.headState t r ver = t.readVer (t.readKey ver []) ver []) (hT : WF (PointReads.headState t r ver))
    (hty : t.tyOf ver = some ty) :
    (PointReads.headState t r ver).tyOf (PointReads.headName t r ver) = some ty := by
  have hty' : (t.tyOf ver).bind (fun b => pathTy σ b (SPath.canonical [] t.canon)) = some ty := by
    rw [hty]
    rfl
  have hn := ReadKey.readKey_read (ver := ver) (p := []) w.wellFormed (Grow.refl t) (fun _ h => nomatch h)
  unfold PointReads.headName
  rw [hs] at hT ⊢
  generalize t.readKey ver [] = name at hn hT ⊢
  rcases hn with ⟨h1, h2, _⟩ | ⟨n, hn, rfl, hk⟩
  · obtain ⟨n, hn, e1, e2, _⟩ := readVer_found hl (readable_of_wf w.wellFormed) h1 h2 hty'
    rw [← e1, tyOf_of_mem hT.nodup hn, e2]
  · have hnt : n.ty = ty := by
      have h1 := w.kinds n hn
      unfold kindOk at h1
      rw [hk] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [hty] at h2
      exact (hl.same_ty _ _ h2).symm
    have hh : t.has n.name = true := has_of_mem hn
    have hfree : NameFree t n.name := fun h => by rw [hh] at h; cases h
    have g := grow_readVer hfree ver []
    rw [hT.canon (g.has hh), tyOf_of_mem hT.nodup (g.mem n hn), hnt]

theorem nameStep_typed (hl : StateLaws σ) {st0 t : State σ} {m : ReadMap} (w0 : WF st0) (ev : String → Option String)
    (hinv : MapInv st0 (t, m) ∧ NamesInv (t, m)) (h : NamesTyped st0 (t, m)) (x : String) :
    NamesTyped st0 (nameStep ev (t, m) x) := by
  have w : WF t := hinv.1.wf
  have wT : WF (nameStep ev (t, m) x).1 := (nameStep_inv hl ev hinv x).1.wf
  have g := PointReads.name_grow ev w.wellFormed m x
  have up : ∀ {u : State σ}, Grow u (nameStep ev (t, m) x).1 → ∀ {v : String} {ty : σ.Ty}, u.tyOf v = some ty →
      (nameStep ev (t, m) x).1.tyOf v = some ty := by
    intro u gu v ty hv
    obtain ⟨n, hn, hnt⟩ := node?_of_tyOf hv
    obtain ⟨h1, h2⟩ := node?_mem hn
    rw [← h2, tyOf_of_mem wT.nodup (gu.mem n h1), hnt]
  intro y v hy
  by_cases hyx : y = x
  · subst hyx
    by_cases hres : ∃ r ver, t.names.lookup y = some r ∧ t.rootVer r = some ver
    · obtain ⟨r, ver, h1, h2⟩ := hres
      have hver := wf_rootVer w.wellFormed _ (mem_of_lookup _ h2)
      obtain ⟨ty, hty⟩ := Writes.version_typed w h2
      have e := PointReads.nameStep_resolved (ev := ev) (m := m) h1 h2 hver
      have tg := PointReads.tail_grow ev (PointReads.headState t r ver)
        (PointReads.headMap m y (PointReads.headName t r ver)) y (PointReads.headName t r ver)
      have hp : t.projectionOf r = none := by
        unfold State.projectionOf
        rw [formal?_of_name h1]
        rfl
      have hs : PointReads.headState t r ver = t.readVer (t.readKey ver []) ver [] := by
        simp only [PointReads.headState, State.readInto, h2, hp]
      have hT : WF (PointReads.headState t r ver) := by
        rw [hs]
        exact (readVer_wf hl w (readKey_name hl w ver []) hver (fun i hi => by cases hi)).wf
      have hv : v = PointReads.headName t r ver := by
        rw [e, tg.2.1.name] at hy
        have hy' : (if (y == y) = true then some (PointReads.headName t r ver) else m.name y) = some v := hy
        rw [ite_eq_left (beq_self_eq_true y)] at hy'
        exact (Option.some.inj hy').symm
      refine ⟨r, ty, by rw [← hinv.1.quiet.names]; exact h1,
        (rootTyOf_quiet w0 hinv.1.quiet r).symm.trans (rootTyOf_some h2 hty), ?_⟩
      rw [hv]
      refine up ?_ (headName_typed hl w hs hT hty)
      rw [e]
      exact tg.1
    · have he := PointReads.nameStep_unresolved (ev := ev) (m := m) fun r ver h1 h2 => hres ⟨r, ver, h1, h2⟩
      rw [he] at hy ⊢
      exact h y v hy
  · rw [g.name y hyx] at hy
    obtain ⟨r, ty, h1, h2, h3⟩ := h y v hy
    exact ⟨r, ty, h1, h2, up g.grow h3⟩

/-- Each name `State.valuesFor` maps has the type of the name's root. -/
theorem valuesFor_typed (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String) (ev : String → Option String)
    (requests : Option (List ReadUse)) : NamesTyped st (st.valuesFor xs ev requests) := by
  rw [valuesFor_eq]
  exact (foldl_inv (fun r => (MapInv st r ∧ NamesInv r) ∧ NamesTyped st r) _
    (fun r x _ hr => ⟨nameStep_inv hl ev hr.1 x, nameStep_typed hl w ev hr.1 hr.2 x⟩) _
    ⟨⟨MapInv.start w rfl, fun _ _ h => by cases h⟩, fun _ _ h => by cases h⟩).2

/-! ## The header -/

/-- The header's versions and summaries give no root a type it did not have. -/
theorem rootTyOf_summaries (hl : StateLaws σ) {st : State σ} (w : WF st) {h : HeaderInfo} {nexts : List (State σ)}
    (hf : h.formedIn st nexts = true) {r : String} {ty : σ.Ty} (hr : (headerSummaries st h).rootTyOf r = some ty) :
    st.rootTyOf r = some ty := by
  cases h0 : st.rootTyOf r with
  | some t =>
    obtain ⟨ev, hv, ht⟩ := rootTyOf_ver h0
    obtain ⟨sv, h1, h2⟩ := HeaderBinder.summaries_typed hl w.wellFormed hf hv ht
    rw [rootTyOf_some h1 h2] at hr
    exact hr
  | none =>
    have hno : ∀ ev, st.rootVer r ≠ some ev := by
      intro ev he
      obtain ⟨t, ht⟩ := Writes.version_typed w he
      rw [rootTyOf_some he ht] at h0
      cases h0
    obtain ⟨sv, hv, _⟩ := rootTyOf_ver hr
    rcases Iterations.headerSummaries_roots st h (r, sv) (mem_of_lookup _ hv) with ⟨⟨r', ts⟩, hx, he⟩ | hm
    · have he' : r' = r := he
      subst he'
      obtain ⟨_, ht', _⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of hf)).done _ _ hx
      obtain ⟨ev, hv', _⟩ := HeaderSummary.version_of_type ht'
      exact absurd hv' (hno ev)
    · rw [Iterations.headerBases_roots] at hm
      have P := Iterations.headerParts_of hl hf
      rcases Iterations.versions_roots st h h.overlayRoots st P.nodup P.fresh
          (fun rv hrv => has_of_isVer (w.rootsVer rv hrv)) (r, sv) hm with ⟨_, hm⟩ | ⟨_, ev, _, hv', _⟩
      · cases hq : st.rootVer r with
        | none => exact absurd hq (lookup_ne_none _ hm)
        | some ev => exact absurd hq (hno ev)
      · exact absurd hv' (hno ev)

/-- The header's values give a root a version only where it is the counted
binder's, and then at the type of the root its lower endpoint names. -/
theorem headerValues_roots (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    {h : HeaderInfo} {nexts : List (State σ)} (hf : h.formedIn st nexts = true) :
    (headerValues σ derives st h).roots = (headerSummaries st h).roots ∨
      ∃ b root t, h.counted = some b ∧ st.names.lookup b.lower = some root ∧ st.rootTyOf root = some t ∧
        (headerValues σ derives st h).roots = (b.root, b.ver) :: (headerSummaries st h).roots.filter (·.1 != b.root) ∧
        (⟨b.ver, .ver (.value b.value), t⟩ : SNode σ) ∈ (headerValues σ derives st h).nodes := by
  have hm := headerSummaries_made hl w (headerOk_of hf)
  unfold headerValues
  dsimp only
  cases hc : h.counted with
  | none => exact Or.inl rfl
  | some b =>
    dsimp only
    obtain ⟨⟨f1, hv0⟩, ⟨f2, hv1⟩, hne⟩ := HeaderBinder.binder_new hl w.wellFormed hf hc
    have hE := valuesFor_empty hl hm.wf [b.lower, b.upper]
    have hT := valuesFor_typed hl hm.wf [b.lower, b.upper] (fun _ => none) (some [])
    have hQ := (valuesFor_inv hl hm.wf [b.lower, b.upper] (fun _ => none) (some [])).quiet
    generalize (headerSummaries st h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = p at hE hT hQ ⊢
    obtain ⟨s, m⟩ := p
    have hq : s.roots = (headerSummaries st h).roots := hQ.roots
    dsimp only
    cases hlo : m.name b.lower with
    | none => cases m.name b.upper <;> exact Or.inl hq
    | some lo =>
      cases m.name b.upper with
      | none => exact Or.inl hq
      | some hi =>
        dsimp only
        obtain ⟨root, t, h1, h2, h3⟩ := hT _ _ hlo
        have h3' : s.tyOf lo = some t := h3
        rw [h3']
        dsimp only
        have w1 : Unused s b.value := hE.unused _ (fresh_parts f1).2.2.1 hv0
        have w2 : Unused s b.ver := hE.unused _ (fresh_parts f2).2.2.1 hv1
        obtain ⟨terms, hA⟩ := HeaderBinder.binderValue_added (b := b) (ty := t) w1.new (w2.addValue hne .own t).new
        have hB := HeaderBinder.binderFacts_added hA (h.name ++ " binder lower") (h.name ++ " binder upper") lo hi
          (derives st (.holds .headerInvariant 0 (.rel (.cmp .le (.name b.lower) (.name b.upper))) none))
        have hin : ∀ L : List (SNode σ), L = ⟨b.ver, .ver (.value b.value), t⟩ :: ⟨b.value, .val .own, t⟩ :: s.nodes →
            ⟨b.ver, .ver (.value b.value), t⟩ ∈ L := by
          rintro _ rfl
          exact List.mem_cons_self
        refine Or.inr ⟨b, root, t, rfl, ?_, rootTyOf_summaries hl w hf h2, ?_, hin _ hB.nodes⟩
        · rw [← hm.rooted.names]
          exact h1
        · rw [← hq]
          exact hB.roots

/-- A type a root has after a loop's header is one it had, or, for the counted
binder, that of the root its lower endpoint names. -/
theorem rootTyOf_header (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    {h : HeaderInfo} {nexts : List (State σ)} (hf : h.formedIn st nexts = true) {r : String} {ty : σ.Ty}
    (hr : (header σ derives st h).rootTyOf r = some ty) :
    st.rootTyOf r = some ty ∨ ∃ b root, h.counted = some b ∧ r = b.root ∧ st.names.lookup b.lower = some root ∧
      st.rootTyOf root = some ty := by
  have ok := headerOk_of hf
  have wS := (headerSummaries_made hl w ok).wf
  obtain ⟨A, wV⟩ := headerValues_wf hl derives w ok
  rw [rootTyOf_quiet wV (header_wf hl derives wV).1] at hr
  rcases headerValues_roots hl derives w hf with e | ⟨b, root, t, hc, h1, h2, e, hn⟩
  · rw [rootTyOf_same wS A.kept (HeaderSummary.rootVer_of_roots e r)] at hr
    exact Or.inl (rootTyOf_summaries hl w hf hr)
  · have e' : ∀ r, (headerValues σ derives st h).rootVer r =
        ((headerSummaries st h).setRoot b.root b.ver).rootVer r := HeaderSummary.rootVer_of_roots e
    by_cases he : r = b.root
    · rw [he, rootTyOf_some ((e' _).trans (setRoot_rootVer_self _ _ _)) (tyOf_of_mem wV.nodup hn)] at hr
      exact Or.inr ⟨b, root, hc, he, h1, h2.trans hr⟩
    · rw [rootTyOf_same wS A.kept ((e' r).trans (setRoot_rootVer_ne _ _ he))] at hr
      exact Or.inl (rootTyOf_summaries hl w hf hr)

end Kernel.DescribeProof.RootTypes
