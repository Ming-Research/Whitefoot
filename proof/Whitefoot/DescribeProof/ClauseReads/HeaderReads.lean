module

public import Whitefoot.DescribeProof.ClauseReads.Selected
public import Whitefoot.StateProof.Header.Invariants

/-!
# The names, roots and versions of a loop's header (part L8)

What a formed header gives of its state (`headerValues`) without an arrival the
state covers: the counted binder's version has the endpoints' type, since the
read of an endpoint gives a value of its version's type (`whole_type`), and
every other name and root is as the header's versions and summaries have it
(`HeaderReads`, `headerReads`). A root those have is one of the entering state,
at its type (`summary_root`). The version of a summarized root follows the
summary, whose selected target the agreement with the arrival checked
(`summary_selected`).
-/

@[expose] public section


namespace Kernel
namespace ClauseReads

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderBinder
open StateProof.HeaderSummary (version_of_type)
open StateProof.HeaderInvariants (root_typed)

variable {σ : StateSetting}

/-! ## The type of a name's value -/

/-- The read of a whole version gives a value of the version's type. -/
theorem whole_type (hl : StateLaws σ) {t : State σ} (w : WF t) {ver : String} (hver : t.isVer ver = true) {ty : σ.Ty}
    (hty : t.tyOf ver = some ty) :
    (t.readVer (t.readKey ver []) ver []).tyOf
      ((t.readVer (t.readKey ver []) ver []).canon (t.readKey ver [])) = some ty := by
  have hwT := (readVer_wf hl w (readKey_name hl w ver []) hver (fun i hi => by cases hi)).wf.wellFormed
  have G := grow_readVer (ReadKey.readKey_free t ver []) ver []
  have hname := ReadKey.readKey_read (ver := ver) (p := []) hwT G (fun _ h => nomatch h)
  have hty' : (t.tyOf ver).bind (fun b => pathTy σ b (SPath.canonical [] t.canon)) = some ty := by
    rw [hty]
    rfl
  rcases hname with ⟨hhas, hal, _⟩ | ⟨n, hn, hnn, hk⟩
  · obtain ⟨n, hn, hnn, hnt, _⟩ := readVer_found hl (G.readable hwT) hhas hal hty'
    rw [← hnn, ← hnt]
    exact tyOf_of_mem (wf_parts hwT).1 hn
  · have hmem := G.mem n hn
    have hnt : n.ty = ty := by
      have h1 := w.kinds n hn
      unfold StateProof.Extend.kindOk at h1
      rw [hk] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [hty] at h2
      exact (hl.same_ty _ _ h2).symm
    have hc : (t.readVer (t.readKey ver []) ver []).canon (t.readKey ver []) = n.name :=
      (congrArg (t.readVer (t.readKey ver []) ver []).canon hnn.symm).trans (canon_of_has hwT (has_of_mem hmem))
    rw [hc, ← hnt]
    exact tyOf_of_mem (wf_parts hwT).1 hmem

/-- Each value a map gives a name is of the type of the version of the name's
root. -/
structure NamesTyped (st0 : State σ) (r : State σ × ReadMap) : Prop where
  map : MapInv st0 r
  names : NamesInv r
  typed : ∀ x y, r.2.name x = some y → ∃ rt ver ty, st0.names.lookup x = some rt ∧ st0.rootVer rt = some ver ∧
    st0.tyOf ver = some ty ∧ r.1.tyOf y = some ty

theorem nameStep_typed (hl : StateLaws σ) {st0 : State σ} (w0 : WF st0) (ev : String → Option String)
    {acc : State σ × ReadMap} (h : NamesTyped st0 acc) (x : String) : NamesTyped st0 (nameStep ev acc x) := by
  obtain ⟨t, m⟩ := acc
  have w : WF t := h.map.wf
  have quiet : Quiet st0 t := h.map.quiet
  have inv := nameStep_inv hl ev ⟨h.map, h.names⟩ x
  refine ⟨inv.1, inv.2, fun y z hy => ?_⟩
  by_cases hres : ∃ r ver, t.names.lookup x = some r ∧ t.rootVer r = some ver
  · obtain ⟨r, ver, hx, hr⟩ := hres
    have g := PointReads.name_grow ev w.wellFormed m x
    have hwT : (nameStep ev (t, m) x).1.WellFormed = true := WF.wellFormed inv.1.wf
    by_cases hyx : y = x
    · subst hyx
      have hver := wf_rootVer w.wellFormed _ (mem_of_lookup _ hr)
      obtain ⟨ty, hty⟩ := root_typed w hr
      have head : (PointReads.headState t r ver).tyOf (PointReads.headName t r ver) = some ty := by
        have hs : PointReads.headState t r ver = t.readVer (t.readKey ver []) ver [] := by
          have hp : t.projectionOf r = none := by
            unfold State.projectionOf
            rw [formal?_of_name hx]
            rfl
          unfold PointReads.headState
          simp only [State.readInto, hr, hp]
        unfold PointReads.headName
        rw [hs]
        exact whole_type hl w hver hty
      have hstep := PointReads.nameStep_resolved (ev := ev) (m := m) hx hr hver
      rw [hstep] at hy hwT ⊢
      obtain ⟨g1, g2, _⟩ := PointReads.tail_grow ev (PointReads.headState t r ver)
        (PointReads.headMap m y (PointReads.headName t r ver)) y (PointReads.headName t r ver)
      rw [g2.name] at hy
      have hz : PointReads.headName t r ver = z := by
        have h1 : (if (y == y) = true then some (PointReads.headName t r ver) else m.name y) = some z := hy
        rw [beq_self_eq_true] at h1
        exact Option.some.inj h1
      subst hz
      refine ⟨r, ver, ty, ?_, ?_, ?_, (g1.tyOf hwT (has_of_tyOf head)).trans head⟩
      · rw [← quiet.names]
        exact hx
      · rw [← quiet.rootVer]
        exact hr
      · obtain ⟨ty', hty'⟩ := root_typed w0 ((quiet.rootVer r).symm.trans hr)
        rw [hty', ← quiet.adds.kept.tyOf ty' hty', hty]
    · have hy' : m.name y = some z := (g.name y hyx).symm.trans hy
      obtain ⟨rt, ver', ty, h1, h2, h3, h4⟩ := h.typed y z hy'
      exact ⟨rt, ver', ty, h1, h2, h3, (g.grow.tyOf hwT (has_of_tyOf h4)).trans h4⟩
  · have same : nameStep ev (t, m) x = (t, m) :=
      PointReads.nameStep_unresolved fun r ver hx hr => hres ⟨r, ver, hx, hr⟩
    rw [same] at hy ⊢
    exact h.typed y z hy

theorem valuesFor_typed (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String)
    (ev : String → Option String) (us : Option (List ReadUse)) : NamesTyped st (st.valuesFor xs ev us) := by
  rw [valuesFor_eq]
  refine foldl_inv (NamesTyped st) _ (fun r x _ hr => nameStep_typed hl w ev hr x) _ ?_
  exact ⟨MapInv.start w rfl, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

/-! ## The header's state -/

/-- What the header's state has of a counted binder and beside it. -/
structure CounterShape (entering : State σ) (h : HeaderInfo) (H : State σ) (b : Counted) (tl : σ.Ty) : Prop where
  name : H.names.lookup b.name = some b.root
  root : H.rootVer b.root = some b.ver
  unique : ∀ x, (b.root, x) ∈ H.roots → x = b.ver
  node : H.node? b.ver = some ⟨b.ver, .ver (.value b.value), tl⟩
  type : H.tyOf b.ver = some tl
  names : ∀ y, y ≠ b.name → H.names.lookup y = entering.names.lookup y
  roots : ∀ r, r ≠ b.root → H.rootVer r = (headerSummaries entering h).rootVer r
  known : H.known = entering.known

theorem counter_shape (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hw : entering.WellFormed = true)
    (hf : h.formedIn entering nexts = true) {b : Counted} (hc : h.counted = some b) {rl ru vl vu : String}
    {tl : σ.Ty} (cok : CountedOk entering nexts h b rl ru vl vu tl) :
    CounterShape entering h (headerValues σ derives entering h) b tl := by
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)
  have hwH := hm.wf
  have wfH := (headerValues_wf hl derives (wellFormed_iff.1 hw) (headerOk_of hf)).2
  obtain ⟨sl, l1, l2⟩ := summaries_typed hl hw hf cok.verLower cok.tyLower
  obtain ⟨su, u1, _⟩ := summaries_typed hl hw hf cok.verUpper cok.tyUpper
  have nameL : (headerSummaries entering h).names.lookup b.lower = some rl := by
    rw [hm.rooted.names]
    exact cok.nameLower
  have nameU : (headerSummaries entering h).names.lookup b.upper = some ru := by
    rw [hm.rooted.names]
    exact cok.nameUpper
  have hE := valuesFor_empty hl hwH [b.lower, b.upper]
  have hT := valuesFor_typed hl hwH [b.lower, b.upper] (fun _ => none) (some [])
  have nl := valuesFor_named hl hwH (ev := fun _ => none) (us := some []) (xs := [b.lower, b.upper])
    List.mem_cons_self nameL l1
  have nu := valuesFor_named hl hwH (ev := fun _ => none) (us := some []) (xs := [b.lower, b.upper])
    (List.mem_cons_of_mem _ List.mem_cons_self) nameU u1
  generalize hRe : (headerSummaries entering h).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = R
    at hE hT nl nu
  obtain ⟨s, m⟩ := R
  obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.1 nl
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.1 nu
  have hlo' : m.name b.lower = some lo := hlo
  have hhi' : m.name b.upper = some hi := hhi
  have quiet : Quiet (headerSummaries entering h) s := hT.map.quiet
  have htlo : s.tyOf lo = some tl := by
    obtain ⟨r1, ver1, t1, n1, v1, ty1, c1⟩ := hT.typed _ _ hlo
    obtain rfl := Option.some.inj (nameL.symm.trans n1)
    obtain rfl := Option.some.inj (l1.symm.trans v1)
    exact c1.trans (ty1.symm.trans l2)
  obtain ⟨⟨f1, hv0⟩, ⟨f2, hv1⟩, hne⟩ := binder_new hl hw hf hc
  have w1 : Unused s b.value := hE.unused _ (fresh_parts f1).2.2.1 hv0
  have w2 : Unused s b.ver := hE.unused _ (fresh_parts f2).2.2.1 hv1
  obtain ⟨terms, hA⟩ := binderValue_added (b := b) (ty := tl) w1.new (w2.addValue hne .own tl).new
  have hB := binderFacts_added hA (h.name ++ " binder lower") (h.name ++ " binder upper") lo hi
    (derives entering (orderedEnds b))
  have hH : BinderAdded s b tl terms (BinderFact b terms lo hi (derives entering (orderedEnds b)))
      (headerValues σ derives entering h) := by
    unfold headerValues
    dsimp only
    rw [hc]
    dsimp only
    rw [hRe]
    dsimp only
    rw [hlo', hhi']
    dsimp only
    rw [htlo]
    exact hB
  have hn : (⟨b.ver, .ver (.value b.value), tl⟩ : SNode σ) ∈ (headerValues σ derives entering h).nodes := by
    rw [hH.nodes]
    exact List.mem_cons_self
  refine ⟨?_, ?_, ?_, ?_, ?_, fun y hy => ?_, fun r hr => ?_, ?_⟩
  · rw [hH.names, List.lookup_cons, beq_self_eq_true]
  · unfold State.rootVer
    rw [hH.roots, List.lookup_cons, beq_self_eq_true]
  · intro x mem
    rw [hH.roots] at mem
    simpa using mem
  · exact node?_of_mem wfH.nodup hn
  · exact tyOf_of_mem wfH.nodup hn
  · rw [hH.names, List.lookup_cons, beq_eq_false_iff_ne.2 hy]
    show List.lookup y (s.names.filter (·.1 != b.name)) = _
    rw [lookup_filter_ne b.name y hy, quiet.names, hm.rooted.names]
  · unfold State.rootVer
    rw [hH.roots, List.lookup_cons, beq_eq_false_iff_ne.2 hr]
    show List.lookup r (s.roots.filter (·.1 != b.root)) = _
    rw [lookup_filter_ne b.root r hr, quiet.roots]
  · rw [hH.known, quiet.known, hm.rooted.known]

/-- What the state of a formed header has: the nodes of the entering state and
of the header's versions and summaries, and the names and roots of those but
the counted binder's, which has a version of the endpoints' type. -/
structure HeaderReads (entering : State σ) (h : HeaderInfo) (nexts : List (State σ)) (H : State σ) : Prop where
  wf : H.WellFormed = true
  wfs : (headerSummaries entering h).WellFormed = true
  inner : ∀ n ∈ entering.nodes, n ∈ (headerSummaries entering h).nodes
  sub : ∀ n ∈ (headerSummaries entering h).nodes, n ∈ H.nodes
  knowns : (headerSummaries entering h).known = entering.known
  known : H.known = entering.known
  names : ∀ y, (∀ b, h.counted = some b → y ≠ b.name) → H.names.lookup y = entering.names.lookup y
  roots : ∀ r, (∀ b, h.counted = some b → r ≠ b.root) → H.rootVer r = (headerSummaries entering h).rootVer r
  counter : ∀ b, h.counted = some b → ∃ tl, CounterShape entering h H b tl ∧
    ∃ rl ru vl vu, CountedOk entering nexts h b rl ru vl vu tl

theorem headerReads (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {entering : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (hw : entering.WellFormed = true)
    (hf : h.formedIn entering nexts = true) :
    HeaderReads entering h nexts (headerValues σ derives entering h) := by
  have hm := headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)
  have adds := headerValues_wf hl derives (wellFormed_iff.1 hw) (headerOk_of hf)
  cases hc : h.counted with
  | none =>
    have he : headerValues σ derives entering h = headerSummaries entering h := by
      unfold headerValues
      dsimp only
      rw [hc]
    rw [he] at adds ⊢
    exact ⟨hm.wf.wellFormed, hm.wf.wellFormed, hm.rooted.adds.nodes, fun _ h => h, hm.rooted.known, hm.rooted.known,
      fun y _ => by rw [hm.rooted.names], fun _ _ => rfl, fun b hb => by cases hc.symm.trans hb⟩
  | some b =>
    obtain ⟨rl, ru, vl, vu, tl, cok⟩ := countedOk_of hl hf hc
    have C := counter_shape hl derives hw hf hc cok
    refine ⟨adds.2.wellFormed, hm.wf.wellFormed, hm.rooted.adds.nodes, adds.1.nodes, hm.rooted.known, C.known,
      fun y hy => C.names y (hy b hc), fun r hr => C.roots r (hr b hc), fun c hc' => ?_⟩
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact ⟨tl, C, rl, ru, vl, vu, cok⟩

/-- A root the header's versions and summaries have is one of the entering
state, at the type it has there. -/
theorem summary_root (hl : StateLaws σ) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hw : entering.WellFormed = true) (hf : h.formedIn entering nexts = true) {r sv : String}
    (hv : (headerSummaries entering h).rootVer r = some sv) :
    ∃ ev ty, entering.rootVer r = some ev ∧ entering.tyOf ev = some ty ∧
      (headerSummaries entering h).tyOf sv = some ty := by
  have there : ∃ ev, entering.rootVer r = some ev := by
    cases hs : h.summaries.any (·.1 == r) with
    | true =>
      obtain ⟨⟨r', ts⟩, hp, he⟩ := List.any_eq_true.1 hs
      have he' : r' = r := beq_iff_eq.1 he
      subst he'
      obtain ⟨ty, ht, _⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of hf)).done _ _ hp
      obtain ⟨ev, h1, _⟩ := version_of_type ht
      exact ⟨ev, h1⟩
    | false =>
      rcases Iterations.root_cases hw (Iterations.headerParts_of hl hf) (mem_of_lookup _ hv) hs with
        ⟨h1, _⟩ | ⟨_, ev, _, h1, _⟩
      · exact Option.ne_none_iff_exists'.1 (lookup_ne_none _ h1)
      · exact ⟨ev, h1⟩
  obtain ⟨ev, he⟩ := there
  obtain ⟨ty, hty⟩ := root_typed (wellFormed_iff.1 hw) he
  obtain ⟨sv', h1, h2⟩ := summaries_typed hl hw hf he hty
  obtain rfl := Option.some.inj (hv.symm.trans h1)
  exact ⟨ev, ty, he, hty, h2⟩

/-- A root the header's versions and summaries have, which no summary gives and
whose version records a target, has its entering version, and the loop writes
nothing under it. -/
theorem unwritten_root (hl : StateLaws σ) {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (hw : entering.WellFormed = true) (hf : h.formedIn entering nexts = true) {r sv : String}
    (hv : (headerSummaries entering h).rootVer r = some sv) (hs : h.summaries.any (·.1 == r) = false)
    (reads : (headerSummaries entering h).readsTarget sv = true) :
    entering.rootVer r = some sv ∧ r ∉ h.overlayRoots := by
  have wfs := (headerSummaries_made hl (wellFormed_iff.1 hw) (headerOk_of hf)).wf.wellFormed
  rcases Iterations.root_cases hw (Iterations.headerParts_of hl hf) (mem_of_lookup _ hv) hs with
    ⟨_, hp⟩ | ⟨_, ev, ty, _, _, h3, h4⟩
  · have hn : ∀ x ∈ h.writes, x.1 ≠ r := by
      intro x hx he
      have h6 : x ∈ h.writes.filter (·.1 == r) := List.mem_filter.2 ⟨hx, beq_iff_eq.2 he⟩
      rw [List.map_eq_nil_iff.1 hp] at h6
      cases h6
    refine ⟨(headerSummaries_rootVer hs hn).symm.trans hv, fun hr => ?_⟩
    unfold HeaderInfo.overlayRoots at hr
    obtain ⟨x, hx, he⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 hr).1)
    exact hn x hx he
  · exfalso
    have h5 : sv = HeaderSummary.versionName h r := h3
    have none' : (headerSummaries entering h).targetsOf (headerSummaries entering h).nodes.length sv = [] := by
      rw [h5]
      exact ReadKey.targetsOf_node wfs h4
    unfold State.readsTarget State.singleTarget State.hasAlternatives at reads
    rw [none'] at reads
    exact absurd reads (by simp)

/-! ## The target a summary selects -/

theorem summary_agrees {st : State σ} {h : HeaderInfo} {w : SValuation} {a : ArrivalAt σ}
    (hs : SummaryHolds σ st h w a) {r : String} {ls : List HeaderLoc} (hp : (r, ls) ∈ h.summaries) {p : Place}
    (hpl : a.place r = some p) (hlive : σ.refValid a.history p.root = true) :
    ∃ x refTy ty, a.store.get? p = some x ∧ (headerSummaries st h).tyOf (h.summaryName r) = some refTy ∧
      σ.referent refTy = some ty ∧
      SelectedSource σ (headerSummaries st h) w a.store (h.summaryName r) x ty := by
  unfold SummaryHolds summaryAgreement at hs
  have h1 := List.all_eq_true.1 hs (r, ls) hp
  dsimp only [Id.run, pure, bind] at h1
  cases hst : a.store.get? p with
  | none => simp [hpl, hst] at h1
  | some x =>
  cases hty : (headerSummaries st h).tyOf (h.summaryName r) with
  | none => simp [hpl, hst, hty] at h1
  | some refTy =>
  cases hrf : σ.referent refTy with
  | none => simp [hpl, hst, hty, hrf] at h1
  | some ty =>
  cases hsame : sameHeld (some x) (contentIn (evalAll σ w (headerSummaries st h)) (h.summaryName r)) with
  | false => simp [hpl, hst, hty, hrf, hsame] at h1
  | true =>
  generalize hsel : ((headerSummaries st h).targetsOf (headerSummaries st h).nodes.length
      (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w (headerSummaries st h))) = sel at h1
  rcases sel with _ | ⟨t, _ | ⟨t', rest⟩⟩
  · simp [hpl, hst, hty, hrf, hsame, hlive] at h1
  · cases hch : t.choice with
    | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch] at h1
    | some key =>
    cases hsv : contentIn (evalAll σ w (headerSummaries st h)) key with
    | none => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv] at h1
    | some saved =>
    cases hsx : saved.same x with
    | false => simp [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hsx] at h1
    | true =>
    obtain rfl := Held.same_eq hsx
    refine ⟨saved, refTy, ty, rfl, rfl, hrf, t, hsel, ?_⟩
    cases hat : targetAt σ (headerSummaries st h) w a.store t saved ty with
    | true => rfl
    | false =>
      simp only [hpl, hst, hty, hrf, hsame, hlive, hch, hsv, hsx, hat, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true] at h1
      split at h1 <;> cases h1
  · simp [hpl, hst, hty, hrf, hsame, hlive] at h1

/-- The version the header gives a summarized root selects the target the
summary selects. -/
theorem summary_selected {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (wfs : (headerSummaries entering h).WellFormed = true) (hf : h.formedIn entering nexts = true)
    {w : SValuation} {a : ArrivalAt σ} (hs : SummaryHolds σ entering h w a) {r sv : String}
    (hv : (headerSummaries entering h).rootVer r = some sv) (summarized : h.summaries.any (·.1 == r) = true)
    {ty rty : σ.Ty} (ht : (headerSummaries entering h).tyOf sv = some ty) (referent : σ.referent ty = some rty)
    {p : Place} (hp : a.place r = some p) {hd : Held} (hg : a.store.get? p = some hd)
    (valid : σ.refValid a.history p.root = true) :
    SelectedSource σ (headerSummaries entering h) w a.store sv hd rty := by
  obtain ⟨⟨r', ls⟩, hm, he⟩ := List.any_eq_true.1 summarized
  have he' : r' = r := beq_iff_eq.1 he
  subst he'
  obtain ⟨ty', _, D⟩ := (HeaderSummary.summariesShape (HeaderSummary.headerFormed_of hf)).done _ _ hm
  have h5 : sv = HeaderSummary.versionName h r' := D.root (r', sv) (mem_of_lookup _ hv) rfl
  subst h5
  obtain ⟨hn, hname⟩ := node?_mem D.version
  obtain ⟨x, refTy, ty2, hx, h1, h2, t, hsel, hat⟩ := summary_agrees hs hm hp valid
  obtain rfl := Option.some.inj (hg.symm.trans hx)
  rw [tyOf_of_node? D.version] at ht
  have value := D.value
  rw [tyOf_of_node? value] at h1
  cases ht
  cases h1
  obtain rfl := Option.some.inj (referent.symm.trans h2)
  have follows : (headerSummaries entering h).targetsOf (headerSummaries entering h).nodes.length
      (HeaderSummary.versionName h r') =
        (headerSummaries entering h).targetsOf (headerSummaries entering h).nodes.length (h.summaryName r') :=
    ReadKey.targetsOf_node wfs hn
  exact ⟨t, by rw [follows]; exact hsel, hat⟩

end ClauseReads
end Kernel
