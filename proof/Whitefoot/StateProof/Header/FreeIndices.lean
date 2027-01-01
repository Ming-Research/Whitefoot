module

public import Whitefoot.StateProof.Header.CapturePositions

/-! # The indices of targets a visit did not select are free

A frame reads a value with no content as the least value of its type, so an
undefined index does not make a comparison undefined. The summary judgment
reads only the selected target's indices. Every other index can therefore be
given any `u64`, and the state still covers the same arrival. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.SavedPaths
  StateProof.HeaderBinder StateProof.ReadKey StateProof.Growing StateProof.Iterations
open StateProof.Extend (wellFormed_iff headerOk_of headerSummaries_made headerBases_made)

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a0 a : ArrivalAt σ} {v0 v : SValuation}

theorem arrival_own {x : String} (off : x ∉ h.indices) (ix iy : String → Option Held) :
    (h.atArrival E I a v ix).own x = (h.atArrival E I a v iy).own x := by
  have none_ : ∀ i : String → Option Held, (h.indices.map fun key => (key, i key)).lookup x = none := fun i =>
    Bounds.lookup_none_of _ fun p hp eq => by
      obtain ⟨key, mem, rfl⟩ := List.mem_map.1 hp
      have same : key = x := eq
      exact off (same ▸ mem)
  unfold HeaderInfo.atArrival
  simp only [SValuation.supply, List.lookup_append, none_]

section Contents

variable (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
  (ix iy : String → Option Held)
include A

theorem arrival_entering {y : String} (hy : E.has y = true) :
    contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) y =
      contentIn (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) y := by
  rw [content_cases _ A.wf A.wfS A.sub (Or.inl hy), content_cases _ A.wf A.wfS A.sub (Or.inl hy)]
  obtain ⟨n, hn, rfl⟩ := node_of_has hy
  exact ((atArrival_inputs A.ok ix A.covers.1 A.covers.2.1).1.1 n hn).symm.trans
    ((atArrival_inputs A.ok iy A.covers.1 A.covers.2.1).1.1 n hn)

/-- The version a target reads below its root has one content, whatever the
indices are. -/
theorem arrival_base {root ev bv : String} (hr : E.rootVer root = some ev)
    (hb : (headerBases E h).rootVer root = some bv) :
    contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) bv =
      contentIn (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) bv := by
  have there : ∀ r ver, E.rootVer r = some ver → E.has ver = true := fun r ver eq =>
    has_of_isVer ((wellFormed_iff.1 A.wf).rootsVer (r, ver) (mem_of_lookup _ eq))
  have sh := summariesShape A.ok
  cases hs : h.summaries.any (·.1 == root) with
  | true =>
    have hm : root ∈ h.summaries.map (·.1) := by
      obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hs
      exact List.mem_map.2 ⟨x, hx, beq_iff_eq.1 he⟩
    obtain rfl := Option.some.inj (hb.symm.trans ((sh.summarized root hm).trans hr))
    exact arrival_entering A ix iy (there root bv hr)
  | false =>
    have hm : root ∉ h.summaries.map (·.1) := by
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
      exact List.any_eq_false.1 hs x hx (beq_iff_eq.2 he)
    have atRoot := (sh.others root hm).trans hb
    rcases root_cases (rv := (root, bv)) A.wf (headerParts_of A.laws A.formed) (mem_of_lookup _ atRoot) hs with
      ⟨old, _⟩ | ⟨overlaid, ev', ty, he, _, name, node⟩
    · exact arrival_entering A ix iy (has_of_isVer ((wellFormed_iff.1 A.wf).rootsVer _ old))
    · have name : bv = versionName h root := name
      have off : versionName h root ∉ h.indices := fun mem =>
        (A.ok.apart.index _ mem).1 (List.mem_map.2 ⟨root, List.mem_append_left _ overlaid, rfl⟩)
      have content := fun w => node_content A.wfS w node
      have base := arrival_entering A ix iy (there root ev' he)
      have owned := arrival_own (E := E) (I := I) (a := a) (v := v) off ix iy
      rw [name]
      refine (content _).trans (Eq.trans ?_ (content _).symm)
      simp only [evalNode, nodeContent, contentValue, base, owned]

theorem arrival_parent {root ev c : String} (hr : E.rootVer root = some ev)
    (hc : E.projectionOf root = some c) :
    contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) c =
      contentIn (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) c := by
  obtain ⟨d, hf, _, rfl⟩ := projection_formal hc
  obtain ⟨p, _, agree⟩ := A.first.covers.2.2.2.1 (root, ev) (mem_of_lookup _ hr)
  unfold RootAgreement at agree
  dsimp only at agree
  rw [hf] at agree
  obtain ⟨_, _, F⟩ := formalParts_of A.laws agree
  exact arrival_entering A ix iy (has_of_content F.capture)

variable {r : String} {ls : List HeaderLoc}

theorem arrival_choice (hr : (r, ls) ∈ h.summaries) {l : HeaderLoc} (hl : l ∈ ls) :
    contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) (h.choiceName r l.root l.numbered) =
      contentIn (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) (h.choiceName r l.root l.numbered) := by
  have hx : h.choiceName r l.root l.numbered ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  obtain ⟨ty, hty⟩ := (A.ok.typed r ls hr).1
  have node := (summariesShape A.ok).choices r ls hr _ hx ty hty
  have off : h.choiceName r l.root l.numbered ∉ h.indices := fun mem =>
    (A.ok.apart.index _ mem).2.1 (capture_mem hr hx)
  rw [own_content A.wfS _ node, own_content A.wfS _ node, arrival_own off ix iy]

/-- A summary selects the same targets, whatever the indices are. -/
theorem arrival_selects (hr : (r, ls) ∈ h.summaries) :
    ∀ t ∈ ls.map (h.target (headerBases E h) r),
      t.selected (h.atArrival E I a v ix) (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) =
        t.selected (h.atArrival E I a v iy) (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) := by
  intro t ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
  rw [Arrived.target_selected, Arrived.target_selected, arrival_choice A ix iy hr hl]

/-- What a target gives reads the target's own indices alone. -/
theorem arrival_reads (hr : (r, ls) ∈ h.summaries) {l : HeaderLoc} (hl : l ∈ ls)
    (own : ∀ x ∈ (h.indexPath r l.root l.path).subscripts,
      contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) x =
        contentIn (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) x) :
    let t := h.target (headerBases E h) r l
    ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands),
      contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) y =
        contentIn (evalAll σ (h.atArrival E I a v iy) (headerSummaries E h)) y := by
  intro t y hy
  obtain ⟨ev, hev⟩ := A.ok.located r ls hr l hl
  rcases List.mem_cons.1 hy with rfl | hy
  · have found : ∃ bv, (headerBases E h).rootVer l.root = some bv := by
      have hv := (wellFormed_iff.1 A.wf).rootsVer (l.root, ev) (mem_of_lookup _ hev)
      obtain ⟨n, hn, named⟩ := node_of_has (has_of_isVer hv)
      have named : n.name = ev := named
      have typed : E.tyOf ev = some n.ty := by
        rw [← named]
        exact Extend.tyOf_of_node? (node?_of_mem (wf_parts A.wf).1 hn)
      obtain ⟨bv, hb, _⟩ := A.base_version hev typed
      exact ⟨bv, hb⟩
    obtain ⟨bv, hb⟩ := found
    have eq : t.ver = bv := by
      show ((headerBases E h).rootVer l.root).getD "" = bv
      rw [hb]
      rfl
    rw [eq]
    exact arrival_base A ix iy hev hb
  · rcases List.mem_append.1 hy with hy | hy
    · exact own y hy
    · have parts : y ∈ t.capture.operands ++ t.projection.toList ++ choiceReads t.choice := hy
      rcases List.mem_append.1 parts with parts | chosen
      · rcases List.mem_append.1 parts with captured | projected
        · have empty : t.capture.operands = [] := by
            show Capture.operands (if l.plain then Capture.plain else Capture.saved l) = []
            split <;> rfl
          rw [empty] at captured
          cases captured
        · have same : t.projection = E.projectionOf l.root :=
            (headerBases_made (wellFormed_iff.1 A.wf) (headerOk_of A.formed)).rooted.projectionOf l.root
          rw [same] at projected
          exact arrival_parent A ix iy hev (Option.mem_toList.1 projected)
      · have one : y = h.choiceName r l.root l.numbered := by
          simpa [t, HeaderInfo.target, choiceReads] using chosen
        rw [one]
        exact arrival_choice A ix iy hr hl

end Contents

/-- A target whose own reads do not change leads to the same places. -/
theorem target_moves {S : State σ} {t : RefTarget} {w w' : SValuation} {s : Store} {x : Held} {ty : σ.Ty}
    (cap : t.capture = .plain ∨ ∃ d, t.capture = .saved d) (place : w'.place t.root = w.place t.root)
    (parent : ∀ c, S.projectionOf t.root = some c → contentIn (evalAll σ w' S) c = contentIn (evalAll σ w S) c)
    (own : ∀ y ∈ t.path.subscripts, contentIn (evalAll σ w' S) y = contentIn (evalAll σ w S) y) :
    targetAt σ S w' s t x ty = targetAt σ S w s t x ty := by
  have hpar : ∀ p, parentIn (evalAll σ w' S) (S.projectionOf t.root) p =
      parentIn (evalAll σ w S) (S.projectionOf t.root) p := by
    intro p
    cases hc : S.projectionOf t.root with
    | none => rfl
    | some c => exact parent c hc
  have projected : (S.projectionOf t.root).bind (contentIn (evalAll σ w' S)) =
      (S.projectionOf t.root).bind (contentIn (evalAll σ w S)) := by
    cases hc : S.projectionOf t.root with
    | none => rfl
    | some c => exact parent c hc
  have hsel : ∀ (T : σ.Ty) (H : Held), selectedPlace σ s (contentIndex (evalAll σ w' S)) T H t.path =
      selectedPlace σ s (contentIndex (evalAll σ w S)) T H t.path := fun T H =>
    selectedPlace_congr fun y hy => by
      unfold contentIndex contentValue
      rw [own y hy]
  unfold targetAt
  simp only [place, hpar, hsel, projected]
  cases hc : t.capture with
  | element p b =>
    rcases cap with cap | ⟨d, cap⟩ <;> · rw [hc] at cap; cases cap
  | _ => rfl

section Free

variable (A : Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
  (ix : String → Option Held) (keeps : ∀ key c, h.indexValues I v key = some c → ix key = some c)
include A keeps

/-- An index the visit gave a value keeps it. -/
theorem free_content {x : String} (listed : x ∈ h.indices) {c : Held}
    (has : contentIn (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) x = some c) :
    contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) x = some c := by
  have node := (summariesShape A.ok).indices x listed
  rw [own_content A.wfS _ node, atArrival_index A.ok listed] at has ⊢
  obtain ⟨given, fits⟩ := Option.filter_eq_some_iff.1 has
  rw [keeps x c given]
  exact kept_some fits

theorem free_recorded {r : String} {ls : List HeaderLoc} (hr : (r, ls) ∈ h.summaries) {d : HeaderLoc}
    (hd : d ∈ ls) {t : RefTarget}
    (rec_ : Recorded I (headerSummaries E h) v (h.atArrival E I a v (h.indexValues I v)) t
      (h.target (headerBases E h) r d)) :
    Recorded I (headerSummaries E h) v (h.atArrival E I a v ix) t (h.target (headerBases E h) r d) := by
  intro x y pair
  obtain ⟨z, left, typed, right⟩ := rec_ x y pair
  have listed : x ∈ h.indices := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(r, ls), hr,
    List.mem_flatMap.2 ⟨d, hd, (List.of_mem_zip pair).1⟩⟩)
  exact ⟨z, left, typed, free_content A ix keeps listed right⟩

/-- The summary judgment holds for every choice of the other indices. -/
theorem free_summary
    (from_ : SummaryFrom σ E I h v (h.atArrival E I a v (h.indexValues I v)) a) :
    SummaryHolds σ E h (h.atArrival E I a v ix) a := by
  unfold SummaryHolds summaryAgreement
  refine List.all_eq_true.2 fun x hx => ?_
  obtain ⟨r, ls⟩ := x
  obtain ⟨rty, hty, D⟩ := (summariesShape A.ok).done r ls hx
  have href := A.ok.referent r ls hx
  rw [hty] at href
  obtain ⟨ty, href⟩ := Option.isSome_iff_exists.1 href
  have href : σ.referent rty = some ty := href
  obtain ⟨p, g, hp, hg, hc⟩ := summary_stored from_.1 hx
  have selects := arrival_selects A ix (h.indexValues I v) hx
  have offName : h.summaryName r ∉ h.indices := fun mem => (A.ok.apart.index _ mem).2.2 (summary_mem hx)
  have own := arrival_own (E := E) (I := I) (a := a) (v := v) offName ix (h.indexValues I v)
  have named_ : (headerSummaries E h).tyOf (h.summaryName r) = some rty := Extend.tyOf_of_node? D.value
  have same : sameHeld (some g) (some g) = true := held_same_refl g
  have filters := List.filter_congr selects
  have reads : ∀ l ∈ ls, (h.target (headerBases E h) r l).selected (h.atArrival E I a v (h.indexValues I v))
      (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) = true →
      ∀ y ∈ (h.target (headerBases E h) r l).ver :: ((h.target (headerBases E h) r l).path.subscripts ++
        (h.target (headerBases E h) r l).operands),
        contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) y =
          contentIn (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) y := by
    intro l hl chosen
    apply arrival_reads A ix (h.indexValues I v) hx hl
    intro y hy
    have listed : y ∈ h.indices := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(r, ls), hx,
      List.mem_flatMap.2 ⟨l, hl, hy⟩⟩)
    have picked : h.target (headerBases E h) r l ∈ ((headerSummaries E h).targetsOf
        (headerSummaries E h).nodes.length (h.summaryName r)).filter
        (RefTarget.selected (h.atArrival E I a v (h.indexValues I v))
          (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h))) := by
      rw [A.summary_targets hx]
      exact List.mem_filter.2 ⟨List.mem_map.2 ⟨l, hl, rfl⟩, chosen⟩
    cases valid : σ.refValid a.history p.root with
    | false =>
      rw [(ended A from_ hx hp valid).2] at picked
      cases picked
    | true =>
      obtain ⟨_, t, _, _, _, _, one, _, counted, _⟩ := Identities.selected_target from_.1 hx hp valid
      rw [one] at picked
      have eq := List.mem_singleton.1 picked
      have counts := List.all_eq_true.1 counted y (eq ▸ hy)
      cases has : contentIn (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) y with
      | none =>
        rw [has] at counts
        cases counts
      | some c => exact free_content A ix keeps listed has
  have gives : ∀ l ∈ ls, (h.target (headerBases E h) r l).selected (h.atArrival E I a v (h.indexValues I v))
      (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) = true →
      (h.target (headerBases E h) r l).given σ (h.atArrival E I a v ix)
          (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) (headerSummaries E h).tyOf (h.summaryName r) =
        (h.target (headerBases E h) r l).given σ (h.atArrival E I a v (h.indexValues I v))
          (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) (headerSummaries E h).tyOf
          (h.summaryName r) :=
    fun l hl chosen => given_congr _ rfl own (reads l hl chosen) (fun _ _ => rfl)
  have content : contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) (h.summaryName r) = some g := by
    have value := fun w => (node_content A.wfS w (node?_mem D.value).1).trans (evalNode_val
      (n := (⟨h.summaryName r, .val (.summary (h.targets (headerBases E h) r ls)), rty⟩ : SNode σ)) rfl)
    refine (value _).trans (Eq.trans (congrArg (Option.filter _) ?_) ((value _).symm.trans hc))
    have finds := listFind?_congr _ selects
    have active := activeChoice_congr _ selects
    change (match (ls.map (h.target (headerBases E h) r)).find? _ with
      | some t => if activeChoice _ _ (ls.map (h.target (headerBases E h) r)) && _ then _ else none
      | none => _) = (match (ls.map (h.target (headerBases E h) r)).find? _ with
      | some t => if activeChoice _ _ (ls.map (h.target (headerBases E h) r)) && _ then _ else none
      | none => _)
    rw [finds, active, own]
    cases found : (ls.map (h.target (headerBases E h) r)).find?
        (RefTarget.selected (h.atArrival E I a v (h.indexValues I v))
          (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h))) with
    | none => rfl
    | some t =>
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
      dsimp only
      rw [gives l hl (List.find?_some found)]
  cases valid : σ.refValid a.history p.root with
  | false =>
    have none_ := (ended A from_ hx hp valid).2
    rw [A.summary_targets hx, ← filters] at none_
    dsimp only [Id.run, pure, bind]
    simp only [hp, hg, named_, href, content, same, A.summary_targets hx, none_, valid, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true]
    have old := List.all_eq_true.1 from_.1 (r, ls) hx
    dsimp only [Id.run, pure, bind] at old
    rw [A.summary_targets hx] at old
    simp only [hp, hg, named_, href, hc, same, ← filters, none_, valid, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true] at old
    exact old
  | true =>
    obtain ⟨g', t, ty', hg', ht, leads, one, ⟨key, hkey, saved⟩, counted, rty', hrty', href', plain⟩ :=
      Identities.selected_target from_.1 hx hp valid
    obtain rfl := Option.some.inj (hg.symm.trans hg')
    obtain rfl := Option.some.inj (named_.symm.trans hrty')
    obtain rfl := Option.some.inj (href.symm.trans href')
    rw [A.summary_targets hx] at one ht
    have chosen : t.selected (h.atArrival E I a v (h.indexValues I v))
        (evalAll σ (h.atArrival E I a v (h.indexValues I v)) (headerSummaries E h)) = true :=
      (List.mem_filter.1 (one ▸ List.mem_singleton_self t)).2
    have chosen' : t.selected (h.atArrival E I a v ix)
        (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) = true := (selects t ht).trans chosen
    have one' := filters.trans one
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
    have moves := reads l hl chosen
    have saved' : contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) key = some g := by
      refine (moves key ?_).trans saved
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      unfold RefTarget.operands choiceReads
      rw [hkey]
      exact List.mem_append_right _ (List.mem_singleton_self key)
    have counted' : ((h.target (headerBases E h) r l).path.subscripts.all fun x =>
        match contentIn (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h)) x with
        | some (.owned (.int 64 false z)) => typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false)
        | _ => false) = true := by
      refine List.all_eq_true.2 fun y hy => ?_
      rw [moves y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))]
      exact List.all_eq_true.1 counted y hy
    have leads' : targetAt σ (headerSummaries E h) (h.atArrival E I a v ix) a.store
        (h.target (headerBases E h) r l) g ty = true := by
      refine (target_moves (w := h.atArrival E I a v (h.indexValues I v)) (w' := h.atArrival E I a v ix) ?_ rfl ?_ ?_).trans
        leads
      · by_cases shape : l.plain = true
        · exact .inl (by simp [HeaderInfo.target, shape])
        · exact .inr ⟨l, by simp [HeaderInfo.target, shape]⟩
      · intro c hc
        have projected : (headerSummaries E h).projectionOf l.root = E.projectionOf l.root :=
          projection_known A.wf A.wfS A.knownS l.root
        obtain ⟨ev, hev⟩ := A.ok.located r ls hx l hl
        exact arrival_parent A ix (h.indexValues I v) hev (projected.symm.trans hc)
      · exact fun y hy => moves y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    have again : (h.target (headerBases E h) r l).capture = .plain → sameHeld (some g)
        (nodeContent σ (h.atArrival E I a v ix) (evalAll σ (h.atArrival E I a v ix) (headerSummaries E h))
          (headerSummaries E h).tyOf ⟨h.summaryName r, .val (.ref [h.target (headerBases E h) r l]), rty⟩) = true := by
      intro shape
      refine Eq.trans (congrArg (sameHeld (some g)) ?_) (plain shape)
      have reach : ∀ (w : SValuation) memo, (h.target (headerBases E h) r l).selected w memo = true →
          nodeContent σ w memo (headerSummaries E h).tyOf
            ⟨h.summaryName r, .val (.ref [h.target (headerBases E h) r l]), rty⟩ =
          (h.target (headerBases E h) r l).given σ w memo (headerSummaries E h).tyOf (h.summaryName r) := by
        intro w memo on
        unfold nodeContent
        dsimp only
        rw [List.find?_cons, on]
      rw [reach _ _ chosen', reach _ _ chosen, gives l hl chosen]
    dsimp only [Id.run, pure, bind]
    simp only [hp, hg, named_, href, content, same, A.summary_targets hx, one', valid, hkey, saved', held_same_refl g,
      leads', Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · next uncounted => exact absurd (counted'.symm.trans (Bool.not_eq_true' _ |>.mp uncounted)) (by decide)
    · split
      · rfl
      · next shape => exact again (by simpa using shape)

/-- Each choice of the other indices covers the same arrival. -/
theorem free_covered (ha : ArrivesAtHeader σ E h nexts I a v)
    (from_ : SummaryFrom σ E I h v (h.atArrival E I a v (h.indexValues I v)) a) :
    CoversUnder σ (headerSummaries E h) a (h.atArrival E I a v ix) ∧
      Kernel.HeaderInputs σ E h a v (h.atArrival E I a v ix) ∧
      SummaryFrom σ E I h v (h.atArrival E I a v ix) a := by
  obtain ⟨inputs, summary, evidence⟩ :=
    summaryEvidence_at headerExtends ha ix (free_summary A ix keeps from_)
  exact ⟨summaryCoverage headerExtends headerIterationsKept ha inputs evidence, inputs, summary⟩

end Free

#print axioms free_covered

end Kernel.HeaderPaths
