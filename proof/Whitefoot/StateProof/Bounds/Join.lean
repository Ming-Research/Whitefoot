module

public import Whitefoot.StateProof.Bounds.Fold

/-!
# What the bounds need of a join (piece 7 of part L8's proofs)

`joinPlaces_of` gathers the two folds of a join for one input it keeps: the
state the bounds are added to, and for each place its joined value, which no
input has as a node, the input's value of it, which has the joined value's
content and type under a valuation that took that input, and its value where
the inputs fork, which the input has.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Bounds

open JoinStages (versionsOf placesOf mem_joinInputs mem_joinRemaining mem_unionNodes unionNodes_name joinBounds_nodes)

variable {σ : StateSetting}

/-! ## The formals a root's projection reads -/

theorem projection_some {st : State σ} {r : String} :
    (st.projectionOf r).isSome = true ↔ ∃ d, st.formal? r = some d ∧ d.mode.isSome = true := by
  unfold State.projectionOf
  cases h : st.formal? r with
  | none => simp
  | some d => cases hm : d.mode <;> simp [hm, guard]

theorem lookup_same {r : String} {d : FormalReads} : ∀ {a b : List (String × FormalReads)},
    State.listSame (fun (x y : String × FormalReads) => x.1 == y.1 && x.2.same y.2) a b = true →
      b.lookup r = some d → ∃ d', a.lookup r = some d' ∧ d'.same d = true
  | [], [], _, h => by cases h
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | (x, e) :: a, (y, e') :: b, h, hl => by
    simp only [State.listSame, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h1
    rw [List.lookup_cons] at hl ⊢
    cases hx : r == x with
    | true =>
      rw [hx] at hl
      cases hl
      exact ⟨e, rfl, h2⟩
    | false =>
      rw [hx] at hl
      exact lookup_same h3 hl

theorem formal_mode {a b : FormalReads} (h : a.same b = true) : a.mode = b.mode := by
  unfold FormalReads.same at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.2

/-- A root the formals of a join's fork give a projection is projected by
every input. -/
theorem projected_input {s fork T : State σ} (hw : s.WellFormed = true) (hk : s.sameFormals fork = true)
    (hT : T.known = fork.known) {r : String} (h : (T.projectionOf r).isSome = true) :
    (s.projectionOf r).isSome = true := by
  obtain ⟨d, hd, hm⟩ := projection_some.1 h
  unfold State.formal? at hd
  split at hd
  · cases hd
  · rw [hT] at hd
    obtain ⟨d', hd', hs⟩ := lookup_same hk hd
    refine projection_some.2 ⟨d', ?_, by rw [formal_mode hs]; exact hm⟩
    have hmem := mem_of_lookup _ hd'
    have hnn : s.names.any (·.2 == r) = false := by
      have hw' := hw
      unfold State.WellFormed at hw'
      simp only [Bool.and_eq_true] at hw'
      have h1 := List.all_eq_true.1 hw'.2.2.2.2 _ hmem
      simp only [Bool.and_eq_true] at h1
      simpa using h1.1.1.1
    have hne : s.known.isEmpty = false := by
      cases hc : s.known with
      | nil => rw [hc] at hmem; cases hmem
      | cons _ _ => rfl
    unfold State.formal?
    rw [hnn, hne]
    exact hd'

/-! ## The fork inside an input -/

theorem readsOlder_drop : ∀ (k : Nat) (ns : List (SNode σ)), readsOlder ns = true → readsOlder (ns.drop k) = true
  | 0, _, h => h
  | _ + 1, [], h => h
  | k + 1, _ :: ns, h => readsOlder_drop k ns (readsOlder_cons h).2

theorem fork_value {j : String} {fork : State σ} {inputs : List (State σ)} (F : Formed j fork inputs)
    {st : State σ} (hs : st ∈ inputs) (hw : st.WellFormed = true) {k : Key} {x : String}
    (h : valueAt fork k = some x) : st.isVal x = true := by
  have hn := F.forkNodes st hs
  have hsub : ∀ n ∈ fork.nodes, n ∈ st.nodes := by
    intro n h
    rw [hn] at h
    exact List.mem_of_mem_drop h
  have hold : readsOlder fork.nodes = true := by
    rw [hn]
    exact readsOlder_drop _ _ (wf_parts hw).2.1
  obtain ⟨r, _ | _ | ⟨p, m⟩⟩ := k
  · obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.1 h
    rcases valueOf_cases hu with ⟨y, t, hm, e⟩ | ⟨t, hm⟩
    · obtain ⟨n, hnm, hny⟩ := readsOlder_mem fork.nodes hold _ hm y List.mem_cons_self
      have hc : fork.canon y = y := by
        apply canon_of_alias
        intro a ha e'
        have h1 := F.forkAlias a ha
        rw [e', ← hny, has_of_mem hnm] at h1
        cases h1
      rw [e, hc]
      have hk := kind_clause hw (hsub _ hm)
      dsimp only at hk
      rw [Bool.and_eq_true] at hk
      exact hk.1
    · exact isVal_of_node (wf_parts hw).1 (hsub _ hm) rfl
  · obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, t, hm, _⟩ := extentOf_node hu
    exact isVal_of_node (wf_parts hw).1 (hsub _ hm) rfl
  · obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, t, hm, _⟩ := measureAt_node hu
    exact isVal_of_node (wf_parts hw).1 (hsub _ hm) rfl

/-! ## The join -/

/-- What the bounds take of a join, for an input it keeps. -/
structure JoinPlaces (j : String) (fork : State σ) (inputs : List (State σ)) (i : Nat) (st : State σ)
    (v : SValuation) (T : State σ) (bs : List Bounded) (barred : List String) : Prop where
  eq : joinWhole σ j fork inputs = joinBounds σ j fork (joinRemaining σ inputs) bs barred T
  apart : bs.Pairwise fun a b => a.v ≠ b.v
  facts : ∀ x ∈ T.facts, x.source = .join → ∃ s ∈ inputs, ∃ y ∈ s.facts, y.id = x.id
  carried : ∀ c ∈ T.carried, ∃ d ∈ st.carried, d.rel = c.rel
  joined : ∀ b ∈ bs, (joinWhole σ j fork inputs).has b.v = true ∧ st.has b.v = false
  ends : ∀ b ∈ bs, ∃ e, b.ends.lookup i = some e ∧ st.readPlain e = true ∧ Same v st (joinWhole σ j fork inputs) e b.v
  x0 : ∀ b ∈ bs, ∀ x, b.x0 = some x → st.isVal x = true

theorem joinPlaces_of (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (F : Formed j fork inputs) (hin : ∀ s ∈ inputs, s.WellFormed = true)
    (hJ : (joinWhole σ j fork inputs).WellFormed = true)
    (hkeep : ∀ i s, (i, s) ∈ joinRemaining σ inputs → ∀ n ∈ s.nodes, n ∈ (joinWhole σ j fork inputs).nodes)
    {i : Nat} {st : State σ} (hst : (i, st) ∈ joinRemaining σ inputs) {v : SValuation}
    (htook : v.took j = some i) : ∃ T bs barred, JoinPlaces j fork inputs i st v T bs barred := by
  have hinp : ∀ {i : Nat} {s : State σ}, (i, s) ∈ joinRemaining σ inputs → s ∈ inputs :=
    fun h => List.mem_of_getElem? (mem_joinRemaining.1 h).1
  obtain ⟨⟨i0, first⟩, rest, hrem⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hst)
  have hne : (joinRemaining σ inputs).isEmpty = false := by rw [hrem]; rfl
  have hlive : liveInputs σ inputs = joinRemaining σ inputs := by
    unfold liveInputs
    rw [hne]
    rfl
  have hfirst : (i0, first) ∈ joinRemaining σ inputs := by rw [hrem]; exact List.mem_cons_self
  have hff := hinp hfirst
  have heq := join_eq (j := j) (fork := fork) (hlive.trans hrem) hne
  generalize hP : placesOf j fork inputs first = P at heq
  obtain ⟨T1, hT1⟩ : ∃ T1, versionsOf j fork inputs first = T1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B,
      joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, joinedRoots (liveInputs σ inputs) first = R := ⟨_, rfl⟩
  have hRsub : ∀ x ∈ R, x ∈ first.roots := by
    intro x hx
    rw [← hR] at hx
    exact (List.mem_filter.1 (List.mem_filter.1 hx).1).1
  have hRnodup : (R.map (·.1)).Nodup := by
    rw [← hR]
    exact List.Pairwise.sublist (List.Sublist.map _ (List.filter_sublist.trans List.filter_sublist))
      (F.roots first hff)
  -- Each such root has a version in the first input, a node of one type.
  have hty : ∀ x ∈ R, ∃ ty, ∃ n ∈ first.nodes, n.name = x.2 ∧ n.ty = ty ∧
      ∀ i s, (i, s) ∈ joinRemaining σ inputs → ∀ u, s.rootVer x.1 = some u → s.tyOf u = some ty := by
    intro x hx
    have hxr := hRsub x hx
    obtain ⟨ty, h1, _⟩ := F.types first hff first hff x hxr x.2
      (lookup_mem_nodup first.roots (F.roots first hff) hxr)
    have h1' := h1
    unfold State.tyOf at h1
    rw [Option.map_eq_some_iff] at h1
    obtain ⟨n, hn, hnt⟩ := h1
    obtain ⟨hnm, hnn⟩ := node?_mem hn
    refine ⟨ty, n, hnm, hnn, hnt, fun i s hs u hu => ?_⟩
    obtain ⟨ty', h2, h3⟩ := F.types first hff s (hinp hs) x hxr u hu
    rw [h1'] at h2
    rw [h3, Option.some.inj h2]
  have hBnodes : B.nodes = State.unionNodes fork inputs := by rw [← hB]; rfl
  have hBfresh : ∀ n ∈ B.nodes, n.name.startsWith (j ++ " ") = false := by
    intro n hn
    rw [hBnodes] at hn
    rcases mem_unionNodes hn with h | ⟨s, hs, h⟩
    · rw [F.forkNodes first hff] at h
      exact F.fresh first hff n (List.mem_of_mem_drop h)
    · exact F.fresh s hs n h
  have V : Versions j inputs B T1 R := by
    have h := versions_fold (inputs := inputs) hBfresh R [] B (by simpa using hRnodup) (fun x hx => by
        obtain ⟨_, n, hn, hnn, _⟩ := hty x hx
        rw [← hnn]
        exact F.fresh first hff n hn)
      { nodes := fun _ h => h, new := fun _ h => Or.inl h, aliases := rfl, names := rfl, known := rfl,
        facts := rfl, carried := rfl, tys := fun _ _ => rfl, made := fun _ h => by cases h }
    have e : R.foldl (joinVersion j inputs) B = T1 := by rw [← hT1, ← hB, ← hR]; rfl
    rw [e] at h
    simpa using h
  have hPeq : (declaredOrder first R).foldl (joinPlace j fork (joinRemaining σ inputs)) (T1, [], []) = P := by
    rw [← hP, ← hT1, ← hR]; rfl
  have G : Grown T1 P.1 := by
    rw [← hPeq]
    exact grown_placed (grown_joinPlace j fork (joinRemaining σ inputs)) (declaredOrder first R) (T1, [], [])
  have hPJ : ∀ n ∈ P.1.nodes, n ∈ (joinWhole σ j fork inputs).nodes := by
    intro n hn
    rw [heq, joinBounds_nodes]
    exact hn
  have LP : Below P.1 (joinWhole σ j fork inputs) := ⟨hPJ, fun a ha => by
    rw [heq, joinBounds_aliases]
    exact ha⟩
  have LT := G.below LP
  have LB : Below B (joinWhole σ j fork inputs) :=
    ⟨fun n hn => LT.nodes n (V.nodes n hn), fun a ha => LT.aliases a (by rw [V.aliases]; exact ha)⟩
  have hBty : ∀ x ∈ R, ∃ ty, B.tyOf x.2 = some ty ∧
      ∀ i s, (i, s) ∈ joinRemaining σ inputs → ∀ u, s.rootVer x.1 = some u → s.tyOf u = some ty := by
    intro x hx
    obtain ⟨ty, n, hn, hnn, hnt, hall⟩ := hty x hx
    refine ⟨ty, ?_, hall⟩
    obtain ⟨m, hm, hmn⟩ := unionNodes_name (fork := fork) hff hn
    have hmB : m ∈ B.nodes := by rw [hBnodes]; exact hm
    have e := node_unique hJ (LB.nodes m hmB) (hkeep i0 first hfirst n hn) hmn
    subst e
    have h := tyOf_below LB hJ hmB
    rw [hnn, hnt] at h
    exact h
  have hknown : T1.known = fork.known := by
    rw [V.known, ← hB]
    rfl
  have hxs : ∀ x ∈ R, x.2.startsWith (j ++ " ") = false := by
    intro x hx
    obtain ⟨_, n, hn, hnn, _⟩ := hty x hx
    rw [← hnn]
    exact F.fresh first hff n hn
  have A : Around j fork (joinRemaining σ inputs) R T1 (joinWhole σ j fork inputs) :=
    { wf := hJ
      unique := fun _ _ _ h h' => joinRemaining_unique h h'
      nonempty := List.ne_nil_of_mem hst
      kept := hkeep
      made := fun x hx => by
        obtain ⟨ty, h1, h2⟩ := hBty x hx
        obtain ⟨h3, h4⟩ := V.made x hx ty h1
        exact ⟨ty, _, (V.tys x.2 (hxs x hx)).trans h1, h3, h4, h2⟩
      projected := fun r hr i s hs k hk => by
        have hw := hin s (hinp hs)
        have hp := projected_input hw (F.known s (hinp hs)) hknown hr
        obtain ⟨r', kk⟩ := k
        have hk' : r' = r := hk
        subst hk'
        cases hu : s.rootVer r' with
        | none => cases kk <;> simp only [valueAt, hu, Option.bind_none]
        | some u =>
          obtain ⟨h1, h2⟩ := F.projected s (hinp hs) (r', u) (mem_of_lookup _ hu) hp
          cases kk with
          | value => simp only [valueAt, hu, Option.bind_some]; exact h1
          | length =>
            simp only [valueAt, hu, Option.bind_some]
            cases hm : s.extentOf? u with
            | none => rfl
            | some e =>
              obtain ⟨y, _, _, hy, _⟩ := extentOf_node hm
              rw [h1] at hy
              cases hy
          | measure p m =>
            simp only [valueAt, hu, Option.bind_some]
            cases hm : s.measureAt? u p m with
            | none => rfl
            | some e => exact absurd h2 (measuresOf_of_at hm)
      inputs := fun i s hs => hin s (hinp hs) }
  obtain ⟨D, hrec⟩ := places_fold A laws (declaredOrder first R) (T1, [], []) (fun _ => False)
    (JoinStages.declaredOrder_nodup hRnodup) (fun _ h => JoinStages.mem_declaredOrder.1 h)
    (fun _ _ _ _ h => h) (Grown.refl T1) ⟨(fun _ h => by cases h), List.Pairwise.nil⟩ (by rw [hPeq]; exact LP)
  rw [hPeq] at hrec
  have hw := hin st (hinp hst)
  have hsub := hkeep i st hst
  -- A node of the join that reads a joined version is no node of an input.
  have hnew : ∀ {r y : String} {p : SPath} {t : σ.Ty},
      (⟨y, .val (.read (j ++ " " ++ r) p), t⟩ : SNode σ) ∈ (joinWhole σ j fork inputs).nodes → st.has y = false := by
    intro r y p t hn
    cases hh : st.has y
    · rfl
    · exfalso
      obtain ⟨n, hns, hny⟩ := node_of_has hh
      have e := node_unique hJ (hsub n hns) hn hny
      subst e
      obtain ⟨m, hm, hmn⟩ := readsOlder_mem st.nodes (wf_parts hw).2.1 _ hns (j ++ " " ++ r) List.mem_cons_self
      have h := F.fresh st (hinp hst) m hm
      rw [hmn, jv_starts] at h
      cases h
  -- Nor is one that reads such a node.
  have hbelow : ∀ {r y x : String} {p : SPath} {t t' : σ.Ty} {sv : SVal},
      (⟨y, .val (.read (j ++ " " ++ r) p), t⟩ : SNode σ) ∈ (joinWhole σ j fork inputs).nodes →
      (⟨x, .val sv, t'⟩ : SNode σ) ∈ (joinWhole σ j fork inputs).nodes →
      y ∈ (⟨x, .val sv, t'⟩ : SNode σ).reads → st.has x = false := by
    intro r y x p t t' sv h1 h2 hy
    cases hh : st.has x
    · rfl
    · exfalso
      obtain ⟨n, hns, hny⟩ := node_of_has hh
      have e := node_unique hJ (hsub n hns) h2 hny
      subst e
      obtain ⟨k, hk, hky⟩ := readsOlder_mem st.nodes (wf_parts hw).2.1 _ hns y hy
      have h := hnew h1
      rw [← hky, has_of_mem hk] at h
      cases h
  -- The content and the type of a joined version at an arrival of the input.
  have hver : ∀ {r ver u : String}, (r, ver) ∈ R → st.rootVer r = some u → ∃ ty, st.tyOf u = some ty ∧
      (joinWhole σ j fork inputs).tyOf (j ++ " " ++ r) = some ty ∧
      contentIn (evalAll σ v st) u = contentIn (evalAll σ v (joinWhole σ j fork inputs)) (j ++ " " ++ r) := by
    intro r ver u hr hu
    obtain ⟨ty, h1, h2⟩ := hBty (r, ver) hr
    obtain ⟨_, h4⟩ := V.made (r, ver) hr ty h1
    have hjn := LT.nodes _ h4
    have hut := h2 i st hst u hu
    refine ⟨ty, hut, tyOf_of_mem (wf_parts hJ).1 hjn, ?_⟩
    have hc := Growing.node_content hJ v hjn
    rw [joined_content _ v _ _ _ htook (ver := u)] at hc
    · have hun : ∃ n ∈ st.nodes, n.name = u := by
        unfold State.tyOf at hut
        rw [Option.map_eq_some_iff] at hut
        obtain ⟨n, hn, _⟩ := hut
        exact ⟨n, (node?_mem hn).1, (node?_mem hn).2⟩
      obtain ⟨n, hn, hnu⟩ := hun
      have hs := content_sub v hw hJ hsub n hn
      rw [hnu] at hs
      exact hs.symm.trans hc.symm
    · rw [List.getElem?_map, (mem_joinRemaining.1 hst).1, Option.map_some]
      dsimp only
      rw [hu]
      rfl
  refine ⟨P.1, P.2.1, P.2.2, heq, hrec.apart, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hsrc
    rcases G.facts x hx with h | h
    · rw [V.facts, ← hB, hlive] at h
      rcases List.mem_append.1 h with h | h
      · exact ⟨first, hff, x, (List.mem_filter.1 h).1, rfl⟩
      · obtain ⟨⟨i', s⟩, hs, h⟩ := List.mem_flatMap.1 h
        obtain ⟨y, hy, e⟩ := List.mem_map.1 h
        exact ⟨s, hinp hs, y, (List.mem_filter.1 hy).1, by rw [← e]⟩
    · exact absurd hsrc h
  · intro c hc
    rw [G.carried, V.carried, ← hB] at hc
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    have h3 := List.all_eq_true.1 h2 (i, st) (mem_joinInputs.2 (mem_joinRemaining.1 hst).1)
    dsimp only at h3
    cases hf : st.carried.find? (·.id == c.id) with
    | none =>
      obtain ⟨d, hd, hdi⟩ := List.any_eq_true.1 h3
      exact absurd hdi (List.find?_eq_none.1 hf d hd)
    | some d => exact ⟨d, List.mem_of_find?_eq_some hf, F.carried first hff st (hinp hst) c h1 d hf⟩
  · intro b hb
    obtain ⟨⟨r, k⟩, _, hp⟩ := hrec.each b hb
    have hj := hp.joined.grow hPJ
    cases k with
    | value =>
      obtain ⟨t, h⟩ := hj
      exact ⟨has_of_mem h, hnew h⟩
    | length =>
      obtain ⟨y, t, h1, h2⟩ := hj
      exact ⟨has_of_mem h2, hbelow h1 h2 List.mem_cons_self⟩
    | measure p m =>
      obtain ⟨y, t, h1, h2⟩ := hj
      exact ⟨has_of_mem h2, hbelow h1 h2 List.mem_cons_self⟩
  · intro b hb
    obtain ⟨⟨r, k⟩, _, hp⟩ := hrec.each b hb
    have hj := hp.joined.grow hPJ
    obtain ⟨ver, hr⟩ := hp.root
    obtain ⟨e, he, hre, hle⟩ := hp.ends i st hst
    refine ⟨e, hle, hre, ?_⟩
    cases k with
    | value =>
      obtain ⟨t, h⟩ := hj
      obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨ty, h1, h2, h3⟩ := hver hr hu
      exact same_read laws v hw hJ (Or.inl ⟨rfl, hv⟩) (Or.inr ⟨t, h⟩) h1 h2 h3 fun z hz => by cases hz
    | length =>
      obtain ⟨y, t, h1, h2⟩ := hj
      obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨ty, k1, k2, k3⟩ := hver hr hu
      obtain ⟨y', t', hn, hy, ht⟩ := extentOf_node hv
      have ht := laws.same_ty _ _ ht
      subst ht
      exact same_extent v hw hJ (same_read laws v hw hJ (Or.inl ⟨rfl, hy⟩) (Or.inr ⟨t, h1⟩) k1 k2 k3
        fun z hz => by cases hz) hn h2
    | measure p m =>
      obtain ⟨y, t, h1, h2⟩ := hj
      obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨ty, k1, k2, k3⟩ := hver hr hu
      obtain ⟨y', t', hn, hra⟩ := measureAt_node hv
      have ht : t' = σ.int 64 false := F.measures st (hinp hst) _ hn y' m rfl
      subst ht
      refine same_measure v hw hJ (same_read laws v hw hJ hra (Or.inr ⟨t, h1⟩) k1 k2 k3 fun z hz => ?_) hn h2
      rcases hra with ⟨hp0, _⟩ | ⟨t'', hrd⟩
      · subst hp0
        cases hz
      · obtain ⟨n, hns, hnz⟩ := readsOlder_mem st.nodes (wf_parts hw).2.1 _ hrd z (List.mem_cons_of_mem _ hz)
        rw [← hnz]
        exact (content_sub v hw hJ hsub n hns).symm
  · intro b hb x hx
    obtain ⟨k, _, hp⟩ := hrec.each b hb
    exact fork_value F (hinp hst) hw (hp.x0.symm.trans hx)

end Bounds
end StateProof
end Kernel
