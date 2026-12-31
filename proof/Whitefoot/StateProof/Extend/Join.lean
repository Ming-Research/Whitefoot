module

public import Whitefoot.StateProof.Extend.JoinForms

/-!
# A join only adds and stays well formed (piece 3d of part L8's proofs, #1711)

`joinExtends` proves `JoinExtends`: a join of well-formed inputs is well
formed and, for the valuations that took an input the basis does not leave
out, extends that input. It follows the stages of `join` (`StateJoin.lean`):

- **What the inputs give** (`joinBase`). Two inputs give one name one node, one
  fact and one recorded join (`Inputs`), so their nodes together are distinct
  and each still follows the older ones it reads (`union_shape`), and what an
  input's state may hold the join may hold (`base_wf`). A fact or a join that
  one input alone has is kept under that input's literal, which holds for
  the valuations that took it (`base_extends`).
- **The joined versions** (`joinVersion`): each reads the version every input
  passes, of the inputs left out too, all nodes of the state (`versions_wf`).
- **The joined values** (`joinPlace`): reads and measures of the joined versions
  (`places_ok`).
- **The bounds and the carried forms** (`joinBounds_wf`).
- **The bounds of the parts of joined values** (`join_parts_wf`): reads of the
  joined versions, and facts over them.

`StateProof/Bounds/Join.lean` describes the same stages from the join's own
well-formedness, which is what is proved here, so only its lemmas that do not
take it are used.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open JoinStages (placesOf versionsOf mem_joinInputs mem_joinRemaining mem_liveInputs liveInputs_ne fact_same_eq
  rel_same_eq sameFormals_eq mem_unionNodes unionNodes_name)

variable {σ : StateSetting}

/-! ## What `joinFormed` gives of the inputs -/

/-- What a join's formation gives besides `Bounds.Formed`. -/
structure Inputs (j : String) (fork : State σ) (inputs : List (State σ)) : Prop where
  plain : Plain (j ++ " ").toList
  known : ∀ s ∈ inputs, s.known = fork.known
  jAlias : ∀ s ∈ inputs, ∀ a ∈ s.aliases, a.1.startsWith (j ++ " ") = false
  forkFacts : ∀ s ∈ inputs, ∀ f ∈ fork.facts, f ∈ s.facts
  forkCarried : ∀ s ∈ inputs, ∀ c ∈ fork.carried, ∃ d ∈ s.carried, d.rel = c.rel
  node : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ n ∈ s.nodes, ∀ m ∈ t.nodes, n.name = m.name → n = m
  fact : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ f ∈ s.facts, t.facts.any (·.id == f.id) = true → f ∈ t.facts
  join : ∀ s ∈ inputs, ∀ t ∈ inputs, ∀ e ∈ s.joins, t.joins.any (·.2.1 == e.2.1) = true → e ∈ t.joins

theorem plain_of_made {x : String} (hs : ' ' ∈ x.toList) (h : State.madeByTransfer x = false) :
    Plain x.toList := by
  refine ⟨hs, fun hp => ?_⟩
  have h1 : x.startsWith "v " = true := by
    rw [String.startsWith_string_iff, show "v ".toList = ['v', ' '] by decide]
    exact hp
  unfold State.madeByTransfer at h
  rw [h1] at h
  simp at h

theorem inputs_of (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (h : joinFormed j fork inputs = true) (hw : ∀ s ∈ inputs, WF s) : Inputs j fork inputs := by
  have F := Bounds.formed_of hl h
  simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hj⟩, _⟩, h2⟩, h3⟩, _⟩, h5⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hsub : ∀ s ∈ inputs, ∀ n ∈ fork.nodes, n ∈ s.nodes := by
    intro s hs n hn
    rw [F.forkNodes s hs] at hn
    exact List.mem_of_mem_drop hn
  refine
    { plain := plain_of_made ?_ (by simpa using hj)
      known := fun s hs => sameFormals_eq (h2 s hs).1.1
      jAlias := fun s hs a ha => by simpa using (h2 s hs).2 a ha
      forkFacts := fun s hs f hf => ?_
      forkCarried := fun s hs c hc => ?_
      node := fun s hs t ht n hn m hm e => ?_
      fact := fun s hs t ht f hf ha => ?_
      join := fun s hs t ht e he ha => ?_ }
  · rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  · obtain ⟨g, hg, e⟩ := List.any_eq_true.1 ((h3 s hs).1.1 f hf)
    rw [fact_same_eq f g e]
    exact hg
  · obtain ⟨d, hd, e⟩ := List.any_eq_true.1 ((h3 s hs).1.2 c hc)
    rw [Bool.and_eq_true] at e
    exact ⟨d, hd, (rel_same_eq _ _ e.2).symm⟩
  · have hm' := node?_of_mem (hw t ht).nodup hm
    rw [← List.take_append_drop (s.nodes.length - fork.nodes.length) s.nodes] at hn
    rcases List.mem_append.1 hn with hn | hn
    · have h1 := (h5 s hs t ht).1.1.1.1.1 n hn
      rw [e, hm'] at h1
      exact Bounds.node_same_eq hl h1
    · rw [← F.forkNodes s hs] at hn
      have h1 := node?_of_mem (hw t ht).nodup (hsub t ht n hn)
      rw [e, hm'] at h1
      exact (Option.some.inj h1).symm
  · exact find_same ((h5 s hs t ht).1.1.1.1.2 f hf) ha fun g hg => (fact_same_eq f g hg).symm
  · exact find_same ((h5 s hs t ht).1.1.1.2 e he) ha fun g hg => beq_iff_eq.1 hg

/-! ## The inputs the join is made from -/

/-- An input the basis keeps is one the join is made from, and so is every
input where it keeps none. -/
theorem mem_live {inputs : List (State σ)} {i : Nat} {s : State σ} (h : inputs[i]? = some s)
    (hb : basisContradictory σ s = false ∨ inputs.all (basisContradictory σ ·) = true) :
    (i, s) ∈ liveInputs σ inputs := by
  unfold liveInputs
  split
  · exact mem_joinInputs.2 h
  · next hne =>
    rcases hb with hb | hb
    · exact mem_joinRemaining.2 ⟨h, hb⟩
    · exfalso
      cases hr : joinRemaining σ inputs with
      | nil =>
        rw [hr] at hne
        exact hne rfl
      | cons p l =>
        obtain ⟨i', s'⟩ := p
        have hm := mem_joinRemaining.1 (show (i', s') ∈ joinRemaining σ inputs by rw [hr]; exact List.mem_cons_self)
        have h1 := List.all_eq_true.1 hb s' (List.mem_of_getElem? hm.1)
        rw [hm.2] at h1
        cases h1

/-! ## The inputs' nodes together -/

theorem readsOlder_over {acc : List (SNode σ)} (ha : readsOlder acc = true) :
    ∀ ns : List (SNode σ), readsOlder ns = true →
      readsOlder (ns.filter (fun n => !acc.any (·.name == n.name)) ++ acc) = true
  | [], _ => ha
  | n :: ns, h => by
    obtain ⟨h1, h2⟩ := readsOlder_cons h
    have ih := readsOlder_over ha ns h2
    cases hn : (!acc.any (·.name == n.name)) with
    | false =>
      simp only [List.filter_cons, hn, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      simp only [List.filter_cons, hn, ↓reduceIte, List.cons_append]
      show (n.reads.all (fun y => (ns.filter (fun n => !acc.any (·.name == n.name)) ++ acc).any (·.name == y)) &&
        readsOlder (ns.filter (fun n => !acc.any (·.name == n.name)) ++ acc)) = true
      rw [ih, Bool.and_true, List.all_eq_true]
      intro y hy
      obtain ⟨m, hm, he⟩ := h1 y hy
      subst he
      cases ha' : acc.any (·.name == m.name) with
      | true =>
        obtain ⟨k, hk, hkn⟩ := List.any_eq_true.1 ha'
        exact List.any_eq_true.2 ⟨k, List.mem_append_right _ hk, hkn⟩
      | false =>
        exact List.any_eq_true.2 ⟨m, List.mem_append_left _ (List.mem_filter.2 ⟨hm, by simp [ha']⟩), by simp⟩

/-- The nodes a join takes have distinct names, and each reads older ones. -/
theorem union_shape : ∀ (l : List (State σ)) (acc : List (SNode σ)), (∀ s ∈ l, WF s) →
    (acc.map (·.name)).Nodup → readsOlder acc = true →
    ((l.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc).map
        (·.name)).Nodup ∧
      readsOlder (l.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc) = true
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | s :: l, acc, hw, h1, h2 => by
    rw [List.foldl_cons]
    have w := hw s List.mem_cons_self
    refine union_shape l _ (fun t ht => hw t (List.mem_cons_of_mem _ ht)) ?_ (readsOlder_over h2 _ w.older)
    rw [List.map_append, List.nodup_append]
    refine ⟨(noRepeat_iff.1 w.nodup).sublist (List.filter_sublist.map _), h1, fun x hx y hy e => ?_⟩
    obtain ⟨n, hn, hnx⟩ := List.mem_map.1 hx
    obtain ⟨m, hm, hmy⟩ := List.mem_map.1 hy
    have h3 := (List.mem_filter.1 hn).2
    have h4 : acc.any (·.name == n.name) = true :=
      List.any_eq_true.2 ⟨m, hm, beq_iff_eq.2 (hmy.trans (e.symm.trans hnx.symm))⟩
    rw [h4] at h3
    cases h3

/-! ## What the join takes from its inputs -/

theorem base_kept {j : String} {fork : State σ} {inputs : List (State σ)} (F : Bounds.Formed j fork inputs)
    (I : Inputs j fork inputs) (hw : ∀ s ∈ inputs, WF s) {first : State σ} (live : List (Nat × State σ)) :
    noRepeat ((joinBase j fork inputs (joinRemaining σ inputs) live first).nodes.map (·.name)) = true ∧
      readsOlder (joinBase j fork inputs (joinRemaining σ inputs) live first).nodes = true ∧
      (∀ n ∈ (joinBase j fork inputs (joinRemaining σ inputs) live first).nodes, ∃ s ∈ inputs, n ∈ s.nodes) ∧
      (∀ s ∈ inputs, ∀ n ∈ s.nodes, n ∈ (joinBase j fork inputs (joinRemaining σ inputs) live first).nodes) ∧
      ∀ s ∈ inputs, NodesKept s (joinBase j fork inputs (joinRemaining σ inputs) live first) := by
  obtain ⟨s0, l0, e0⟩ := List.exists_cons_of_ne_nil F.nonempty
  have hs0 : s0 ∈ inputs := by rw [e0]; exact List.mem_cons_self
  have w0 := hw s0 hs0
  have hfn := F.forkNodes s0 hs0
  have hfork : ∀ n ∈ fork.nodes, n ∈ s0.nodes := by
    intro n hn
    rw [hfn] at hn
    exact List.mem_of_mem_drop hn
  have hnd : (fork.nodes.map (·.name)).Nodup := by
    rw [hfn]
    exact (noRepeat_iff.1 w0.nodup).sublist ((List.drop_sublist _ _).map _)
  have hol : readsOlder fork.nodes = true := by
    rw [hfn]
    exact Bounds.readsOlder_drop _ _ w0.older
  obtain ⟨h1, h2⟩ := union_shape inputs fork.nodes hw hnd hol
  have h3 : ∀ n ∈ State.unionNodes fork inputs, ∃ s ∈ inputs, n ∈ s.nodes := by
    intro n hn
    rcases mem_unionNodes hn with h | h
    · exact ⟨s0, hs0, hfork n h⟩
    · exact h
  have h4 : ∀ s ∈ inputs, ∀ n ∈ s.nodes, n ∈ State.unionNodes fork inputs := by
    intro s hs n hn
    obtain ⟨m, hm, hmn⟩ := unionNodes_name (fork := fork) hs hn
    obtain ⟨t, ht, hmt⟩ := h3 m hm
    rw [I.node s hs t ht n hn m hmt hmn.symm]
    exact hm
  refine ⟨noRepeat_iff.2 h1, h2, h3, h4, fun s hs x n hn => ?_⟩
  obtain ⟨hm, he⟩ := node?_mem hn
  rw [← he]
  exact node?_of_mem (noRepeat_iff.2 h1) (h4 s hs n hm)

theorem base_wf {j : String} {fork : State σ} {inputs : List (State σ)} (F : Bounds.Formed j fork inputs)
    (I : Inputs j fork inputs) (hw : ∀ s ∈ inputs, WF s) {first : State σ} (hf : first ∈ inputs)
    {live : List (Nat × State σ)} (hlive : ∀ i s, (i, s) ∈ live → s ∈ inputs) :
    WF (joinBase j fork inputs (joinRemaining σ inputs) live first) := by
  obtain ⟨h1, h2, h3, _, kept⟩ := base_kept F I hw (first := first) live
  have hnc : NoConst (joinBase j fork inputs (joinRemaining σ inputs) live first) := by
    intro n hn
    obtain ⟨s, hs, hm⟩ := h3 n hn
    exact (hw s hs).noConst n hm
  have hfact : ∀ s ∈ inputs, ∀ f ∈ s.facts, FactOk (joinBase j fork inputs (joinRemaining σ inputs) live first) f :=
    fun s hs f h => ((hw s hs).facts f h).mono (kept s hs) hnc
  refine ⟨h1, h2, hnc, fun f h => ?_, fun rv h => ?_, fun n h => ?_, fun n h => ?_, fun c h => ?_, ?_,
    fun a h => ?_, fun e h => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact hfact first hf f (List.mem_filter.1 h).1
    · obtain ⟨⟨i, s⟩, hs, h⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      have ok := hfact s (hlive i s hs) y (List.mem_filter.1 hy).1
      rw [← e]
      exact ⟨ok.reads, ok.inScope, ok.route, ok.stable, ok.source⟩
  · exact (kept first hf).isVer ((hw first hf).rootsVer rv (List.mem_filter.1 h).1)
  · obtain ⟨s, hs, hm⟩ := h3 n h
    exact kindOk_mono (kept s hs) ((hw s hs).kinds n hm)
  · obtain ⟨s, hs, hm⟩ := h3 n h
    exact (hw s hs).named n hm
  · have hc := (hw first hf).carried c (List.mem_filter.1 h).1
    exact ⟨hc.1, readsValues_mono (kept first hf) hnc hc.2⟩
  · have hk := (hw first hf).knownNodup
    rw [I.known first hf] at hk
    exact hk
  · have h' := List.mem_eraseDups.1 h
    obtain ⟨⟨i, s⟩, hs, ha⟩ := List.mem_flatMap.1 h'
    rw [has_false_iff]
    intro n hn e
    obtain ⟨t, ht, hm⟩ := h3 n hn
    have h4 := F.aliases s (hlive i s hs) t ht a ha
    rw [← e, has_iff.2 ⟨n, hm, rfl⟩] at h4
    cases h4
  · have h' : e ∈ first.known := by
      rw [I.known first hf]
      exact h
    have k := (hw first hf).known e h'
    have k' := k.mono (kept first hf)
    refine ⟨?_, k'.entry, k'.capture, k'.typed⟩
    rw [List.any_eq_false]
    intro p hp
    exact (List.any_eq_false.1 k.unnamed) p (List.mem_filter.1 hp).1

/-- What the join takes from its inputs extends each input it is made from,
for the valuations that took that input. -/
theorem base_extends {j : String} {fork : State σ} {inputs : List (State σ)} (F : Bounds.Formed j fork inputs)
    (I : Inputs j fork inputs) (hw : ∀ s ∈ inputs, WF s) {first : State σ} (hf : first ∈ inputs)
    {live : List (Nat × State σ)} {i0 : Nat} (hfl : (i0, first) ∈ live) {i : Nat} {s : State σ}
    (hs : s ∈ inputs) (hsl : (i, s) ∈ live) :
    State.ExtendsWhere (fun v => v.took j = some i) s (joinBase j fork inputs (joinRemaining σ inputs) live first) := by
  have hnodes := (base_kept F I hw (first := first) live).2.2.2.1
  have hlit : ∀ (v : SValuation) (c : Cond), v.took j = some i → v.holds c = true →
      v.holds ({ join := j, input := i } :: c) = true := by
    intro v c hv hc
    show ((v.took j == some i) && v.holds c) = true
    rw [hc, Bool.and_true]
    exact beq_iff_eq.2 hv
  refine ⟨hnodes s hs, fun f h => ?_, fun e h => ?_⟩
  · cases hc : live.all fun (_, st) => st.facts.any (·.id == f.id) with
    | true =>
      have h1 := List.all_eq_true.1 hc (i0, first) hfl
      refine ⟨f, List.mem_append_left _ (List.mem_filter.2 ⟨I.fact s hs first hf f h h1, hc⟩), rfl, rfl, rfl, rfl,
        fun _ _ h => h⟩
    | false =>
      refine ⟨{ f with cond := { join := j, input := i } :: f.cond }, List.mem_append_right _
        (List.mem_flatMap.2 ⟨(i, s), hsl, List.mem_map.2 ⟨f, List.mem_filter.2 ⟨h, ?_⟩, rfl⟩⟩), rfl, rfl, rfl, rfl,
        fun v hv hh => hlit v _ hv hh⟩
      show (!(live.all fun (_, st) => st.facts.any (·.id == f.id))) = true
      rw [hc]
      rfl
  · cases hc : live.all fun (_, st) => st.joins.any (·.2.1 == e.2.1) with
    | true =>
      have h1 := List.all_eq_true.1 hc (i0, first) hfl
      exact ⟨e, List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_filter.2 ⟨I.join s hs first hf e h h1, hc⟩)), rfl, fun _ _ h => h⟩
    | false =>
      refine ⟨({ join := j, input := i } :: e.1, e.2), List.mem_append_right _
        (List.mem_flatMap.2 ⟨(i, s), hsl, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨h, ?_⟩, rfl⟩⟩), rfl,
        fun v hv hh => hlit v _ hv hh⟩
      show (!(live.all fun (_, st) => st.joins.any (·.2.1 == e.2.1))) = true
      rw [hc]
      rfl

/-! ## The joined versions -/

theorem plain_jv {j : String} (hj : Plain (j ++ " ").toList) (r : String) : Plain (j ++ " " ++ r).toList :=
  plain_pre hj r

theorem versions_wf (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (I : Inputs j fork inputs) (hw : ∀ s ∈ inputs, WF s) {B : State σ} (wB : WF B)
    (kept : ∀ s ∈ inputs, NodesKept s B) (hB : ∀ n ∈ B.nodes, n.name.startsWith (j ++ " ") = false)
    (hA : ∀ a ∈ B.aliases, a.1.startsWith (j ++ " ") = false) (R : List (String × String)) :
    Adds B (R.foldl (joinVersion j inputs) B) ∧ WF (R.foldl (joinVersion j inputs) B) := by
  have key := foldl_inv
    (fun T : State σ => Adds B T ∧ WF T ∧ T.aliases = B.aliases ∧
      ∀ x, x.startsWith (j ++ " ") = true → T.has x = true → T.isVer x = true)
    (g := joinVersion j inputs) R ?_ B ⟨Adds.refl B, wB, rfl, ?_⟩
  · exact ⟨key.1, key.2.1⟩
  · rintro T ⟨r, ver⟩ _ ⟨ha, w, hal, hv⟩
    unfold joinVersion joinedVer
    dsimp only
    cases ht : T.tyOf ver with
    | none => exact ⟨ha, w, hal, hv⟩
    | some ty =>
      dsimp only
      have hp := plain_jv I.plain r
      have ok : NodeOk T ⟨j ++ " " ++ r, .ver (.joined j (inputs.map fun s => (s.rootVer r).getD ver)), ty⟩ := by
        refine ⟨?_, noConst_of_space hl hp.1, fun y hy => ?_, rfl, readNamed_of_not_v (not_v_of_plain hp)⟩
        · rw [hal]
          refine Bounds.lookup_none_of _ fun a ha' e => ?_
          have h1 := hA a ha'
          rw [e] at h1
          have h2 := Bounds.jv_starts j r
          rw [h1] at h2
          cases h2
        · have hy' : y ∈ inputs.map fun s => (s.rootVer r).getD ver := hy
          obtain ⟨s, hs, e⟩ := List.mem_map.1 hy'
          rw [← e]
          cases hu : s.rootVer r with
          | none => exact has_of_tyOf ht
          | some u =>
            exact has_of_isVer (ha.kept.isVer ((kept s hs).isVer
              ((hw s hs).rootsVer (r, u) (mem_of_lookup _ hu))))
      have h1 := addNode_wf w fun _ => ok
      have hver := addNode_isVer (v := .joined j (inputs.map fun s => (s.rootVer r).getD ver)) (ty := ty)
        (hv (j ++ " " ++ r) (Bounds.jv_starts j r))
      have h2 := setRoot_wf h1.2 r hver
      refine ⟨(ha.trans h1.1).trans h2.1, h2.2, (addNode_aliases T _ _ _).trans hal, fun x hx hh => ?_⟩
      by_cases e : x = j ++ " " ++ r
      · rw [e]
        exact hver
      · have hh' : T.has x = true := by
          have h3 : (T.addNode (j ++ " " ++ r) (.ver (.joined j (inputs.map fun s => (s.rootVer r).getD ver)))
            ty).has x = true := hh
          unfold State.has at h3 ⊢
          rw [addNode_node?_ne T _ _ _ e] at h3
          exact h3
        exact h1.1.kept.isVer (hv x hx hh')
  · intro x hx hh
    obtain ⟨n, hn, e⟩ := has_iff.1 hh
    have h1 := hB n hn
    rw [e, hx] at h1
    cases h1

/-! ## The joined values -/

/-- What each step of the places' fold keeps: the state only grows and stays
well formed, and each place's joined value, and its value at the fork, are
values of it. -/
def PlacesOk (T : State σ) (acc : JoinPlaced σ) : Prop :=
  Quiet T acc.1 ∧ WF acc.1 ∧ ∀ b ∈ acc.2.1, acc.1.isVal b.v = true ∧ ∀ x, b.x0 = some x → acc.1.isVal x = true

theorem placesOk_add {T st st' : State σ} {bs : List Bounded} {barred : List String}
    (h : PlacesOk T (st, bs, barred)) (q : Quiet st st') (w : WF st') {b : Bounded} (hv : st'.isVal b.v = true)
    (hx : ∀ x, b.x0 = some x → T.isVal x = true) : PlacesOk T (st', bs ++ [b], barred) := by
  have q0 : Quiet T st := h.1
  refine ⟨q0.trans q, w, fun b' hb' => ?_⟩
  rcases List.mem_append.1 hb' with h1 | h1
  · have h2 := h.2.2 b' h1
    exact ⟨q.adds.kept.isVal h2.1, fun x hx' => q.adds.kept.isVal (h2.2 x hx')⟩
  · rw [List.mem_singleton.1 h1]
    exact ⟨hv, fun x hx' => (q0.trans q).adds.kept.isVal (hx x hx')⟩

theorem bindingPlace_ok (hl : StateLaws σ) {j : String} (hj : Plain (j ++ " ").toList) {T fork : State σ}
    {rem : List (Nat × State σ)} {r : String} {t : σ.Ty} (hr : T.rootVer r = some (j ++ " " ++ r))
    (ht : T.tyOf (j ++ " " ++ r) = some t)
    (hx : ∀ x, (fork.rootVer r).bind fork.valueOf = some x → T.isVal x = true) (ty : σ.Ty)
    {st : State σ} {bs : List Bounded} {barred : List String} (h : PlacesOk T (st, bs, barred)) :
    PlacesOk T (bindingPlace j fork rem (st, bs, barred) r ty) := by
  have q : Quiet T st := h.1
  have w : WF st := h.2.1
  unfold bindingPlace bindingEnds joinedVer
  dsimp only
  split
  · split
    · have hp : Plain (j ++ " " ++ r ++ " value").toList := plain_pre (plain_jv hj r) " value"
      have hrd := readInto_wf hl w (name := st.unused (j ++ " " ++ r ++ " value")) (root := r) (path := [])
        (fun ver _ => readName_unused hl st [] ver [] hp) (Or.inr (not_v_of_plain (plain_unused st [] hp)))
        (fun i hi => by
          have hi' : i ∈ ([] : List String) := hi
          cases hi')
      refine placesOk_add h hrd.quiet hrd.wf (hrd.value ?_) hx
      rw [q.rootVer r, hr, Option.bind_some, q.adds.kept.tyOf t ht]
      rfl
    · exact h
  · exact h

theorem lengthPlace_ok (hl : StateLaws σ) {j : String} (hj : Plain (j ++ " ").toList) {T fork : State σ}
    {rem : List (Nat × State σ)} {r : String} {t : σ.Ty} (hr : T.rootVer r = some (j ++ " " ++ r))
    (ht : T.tyOf (j ++ " " ++ r) = some t)
    (hx : ∀ x, (fork.rootVer r).bind fork.extentOf? = some x → T.isVal x = true)
    {acc : JoinPlaced σ} (h : PlacesOk T acc) : PlacesOk T (lengthPlace j fork rem r acc) := by
  obtain ⟨st, bs, barred⟩ := acc
  have q : Quiet T st := h.1
  have w : WF st := h.2.1
  unfold lengthPlace joinedVer
  dsimp only
  split
  · split
    · have hp : Plain (j ++ " " ++ r ++ " value").toList := plain_pre (plain_jv hj r) " value"
      have hn := plain_unused st [] hp
      have hrd := readInto_wf hl w (name := st.unused (j ++ " " ++ r ++ " value")) (root := r) (path := [])
        (fun ver _ => readName_unused hl st [] ver [] hp) (Or.inr (not_v_of_plain hn))
        (fun i hi => by
          have hi' : i ∈ ([] : List String) := hi
          cases hi')
      have hval := hrd.value (by
        rw [q.rootVer r, hr, Option.bind_some, q.adds.kept.tyOf t ht]
        rfl)
      have hm := plain_unused (st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []) [] (plain_pre hn ".len")
      have hu := Growing.unused_apart (st.readInto (st.unused (j ++ " " ++ r ++ " value")) r [])
        (st.unused (j ++ " " ++ r ++ " value") ++ ".len") []
      have hlen := addValue_reads hrd.wf
        (name := (st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []).unused
          (st.unused (j ++ " " ++ r ++ " value") ++ ".len"))
        (sv := .extent ((st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []).canon
          (st.unused (j ++ " " ++ r ++ " value")))) (ty := σ.int 64 false) True
        (fun hh => by rw [hu.2.1] at hh; cases hh)
        fun _ => ⟨hu.2.2, noConst_of_space hl hm.1, fun y hy => by
          have hy' : y ∈ [(st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []).canon
            (st.unused (j ++ " " ++ r ++ " value"))] := hy
          rw [List.mem_singleton.1 hy']
          exact has_of_isVal hval, rfl, readNamed_of_not_v (not_v_of_plain hm)⟩
      exact placesOk_add h (hrd.quiet.trans hlen.quiet) hlen.wf (hlen.value trivial) hx
    · exact h
  · exact h

theorem measurePlace_ok (hl : StateLaws σ) {j : String} (hj : Plain (j ++ " ").toList) {T fork : State σ}
    {rem : List (Nat × State σ)} {r : String} {t : σ.Ty} (hr : T.rootVer r = some (j ++ " " ++ r))
    (ht : T.tyOf (j ++ " " ++ r) = some t) {p : SPath} {m : String} {t' : σ.Ty} (hpt : pathTy σ t p = some t')
    (hps : ∀ i ∈ p.subscripts, T.has i = true)
    (hx : ∀ x, ((fork.rootVer r).bind fun fv => fork.measureAt? fv p m) = some x → T.isVal x = true)
    {st : State σ} {bs : List Bounded} {barred : List String} (h : PlacesOk T (st, bs, barred)) :
    PlacesOk T (measurePlace j fork rem r (st, bs, barred) (p, m)) := by
  have q : Quiet T st := h.1
  have w : WF st := h.2.1
  unfold measurePlace measureEnds joinedVer
  dsimp only
  split
  · have hp : Plain (j ++ " " ++ r ++ SPath.key p ++ " value").toList :=
      plain_pre (plain_pre (plain_jv hj r) (SPath.key p)) " value"
    have hn := plain_unused st [] hp
    have hrd := readInto_wf hl w (name := st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")) (root := r)
      (path := p) (fun ver _ => readName_unused hl st [] ver p hp) (Or.inr (not_v_of_plain hn))
      (canonical_has_of_has w fun i hi => q.adds.kept.has (hps i hi))
    have hval := hrd.value (by
      rw [q.rootVer r, hr, Option.bind_some, q.adds.kept.tyOf t ht, Option.bind_some, hpt]
      rfl)
    have hm := plain_unused (st.readInto (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")) r p) []
      (plain_pre (plain_pre hn ".") m)
    have hu := Growing.unused_apart (st.readInto (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")) r p)
      (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value") ++ "." ++ m) []
    have hms := measureRead_wf (linked := false) hl hrd.wf m hval hu.2.2 (noConst_of_space hl hm.1) (not_v_of_plain hm)
      (fun hh => by rw [hu.2.1] at hh; cases hh)
    exact placesOk_add h (hrd.quiet.trans hms.quiet) hms.wf (hms.value trivial) hx
  · exact h

/-- What the places' fold needs of a root that takes a joined version. -/
structure RootOk (j : String) (inputs : List (State σ)) (T : State σ) (r : String) (t : σ.Ty) : Prop where
  root : T.rootVer r = some (j ++ " " ++ r)
  ty : T.tyOf (j ++ " " ++ r) = some t
  tys : ∀ s ∈ inputs, ∀ u, s.rootVer r = some u → s.tyOf u = some t

theorem places_ok (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (F : Bounds.Formed j fork inputs) (hj : Plain (j ++ " ").toList) (hw : ∀ s ∈ inputs, WF s)
    {T : State σ} (w : WF T) (kept : ∀ s ∈ inputs, NodesKept s T) {rem : List (Nat × State σ)}
    (hrem : ∀ i s, (i, s) ∈ rem → s ∈ inputs) (R : List (String × String))
    (hR : ∀ x ∈ R, ∃ t, RootOk j inputs T x.1 t) :
    PlacesOk T (R.foldl (joinPlace j fork rem) (T, [], [])) := by
  obtain ⟨s0, l0, e0⟩ := List.exists_cons_of_ne_nil F.nonempty
  have hs0 : s0 ∈ inputs := by rw [e0]; exact List.mem_cons_self
  have hx0 : ∀ (k : Bounds.Key) x, Bounds.valueAt fork k = some x → T.isVal x = true := fun k x hx =>
    (kept s0 hs0).isVal (Bounds.fork_value F hs0 (hw s0 hs0).wellFormed hx)
  refine foldl_inv (PlacesOk T) R ?_ (T, [], []) ⟨Quiet.refl T, w, fun b hb => by cases hb⟩
  rintro ⟨st, bs, barred⟩ ⟨r, ver⟩ hx h
  obtain ⟨t, ok⟩ := hR (r, ver) hx
  unfold joinPlace
  dsimp only
  cases st.tyOf ver with
  | none => exact h
  | some ty =>
    refine foldl_inv (PlacesOk T) _ ?_ _ (lengthPlace_ok hl hj ok.root ok.ty (fun x hx => hx0 (r, .length) x hx)
      (bindingPlace_ok hl hj ok.root ok.ty (fun x hx => hx0 (r, .value) x hx) ty h))
    rintro ⟨st, bs, barred⟩ ⟨p, m⟩ hpm h
    obtain ⟨i, s, u, hs, hu, hmem⟩ := Bounds.measuredPlaces_mem hpm
    have hsi := hrem i s hs
    have ws := hw s hsi
    have hpath : (∃ t', pathTy σ t p = some t') ∧ ∀ i ∈ p.subscripts, T.has i = true := by
      rcases Bounds.measuresOf_mem hmem with e | ⟨y, t', hy⟩
      · subst e
        exact ⟨⟨t, rfl⟩, fun i hi => by cases hi⟩
      · exact ⟨⟨t', Bounds.read_ty hl ws.wellFormed hy (ok.tys s hsi u hu)⟩, fun i hi =>
          (kept s hsi).has (ws.reads hy i (List.mem_cons_of_mem _ hi))⟩
    obtain ⟨⟨t', hpt⟩, hps⟩ := hpath
    exact measurePlace_ok hl hj ok.root ok.ty hpt hps (fun x hx => hx0 (r, .measure p m) x hx) h

/-! ## The join -/

/-- A join of inputs the basis leaves out all together records no bound. -/
theorem join_eq_none {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat} {first : State σ}
    {rest : List (Nat × State σ)} (hl : liveInputs σ inputs = (i, first) :: rest)
    (hne : (joinRemaining σ inputs).isEmpty = true) :
    joinWhole σ j fork inputs = (placesOf j fork inputs first).1 := by
  simp only [Kernel.joinWhole, placesOf, versionsOf, hl, hne, ↓reduceIte]

/-- A join adds to what it takes from its inputs and is well formed. -/
theorem whole_adds (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (F : Bounds.Formed j fork inputs) (I : Inputs j fork inputs) (hw : ∀ s ∈ inputs, WF s) {i0 : Nat}
    {first : State σ} {rest : List (Nat × State σ)} (hlive : liveInputs σ inputs = (i0, first) :: rest) :
    Adds (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first) (joinWhole σ j fork inputs) ∧
      WF (joinWhole σ j fork inputs) := by
  have hf : first ∈ inputs := List.mem_of_getElem? (mem_liveInputs (by rw [hlive]; exact List.mem_cons_self))
  have hli : ∀ i s, (i, s) ∈ liveInputs σ inputs → s ∈ inputs := fun i s h => List.mem_of_getElem? (mem_liveInputs h)
  have hrem : ∀ i s, (i, s) ∈ joinRemaining σ inputs → s ∈ inputs := fun i s h =>
    List.mem_of_getElem? (mem_joinRemaining.1 h).1
  obtain ⟨_, _, hBn, _, hBk⟩ := base_kept F I hw (first := first) (liveInputs σ inputs)
  have wB := base_wf F I hw hf hli
  obtain ⟨B, hB⟩ : ∃ B, joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first = B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, joinedRoots (liveInputs σ inputs) first = R := ⟨_, rfl⟩
  have hBa : ∀ a ∈ B.aliases, a.1.startsWith (j ++ " ") = false := by
    intro a ha
    rw [← hB] at ha
    obtain ⟨⟨i, s⟩, hs, h⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 ha)
    exact I.jAlias s (hli i s hs) a h
  rw [hB] at hBn hBk wB ⊢
  have hBfresh : ∀ n ∈ B.nodes, n.name.startsWith (j ++ " ") = false := by
    intro n hn
    obtain ⟨s, hs, hm⟩ := hBn n hn
    exact F.fresh s hs n hm
  obtain ⟨a1, w1⟩ := versions_wf hl I hw wB hBk hBfresh hBa R
  -- Each root that takes a joined version has one type in every input.
  have hRsub : ∀ x ∈ R, x ∈ first.roots := by
    intro x hx
    rw [← hR] at hx
    exact (List.mem_filter.1 (List.mem_filter.1 hx).1).1
  have hRnodup : (R.map (·.1)).Nodup := by
    rw [← hR]
    exact List.Pairwise.sublist (List.Sublist.map _ (List.filter_sublist.trans List.filter_sublist))
      (F.roots first hf)
  have hty : ∀ x ∈ R, ∃ t, first.tyOf x.2 = some t ∧
      ∀ s ∈ inputs, ∀ u, s.rootVer x.1 = some u → s.tyOf u = some t := by
    intro x hx
    have hxr := hRsub x hx
    obtain ⟨t, h1, _⟩ := F.types first hf first hf x hxr x.2
      (Bounds.lookup_mem_nodup first.roots (F.roots first hf) hxr)
    refine ⟨t, h1, fun s hs u hu => ?_⟩
    obtain ⟨t', h2, h3⟩ := F.types first hf s hs x hxr u hu
    rw [h1] at h2
    rw [h3, Option.some.inj h2]
  have V := Bounds.versions_fold (inputs := inputs) hBfresh R [] B (by simpa using hRnodup) (fun x hx => by
      obtain ⟨t, h1, _⟩ := hty x hx
      obtain ⟨n, hn, _⟩ := node?_of_tyOf h1
      obtain ⟨hm, he⟩ := node?_mem hn
      rw [← he]
      exact F.fresh first hf n hm)
    { nodes := fun _ h => h, new := fun _ h => Or.inl h, aliases := rfl, names := rfl, known := rfl,
      facts := rfl, carried := rfl, tys := fun _ _ => rfl, made := fun _ h => by cases h }
  have hroots : ∀ x ∈ R, ∃ t, RootOk j inputs (R.foldl (joinVersion j inputs) B) x.1 t := by
    intro x hx
    obtain ⟨t, h1, h2⟩ := hty x hx
    obtain ⟨h3, h4⟩ := V.made x (by simpa using hx) t ((hBk first hf).tyOf t h1)
    exact ⟨t, h3, tyOf_of_mem w1.nodup h4, h2⟩
  obtain ⟨T1, hT1⟩ : ∃ T1, R.foldl (joinVersion j inputs) B = T1 := ⟨_, rfl⟩
  rw [hT1] at a1 w1 hroots
  have kept1 : ∀ s ∈ inputs, NodesKept s T1 := fun s hs x n hn => a1.kept x n (hBk s hs x n hn)
  have hP := places_ok hl F I.plain hw w1 kept1 hrem (declaredOrder first R)
    fun x hx => hroots x (JoinStages.mem_declaredOrder.1 hx)
  have hPeq : placesOf j fork inputs first =
      (declaredOrder first R).foldl (joinPlace j fork (joinRemaining σ inputs)) (T1, [], []) := by
    rw [← hT1, ← hB, ← hR]
    rfl
  rw [← hPeq] at hP
  have q := hP.1
  have w2 := hP.2.1
  have a2 := a1.trans q.adds
  cases hne : (joinRemaining σ inputs).isEmpty with
  | true =>
    rw [join_eq_none hlive hne]
    exact ⟨a2, w2⟩
  | false =>
    rw [Bounds.join_eq hlive hne]
    have kept2 : ∀ s ∈ inputs, NodesKept s (placesOf j fork inputs first).1 :=
      fun s hs x n hn => q.adds.kept x n (kept1 s hs x n hn)
    have h3 := joinBounds_wf w2 (fork := fork) (rem := joinRemaining σ inputs)
      (bs := (placesOf j fork inputs first).2.1)
      { forkFacts := fun f h => ((hw first hf).facts f (I.forkFacts first hf f h)).mono (kept2 first hf) w2.noConst
        forkCarried := fun c h => by
          obtain ⟨d, hd, e⟩ := I.forkCarried first hf c h
          have hc := (hw first hf).carried d hd
          unfold CarriedOk at hc ⊢
          rw [e] at hc
          exact ⟨hc.1, readsValues_mono (kept2 first hf) w2.noConst hc.2⟩
        facts := fun i s hs f h => ((hw s (hrem i s hs)).facts f h).mono (kept2 s (hrem i s hs)) w2.noConst
        joined := fun b hb => (hP.2.2 b hb).1
        x0 := fun b hb => (hP.2.2 b hb).2 } j (placesOf j fork inputs first).2.2
    exact ⟨a2.trans h3.1, h3.2⟩

/-! ### The bounds of parts -/

theorem not_v_of_made {x : String} (h : State.madeByTransfer x = false) : x.startsWith "v " = false := by
  cases h1 : x.startsWith "v " with
  | false => rfl
  | true =>
    unfold State.madeByTransfer at h
    rw [h1] at h
    simp at h

theorem placePart_wf {ver : String} {acc : State σ × List (PartKey × String)} (w : WF acc.1) (hl : StateLaws σ)
    (k : PartKey) : QuietWF acc.1 (placePart ver acc k).1 := by
  unfold placePart
  split
  · next hs =>
    split
    · exact ⟨Quiet.refl _, w⟩
    · split
      · next t _ ht =>
        dsimp only
        split
        · next hg =>
          rw [Bool.and_eq_true] at hg
          obtain ⟨h1, h2, h3, h4⟩ := Growing.fresh_parts hg.1
          refine addVal_wf w fun _ => ⟨Option.isNone_iff_eq_none.1 h2, h4, fun y hy => ?_, ?_,
            readNamed_of_not_v (not_v_of_made h3)⟩
          · have hy' : y ∈ ver :: k.1.subscripts := hy
            rw [List.isEmpty_iff.1 hs, List.mem_singleton] at hy'
            rw [hy']
            exact has_of_isVer hg.2
          · show (acc.1.isVer ver && ((acc.1.tyOf ver).bind fun ty => pathTy σ ty k.1).any fun ty => σ.sameTy ty t) = true
            rw [hg.2, ht, Bool.true_and]
            exact hl.same_ty_refl t
        · exact ⟨Quiet.refl _, w⟩
      · exact ⟨Quiet.refl _, w⟩
  · exact ⟨Quiet.refl _, w⟩

theorem foldl_placePart_wf (hl : StateLaws σ) (ver : String) : ∀ (l : List PartKey)
    (acc : State σ × List (PartKey × String)), WF acc.1 → QuietWF acc.1 (l.foldl (placePart ver) acc).1
  | [], acc, w => ⟨Quiet.refl acc.1, w⟩
  | k :: l, acc, w => by
    rw [List.foldl_cons]
    have h := placePart_wf (ver := ver) w hl k
    exact h.trans (foldl_placePart_wf hl ver l _ h.2)

theorem addPart_wf {st : State σ} (w : WF st) (ver : String) (b : (PartForm × Int) × Nat) :
    FactsWF st (addPart ver st b) :=
  addRead_wf_of w _ _ _ _ _ (by cases b.1.1.route <;> rfl)

theorem verParts_wf (hl : StateLaws σ) {st : State σ} (w : WF st) (fork : State σ)
    (remaining : List (Nat × State σ)) (ver : JoinedVer σ) : QuietWF st (verParts σ fork remaining st ver) := by
  unfold verParts
  split
  · exact ⟨Quiet.refl st, w⟩
  · have h : QuietWF st (verPlaced remaining st ver).1 := foldl_placePart_wf hl ver.1 _ (st, []) w
    exact h.trans (factsWF_foldl (g := addPart ver.1) h.2
      (verBounds σ fork remaining ver (verPlaced remaining st ver)).zipIdx fun s _ ws b _ => addPart_wf ws ver.1 b).quiet

theorem foldl_verParts_wf (hl : StateLaws σ) (fork : State σ) (remaining : List (Nat × State σ)) :
    ∀ (l : List (JoinedVer σ)) (st : State σ), WF st → QuietWF st (l.foldl (verParts σ fork remaining) st)
  | [], st, w => ⟨Quiet.refl st, w⟩
  | ver :: l, st, w => by
    rw [List.foldl_cons]
    have h := verParts_wf hl w fork remaining ver
    exact h.trans (foldl_verParts_wf hl fork remaining l _ h.2)

/-- The last stage of a join keeps it well formed. -/
theorem join_parts_wf (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (w : WF (joinWhole σ j fork inputs)) : QuietWF (joinWhole σ j fork inputs) (join σ j fork inputs) :=
  foldl_verParts_wf hl fork (joinRemaining σ inputs) _ _ w

theorem extendsWhere_all {P : SValuation → Prop} {a b : State σ} (h : a.Extends b) : State.ExtendsWhere P a b := by
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := h
  refine ⟨h1, fun f hf => ?_, fun e he => ?_⟩
  · obtain ⟨f', hf', e1, e2, e3, e4, hc⟩ := h2 f hf
    exact ⟨f', hf', e1, e2, e3, e4, fun v _ => hc v trivial⟩
  · obtain ⟨e', he', e1, hc⟩ := h3 e he
    exact ⟨e', he', e1, fun v _ => hc v trivial⟩

end Extend
end StateProof

open StateProof StateProof.Extend

theorem StateProof.Extend.wholeExtends (σ : StateSetting) : StateProof.WholeExtends σ := by
  intro hl j fork inputs hjf hin
  have hw : ∀ s ∈ inputs, WF s := fun s hs => wellFormed_iff.1 (hin s hs)
  have F := StateProof.Bounds.formed_of hl hjf
  have I := inputs_of hl hjf hw
  obtain ⟨⟨i0, first⟩, rest, hlive⟩ := List.exists_cons_of_ne_nil
    (StateProof.JoinStages.liveInputs_ne (σ := σ) F.nonempty)
  have hfl : (i0, first) ∈ liveInputs σ inputs := by rw [hlive]; exact List.mem_cons_self
  obtain ⟨ha, w⟩ := whole_adds hl F I hw hlive
  refine ⟨w.wellFormed, fun i s hs hb => ?_⟩
  exact extendsWhere_trans
    (base_extends F I hw (List.mem_of_getElem? (StateProof.JoinStages.mem_liveInputs hfl)) hfl
      (List.mem_of_getElem? hs) (mem_live hs hb))
    (extendsWhere_all ha.extends)

theorem joinExtends : JoinExtends := by
  intro σ hl j fork inputs hjf hin
  obtain ⟨hw, hext⟩ := StateProof.Extend.wholeExtends σ hl j fork inputs hjf hin
  have h := join_parts_wf hl (wellFormed_iff.1 hw)
  exact ⟨h.2.wellFormed, fun i s hs hb => extendsWhere_trans (hext i s hs hb) (extendsWhere_all h.1.adds.extends)⟩

end Kernel
