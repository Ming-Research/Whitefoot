module

public import Whitefoot.OperandViews
public import Whitefoot.StateProof.ExitView
public import Whitefoot.StateProof.Selections

/-!
# The proofs that a view of operands describes an arrival

`bindOperandViews` and `lengthNodeViews` keep a state a view (`OperandView`) as
a judgment makes it; `viewsDescribe` gives the frame it describes. The rest
says what the terms of a view read in that frame.
-/

@[expose] public section


namespace Kernel

open StateProof StateProof.Growing ExitProof

variable {σ : StateSetting}

/-! ## Made names -/

theorem MadeName.append {s : String} (h : MadeName s) (t : String) : MadeName (s ++ t) := by
  obtain ⟨c, u, hu, hc, hs⟩ := h
  exact ⟨c, u ++ t.toList, by rw [String.toList_append, hu]; rfl, hc, List.mem_append_left _ hs⟩

theorem MadeName.unused (st : State σ) {base : String} (h : MadeName base) (extra : List String) :
    MadeName (st.unused base extra) := by
  obtain ⟨c, u, hu, hc, hs⟩ := h
  obtain ⟨t, ht⟩ := unused_begins st base extra
  exact ⟨c, u ++ t, by rw [ht, hu]; rfl, hc, List.mem_append_left _ hs⟩

theorem madeName_ne_entry {s : String} (h : MadeName s) (y : String) : s ≠ entryVerName y := by
  intro he
  obtain ⟨c, t, ht, hc, _⟩ := h
  have h2 : s.toList = ("entry " ++ y).toList := congrArg String.toList he
  have hen : "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] := by decide
  rw [ht, String.toList_append, hen] at h2
  exact hc (List.cons.inj h2).1

theorem madeName_not_const (hl : StateLaws σ) {s : String} (h : MadeName s) : (σ.constant s).isNone = true := by
  cases hc : σ.constant s with
  | none => rfl
  | some _ =>
    obtain ⟨c, t, ht, _, hs⟩ := h
    have hsp : ' ' ∈ s.toList := by
      rw [ht]
      exact List.mem_cons_of_mem _ hs
    exact absurd List.mem_cons_self (hl.const_names s (by rw [hc]; rfl) ' ' hsp)

theorem madeName_length : MadeName "length " :=
  ⟨'l', "ength ".toList, by decide, by decide, by decide⟩

/-! ## Making a view -/

theorem OperandView.refl {st : State σ} (hw : st.WellFormed = true) : OperandView st st [] := by
  obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
  exact ⟨⟨[], rfl, fun _ h => by cases h⟩, hnr, hro, rfl, fun y h => canon_of_has hw h, rfl, rfl, rfl,
    ⟨[], rfl, fun _ h => by cases h⟩, fun _ h => .inl h, fun _ _ => rfl, (fun _ h => by cases h),
    List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem ViewGrows.refl (V : State σ) (bs : List (String × String)) (xs : List String) : ViewGrows V V bs bs xs :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

theorem ViewGrows.trans {V V' V'' : State σ} {bs bs' bs'' : List (String × String)} {xs ys zs : List String}
    (h : ViewGrows V V' bs bs' xs) (h' : ViewGrows V' V'' bs' bs'' ys) (hx : ∀ x ∈ xs, x ∈ zs)
    (hy : ∀ y ∈ ys, y ∈ zs) : ViewGrows V V'' bs bs'' zs :=
  ⟨fun n hn => h'.nodes n (h.nodes n hn), fun b hb => h'.bound b (h.bound b hb), fun b hb =>
    (h'.only b hb).elim (fun h1 => (h.only b h1).imp id (hx _)) (fun h1 => .inr (hy _ h1))⟩

theorem ReadsValue.mono {V V' : State σ} {bs bs' : List (String × String)} {xs : List String} {t : Term} {x : String}
    (h : ReadsValue V bs t x) (g : ViewGrows V V' bs bs' xs) : ReadsValue V' bs' t x := by
  rcases h with ⟨n, e, hn⟩ | ⟨b, s, z, ty, e, hn⟩
  · exact .inl ⟨n, e, g.bound _ hn⟩
  · exact .inr ⟨b, s, z, ty, e, g.nodes _ hn⟩

theorem OperandView.canon {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs) (x : String) :
    V.canon x = st.canon x := by
  unfold State.canon
  rw [h.aliases]

theorem OperandView.has {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs) {x : String}
    (hx : st.has x = true) : V.has x = true := by
  obtain ⟨n, hn, rfl⟩ := node_of_has hx
  obtain ⟨N, hN, _⟩ := h.nodes
  exact has_of_mem (grow_sub hN n hn)

/-- A node of a made name, of a value or a version, keeps a view one: what it
reads is a node, and its name is new. -/
theorem OperandView.addNode {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs)
    {name : String} {k : NodeKind} {ty : σ.Ty} (hm : MadeName name) (hnew : V.has name = false)
    (hal : V.aliases.lookup name = none)
    (hr : ∀ y ∈ (⟨name, k, ty⟩ : SNode σ).reads, V.has y = true) :
    OperandView st (V.addNode name k ty) bs ∧ (∀ n ∈ V.nodes, n ∈ (V.addNode name k ty).nodes) ∧
      (⟨name, k, ty⟩ : SNode σ) ∈ (V.addNode name k ty).nodes := by
  have he : V.addNode name k ty = { V with nodes := ⟨name, k, ty⟩ :: V.nodes } := by
    simp [State.addNode, hnew]
  have hnot : name ∉ V.nodes.map (·.name) := by
    intro hmem
    obtain ⟨n, hn, hne⟩ := List.mem_map.1 hmem
    have h1 := has_of_mem hn
    rw [hne, hnew] at h1
    cases h1
  rw [he]
  have hdist : noRepeat (((⟨name, k, ty⟩ : SNode σ) :: V.nodes).map (·.name)) = true := noRepeat_cons_of hnot h.distinct
  obtain ⟨N, hN, hmade⟩ := h.nodes
  refine ⟨⟨⟨⟨name, k, ty⟩ :: N, ?_, ?_⟩, hdist, ?_, h.aliases, ?_, h.facts, h.joins, h.known, h.names, h.roots,
    h.kept, ?_, h.apart, h.new, h.made⟩, fun n hn => List.mem_cons_of_mem _ hn, List.mem_cons_self⟩
  · show (⟨name, k, ty⟩ : SNode σ) :: V.nodes = _
    rw [hN]
    rfl
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact hm
    · exact hmade n hn
  · show ((⟨name, k, ty⟩ : SNode σ).reads.all (fun y => V.nodes.any (·.name == y)) && readsOlder V.nodes) = true
    rw [h.older, Bool.and_true, List.all_eq_true]
    intro y hy
    obtain ⟨n, hn, hne⟩ := node_of_has (hr y hy)
    exact List.any_eq_true.2 ⟨n, hn, by simp [hne]⟩
  · intro y hy
    by_cases hyn : y = name
    · subst hyn
      show (V.aliases.lookup y).getD y = y
      rw [hal]
      rfl
    · refine h.unaliased y ?_
      obtain ⟨n, hn, hne⟩ := node_of_has hy
      rcases List.mem_cons.1 (show n ∈ (⟨name, k, ty⟩ : SNode σ) :: V.nodes from hn) with rfl | hn
      · exact absurd hne.symm hyn
      · rw [← hne]
        exact has_of_mem hn
  · intro b hb
    obtain ⟨r, ver, t, h1, h2, h3, h4⟩ := h.bound b hb
    refine ⟨r, ver, t, h1, h2, List.mem_cons_of_mem _ h3, ?_⟩
    obtain ⟨m, hm', hmt⟩ : ∃ m, V.node? b.2 = some m ∧ m.ty = t := by
      unfold State.tyOf at h4
      exact Option.map_eq_some_iff.1 h4
    have hmem := List.mem_of_find?_eq_some hm'
    have hmn : m.name = b.2 := by simpa using List.find?_some hm'
    have h5 := tyOf_of_mem (st := { V with nodes := (⟨name, k, ty⟩ : SNode σ) :: V.nodes }) hdist
      (List.mem_cons_of_mem _ hmem)
    rw [hmn, hmt] at h5
    exact h5

theorem lengthNodeViews : LengthNodeViews := by
  intro σ st V bs ref h href
  unfold State.lengthNode
  dsimp only
  split
  · exact ⟨h, fun _ hn => hn⟩
  · obtain ⟨_, h2, h3⟩ := unused_apart V ("length " ++ ref) []
    obtain ⟨h4, h5, _⟩ := h.addNode (k := .val (.extent (V.canon ref))) (ty := σ.int 64 false)
      ((madeName_length.append ref).unused V []) h2 h3 (by
        intro y hy
        have e : y = V.canon ref := by simpa [SNode.reads] using hy
        rw [e]
        exact href)
    exact ⟨h4, h5⟩

theorem termOf_cases (V : State σ) (x : String) :
    (∃ b s z ty, V.termOf x = .lit b s z ∧ (⟨V.canon x, .val (.lit (.int b s z)), ty⟩ : SNode σ) ∈ V.nodes) ∨
      V.termOf x = .name (V.canon x) := by
  unfold State.termOf
  split
  · rename_i nm b s z ty hn
    have hm := List.mem_of_find?_eq_some hn
    have he : nm = V.canon x := by simpa using List.find?_some hn
    subst he
    exact .inl ⟨b, s, z, ty, rfl, hm⟩
  · exact .inr rfl

theorem bindOperandViews : BindOperandViews := by
  intro σ st V bs root ver x h hroot hver hx
  have hcx : V.canon x = st.canon x := h.canon x
  rcases termOf_cases V x with ⟨b, s, z, ty, ht, hm⟩ | ht
  · have he : V.bindOperand root ver x = (V, .lit b s z) := by
      unfold State.bindOperand
      rw [ht]
    rw [he]
    exact ⟨bs, h, ViewGrows.refl _ _ _, .inr ⟨b, s, z, ty, rfl, by rw [← hcx]; exact hm⟩⟩
  · obtain ⟨hrx, _, hrr⟩ := unused_fresh V root (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots)
    have he : V.bindOperand root ver x =
        (V.declare (V.unused root (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots))
            (V.unused root (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots)) (V.canon x)
            (V.unused ver [V.unused root (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots)]),
          .name (V.unused root (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots))) := by
      unfold State.bindOperand
      rw [ht]
    rw [he]
    have hrm := hroot.unused V (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots)
    generalize V.unused root (V.names.map (·.1) ++ V.names.map (·.2) ++ V.nodeRoots) = r at hrx hrr hrm
    simp only [List.mem_append, not_or] at hrx
    obtain ⟨⟨hr1, hr2⟩, hr3⟩ := hrx
    obtain ⟨_, hw1, hw2⟩ := unused_apart V ver [r]
    have hwm := hver.unused V [r]
    generalize V.unused ver [r] = w at hw1 hw2 hwm
    have hcc : V.canon (V.canon x) = V.canon x := h.unaliased _ hx
    obtain ⟨ty, hty⟩ := tyOf_of_has hx
    rw [declare_eq V r r (V.canon x) w (by rw [hcc]; exact hty), hcc]
    obtain ⟨h1, h2, h3⟩ := h.addNode (k := .ver (.value (V.canon x))) (ty := ty) hwm hw1 hw2 (by
      intro y hy
      have e : y = V.canon x := by simpa [SNode.reads] using hy
      rw [e]
      exact hx)
    have hxty : (V.addNode w (.ver (.value (V.canon x))) ty).tyOf (V.canon x) = some ty := by
      obtain ⟨m, hm, hmt⟩ : ∃ m, V.node? (V.canon x) = some m ∧ m.ty = ty := by
        unfold State.tyOf at hty
        exact Option.map_eq_some_iff.1 hty
      have hmn : m.name = V.canon x := by simpa using List.find?_some hm
      have h5 := tyOf_of_mem h1.distinct (h2 m (List.mem_of_find?_eq_some hm))
      rw [hmn, hmt] at h5
      exact h5
    have hnames : (V.addNode w (.ver (.value (V.canon x))) ty).names = V.names := by
      simp [State.addNode, hw1]
    have hroots : (V.addNode w (.ver (.value (V.canon x))) ty).roots = V.roots := by
      simp [State.addNode, hw1]
    generalize V.addNode w (.ver (.value (V.canon x))) ty = U at h1 h2 h3 hxty hnames hroots
    rw [hcx] at h3 hxty
    have hUr : U.rootVer r = none := by
      unfold State.rootVer
      rw [hroots]
      exact RelSubst.lookup_none_of hrr
    have hstr : st.rootVer r = none := by
      cases hs : st.rootVer r with
      | none => rfl
      | some u =>
        have h4 := h1.kept r (by rw [hs]; rfl)
        rw [hUr, hs] at h4
        cases h4
    obtain ⟨M, hM, hMr⟩ := h1.names
    have hkeys : ∀ b ∈ bs, b.1 ∈ V.names.map (·.1) := by
      intro b hb
      obtain ⟨r', _, _, hl, _⟩ := h.bound b hb
      exact List.mem_map.2 ⟨_, mem_of_lookup _ hl, rfl⟩
    refine ⟨(r, st.canon x) :: bs, ⟨h1.nodes, h1.distinct, h1.older, h1.aliases, h1.unaliased, h1.facts, h1.joins,
      h1.known, ⟨(r, r) :: M, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h2, fun b hb => List.mem_cons_of_mem _ hb, ?_⟩,
      .inl ⟨r, rfl, List.mem_cons_self⟩⟩
    · show (r, r) :: V.names = _
      rw [← hnames, hM]
      rfl
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hstr, by simp⟩
      · obtain ⟨h4, h5⟩ := hMr q hq
        exact ⟨h4, by rw [List.map_cons]; exact List.mem_cons_of_mem _ h5⟩
    · intro rr hrr'
      change rr ∈ (r, w) :: U.roots.filter (·.1 != r) at hrr'
      rcases List.mem_cons.1 hrr' with rfl | hrr'
      · refine .inr ⟨hstr, fun hc => hr3 ?_, fun hc => hr2 ?_, ?_⟩
        · obtain ⟨N, hN, _⟩ := h.nodes
          exact nodeRoots_mono (grow_sub hN) hc
        · rw [← hnames, hM, List.map_append]
          exact List.mem_append_right _ hc
        · show r ∈ ((r, r) :: V.names).map (·.2)
          exact List.mem_cons_self
      · rcases h1.roots rr (List.mem_filter.1 hrr').1 with h4 | ⟨h4, h5, h6, h7⟩
        · exact .inl h4
        · refine .inr ⟨h4, h5, h6, ?_⟩
          rw [hnames] at h7
          show rr.1 ∈ ((r, r) :: V.names).map (·.2)
          exact List.mem_cons_of_mem _ h7
    · intro k hk
      have hne : k ≠ r := fun e => by rw [e, hstr] at hk; cases hk
      show (U.setRoot r w).rootVer k = _
      rw [setRoot_rootVer_ne U w hne]
      exact h1.kept k hk
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨r, w, ty, ?_, setRoot_rootVer_self U r w, h3, hxty⟩
        show List.lookup r ((r, r) :: V.names) = some r
        simp
      · obtain ⟨r', ver', t, h4, h5, h6, h7⟩ := h1.bound b hb
        have hne1 : (b.1 == r) = false := by
          cases hb' : b.1 == r
          · rfl
          · exact absurd (beq_iff_eq.1 hb' ▸ hkeys b hb) hr1
        have hne2 : r' ≠ r := fun e => by rw [e, hUr] at h5; cases h5
        refine ⟨r', ver', t, ?_, ?_, h6, h7⟩
        · show List.lookup b.1 ((r, r) :: V.names) = some r'
          rw [List.lookup_cons, hne1, ← hnames]
          exact h4
        · show (U.setRoot r w).rootVer r' = _
          rw [setRoot_rootVer_ne U w hne2]
          exact h5
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hc => ?_, h1.apart⟩
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hc
      have hbe' : b.1 = r := hbe
      exact hr1 (hbe' ▸ hkeys b hb)
    · intro b hb hc
      rcases List.mem_cons.1 hb with rfl | hb
      · refine hr1 ?_
        rw [← hnames, hM, List.map_append]
        exact List.mem_append_right _ hc
      · exact h1.new b hb hc
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hrm
      · exact h1.made b hb
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr List.mem_cons_self
      · exact .inl hb

/-! ## The frame of a view -/

theorem lookup_none_append {β : Type} {x : String} : ∀ (M l : List (String × β)), (∀ q ∈ M, q.1 ≠ x) →
    (M ++ l).lookup x = l.lookup x
  | [], _, _ => rfl
  | (k, b) :: M, l, h => by
    have hb : (x == k) = false := by simpa using fun e : x = k => h (k, b) List.mem_cons_self e.symm
    rw [List.cons_append, List.lookup_cons, hb]
    exact lookup_none_append M l fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem OperandView.lookup_old {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs) {x : String}
    (hx : x ∉ bs.map (·.1)) : V.names.lookup x = st.names.lookup x := by
  obtain ⟨M, hM, hMr⟩ := h.names
  rw [hM]
  exact lookup_none_append M st.names fun q hq e => hx (e ▸ (hMr q hq).2)

theorem boundEntry_spec {st V : State σ} {v : SValuation} {root : String → Root} {b : String × String}
    {e : RootEntry σ.toRelSetting} (h : boundEntry σ st V v root b = some e) :
    e.name = b.1 ∧ e.root = root b.1 ∧ contentIn (viewContents σ st V v) b.2 = some e.held ∧
      V.tyOf b.2 = some e.ty := by
  unfold boundEntry at h
  split at h
  · rename_i hd ty h1 h2
    cases h
    exact ⟨rfl, rfl, h1, h2⟩
  · cases h

theorem OperandView.formal? {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs) {R : String}
    (hR : (st.rootVer R).isSome = true) : V.formal? R = st.formal? R := by
  obtain ⟨M, hM, hMr⟩ := h.names
  have hn : V.names.any (·.2 == R) = st.names.any (·.2 == R) := by
    rw [hM, List.any_append]
    have h0 : M.any (·.2 == R) = false := List.any_eq_false.2 fun q hq hc => by
      have e : q.2 = R := by simpa using hc
      have h1 := (hMr q hq).1
      rw [e] at h1
      rw [h1] at hR
      cases hR
    rw [h0, Bool.false_or]
  unfold State.formal?
  rw [hn, h.known]

/-- What a view keeps of the state it is made from: its nodes' contents, and
what each name that is no made one's node has. -/
theorem OperandView.contents {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs)
    (hw : st.WellFormed = true) (v : SValuation) :
    ∀ n ∈ st.nodes, contentIn (viewContents σ st V v) n.name = contentIn (evalAll σ v st) n.name := by
  obtain ⟨N, hN, _⟩ := h.nodes
  obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
  refine view_contents v hN hnr hro h.distinct h.older ?_
  intro R h1 h2
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 h1
  rcases h.roots (R, ver) (mem_of_lookup _ hv) with hm | ⟨_, hn, _⟩
  · have h3 : (st.rootVer R).isSome = true := lookup_isSome_of_mem hm
    rw [Option.isNone_iff_eq_none.1 h2] at h3
    cases h3
  · exact hn

theorem OperandView.content {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs)
    (hw : st.WellFormed = true) (v : SValuation) {x : String} (hx : st.has x = true) :
    contentIn (viewContents σ st V v) x = contentIn (evalAll σ v st) x := by
  obtain ⟨n, hn, rfl⟩ := node_of_has hx
  exact h.contents hw v n hn

theorem OperandView.tyOf {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs)
    (hw : st.WellFormed = true) {x : String} (hx : st.has x = true) : V.tyOf x = st.tyOf x := by
  obtain ⟨n, hn, rfl⟩ := node_of_has hx
  obtain ⟨N, hN, _⟩ := h.nodes
  rw [tyOf_of_mem h.distinct (grow_sub hN n hn), tyOf_of_mem (wf_parts hw).1 hn]

theorem viewsDescribe : ViewsDescribe := by
  intro σ st V bs a v root hl hw hcov h typed
  refine ⟨?_, h.contents hw v⟩
  obtain ⟨N, hN, hmade⟩ := h.nodes
  obtain ⟨hnr, _, hcn, _⟩ := wf_parts hw
  have hsub := grow_sub hN
  have hcnV : ∀ n ∈ V.nodes, (σ.constant n.name).isNone = true := by
    intro n hn
    rw [hN] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact madeName_not_const hl (hmade n hn)
    · exact hcn n hn
  have hcont := h.contents hw v
  have hold : ∀ y, y ∉ N.map (·.name) → contentIn (viewContents σ st V v) y =
      contentIn (evalAll σ v st) y ∧ V.node? y = st.node? y := fun y hy => view_old v hN hcont hy
  have hent : ∀ y, entryVerName y ∉ N.map (·.name) := by
    intro y hy
    obtain ⟨n, hn, hne⟩ := List.mem_map.1 hy
    exact madeName_ne_entry (hmade n hn) y hne
  have hstOld : ∀ y, st.has y = true → y ∉ N.map (·.name) := by
    intro y hy
    obtain ⟨n, hn, hne⟩ := node_of_has hy
    rw [← hne]
    exact not_mem_of_noRepeat_append (by rw [← hN]; exact h.distinct) n hn
  have hver : ∀ ver y t, (⟨ver, .ver (.value y), t⟩ : SNode σ) ∈ V.nodes →
      contentIn (viewContents σ st V v) ver = contentIn (viewContents σ st V v) y :=
    fun ver y t hn => fold_content (viewValuation st V v) V.tyOf V.nodes h.distinct h.older _ hn
  obtain ⟨hch, _, b1, b2, b3, _, _⟩ := coversUnder_models hcov
  have oldKey : ∀ e ∈ (pointFrame σ st v a).roots, e.name ∉ bs.map (·.1) := by
    intro e he hm
    obtain ⟨r, ver, hr, _⟩ := b1 e he
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hm
    exact h.new b hb (by rw [hbe]; exact List.mem_map.2 ⟨_, mem_of_lookup _ hr, rfl⟩)
  unfold ModelsUnder
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hh
    rw [h.joins] at he
    exact hch e he hh
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨b, hb, hbe⟩ := List.mem_filterMap.1 he
      obtain ⟨e1, _, e3, e4⟩ := boundEntry_spec hbe
      obtain ⟨r, ver, ty, h1, h2, h3, h4⟩ := h.bound b hb
      refine ⟨r, ver, by rw [e1]; exact h1, h2, (hver ver b.2 ty h3).trans e3, ?_⟩
      have h5 : V.tyOf ver = some ty := tyOf_of_mem h.distinct h3
      rw [h5, ← h4, e4]
    · obtain ⟨r, ver, h1, h2, h3, h4⟩ := b1 e he
      have hhas : st.has ver = true := by
        obtain ⟨n, hn, hne⟩ := node_of_content h3
        rw [← hne]
        exact has_of_mem hn
      have h5 : st.rootVer r = some ver := h2
      refine ⟨r, ver, (h.lookup_old (oldKey e he)).trans h1, (h.kept r (by rw [h5]; rfl)).trans h5,
        (h.content hw v hhas).trans h3, (h.tyOf hw hhas).trans h4⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨b, hb, hbe⟩ := List.mem_filterMap.1 he
      obtain ⟨_, _, e3, e4⟩ := boundEntry_spec hbe
      exact typed b hb _ _ e3 e4
    · exact b2 e he
  · intro x r ver hd h1 h2 h3
    by_cases hx : x ∈ bs.map (·.1)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨r', ver', ty, h4, h5, h6, h7⟩ := h.bound b hb
      rw [h1] at h4
      cases h4
      have h8 : V.rootVer r = some ver := h2
      rw [h8] at h5
      cases h5
      have h9 : contentIn (viewContents σ st V v) b.2 = some hd := (hver ver b.2 ty h6).symm.trans h3
      have he : boundEntry σ st V v root b = some { name := b.1, root := root b.1, held := hd, ty } := by
        unfold boundEntry
        rw [h9, h7]
      exact ⟨_, List.mem_append_left _ (List.mem_filterMap.2 ⟨b, hb, he⟩), rfl⟩
    · rw [h.lookup_old hx] at h1
      cases hr : st.rootVer r with
      | none =>
        rcases h.roots (r, ver) (mem_of_lookup _ h2) with hm | ⟨_, _, hn, _⟩
        · have h4 : (st.rootVer r).isSome = true := lookup_isSome_of_mem hm
          rw [hr] at h4
          cases h4
        · exact absurd (List.mem_map.2 ⟨_, mem_of_lookup _ h1, rfl⟩) hn
      | some u =>
        have h4 := h.kept r (by rw [hr]; rfl)
        have h5 : V.rootVer r = some ver := h2
        rw [h5, hr] at h4
        cases h4
        have hhas : st.has ver = true := has_of_isVer (roots_isVer hw _ (mem_of_lookup _ hr))
        have h6 : contentIn (evalAll σ v st) ver = some hd := (h.content hw v hhas).symm.trans h3
        obtain ⟨e, he, hen⟩ := b3 x r ver hd h1 hr h6
        exact ⟨e, List.mem_append_right _ he, hen⟩
  · exact roots_view (T := V) hw hcov (fun y => y ∉ N.map (·.name)) hold hent hstOld
      (fun rr hrr => (h.roots rr hrr).imp id (·.1)) (fun R hR => h.formal? hR)
  · intro fact hf hcond
    rw [h.facts] at hf
    exact oldFacts_view (T := V) (v := v) (v' := viewValuation st V v) hw h.distinct hsub hcnV hcont (fun _ => rfl)
      hcov.2.2.2.2 fact hf hcond

/-- What a sound derivation asks of a state and a frame it describes, beside
the reads of the obligation: a state's formal referents have places, and the
frame's stores hold the named constants as the setting folds them. -/
structure FrameDescribed (σ : StateSetting) (V : State σ) (f : RelFrame σ.toRelSetting) (u : SValuation) : Prop where
  models : ModelsUnder σ V f u
  formals : ∀ r ∈ V.roots, (V.formal? r.1).isSome = true → (u.place r.1).isSome = true
  constants : ConstantsInStore σ.toRelSetting f

/-- The formal referents of a view are those of its state, which have places. -/
theorem OperandView.formals {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs)
    {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v) :
    ∀ r ∈ V.roots, (V.formal? r.1).isSome = true → ((viewValuation st V v).place r.1).isSome = true := by
  intro r hr hf
  rcases h.roots r hr with hm | ⟨_, _, _, hn⟩
  · obtain ⟨_, hplace, _, hrs, _⟩ := hc
    obtain ⟨p, hp, _⟩ := hrs r hm
    have hs : (st.rootVer r.1).isSome = true := lookup_isSome_of_mem hm
    have e : (viewValuation st V v).place r.1 = some p := by
      rw [view_place (fun h' => by rw [Option.isNone_iff_eq_none.1 h'.2] at hs; cases hs), hplace]
      exact hp
    simp [e]
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hn
    have named : V.names.any (·.2 == r.1) = true := List.any_eq_true.2 ⟨q, hq, by simpa using e⟩
    simp [State.formal?, named] at hf

/-! ## What the terms of a view read -/

theorem find_filterMap_key {α β : Type} (F : α × β → Option (RootEntry σ.toRelSetting)) (key : α × β → String)
    (hF : ∀ b e, F b = some e → e.name = key b) : ∀ (l : List (α × β)) (L : List (RootEntry σ.toRelSetting)),
    (l.map key).Nodup → ∀ b ∈ l, ∀ e, F b = some e → (l.filterMap F ++ L).find? (·.name == key b) = some e
  | [], _, _, b, hb, _, _ => by cases hb
  | c :: l, L, hn, b, hb, e, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hb with rfl | hb
    · have hk := hF b e he
      rw [List.filterMap_cons, he]
      simp [hk]
    · have hne : key c ≠ key b := fun e' => hn.1 (e' ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
      have ih := find_filterMap_key F key hF l L hn.2 b hb e he
      rw [List.filterMap_cons]
      cases hc : F c with
      | none => exact ih
      | some e' =>
        have hk := hF c e' hc
        have hf : (e'.name == key b) = false := by rw [hk]; simpa using hne
        simp only [List.cons_append, List.find?_cons, hf]
        exact ih

/-- A bound name holds its operand's content in the frame of the view. -/
theorem OperandView.lookup_bound {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs)
    {v : SValuation} {a : ArrivalAt σ} {root : String → Root} {n x : String} (hb : (n, x) ∈ bs) {hd : Held}
    {ty : σ.Ty} (hc : contentIn (viewContents σ st V v) x = some hd) (ht : V.tyOf x = some ty) :
    (viewFrame σ st V v a root bs).lookup n = some { name := n, root := root n, held := hd, ty } := by
  have he : boundEntry σ st V v root (n, x) = some { name := n, root := root n, held := hd, ty } := by
    unfold boundEntry
    simp only [hc, ht]
  exact find_filterMap_key (boundEntry σ st V v root) (·.1) (fun b e hbe => (boundEntry_spec hbe).1) bs _ h.apart
    (n, x) hb _ he

/-- A name the view does not make reads in its frame what it reads in the
point frame of the state. -/
theorem OperandView.lookup_kept {st V : State σ} {bs : List (String × String)} {v : SValuation} {a : ArrivalAt σ}
    {root : String → Root} {x : String} (hx : x ∉ bs.map (·.1)) :
    (viewFrame σ st V v a root bs).lookup x = (pointFrame σ st v a).lookup x := by
  refine find?_append_none _ _ _ fun e he => ?_
  obtain ⟨b, hb, hbe⟩ := List.mem_filterMap.1 he
  rw [(boundEntry_spec hbe).1]
  cases hc : b.1 == x
  · rfl
  · exact absurd (beq_iff_eq.1 hc ▸ List.mem_map.2 ⟨b, hb, rfl⟩) hx

/-- What the terms of a view read of a value that has a content: that value,
and each read they make reaches it, through no reference. -/
structure TermHolds (σ : StateSetting) (f : RelFrame σ.toRelSetting) (t : Term) (w : Owned) (ty : σ.Ty) : Prop where
  value : evalVal σ.toRelSetting f t = some (Val.ofOwned w)
  type : typeOf σ.toRelSetting f.tyOf t = some ty ∨
    ∃ b s z, w = .int b s z ∧ typeOf σ.toRelSetting f.tyOf t = some (σ.int b s)
  reads : ∀ u ∈ t.reads, readHolds σ.toRelSetting f u = true
  uses : ∀ u ∈ t.readUses [], u.selection = none ∧ u.available σ f

theorem lit_content {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs) {v : SValuation}
    {x : String} {w0 : Owned} {ty : σ.Ty} (hn : (⟨x, .val (.lit w0), ty⟩ : SNode σ) ∈ V.nodes) {hd : Held}
    (hc : contentIn (viewContents σ st V v) x = some hd) : hd = .owned w0 := by
  have h1 := fold_content (viewValuation st V v) V.tyOf V.nodes h.distinct h.older _ hn
  have h2 : contentIn (viewContents σ st V v) x =
      Option.filter (fun h => inTypeRange σ h ty) (some (.owned w0)) := h1
  rw [hc] at h2
  exact Option.some.inj (Option.filter_eq_some_iff.1 h2.symm).1 |>.symm

theorem ReadsValue.holds {st V : State σ} {bs : List (String × String)} (h : OperandView st V bs) {v : SValuation}
    {a : ArrivalAt σ} {root : String → Root} {t : Term} {x : String} (hr : ReadsValue V bs t x) {w : Owned}
    {ty : σ.Ty} (hc : contentIn (viewContents σ st V v) x = some (.owned w)) (ht : V.tyOf x = some ty) :
    TermHolds σ (viewFrame σ st V v a root bs) t w ty := by
  rcases hr with ⟨n, rfl, hb⟩ | ⟨b, s, z, u, rfl, hn⟩
  · have hl := h.lookup_bound (a := a) (root := root) hb hc ht
    have hbd : (viewFrame σ st V v a root bs).bound = [] := rfl
    refine ⟨?_, .inl ?_, ?_, ?_⟩
    · simp [evalVal, hbd, hl]
    · simp [typeOf, RelFrame.tyOf, hbd, hl]
    · intro u hu
      have e : u = .name n := by simpa [Term.reads, Term.norm, Term.normAt, Term.formedReads] using hu
      subst e
      simp [readHolds, readAt, hbd, hl]
    · intro u hu
      have e : u = ⟨[], n, .name n, none⟩ := by
        simpa [Term.readUses, Term.norm, Term.normAt, Term.usesIn] using hu
      subst e
      have here : readHolds σ.toRelSetting (viewFrame σ st V v a root bs) (.name n) = true ∧
          ∀ e, (viewFrame σ st V v a root bs).lookup n = some e → σ.referent e.ty = none →
            ∃ w, e.held = .owned w := by
        refine ⟨by simp [readHolds, readAt, hbd, hl], fun e he _ => ?_⟩
        rw [hl] at he
        cases he
        exact ⟨w, rfl⟩
      exact ⟨rfl, here⟩
  · have e := lit_content h hn hc
    cases e
    refine ⟨by simp [evalVal, Val.ofOwned], .inr ⟨b, s, z, rfl, by simp [typeOf]⟩, ?_, ?_⟩
    · intro u hu
      simp [Term.reads, Term.norm, Term.normAt, Term.formedReads] at hu
    · intro u hu
      simp [Term.readUses, Term.norm, Term.normAt, Term.usesIn] at hu

/-! ## What a derived relation says of the operands -/

/-- A relation a sound derivation gives in a state holds in a frame the state
describes in which its reads reach what the frame holds, through no
reference. -/
theorem derived_holds {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives) {V : State σ}
    {f : RelFrame σ.toRelSetting} {u : SValuation} (hm : FrameDescribed σ V f u) {r : Rel}
    (hd : derives V (.entails [] (.rel r)) = true) (hr : ∀ t ∈ r.reads, readHolds σ.toRelSetting f t = true)
    (hs : ∀ w ∈ r.readUses [], w.selection = none ∧ w.available σ f) :
    evalRel σ.toRelSetting f r = some true := by
  have h := sound V _ f u hd hm.models (by
    refine List.all_eq_true.2 fun t ht => hr t ?_
    have h1 : t ∈ rootReadsOf [] r.reads := by simpa [Obligation.rootReads, Stated.rootReads] using ht
    exact (List.mem_filter.1 h1).1) ⟨hm.formals, fun w hw => by
      have here := hs w (by simpa [Obligation.readUses, Stated.readUses] using hw)
      exact ⟨here.2, fun _ sel => by rw [here.1] at sel; cases sel⟩⟩ hm.constants
  have h1 : (∀ p ∈ ([] : List Stated), Holds σ.toRelSetting f p) → Holds σ.toRelSetting f (.rel r) := h
  exact h1 (fun _ hp => by cases hp)

theorem askRel_nil {derives : State σ → Obligation → Bool} {V : State σ} {r : Rel} (h : askRel derives V r = []) :
    derives V (.entails [] (.rel r)) = true := by
  unfold askRel at h
  dsimp only at h
  split at h
  · assumption
  · cases h

/-- A comparison of two operands a judgment does not refuse holds of their
values. -/
theorem asked_cmp {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives) {V : State σ}
    {f : RelFrame σ.toRelSetting} {u : SValuation} (hm : FrameDescribed σ V f u) {op : Cmp} {s t : Term}
    {b b' : Nat} {g g' : Bool} {x y : Int} {ty ty' : σ.Ty} (hs : TermHolds σ f s (.int b g x) ty)
    (ht : TermHolds σ f t (.int b' g' y) ty') (h : askRel derives V (.cmp op s t) = []) : op.eval x y = true := by
  have h1 := derived_holds sound hm (askRel_nil h) (by
    intro t' ht'
    rcases List.mem_append.1 (show t' ∈ s.reads ++ t.reads from ht') with h' | h'
    · exact hs.reads _ h'
    · exact ht.reads _ h') (by
    intro w hw
    rcases List.mem_append.1 (show w ∈ s.readUses [] ++ t.readUses [] from hw) with h' | h'
    · exact hs.uses _ h'
    · exact ht.uses _ h')
  have h2 : evalVal σ.toRelSetting f s = some (.int x) := hs.value
  have h3 : evalVal σ.toRelSetting f t = some (.int y) := ht.value
  simpa [evalRel, h2, h3] using h1

end Kernel
