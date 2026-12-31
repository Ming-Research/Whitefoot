module

public import Whitefoot.StateProof.Bounds.Places

/-!
# The value a state names of a place (piece 7 of part L8's proofs)

A state names the value of a version along a path as a read of it, or as the
written value of a whole-root version (`ReadsAt`). In a well-formed state that
value has the type the path has and the content the version has there
(`reads_value`), so the values two states name of one path of two versions of
one type and one content are one (`same_read`), and so are the measures of
them (`same_measure`). Each reads the same in the frames of the two states
(`same_eval`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Bounds

variable {σ : StateSetting}

theorem kind_clause {st : State σ} (hw : st.WellFormed = true) {n : SNode σ} (hn : n ∈ st.nodes) :
    (match n.kind with
      | .val (.row r args) => args.all st.isVal && st.operandTypes r args
      | .val (.construct _ fields) => fields.all fun f => st.isVal f.2
      | .ver (.value x) => st.isVal x && (st.tyOf x).any (σ.sameTy n.ty)
      | .val (.read ver path) =>
        st.isVer ver && ((st.tyOf ver).bind fun ty => pathTy σ ty path).any fun ty => σ.sameTy ty n.ty
      | .val (.refRead reads _) => reads.all fun r =>
        st.isVer r.version && (r.source.isSome ||
          ((st.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy n.ty))
      | _ => true) = true := by
  have h := wf_kinds hw
  unfold State.nodeKinds at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.1 h.2 n hn

/-- A read of a version has the type its path has there. -/
theorem read_ty (laws : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) {y ver : String} {p : SPath}
    {t ty : σ.Ty} (hn : (⟨y, .val (.read ver p), t⟩ : SNode σ) ∈ st.nodes) (hty : st.tyOf ver = some ty) :
    pathTy σ ty p = some t := by
  have h := kind_clause hw hn
  dsimp only at h
  rw [hty, Bool.and_eq_true] at h
  have h2 := h.2
  simp only [Option.bind_some] at h2
  cases hp : pathTy σ ty p with
  | none => rw [hp] at h2; simp at h2
  | some t' =>
    rw [hp] at h2
    simp only [Option.any_some] at h2
    rw [laws.same_ty _ _ h2]

/-- `y` is the value a state names of a version along a path: a read of it,
or the value a whole-root version holds. -/
def ReadsAt (st : State σ) (ver : String) (p : SPath) (y : String) : Prop :=
  (p = [] ∧ st.valueOf ver = some y) ∨ ∃ t, (⟨y, .val (.read ver p), t⟩ : SNode σ) ∈ st.nodes

theorem node_eta {n : SNode σ} {y : String} {k : NodeKind} (h1 : n.name = y) (h2 : n.kind = k) :
    n = ⟨y, k, n.ty⟩ := by
  obtain ⟨a, b, c⟩ := n
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- The value a whole-root version holds is its written value or a read. -/
theorem valueOf_cases {st : State σ} {ver y : String} (h : st.valueOf ver = some y) :
    (∃ x t, (⟨ver, .ver (.value x), t⟩ : SNode σ) ∈ st.nodes ∧ y = st.canon x) ∨
      ∃ t, (⟨y, .val (.read ver []), t⟩ : SNode σ) ∈ st.nodes := by
  unfold State.valueOf at h
  split at h
  · rename_i a x t hf
    obtain ⟨hm, hn⟩ := node?_mem hf
    have ha : a = ver := hn
    subst ha
    exact Or.inl ⟨x, t, hm, (Option.some.inj h).symm⟩
  · right
    rw [Option.map_eq_some_iff] at h
    obtain ⟨m, hf, hy⟩ := h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    obtain ⟨a, k, t⟩ := m
    dsimp only at hk hy
    split at hk
    · have hu := beq_iff_eq.1 hk
      subst hu
      subst hy
      exact ⟨t, hm⟩
    · cases hk

theorem filter_idem {α : Type} (q : α → Bool) (o : Option α) : (o.filter q).filter q = o.filter q := by
  cases o with
  | none => rfl
  | some a => cases h : q a <;> simp [Option.filter, h]

theorem reads_value (laws : StateLaws σ) (v : SValuation) {st : State σ} (hw : st.WellFormed = true)
    {ver y : String} {p : SPath} {ty : σ.Ty} (h : ReadsAt st ver p y) (hty : st.tyOf ver = some ty) :
    ∃ n ∈ st.nodes, n.name = y ∧ (∃ sv, n.kind = .val sv) ∧ pathTy σ ty p = some n.ty ∧
      contentIn (evalAll σ v st) y =
        Option.filter (fun w => inTypeRange σ w n.ty) (readContent σ (evalAll σ v st) st.tyOf ver p) := by
  have hread : ∀ {q : SPath} {t : σ.Ty}, (⟨y, .val (.read ver q), t⟩ : SNode σ) ∈ st.nodes →
      ∃ n ∈ st.nodes, n.name = y ∧ (∃ sv, n.kind = .val sv) ∧ pathTy σ ty q = some n.ty ∧
        contentIn (evalAll σ v st) y =
          Option.filter (fun w => inTypeRange σ w n.ty) (readContent σ (evalAll σ v st) st.tyOf ver q) :=
    fun hn => ⟨_, hn, rfl, ⟨_, rfl⟩, read_ty laws hw hn hty, Growing.node_content hw v hn⟩
  rcases h with ⟨rfl, h⟩ | ⟨t, hn⟩
  · rcases valueOf_cases h with ⟨x, t, hm, hy⟩ | ⟨t, hn⟩
    · have hk := kind_clause hw hm
      dsimp only at hk
      rw [Bool.and_eq_true] at hk
      obtain ⟨n, hn, hnx, sv, hsv⟩ := isVal_mem hk.1
      have hyx : y = x := by
        rw [hy, ← hnx]
        exact Growing.canon_of_has hw (has_of_mem hn)
      have ht : n.ty = t := by
        have h2 := hk.2
        rw [← hnx, tyOf_of_mem (wf_parts hw).1 hn] at h2
        exact (laws.same_ty _ _ (by simpa using h2)).symm
      have htt : t = ty := by
        have h3 := tyOf_of_mem (wf_parts hw).1 hm
        rw [show (⟨ver, .ver (.value x), t⟩ : SNode σ).name = ver from rfl, hty] at h3
        exact (Option.some.inj h3).symm
      refine ⟨n, hn, hnx.trans hyx.symm, ⟨sv, hsv⟩, by rw [ht, htt]; rfl, ?_⟩
      have hc : contentIn (evalAll σ v st) ver = contentIn (evalAll σ v st) x := Growing.node_content hw v hm
      have hx := Growing.node_content hw v hn
      rw [evalNode_val hsv, hnx] at hx
      show _ = Option.filter _ (contentIn (evalAll σ v st) ver)
      rw [hc, hyx, hx, filter_idem]
    · exact hread hn
  · exact hread hn

/-- A read's content depends on its version's content and type and on its
subscripts'. -/
theorem readContent_moved {M M' : List (String × Option Held)} {T T' : String → Option σ.Ty}
    {ver ver' : String} {p : SPath} (hc : contentIn M ver = contentIn M' ver') (ht : T ver = T' ver')
    (hs : ∀ x ∈ p.subscripts, contentIn M x = contentIn M' x) :
    readContent σ M T ver p = readContent σ M' T' ver' p := by
  have hv : contentValue M ver = contentValue M' ver' := by
    unfold contentValue
    rw [hc]
  have hi : ∀ x ∈ p.subscripts, contentIndex M x = contentIndex M' x := by
    intro x hx
    unfold contentIndex contentValue
    rw [hs x hx]
  unfold readContent
  split
  · exact hc
  · rw [hv, ht]
    cases contentValue M' ver' with
    | none => rfl
    | some w =>
      cases T' ver' with
      | none => rfl
      | some ty =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [walkPath_congr w ty p hi]

/-- One state's value and another's have one type and one content. -/
def Same (v : SValuation) (st J : State σ) (e x : String) : Prop :=
  ∃ n ∈ st.nodes, ∃ m ∈ J.nodes, n.name = e ∧ m.name = x ∧ (∃ sv, n.kind = .val sv) ∧
    (∃ sv, m.kind = .val sv) ∧ n.ty = m.ty ∧
    contentIn (evalAll σ v st) e = contentIn (evalAll σ v J) x

theorem same_read (laws : StateLaws σ) (v : SValuation) {st J : State σ} (hw : st.WellFormed = true)
    (hJ : J.WellFormed = true) {ver jv e x : String} {p : SPath} {ty : σ.Ty} (h : ReadsAt st ver p e)
    (h' : ReadsAt J jv p x) (hty : st.tyOf ver = some ty) (hty' : J.tyOf jv = some ty)
    (hc : contentIn (evalAll σ v st) ver = contentIn (evalAll σ v J) jv)
    (hs : ∀ z ∈ p.subscripts, contentIn (evalAll σ v st) z = contentIn (evalAll σ v J) z) :
    Same v st J e x := by
  obtain ⟨n, hn, hne, hnk, hnt, hnc⟩ := reads_value laws v hw h hty
  obtain ⟨m, hm, hme, hmk, hmt, hmc⟩ := reads_value laws v hJ h' hty'
  have ht : n.ty = m.ty := Option.some.inj (hnt.symm.trans hmt)
  refine ⟨n, hn, m, hm, hne, hme, hnk, hmk, ht, ?_⟩
  rw [hnc, hmc, ht, readContent_moved hc (hty.trans hty'.symm) hs]

theorem same_measure (v : SValuation) {st J : State σ} (hw : st.WellFormed = true)
    (hJ : J.WellFormed = true) {y y' e x m : String} {t : σ.Ty} (h : Same v st J y y')
    (he : (⟨e, .val (.measure y m), t⟩ : SNode σ) ∈ st.nodes)
    (hx : (⟨x, .val (.measure y' m), t⟩ : SNode σ) ∈ J.nodes) : Same v st J e x := by
  obtain ⟨n, hn, k, hk, hne, hke, _, _, ht, hc⟩ := h
  refine ⟨_, he, _, hx, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ?_⟩
  have h1 := Growing.node_content hw v he
  have h2 := Growing.node_content hJ v hx
  rw [evalNode_val rfl] at h1 h2
  dsimp only at h1 h2
  rw [h1, h2]
  have hv : contentValue (evalAll σ v st) y = contentValue (evalAll σ v J) y' := by
    unfold contentValue
    rw [hc]
  have hty : st.tyOf y = J.tyOf y' := by
    rw [← hne, ← hke, tyOf_of_mem (wf_parts hw).1 hn, tyOf_of_mem (wf_parts hJ).1 hk, ht]
  unfold nodeContent
  dsimp only
  rw [hv, hty]

/-- The lengths of two references with one content have one content. -/
theorem same_extent (v : SValuation) {st J : State σ} (hw : st.WellFormed = true)
    (hJ : J.WellFormed = true) {y y' e x : String} {t : σ.Ty} (h : Same v st J y y')
    (he : (⟨e, .val (.extent y), t⟩ : SNode σ) ∈ st.nodes)
    (hx : (⟨x, .val (.extent y'), t⟩ : SNode σ) ∈ J.nodes) : Same v st J e x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hc⟩ := h
  refine ⟨_, he, _, hx, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ?_⟩
  have h1 := Growing.node_content hw v he
  have h2 := Growing.node_content hJ v hx
  rw [evalNode_val rfl] at h1 h2
  dsimp only at h1 h2
  rw [h1, h2]
  unfold nodeContent
  dsimp only
  rw [hc]

/-- A name's value in a frame with no bound variables that has it. -/
theorem evalVal_name {τ : RelSetting} {f : RelFrame τ} {x : String} {en : RootEntry τ} (hb : f.bound = [])
    (h : f.lookup x = some en) :
    evalVal τ f (.name x) = match en.held with
      | .owned w => some (Val.ofOwned w)
      | _ => none := by
  simp only [evalVal, hb, List.lookup_nil, h]
  cases en.held <;> rfl

theorem frame_entry {st : State σ} (v : SValuation) (hw : st.WellFormed = true) (entry now : Store)
    (history : σ.History) {n : SNode σ} (hn : n ∈ st.nodes) {sv : SVal} (hk : n.kind = .val sv) {h : Held}
    (hc : contentIn (evalAll σ v st) n.name = some h) :
    ∃ en, (frameOf σ st (evalAll σ v st) entry now history).lookup n.name = some en ∧ en.held = h := by
  rw [frame_lookup _ _ _ _ (wf_parts hw).1, node?_of_mem (wf_parts hw).1 hn]
  refine ⟨{ name := n.name, root := .binding ([], 0) n.name, held := h, ty := n.ty }, ?_, rfl⟩
  simp only [Option.bind_some, frameEntry, hk, frameHeld, hc, Option.map_some]

/-- The term a fact reads a value by has, in the value's own state, the value
the name of the same value has in the other. -/
theorem same_eval (v : SValuation) {st J : State σ} (hw : st.WellFormed = true) (hJ : J.WellFormed = true)
    {e x : String} (h : Same v st J e x) (hs : (contentIn (evalAll σ v st) e).isSome = true) (entry now : Store)
    (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (st.termOf e) =
      evalVal σ.toRelSetting (frameOf σ J (evalAll σ v J) entry now history) (.name x) := by
  obtain ⟨n, hn, m, hm, rfl, rfl, ⟨sv, hsv⟩, ⟨sv', hsv'⟩, _, hc⟩ := h
  obtain ⟨w, hcw⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨en, hen, henh⟩ := frame_entry v hw entry now history hn hsv hcw
  obtain ⟨em, hem, hemh⟩ := frame_entry v hJ entry now history hm hsv' (hc.symm.trans hcw)
  rw [evalVal_name rfl hem, hemh]
  unfold State.termOf
  rw [Growing.canon_of_has hw (has_of_mem hn), node?_of_mem (wf_parts hw).1 hn]
  split
  · rename_i a b s z t hnk
    have hnk' : n = ⟨a, .val (.lit (.int b s z)), t⟩ := Option.some.inj hnk
    have h1 := Growing.node_content hw v hn
    rw [hcw, evalNode_val (by rw [hnk'])] at h1
    have h2 : nodeContent σ v (evalAll σ v st) st.tyOf n = some (.owned (.int b s z)) := by
      rw [hnk']
      rfl
    rw [h2] at h1
    have h3 : w = .owned (.int b s z) := by
      simp only [Option.filter] at h1
      split at h1
      · exact Option.some.inj h1
      · cases h1
    rw [h3]
    rfl
  · rw [evalVal_name rfl hen, henh]

/-! ## The measures a state names -/

theorem measureAt_node {st : State σ} {ver e m : String} {p : SPath} (h : st.measureAt? ver p m = some e) :
    ∃ y t, (⟨e, .val (.measure y m), t⟩ : SNode σ) ∈ st.nodes ∧ ReadsAt st ver p y := by
  unfold State.measureAt? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, k, t⟩, hf, hy⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hk := List.find?_some hf
  dsimp only at hk hy
  subst hy
  split at hk
  · rename_i y m'
    rw [Bool.and_eq_true] at hk
    have hmm : m' = m := by simpa using hk.1
    subst hmm
    refine ⟨y, t, hm, ?_⟩
    have h2 := hk.2
    split at h2
    · rename_i hp
      exact Or.inl ⟨by simpa using hp, by simpa using h2⟩
    · split at h2
      · rename_i b u q t' hn
        obtain ⟨h3, h4⟩ := node?_mem hn
        have hb : b = y := h4
        rw [Bool.and_eq_true] at h2
        have hu : u = ver := by simpa using h2.1
        have hq : q = p := by simpa using h2.2
        subst hb
        subst hu
        subst hq
        exact Or.inr ⟨t', h3⟩
      · cases h2
  · cases hk

/-- What a state names as the length of the run a version's reference refers to
is the length of the version's whole value. -/
theorem extentOf_node {st : State σ} {ver e : String} (h : st.extentOf? ver = some e) :
    ∃ y t, (⟨e, .val (.extent y), t⟩ : SNode σ) ∈ st.nodes ∧ st.valueOf ver = some y ∧
      σ.sameTy t (σ.int 64 false) = true := by
  unfold State.extentOf? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, k, t⟩, hf, hy⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hk := List.find?_some hf
  dsimp only at hk hy
  subst hy
  split at hk
  · rename_i y
    rw [Bool.and_eq_true] at hk
    exact ⟨y, t, hm, by simpa using hk.1, hk.2⟩
  · cases hk

/-- What a listed measure of a version is a measure of. -/
theorem measuresOf_mem {st : State σ} {ver m : String} {p : SPath} (h : (p, m) ∈ st.measuresOfVer ver) :
    p = [] ∨ ∃ y t, (⟨y, .val (.read ver p), t⟩ : SNode σ) ∈ st.nodes := by
  unfold State.measuresOfVer at h
  obtain ⟨⟨a, k, t⟩, _, hf⟩ := List.mem_filterMap.1 h
  dsimp only at hf
  split at hf
  · split at hf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
      exact Or.inl hf.1.symm
    · split at hf
      · rename_i b u q t' hn
        split at hf
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hf
          rw [Bool.and_eq_true] at hc
          have hu : u = ver := by simpa using hc.1
          have hq : q = p := hf.1
          subst hu
          subst hq
          exact Or.inr ⟨b, t', (node?_mem hn).1⟩
        · cases hf
      · cases hf
  · cases hf

theorem measuresOf_of_at {st : State σ} {ver e m : String} {p : SPath} (h : st.measureAt? ver p m = some e) :
    st.measuresOfVer ver ≠ [] := by
  unfold State.measureAt? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨a, k, t⟩, hf, _⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hk := List.find?_some hf
  dsimp only at hk
  intro hnil
  unfold State.measuresOfVer at hnil
  have hn := List.filterMap_eq_nil_iff.1 hnil _ hm
  dsimp only at hn
  split at hk
  · rename_i y m'
    dsimp only at hn
    rw [Bool.and_eq_true] at hk
    have h2 := hk.2
    split at hn
    · cases hn
    · rename_i hv
      split at h2
      · exact hv h2
      · rename_i hp
        split at h2
        · rename_i b u q t' hy
          rw [hy] at hn
          rw [Bool.and_eq_true] at h2
          have hq : q = p := by simpa using h2.2
          subst hq
          have hc : (u == ver && !q.isEmpty) = true := by
            rw [h2.1]
            simpa using hp
          dsimp only at hn
          rw [hc] at hn
          cases hn
        · cases h2
  · cases hk

end Bounds
end StateProof
end Kernel
