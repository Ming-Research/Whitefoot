import Whitefoot.StateProof.Extend.Base

/-!
# Reads keep a state well formed and quiet

A read names a value of a version: `State.readVer` gives the name to an older
value where STATE-3 makes the two one, and to a new node otherwise, and
publishes the value's type facts either way. `readVer_wf`, `readInto_wf` and
`measureRead_wf` give that each is quiet (`Quiet`), that the state stays well
formed, and that the name then stands for a value of the state.

`ReadName` is what the name of a read has to be: free of aliases, no
constant's, the canonical name of that read where it begins with `v `, and a
value where it is a node already. The name `State.readKey` chooses is one
(`readKey_name`), and so is any name that is new to the state and begins
otherwise (`readName_of_free`).

`TargetOk` is what each path of a stored reference value meets: its version,
its subscripts and its operands are nodes of the state (`targetsOf_ok`).
-/

namespace Kernel
namespace StateProof
namespace Extend

variable {σ : StateSetting}

/-! ## Paths -/

theorem subscripts_canonical (f : String → String) : ∀ p : SPath,
    SPath.subscripts (p.canonical f) = p.subscripts.map f
  | [] => rfl
  | .field _ :: rest => subscripts_canonical f rest
  | .payload _ _ :: rest => subscripts_canonical f rest
  | .index i :: rest => by
    show f i :: SPath.subscripts (SPath.canonical rest f) = f i :: (SPath.subscripts rest).map f
    rw [subscripts_canonical f rest]

theorem pathTy_canonical (f : String → String) : ∀ (p : SPath) (ty : σ.Ty),
    pathTy σ ty (p.canonical f) = pathTy σ ty p
  | [], _ => rfl
  | .field x :: rest, ty => by
    show ((σ.field ty x).bind fun (_, t) => pathTy σ t (SPath.canonical rest f)) =
      (σ.field ty x).bind fun (_, t) => pathTy σ t rest
    cases σ.field ty x with
    | none => rfl
    | some q => exact pathTy_canonical f rest q.2
  | .payload u x :: rest, ty => by
    show ((σ.payloadField ty u x).bind fun (_, t) => pathTy σ t (SPath.canonical rest f)) =
      (σ.payloadField ty u x).bind fun (_, t) => pathTy σ t rest
    cases σ.payloadField ty u x with
    | none => rfl
    | some q => exact pathTy_canonical f rest q.2
  | .index x :: rest, ty => by
    show ((σ.element ty).bind fun t => pathTy σ t (SPath.canonical rest f)) =
      (σ.element ty).bind fun t => pathTy σ t rest
    cases σ.element ty with
    | none => rfl
    | some t => exact pathTy_canonical f rest t

/-- The subscripts of a path whose names are nodes are nodes once resolved. -/
theorem canonical_has {st : State σ} {path : SPath} (h : ∀ i ∈ path.subscripts, st.has (st.canon i) = true) :
    ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true := by
  intro i hi
  rw [subscripts_canonical] at hi
  obtain ⟨j, hj, he⟩ := List.mem_map.1 hi
  rw [← he]
  exact h j hj

theorem canonical_has_of_has {st : State σ} (w : WF st) {path : SPath} (h : ∀ i ∈ path.subscripts, st.has i = true) :
    ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true :=
  canonical_has fun i hi => by rw [w.canon (h i hi)]; exact h i hi

/-! ## The name of a read -/

/-- What the name of a read of `ver` along `path` has to be in `st`. -/
structure ReadName (st : State σ) (name ver : String) (path : SPath) : Prop where
  free : st.aliases.lookup name = none
  noConst : (σ.constant name).isNone = true
  named : name.startsWith "v " = true → name = versionReadName ver (path.canonical st.canon)
  value : st.has name = true → st.isVal name = true

theorem readName_of_free {st : State σ} {name : String} (ver : String) (path : SPath)
    (hn : st.has name = false) (hf : st.aliases.lookup name = none) (hc : (σ.constant name).isNone = true)
    (hv : name.startsWith "v " = false) : ReadName st name ver path := by
  refine ⟨hf, hc, fun h => ?_, fun h => ?_⟩
  · rw [hv] at h
    cases h
  · rw [hn] at h
    cases h

theorem readName_unused (hl : StateLaws σ) (st : State σ) {base : String} (extra : List String) (ver : String)
    (path : SPath) (h : Plain base.toList) : ReadName st (st.unused base extra) ver path := by
  have hp := plain_unused st extra h
  obtain ⟨_, h1, h2⟩ := unused_apart st base extra
  exact readName_of_free ver path h1 h2 (noConst_of_space hl hp.1) (not_v_of_plain hp)

theorem versionReadName_toList (ver : String) (p : SPath) :
    (versionReadName ver p).toList = 'v' :: ' ' :: ((readComponent ver).toList ++ (SPath.key p).toList) := by
  unfold versionReadName
  rw [String.toList_append, String.toList_append, show "v ".toList = ['v', ' '] by decide]
  rfl

/-- The node of a name that begins with `v ` is a read, so a value. -/
theorem WF.isVal_of_v {st : State σ} (w : WF st) {x : String} (hv : x.startsWith "v " = true)
    (h : st.has x = true) : st.isVal x = true := by
  obtain ⟨n, hn, he⟩ := has_iff.1 h
  subst he
  have hr := w.named n hn
  unfold readNamed at hr
  rw [hv, Bool.not_true, Bool.false_or] at hr
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val sv => exact w.isVal_of_kind hn rfl
  | ver v => cases hr

theorem versionReadName_v (ver : String) (p : SPath) : (versionReadName ver p).startsWith "v " = true := by
  rw [String.startsWith_string_iff, versionReadName_toList, show "v ".toList = ['v', ' '] by decide]
  exact ⟨_, rfl⟩

theorem readKey_name (hl : StateLaws σ) {st : State σ} (w : WF st) (ver : String) (path : SPath) :
    ReadName st (st.readKey ver path) ver path := by
  unfold State.readKey
  dsimp only
  split
  · exact readName_unused hl st [] ver path
      (plain_pre (pre := "read ") ⟨by decide, by decide⟩ _)
  · next h =>
    refine ⟨by simpa using h, noConst_of_space hl ?_, fun _ => rfl, w.isVal_of_v (versionReadName_v _ _)⟩
    rw [versionReadName_toList]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## The read of a version -/

/-- The older value a read of a version names again, where one has the
type the read selects: the whole version's written value, or a read of the
same version along the same path. -/
def olderRead (st : State σ) (ver : String) (path : SPath) (ty : σ.Ty) : Option String :=
  (match path, st.node? ver with
    | [], some ⟨_, .ver (.value x), _⟩ => if (st.tyOf x).any (σ.sameTy ty) then some x else none
    | _, _ => none) <|> (st.nodes.find? fun m =>
      match m.kind with
      | .val (.read u q) => u == ver && q == path && σ.sameTy ty m.ty
      | _ => false).map (·.name)

theorem readVer_eq (st : State σ) (name ver : String) (path : SPath) :
    st.readVer name ver path =
      match (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
      | none => st
      | some ty =>
        match olderRead st ver (path.canonical st.canon) ty with
        | some x => (st.alias name x).addTypeFacts name x ty
        | none => st.addValue name (.read ver (path.canonical st.canon)) ty := rfl

theorem orElse_cases {α : Type} {o p : Option α} {x : α} (h : (o <|> p) = some x) : o = some x ∨ p = some x := by
  cases o with
  | none => exact Or.inr (by simpa using h)
  | some y => exact Or.inl (by simpa using h)

theorem olderRead_isVal {st : State σ} (w : WF st) {ver : String} {p : SPath} {ty : σ.Ty} {x : String}
    (h : olderRead st ver p ty = some x) : st.isVal x = true := by
  unfold olderRead at h
  replace h := orElse_cases h
  rcases h with h | h
  · split at h
    · next nm y t hnode =>
      split at h
      · have hyx : y = x := Option.some.inj h
        have hk := w.kinds _ (node?_mem hnode).1
        have hk' : (st.isVal y && (st.tyOf y).any (σ.sameTy t)) = true := hk
        rw [Bool.and_eq_true] at hk'
        rw [← hyx]
        exact hk'.1
      · cases h
    · cases h
  · cases hfind : st.nodes.find? (fun m =>
      match m.kind with
      | .val (.read u q) => u == ver && q == p && σ.sameTy ty m.ty
      | _ => false) with
    | none =>
      rw [hfind] at h
      cases h
    | some n =>
      rw [hfind] at h
      have hname : n.name = x := Option.some.inj h
      have hprop := List.find?_some hfind
      split at hprop
      · next u q hk =>
        rw [← hname]
        exact w.isVal_of_kind (List.mem_of_find?_eq_some hfind) hk
      · cases hprop

/-- What a read gives: a quiet step that keeps the state well formed, after
which its name stands for a value where the version has the path. -/
structure Reads (st T : State σ) (name : String) (selects : Prop) : Prop where
  quiet : Quiet st T
  wf : WF T
  value : selects → T.isVal (T.canon name) = true

theorem addValue_reads {st : State σ} (w : WF st) {name : String} {sv : SVal} {ty : σ.Ty} (P : Prop)
    (hv : st.has name = true → st.isVal name = true)
    (h : st.has name = false → NodeOk st ⟨name, .val sv, ty⟩) : Reads st (st.addValue name sv ty) name P := by
  have h1 := addValue_wf w h
  refine ⟨h1.1, h1.2, fun _ => ?_⟩
  rw [h1.2.canon (addValue_has st name sv ty)]
  exact addValue_isVal hv

theorem readVer_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name ver : String} {path : SPath}
    (hn : ReadName st name ver path) (hv : st.isVer ver = true)
    (hp : ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true) :
    Reads st (st.readVer name ver path) name
      (((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)).isSome = true) := by
  rw [readVer_eq]
  cases h1 : (st.tyOf ver).bind (fun t => pathTy σ t (path.canonical st.canon)) with
  | none =>
    refine ⟨Quiet.refl st, w, fun h => ?_⟩
    simp at h
  | some ty =>
    dsimp only
    cases h2 : olderRead st ver (path.canonical st.canon) ty with
    | none =>
      refine addValue_reads w _ hn.value fun _ => ⟨hn.free, hn.noConst, fun y hy => ?_, ?_, ?_⟩
      · have hy' : y ∈ ver :: (path.canonical st.canon).subscripts := hy
        rcases List.mem_cons.1 hy' with hy' | hy'
        · rw [hy']
          exact has_of_isVer hv
        · exact hp y hy'
      · show (st.isVer ver && ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)).any
          fun t => σ.sameTy t ty) = true
        rw [hv, h1, Bool.true_and]
        exact hl.same_ty_refl ty
      · show (!name.startsWith "v " || name == versionReadName ver (path.canonical st.canon)) = true
        cases hs : name.startsWith "v " with
        | false => rfl
        | true =>
          rw [Bool.not_true, Bool.false_or]
          exact beq_iff_eq.2 (hn.named hs)
    | some x =>
      dsimp only
      have hx := olderRead_isVal w h2
      have ha := alias_wf w name x
      have hx' := ha.1.adds.kept.isVal hx
      have hf := addTypeFacts_wf ha.2 name ty hx'
      refine ⟨ha.1.trans hf.1.quiet, hf.2, fun _ => ?_⟩
      rw [hf.1.canon, alias_canon_self w (has_of_isVal hx) hn.free]
      cases hh : st.has name with
      | true => exact hf.1.kept.isVal (ha.1.adds.kept.isVal (hn.value hh))
      | false => exact hf.1.kept.isVal hx'

/-- The capture of a projected root is a value of the state. -/
theorem projectionOf_isVal {st : State σ} (w : WF st) {root c : String} (h : st.projectionOf root = some c) :
    st.isVal c = true := by
  unfold State.projectionOf at h
  cases hf : st.formal? root with
  | none =>
    rw [hf] at h
    cases h
  | some d =>
    rw [hf] at h
    have hm : (root, d) ∈ st.known := by
      unfold State.formal? at hf
      split at hf
      · cases hf
      · exact mem_of_lookup _ hf
    have hd : d.capture = c := by
      cases hs : d.mode.isSome with
      | false => simp [hs, guard, failure] at h
      | true => simpa [hs, guard] using h
    rw [← hd]
    exact (w.known _ hm).capture

/-- A range source's reads are nodes: the reference and the capture its root
is projected by. -/
theorem rangeSource_has {st : State σ} (w : WF st) (root : String) {ref : String}
    (h : st.has (st.canon ref) = true) :
    ∀ y ∈ (st.rangeSource root ref).ref :: (st.rangeSource root ref).projection.toList, st.has y = true := by
  intro y hy
  rcases List.mem_cons.1 hy with hy | hy
  · rw [hy]
    exact h
  · have hp : st.projectionOf root = some y := by
      have : y ∈ (st.projectionOf root).toList := hy
      cases hq : st.projectionOf root with
      | none =>
        rw [hq] at this
        simp at this
      | some c =>
        rw [hq] at this
        simp at this
        rw [this]
    exact has_of_isVal (projectionOf_isVal w hp)

theorem readInto_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath}
    (hn : ∀ ver, st.rootVer root = some ver → ReadName st name ver path)
    (hq : st.projectionOf root = none ∨ name.startsWith "v " = false)
    (hp : ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true) :
    Reads st (st.readInto name root path) name
      ((((st.rootVer root).bind st.tyOf).bind fun t => pathTy σ t path).isSome = true) := by
  unfold State.readInto
  cases hr : st.rootVer root with
  | none =>
    refine ⟨Quiet.refl st, w, fun h => ?_⟩
    simp at h
  | some ver =>
    have hv : st.isVer ver = true := w.rootsVer (root, ver) (mem_of_lookup _ hr)
    dsimp only
    cases hc : st.projectionOf root with
    | none =>
      have h1 := readVer_wf hl w (hn ver hr) hv hp
      refine ⟨h1.quiet, h1.wf, fun h => h1.value ?_⟩
      simp only [pathTy_canonical]
      exact h
    | some ref =>
      dsimp only
      cases ht : (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none =>
        refine ⟨Quiet.refl st, w, fun h => ?_⟩
        have h' : ((st.tyOf ver).bind fun t => pathTy σ t path).isSome = true := h
        rw [ht] at h'
        cases h'
      | some ty =>
        dsimp only
        have hnv : name.startsWith "v " = false := by
          rcases hq with hq | hq
          · rw [hc] at hq
            cases hq
          · exact hq
        have href : st.has (st.canon ref) = true := by
          have := has_of_isVal (projectionOf_isVal w hc)
          rw [w.canon this]
          exact this
        refine addValue_reads w _ (hn ver hr).value fun _ =>
          ⟨(hn ver hr).free, (hn ver hr).noConst, fun y hy => ?_, rfl, readNamed_of_not_v hnv⟩
        have hy' : y ∈ ver :: (st.rangeSource root ref).ref :: ((st.rangeSource root ref).projection.toList ++
            (path.canonical st.canon).subscripts) := hy
        rcases List.mem_cons.1 hy' with hy' | hy'
        · rw [hy']
          exact has_of_isVer hv
        · rcases List.mem_cons.1 hy' with hy' | hy'
          · exact rangeSource_has w root href y (by rw [hy']; exact List.mem_cons_self)
          · rcases List.mem_append.1 hy' with hy' | hy'
            · exact rangeSource_has w root href y (List.mem_cons_of_mem _ hy')
            · exact hp y hy'

/-! ## The read of a measure -/

theorem name_names {x y : String} (h : y ∈ (Term.name x).names) : y = x := by
  rw [Term.names, List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨t, ht, hty⟩ := h
  have hr : (Term.name x).reads = [.name x] := rfl
  rw [hr] at ht
  rw [List.mem_singleton.1 ht] at hty
  exact (Option.some.inj hty).symm

theorem lit_names {b : Nat} {s : Bool} {z : Int} {y : String} (h : y ∈ (Term.lit b s z).names) : False := by
  rw [Term.names, List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨t, ht, _⟩ := h
  have hr : (Term.lit b s z).reads = [] := rfl
  rw [hr] at ht
  simp at ht

/-- The term a value is in a relation reads the value alone, or nothing. -/
theorem termOf_form (st : State σ) (x : String) :
    (st.termOf x).stable = true ∧ ∀ y ∈ (st.termOf x).names, y = st.canon x := by
  unfold State.termOf
  split
  · exact ⟨rfl, fun y hy => absurd hy lit_names⟩
  · exact ⟨rfl, fun y hy => name_names hy⟩

theorem rel_factOk {st : State σ} (id : String) {r : Rel} (src : FactSource) (hs : r.stable = true)
    (hn : ∀ y ∈ r.names, st.isVal y = true) : FactOk st { id, cond := [], stated := .rel r, source := src } := by
  refine ⟨?_, rfl, rfl, hs, rfl⟩
  unfold State.readsValues
  rw [List.all_eq_true]
  intro y hy
  rw [hn y hy]
  rfl

theorem measureRead_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name x : String} (m : String)
    (hx : st.isVal (st.canon x) = true) (hf : st.aliases.lookup name = none) (hc : (σ.constant name).isNone = true)
    (hnv : name.startsWith "v " = false) (hv : st.has name = true → st.isVal name = true) :
    Reads st (st.measureRead name x m) name True := by
  have hcc : st.canon (st.canon x) = st.canon x := w.canon (has_of_isVal hx)
  unfold State.measureRead
  dsimp only
  obtain ⟨n, sv, hnode, _⟩ := isVal_iff.1 hx
  rw [tyOf_of_node? hnode]
  dsimp only
  have h1 : Reads st (st.addValue name (.measure (st.canon x) m) (σ.int 64 false)) name True := by
    refine addValue_reads w _ hv fun _ => ⟨hf, hc, fun y hy => ?_, rfl, readNamed_of_not_v hnv⟩
    have hy' : y ∈ [st.canon x] := hy
    rw [List.mem_singleton.1 hy']
    exact has_of_isVal hx
  have hname : (st.addValue name (.measure (st.canon x) m) (σ.int 64 false)).isVal name = true := addValue_isVal hv
  have hx1 := h1.quiet.adds.kept.isVal hx
  have hform := termOf_form (st.addValue name (.measure (st.canon x) m) (σ.int 64 false)) (st.canon x)
  have hcan : (st.addValue name (.measure (st.canon x) m) (σ.int 64 false)).canon (st.canon x) = st.canon x := by
    rw [addValue_canon, hcc]
  have h2 := factsWF_foldl h1.wf
    (σ.measureFacts n.ty m ((st.addValue name (.measure (st.canon x) m) (σ.int 64 false)).termOf (st.canon x))
      (.name name)).zipIdx
    (g := fun (st : State σ) ((f, i) : Rel × Nat) => st.addFact s!"{name}:measure{i}" [] (.rel f) .measure)
    fun s hs ws a ha => by
      obtain ⟨f, i⟩ := a
      have hmem := fst_mem_zipIdx ha
      refine addFact_wf ws _ _ _ _ _ (rel_factOk _ _ ?_ fun y hy => ?_)
      · exact hl.measure_facts_stable _ _ _ _ hform.1 rfl f hmem
      · rcases hl.measure_facts_names _ _ _ _ f hmem y hy with h | h
        · rw [hform.2 y h, hcan]
          exact hs.kept.isVal hx1
        · rw [name_names h]
          exact hs.kept.isVal hname
  refine ⟨h1.quiet.trans h2.1.quiet, h2.2, fun _ => ?_⟩
  have hhas := h2.1.kept.isVal hname
  rw [h2.2.canon (has_of_isVal hhas)]
  exact hhas

/-! ## The paths of a reference value -/

/-- What each path of a stored reference value meets. -/
structure TargetOk (st : State σ) (t : RefTarget) : Prop where
  ver : st.has t.ver = true
  path : ∀ i ∈ t.path.subscripts, st.has i = true
  operands : ∀ y ∈ t.operands, st.has y = true

theorem TargetOk.mono {st T : State σ} (h : Kept st T) {t : RefTarget} (ht : TargetOk st t) : TargetOk T t :=
  ⟨h.has ht.ver, fun i hi => h.has (ht.path i hi), fun y hy => h.has (ht.operands y hy)⟩

theorem stored_ok {st : State σ} (w : WF st) {n : SNode σ} (hn : n ∈ st.nodes) {ts : List RefTarget}
    (hr : n.reads = ts.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands)) :
    ∀ t ∈ ts, TargetOk st t := by
  intro t ht
  have h : ∀ y ∈ t.ver :: (t.path.subscripts ++ t.operands), st.has y = true := fun y hy =>
    w.reads hn y (by rw [hr]; exact List.mem_flatMap.2 ⟨t, ht, hy⟩)
  exact ⟨h _ List.mem_cons_self, fun i hi => h i (List.mem_cons_of_mem _ (List.mem_append_left _ hi)),
    fun y hy => h y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))⟩

/-- What `State.targetInputs` gives is stored at the node or followed from an
older one. -/
theorem targetInputs_mem {α : Type} {kind : NodeKind} {stored : List RefTarget → List α}
    {follow : Cond → String → List α} {a : α} (h : a ∈ State.targetInputs kind stored follow) :
    (∃ ts, (kind = .val (.summary ts) ∨ kind = .val (.ref ts)) ∧ a ∈ stored ts) ∨ ∃ c y, a ∈ follow c y := by
  unfold State.targetInputs at h
  split at h
  · exact Or.inl ⟨_, Or.inl rfl, h⟩
  · exact Or.inl ⟨_, Or.inr rfl, h⟩
  · exact Or.inr ⟨_, _, h⟩
  · exact Or.inr ⟨_, _, h⟩
  · exact Or.inr ⟨_, _, h⟩
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 h
    exact Or.inr ⟨_, _, hp⟩
  · simp at h

theorem targetsVia_ok {st : State σ} (w : WF st) (holds : Cond → Bool) :
    ∀ (n : Nat) (x : String), ∀ t ∈ st.targetsVia holds n x, TargetOk st t
  | 0, _, t, h => by simp [State.targetsVia] at h
  | n + 1, x, t, h => by
    unfold State.targetsVia at h
    split at h
    · simp at h
    · next node hnode =>
      rcases targetInputs_mem h with ⟨ts, hk, ht⟩ | ⟨c, y, ht⟩
      · have hr : node.reads = ts.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands) := by
          obtain ⟨nm, kind, ty⟩ := node
          rcases hk with hk | hk <;> cases hk <;> rfl
        exact stored_ok w (node?_mem hnode).1 hr t ht
      · dsimp only at ht
        split at ht
        · simp at ht
        · split at ht
          · exact targetsVia_ok w holds n y t ht
          · obtain ⟨u, hu, he⟩ := List.mem_map.1 ht
            have ho := targetsVia_ok w holds n y u hu
            rw [← he]
            exact ⟨ho.ver, ho.path, ho.operands⟩

theorem targetsOf_ok {st : State σ} (w : WF st) (n : Nat) (x : String) :
    ∀ t ∈ st.targetsOf n x, TargetOk st t :=
  targetsVia_ok w _ n x

theorem singleTarget_ok {st : State σ} (w : WF st) {x : String} {t : RefTarget} (h : st.singleTarget x = some t) :
    TargetOk st t := by
  unfold State.singleTarget at h
  split at h
  · next u hu =>
    have := targetsOf_ok w st.nodes.length x u (by rw [hu]; exact List.mem_singleton_self u)
    rw [← Option.some.inj h]
    exact this
  · cases h

theorem choice_has {st : State σ} {t : RefTarget} (ht : TargetOk st t) : ∀ y ∈ choiceReads t.choice, st.has y = true :=
  fun y hy => ht.operands y (List.mem_append_right _ hy)

end Extend
end StateProof
end Kernel
