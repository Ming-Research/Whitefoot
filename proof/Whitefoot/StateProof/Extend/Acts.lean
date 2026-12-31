module

public import Whitefoot.StateProof.Extend.ValuesFor
public import Whitefoot.StateProof.Extend.Writes

/-!
# Each act keeps a state well formed: `ActsExtend`

An act is one of twenty steps of a point's symbolic code. Where it is
formed in a well-formed state (`Act.formedIn`), it keeps every node, fact,
join and carried form (`Adds`), and the state stays well formed (`WF`). The
section of each act gives both (`AddsWF`), and `actsExtend` puts them
together.

What formation gives is the same for every act: a name the act makes is new
and of no form a transfer gives (`fresh_name`), and each operand stands for a
value. A fact an act adds is a relation that reads only values of the state
and follows no reference into a live store (`ValueRel`, over `ValueTerm`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs

variable {σ : StateSetting}

/-! ## What an act gives, and the names it makes -/

/-- An act keeps what the state has, and the state stays well formed. -/
def AddsWF (st T : State σ) : Prop := Adds st T ∧ WF T

theorem QuietWF.addsWF {st T : State σ} (h : QuietWF st T) : AddsWF st T := ⟨h.1.adds, h.2⟩

theorem AddsWF.trans {a b c : State σ} (h1 : AddsWF a b) (h2 : AddsWF b c) : AddsWF a c :=
  ⟨h1.1.trans h2.1, h2.2⟩

theorem not_v_of_made {x : String} (h : State.madeByTransfer x = false) : x.startsWith "v " = false := by
  cases hs : x.startsWith "v " with
  | false => rfl
  | true => simp [State.madeByTransfer, hs] at h

theorem fresh_name {st : State σ} {x : String} (h : st.fresh x = true) : VersionName st x := by
  obtain ⟨h1, h2, h3, h4⟩ := fresh_parts h
  exact ⟨h1, lookup_none_of_isNone h2, h4, not_v_of_made h3⟩

theorem versionName_unused (hl : StateLaws σ) (st : State σ) {base : String} (extra : List String)
    (h : Plain base.toList) : VersionName st (st.unused base extra) := by
  have hp := plain_unused st extra h
  obtain ⟨_, h1, h2⟩ := unused_apart st base extra
  exact ⟨h1, h2, noConst_of_space hl hp.1, not_v_of_plain hp⟩

theorem VersionName.node {st : State σ} {name : String} (hn : VersionName st name) {k : NodeKind} {ty : σ.Ty}
    (hr : ∀ y ∈ (⟨name, k, ty⟩ : SNode σ).reads, st.has y = true) (hk : kindOk st ⟨name, k, ty⟩ = true) :
    NodeOk st ⟨name, k, ty⟩ :=
  ⟨hn.free, hn.noConst, hr, hk, readNamed_of_not_v hn.notRead⟩

theorem VersionName.read {st : State σ} {name : String} (hn : VersionName st name) (ver : String) (path : SPath) :
    ReadName st name ver path :=
  readName_of_free ver path hn.new hn.free hn.noConst hn.notRead

theorem VersionName.value {st : State σ} {name : String} (hn : VersionName st name) :
    st.has name = true → st.isVal name = true := by
  intro h
  rw [hn.new] at h
  cases h

/-! ## The relations an act adds -/

theorem mem_term_names {t : Term} {y : String} : y ∈ t.names ↔ ∃ s, s ∈ t.reads ∧ s.root? = some y := by
  unfold Term.names
  rw [List.mem_eraseDups, List.mem_filterMap]

theorem mem_rel_names {r : Rel} {y : String} : y ∈ r.names ↔ ∃ s, s ∈ r.reads ∧ s.root? = some y := by
  unfold Rel.names
  rw [List.mem_eraseDups, List.mem_filterMap]

/-- A term that reads only values of the state. -/
structure ValueTerm (st : State σ) (t : Term) : Prop where
  stable : t.stable = true
  names : ∀ y ∈ t.names, st.isVal y = true

/-- A relation that reads only values of the state. -/
structure ValueRel (st : State σ) (r : Rel) : Prop where
  stable : r.stable = true
  names : ∀ y ∈ r.names, st.isVal y = true

theorem ValueTerm.mono {st T : State σ} (hn : NodesKept st T) {t : Term} (h : ValueTerm st t) : ValueTerm T t :=
  ⟨h.stable, fun y hy => hn.isVal (h.names y hy)⟩

theorem ValueRel.mono {st T : State σ} (hn : NodesKept st T) {r : Rel} (h : ValueRel st r) : ValueRel T r :=
  ⟨h.stable, fun y hy => hn.isVal (h.names y hy)⟩

theorem lit_ok (st : State σ) (b : Nat) (s : Bool) (z : Int) : ValueTerm st (.lit b s z) :=
  ⟨rfl, fun _ hy => absurd hy lit_names⟩

theorem name_ok {st : State σ} {x : String} (h : st.isVal x = true) : ValueTerm st (.name x) :=
  ⟨rfl, fun y hy => by rw [name_names hy]; exact h⟩

theorem termOf_ok {st : State σ} {x : String} (h : st.isVal (st.canon x) = true) : ValueTerm st (st.termOf x) :=
  ⟨(termOf_form st x).1, fun y hy => by rw [(termOf_form st x).2 y hy]; exact h⟩

theorem termOf_value_ok {st : State σ} (w : WF st) {x : String} (h : st.isVal x = true) : ValueTerm st (st.termOf x) :=
  termOf_ok (by rw [w.canon (has_of_isVal h)]; exact h)

theorem termReads_ok {st : State σ} {t : Term} (h : st.termReadsValues t = true) : ValueTerm st t := by
  unfold State.termReadsValues at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

theorem ValueRel.cmp {st : State σ} {op : Cmp} {a b : Term} (ha : ValueTerm st a) (hb : ValueTerm st b) :
    ValueRel st (.cmp op a b) := by
  refine ⟨?_, fun y hy => ?_⟩
  · show (a.stable && b.stable) = true
    rw [ha.stable, hb.stable]
    rfl
  · obtain ⟨t, ht, hr⟩ := mem_rel_names.1 hy
    have ht' : t ∈ a.reads ++ b.reads := ht
    rcases List.mem_append.1 ht' with h | h
    · exact ha.names y (mem_term_names.2 ⟨t, h, hr⟩)
    · exact hb.names y (mem_term_names.2 ⟨t, h, hr⟩)

theorem ValueRel.isV {st : State σ} {t : Term} (h : ValueTerm st t) (neg : Bool) (v : String) :
    ValueRel st (.isV t neg v) :=
  ⟨h.stable, fun y hy => h.names y (mem_term_names.2 (mem_rel_names.1 hy))⟩

theorem ValueRel.bare {st : State σ} {t : Term} (h : ValueTerm st t) : ValueRel st (.bare t) :=
  ⟨h.stable, fun y hy => h.names y (mem_term_names.2 (mem_rel_names.1 hy))⟩

theorem ValueRel.truth1 {st : State σ} {k : TruthRow} {r : Rel} (h : ValueRel st r) : ValueRel st (.truth1 k r) :=
  ⟨h.stable, fun y hy => h.names y (mem_rel_names.2 (mem_rel_names.1 hy))⟩

theorem ValueRel.truth2 {st : State σ} {k : TruthRow} {a b : Rel} (ha : ValueRel st a) (hb : ValueRel st b) :
    ValueRel st (.truth2 k a b) := by
  refine ⟨?_, fun y hy => ?_⟩
  · show (a.stable && b.stable) = true
    rw [ha.stable, hb.stable]
    rfl
  · obtain ⟨t, ht, hr⟩ := mem_rel_names.1 hy
    have ht' : t ∈ a.reads ++ b.reads := ht
    rcases List.mem_append.1 ht' with h | h
    · exact ha.names y (mem_rel_names.2 ⟨t, h, hr⟩)
    · exact hb.names y (mem_rel_names.2 ⟨t, h, hr⟩)

/-- The operands of a row's atom. -/
def rowOperands (st : State σ) (args : List String) : Terms :=
  args.foldr (fun a acc => .cons (st.termOf a) acc) .nil

theorem rowOperands_ok {st : State σ} : ∀ (args : List String), (∀ a ∈ args, ValueTerm st (st.termOf a)) →
    (rowOperands st args).stable = true ∧
      ∀ s ∈ Terms.formedReads (Terms.normAt (rowOperands st args)), ∀ y, s.root? = some y → st.isVal y = true
  | [], _ => ⟨rfl, fun s hs => by
      have hs' : s ∈ ([] : List Term) := hs
      cases hs'⟩
  | a :: args, h => by
    obtain ⟨h1, h2⟩ := rowOperands_ok args fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    refine ⟨?_, fun s hs y hy => ?_⟩
    · show ((st.termOf a).stable && (rowOperands st args).stable) = true
      rw [ha.stable, h1]
      rfl
    · have hs' : s ∈ (st.termOf a).reads ++ Terms.formedReads (Terms.normAt (rowOperands st args)) := hs
      rcases List.mem_append.1 hs' with hs' | hs'
      · exact ha.names y (mem_term_names.2 ⟨s, hs', hy⟩)
      · exact h2 s hs' y hy

theorem rowAtom_ok {st : State σ} (r : String) {args : List String} (h : ∀ a ∈ args, ValueTerm st (st.termOf a)) :
    ValueRel st (.bare (.row r [] (rowOperands st args))) := by
  obtain ⟨h1, h2⟩ := rowOperands_ok args h
  refine .bare ⟨h1, fun y hy => ?_⟩
  obtain ⟨s, hs, hr⟩ := mem_term_names.1 hy
  exact h2 s hs y hr

/-- A relation over values of the state is added as a fact. -/
theorem addRel_wf {st : State σ} (w : WF st) (id : String) (src : FactSource) {r : Rel} (h : ValueRel st r) :
    FactsWF st (st.addFact id [] (.rel r) src) :=
  addFact_wf w id [] (.rel r) src none (rel_factOk id src h.stable h.names)

/-- A list of such relations is. -/
theorem addRels_wf {st : State σ} (w : WF st) (id : Nat → String) (src : FactSource) {l : List Rel}
    (h : ∀ r ∈ l, ValueRel st r) :
    FactsWF st (l.zipIdx.foldl (fun (st : State σ) ((f, i) : Rel × Nat) => st.addFact (id i) [] (.rel f) src) st) :=
  factsWF_foldl w _ fun s hs ws a ha => by
    obtain ⟨f, i⟩ := a
    exact addRel_wf ws (id i) src ((h f (mem_of_mem_zipIdx ha)).mono hs.kept)

/-! ## Paths and versions -/

theorem subscripts_has {st : State σ} {path : SPath} (h : path.subscripts.all st.readsVal = true) :
    ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true :=
  canonical_has fun i hi => has_of_isVal (List.all_eq_true.1 h i hi)

theorem capturePath_subscripts {st : State σ} {root : String} {path : SPath} (h : st.capturePath root path = true) :
    path.subscripts.all st.readsVal = true := by
  unfold State.capturePath at h
  rw [Bool.and_eq_true] at h
  exact h.2

theorem root_isVer {st : State σ} (w : WF st) {root ver : String} (h : st.rootVer root = some ver) :
    st.isVer ver = true :=
  w.rootsVer (root, ver) (mem_of_lookup _ h)

/-! ## Reads -/

theorem readPlace_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath}
    (hn : VersionName st name) (hp : ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true) :
    Reads st (st.readPlace name root path) name
      ((((st.rootVer root).bind st.tyOf).bind fun t => pathTy σ t path).isSome = true) := by
  unfold State.readPlace
  split
  · exact readInto_wf hl w (fun ver _ => hn.read ver path) (Or.inr hn.notRead) hp
  · cases ht : ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
    | none =>
      refine ⟨Quiet.refl st, w, fun h => ?_⟩
      have h' : (((st.rootVer root).bind st.tyOf).bind fun t => pathTy σ t path).isSome = true := by
        first
          | exact h
          | (rw [ht]; exact h)
      rw [ht] at h'
      cases h'
    | some ty => exact addValue_reads w _ hn.value fun _ => hn.node (fun y hy => by cases hy) rfl

/-- Each element a map gives comes from one of the list. -/
theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ (l : List α) {r : List β}, l.mapM f = some r →
    ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by
    simp at h
    subst h
    cases hb
  | c :: l, r, h, b, hb => by
    rw [List.mapM_cons] at h
    cases hc : f c with
    | none => simp [hc] at h
    | some d =>
      cases hs : l.mapM f with
      | none => simp [hc, hs] at h
      | some s =>
        simp [hc, hs] at h
        subst h
        rcases List.mem_cons.1 hb with hb | hb
        · exact ⟨c, List.mem_cons_self, by rw [hb]; exact hc⟩
        · obtain ⟨a, ha, he⟩ := mapM_mem l hs b hb
          exact ⟨a, List.mem_cons_of_mem _ ha, he⟩

/-- Each target a reference is read through is one a node stores, under more
of the conditions that lead to it. -/
theorem readTargets_ok {st : State σ} (w : WF st) {ref : String} {sel : RefSelection}
    {ts : List (String × RefTarget)} (h : st.readTargets ref = some (sel, ts)) : ∀ p ∈ ts, TargetOk st p.2 := by
  unfold State.readTargets at h
  obtain ⟨selected, _, h1⟩ := Option.bind_eq_some_iff.1 h
  have h2 := (Prod.mk.inj (Option.some.inj h1)).2
  intro p hp
  rw [← h2] at hp
  obtain ⟨⟨name, cond⟩, _, hm⟩ := List.mem_flatMap.1 (List.mem_filter.1 hp).1
  dsimp only at hm
  split at hm
  · next node hnode =>
    rcases targetInputs_mem hm with ⟨us, hk, hu⟩ | ⟨_, _, hu⟩
    · have hr : node.reads = us.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands) := by
        obtain ⟨nm, kind, ty⟩ := node
        rcases hk with hk | hk <;> cases hk <;> rfl
      obtain ⟨u, hu', he⟩ := List.mem_map.1 hu
      have ho := stored_ok w (node?_mem hnode).1 hr u hu'
      rw [← he]
      exact ⟨ho.ver, ho.path, ho.operands⟩
    · cases hu
  · cases hm

/-- What a read through a reference at one of its targets meets. -/
structure RefReadOk (st : State σ) (ty : σ.Ty) (r : RefRead) : Prop where
  ver : st.isVer r.version = true
  path : ∀ i ∈ r.path.subscripts, st.has i = true
  typed : (r.source.isSome || ((st.tyOf r.version).bind fun base => pathTy σ base r.path).any (σ.sameTy ty)) = true
  choice : ∀ y ∈ choiceReads r.target.choice, st.has y = true
  source : ∀ y ∈ r.source.toList.flatMap RangeSource.operands, st.has y = true

theorem refReadAt_ok (hl : StateLaws σ) {st : State σ} (w : WF st) {ty : σ.Ty} {ref origin : String} {suffix : SPath}
    {target : RefTarget} {r : RefRead} {m : Option String} (hok : TargetOk st target) (href : st.has (st.canon ref) = true)
    (he : st.refReadAt ty ref suffix origin target m = some r) : RefReadOk st ty r := by
  unfold State.refReadAt at he
  obtain ⟨version, _, e2⟩ := Option.bind_eq_some_iff.1 he
  split at e2
  · obtain ⟨_, _, e2⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨_, g1, e3⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨selected, hs, e4⟩ := Option.bind_eq_some_iff.1 e3
    obtain ⟨_, g2, e5⟩ := Option.bind_eq_some_iff.1 e4
    have e6 := Option.some.inj e5
    subst e6
    have g1' := of_guard_some g1
    simp only [Bool.and_eq_true, List.all_eq_true] at g1'
    have hsame := hl.same_ty _ _ (of_guard_some g2)
    refine ⟨g1'.1.1, fun i hi => has_of_isVal (g1'.1.2 i hi), ?_, choice_has hok, fun y hy => ?_⟩
    rotate_left
    · obtain ⟨src, is_, hy⟩ := List.mem_flatMap.1 hy
      exact plainSource_has w (Option.mem_toList.1 is_) y hy
    refine Bool.or_eq_true_iff.2 (Or.inr (any_mono (o := some selected) (fun a ha => ?_) ?_))
    · rw [← ha]
      exact hs
    · show σ.sameTy ty selected = true
      rw [hsame]
      exact hl.same_ty_refl ty
  · obtain ⟨_, g1, e3⟩ := Option.bind_eq_some_iff.1 e2
    have e4 := Option.some.inj e3
    subst e4
    have g1' := of_guard_some g1
    simp only [Bool.and_eq_true] at g1'
    refine ⟨g1'.1.1.2, fun i hi => has_of_isVal (List.all_eq_true.1 g1'.1.2 i hi), rfl, choice_has hok, fun y hy => ?_⟩
    exact rangeSource_has w target.root (hok.source w href) y (by simpa [RangeSource.operands] using hy)

theorem refReads_ok (hl : StateLaws σ) {st : State σ} (w : WF st) {ref : String} {path : SPath} {ty : σ.Ty}
    {sel : RefSelection} {reads : List RefRead} {m : Option String} (h : st.refReads ref path m = some (ty, sel, reads)) :
    ∀ r ∈ reads, RefReadOk st ty r := by
  unfold State.refReads at h
  obtain ⟨ty', hty, h1⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.1 hty
  obtain ⟨_, ht, _⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨⟨sel', ts⟩, hts, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨_, _, h3⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨rs, hrs, h4⟩ := Option.bind_eq_some_iff.1 h3
  have h5 := Option.some.inj h4
  cases h5
  intro r hr
  obtain ⟨⟨origin, target⟩, hm, he⟩ := mapM_mem ts hrs r hr
  exact refReadAt_ok hl w (readTargets_ok w hts _ hm) (has_of_tyOf ht) he

/-- A name given to an older value. -/
theorem olderValue_wf {st : State σ} (w : WF st) (name : String) {p : SNode σ → Bool} {older : SNode σ} {ty : σ.Ty}
    (h : st.nodes.find? p = some older) (hp : ∀ m, p m = true → ∃ sv, m.kind = .val sv) :
    QuietWF st ((st.alias name older.name).addTypeFacts name older.name ty) := by
  obtain ⟨sv, hk⟩ := hp older (List.find?_some h)
  have hv := w.isVal_of_kind (List.mem_of_find?_eq_some h) hk
  have ha := alias_wf w name older.name
  exact ha.trans (addTypeFacts_wf ha.2 name ty (ha.1.adds.kept.isVal hv)).quiet

/-- A value its operands determine, new or one with an older node. -/
theorem addSame_wf {st : State σ} (w : WF st) {name : String} {sv : SVal} {ty : σ.Ty} (hn : VersionName st name)
    (h : NodeOk st ⟨name, .val sv, ty⟩) : Reads st (st.addSame name sv ty) name True := by
  unfold State.addSame
  split
  · next m hm =>
    have hk : ∀ m : SNode σ, (decide (m.kind = .val sv) && σ.sameTy ty m.ty) = true → ∃ sv, m.kind = .val sv :=
      fun m hp => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact ⟨_, hp.1⟩
    have hq := olderValue_wf (ty := ty) w name hm hk
    have hmem := List.mem_of_find?_eq_some hm
    refine ⟨hq.1, hq.2, fun _ => ?_⟩
    rw [aliased_canon hn.new (fun n hin => w.canon (has_of_mem hin)) hmem]
    have hp := List.find?_some hm
    obtain ⟨sv', hk'⟩ := hk m hp
    exact hq.1.adds.kept.isVal (w.isVal_of_kind hmem hk')
  · exact addValue_reads w _ hn.value fun _ => h

theorem measureOf_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name x : String} (m : String)
    (hn : VersionName st name) (hx : st.has (st.canon x) = true → st.isVal (st.canon x) = true) :
    QuietWF st (st.measureOf name x m) := by
  unfold State.measureOf
  dsimp only
  split
  · next ty hty =>
    have hval : st.isVal (st.canon x) = true := hx (by
      unfold State.tyOf at hty
      unfold State.has
      cases h : st.node? (st.canon x) with
      | none =>
        rw [h] at hty
        cases hty
      | some _ => rfl)
    have S := addSame_wf w (sv := .measure (st.canon x) m) (ty := σ.int 64 false) hn (hn.node (fun y hy => by
      have hy' : y ∈ [st.canon x] := hy
      rw [List.mem_singleton.1 hy']
      exact has_of_isVal hval) rfl)
    have ht := name_ok (S.quiet.adds.kept.isVal hval)
    have hr := name_ok (S.value trivial)
    exact QuietWF.trans ⟨S.quiet, S.wf⟩ (addRels_wf S.wf (fun i => s!"{name}:measure{i}") .measure fun r hm =>
      ⟨hl.measure_facts_stable _ _ _ _ ht.stable hr.stable r hm,
        fun y hy => (hl.measure_facts_names _ _ _ _ r hm y hy).elim (ht.names y) (hr.names y)⟩).quiet
  · exact ⟨Quiet.refl st, w⟩

theorem readMeasured_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath}
    (hn : VersionName st name) (hp : ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true) (m : String) :
    QuietWF st (st.readMeasured name root path m) := by
  unfold State.readMeasured
  split
  · have R := readPlace_wf hl w (root := root) hn hp
    exact ⟨R.quiet, R.wf⟩
  · cases hr : st.rootVer root with
    | none => exact ⟨Quiet.refl st, w⟩
    | some ver =>
      have hv : st.isVer ver = true := root_isVer w hr
      dsimp only
      cases ht : (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => exact ⟨Quiet.refl st, w⟩
      | some ty =>
        dsimp only
        cases hc : st.projectionOf root with
        | none =>
          dsimp only
          split
          · exact alias_wf w name _
          · refine addVal_wf w fun _ => hn.node (fun y hy => ?_) ?_
            · have hy' : y ∈ ver :: (path.canonical st.canon).subscripts := hy
              rcases List.mem_cons.1 hy' with hy' | hy'
              · rw [hy']
                exact has_of_isVer hv
              · exact hp y hy'
            · show (st.isVer ver && ((st.tyOf ver).bind fun t => pathTy σ t (path.canonical st.canon)).any
                fun t => σ.sameTy t ty) = true
              simp only [pathTy_canonical]
              rw [hv, ht, Bool.true_and]
              exact hl.same_ty_refl ty
        | some ref =>
          dsimp only
          split
          · exact alias_wf w name _
          · have href : st.has (st.canon ref) = true := by
              have := has_of_isVal (projectionOf_isVal w hc)
              rw [w.canon this]
              exact this
            refine addVal_wf w fun _ => hn.node (fun y hy => ?_) rfl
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

theorem refRead_node {st : State σ} {name : String} {ty : σ.Ty} {reads : List RefRead} {sel : RefSelection}
    (hn : VersionName st name) (hr : ∀ r ∈ reads, RefReadOk st ty r) :
    NodeOk st ⟨name, .val (.refRead reads sel), ty⟩ := by
  refine hn.node (fun y hy => ?_) ?_
  · have hy' : y ∈ reads.flatMap RefRead.operands := hy
    obtain ⟨r, hm, hy'⟩ := List.mem_flatMap.1 hy'
    have ho := hr r hm
    have hy2 : y ∈ r.version :: (r.path.subscripts ++ choiceReads r.target.choice ++
      r.source.toList.flatMap RangeSource.operands) := hy'
    rcases List.mem_cons.1 hy2 with hy2 | hy2
    · rw [hy2]
      exact has_of_isVer ho.ver
    rcases List.mem_append.1 hy2 with hy2 | hy2
    · rcases List.mem_append.1 hy2 with hy2 | hy2
      · exact ho.path y hy2
      · exact ho.choice y hy2
    · exact ho.source y hy2
  · show (reads.all fun r => st.isVer r.version && (r.source.isSome ||
      ((st.tyOf r.version).bind fun t => pathTy σ t r.path).any (σ.sameTy ty))) = true
    rw [List.all_eq_true]
    intro r hm
    rw [Bool.and_eq_true]
    exact ⟨(hr r hm).ver, (hr r hm).typed⟩

theorem refReadValue_node (hl : StateLaws σ) {st : State σ} {name : String} {ty : σ.Ty} {reads : List RefRead}
    {sel : RefSelection} (hn : VersionName st name) (hr : ∀ r ∈ reads, RefReadOk st ty r) :
    NodeOk st ⟨name, .val (State.refReadValue sel reads), ty⟩ := by
  unfold State.refReadValue
  split
  · next r =>
    split
    · next hs =>
      simp only [Bool.and_eq_true] at hs
      have ho := hr r (List.mem_singleton_self r)
      refine hn.node (fun y hy => ?_) ?_
      · have hy' : y ∈ r.version :: r.path.subscripts := hy
        rcases List.mem_cons.1 hy' with hy' | hy'
        · rw [hy']
          exact has_of_isVer ho.ver
        · exact ho.path y hy'
      · have ht := ho.typed
        rw [Option.isNone_iff_eq_none.1 hs.2, Option.isSome_none, Bool.false_or] at ht
        show (st.isVer r.version && ((st.tyOf r.version).bind fun t => pathTy σ t r.path).any
          fun t => σ.sameTy t ty) = true
        rw [ho.ver, Bool.true_and]
        cases hb : (st.tyOf r.version).bind fun t => pathTy σ t r.path with
        | none =>
          rw [hb] at ht
          cases ht
        | some t =>
          rw [hb] at ht
          have h : σ.sameTy ty t = true := ht
          show σ.sameTy t ty = true
          rw [← hl.same_ty _ _ h]
          exact hl.same_ty_refl ty
    · exact refRead_node hn hr
  · exact refRead_node hn hr

theorem readThrough_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath}
    (hn : VersionName st name) : QuietWF st (st.readThrough name ref path) := by
  unfold State.readThrough
  split
  · next ty sel reads h =>
    have hr := refReads_ok hl w h
    have one : ∀ r, reads = [r] → QuietWF st (st.readVer name r.version r.path) := by
      intro r he
      have ho := hr r (by rw [he]; exact List.mem_singleton_self r)
      have hv := readVer_wf hl w (hn.read r.version r.path) ho.ver (canonical_has_of_has w ho.path)
      exact ⟨hv.quiet, hv.wf⟩
    have many : QuietWF st (st.addValue name (.refRead reads sel) ty) := addValue_wf w fun _ => refRead_node hn hr
    clear hr h
    dsimp only [Id.run, pure, bind]
    repeat' split
    all_goals first
      | exact one _ rfl
      | exact one _ (by assumption)
      | exact many
      | (refine olderValue_wf w name (by assumption) ?_
         intro m hm
         split at hm
         · next hk => exact ⟨_, hk⟩
         · cases hm)
  · exact ⟨Quiet.refl st, w⟩

theorem readMeasuredThrough_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath}
    (hn : VersionName st name) (m : String) : QuietWF st (st.readMeasuredThrough name ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact readThrough_wf hl w hn
  · split
    · exact ⟨Quiet.refl st, w⟩
    · next h =>
      split
      · exact alias_wf w name _
      · exact addVal_wf w fun _ => refReadValue_node hl hn (refReads_ok hl w h)

/-! ## A row's application -/

theorem applyRow_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name r : String} {args : List String} {ty : σ.Ty}
    (hn : VersionName st name) (ha : ∀ a ∈ args, st.readsVal a = true)
    (ht : st.operandTypes r (args.map st.canon) = true) :
    QuietWF st (st.applyRow name r args ty) := by
  unfold State.applyRow
  dsimp only
  split
  · exact alias_wf w name _
  · have hargs : ∀ y ∈ args.map st.canon, st.isVal y = true := by
      intro y hy
      obtain ⟨a, hm, he⟩ := List.mem_map.1 hy
      rw [← he]
      exact ha a hm
    have hk : ((args.map st.canon).all st.isVal && st.operandTypes r (args.map st.canon)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨List.all_eq_true.2 hargs, ht⟩
    have h1 := addValue_wf w (name := name) (sv := .row r (args.map st.canon)) (ty := ty) fun _ =>
      hn.node (fun y hy => has_of_isVal (hargs y hy)) hk
    have hname : (st.addValue name (.row r (args.map st.canon)) ty).isVal name = true := addValue_isVal hn.value
    generalize st.addValue name (.row r (args.map st.canon)) ty = S at h1 hname ⊢
    have hterm : ∀ t ∈ (args.map st.canon).map S.termOf, ValueTerm S t := by
      intro t ht
      obtain ⟨y, hy, he⟩ := List.mem_map.1 ht
      rw [← he]
      exact termOf_value_ok h1.2 (h1.1.adds.kept.isVal (hargs y hy))
    refine h1.trans (addRels_wf h1.2 (fun i => s!"{name}:row{i}") .row fun rel hrel => ⟨?_, fun y hy => ?_⟩).quiet
    · exact hl.row_facts_stable _ _ _ (List.all_eq_true.2 fun t ht => (hterm t ht).stable) rfl rel hrel
    · rcases hl.row_facts_names _ _ _ rel hrel y hy with h | h
      · obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.1 h
        exact (hterm t ht).names y hyt
      · rw [name_names h]
        exact hname

/-! ## A constant's read -/

theorem constVersion_plain (k : String) : Plain (State.constVersion k).toList :=
  plain_pre (pre := "K ") ⟨by decide, by decide⟩ k

theorem constRoot_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {k : String} (hf : st.constantFormed k = true) :
    AddsWF st (st.constRoot k) := by
  obtain ⟨ty, folded, _, hal, _, _, hnode⟩ := constantFormed_spec hf
  unfold State.constRoot
  dsimp only
  split
  · next ty' _ _ _ =>
    have h1 := addNode_wf w (name := State.constVersion k) (k := .ver .base) (ty := ty') fun _ =>
      ⟨hal, noConst_of_space hl (constVersion_plain k).1, fun y hy => (by cases hy), rfl,
        readNamed_of_not_v (not_v_of_plain (constVersion_plain k))⟩
    have hv : (st.addNode (State.constVersion k) (.ver .base) ty').isVer (State.constVersion k) = true := by
      refine addNode_isVer fun h => ?_
      rcases hnode with ⟨h', _⟩ | ⟨nm, t, h', _⟩
      · unfold State.has at h
        rw [h'] at h
        cases h
      · exact isVer_iff.2 ⟨_, .base, h', rfl⟩
    exact AddsWF.trans h1 (setRoot_wf h1.2 _ hv)
  · exact ⟨Adds.refl st, w⟩

theorem constRead_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name k : String} (hfr : st.fresh name = true)
    (hf : st.constantFormed k = true) : AddsWF st (st.constRead name k) := by
  have hn := fresh_name hfr
  obtain ⟨ty, folded, hk, _, _, hroot, hnode⟩ := constantFormed_spec hf
  have S := constRoot_spec hl w.wellFormed hk hroot hnode
  have h1 := constRoot_wf hl w hf
  have hn1 : VersionName (st.constRoot k) name := by
    refine ⟨?_, by rw [S.aliases]; exact hn.free, hn.noConst, hn.notRead⟩
    rw [has_false_iff]
    intro n hm he
    rcases S.nodes n hm with h | h
    · exact has_false_iff.1 hn.new n h he
    · rw [h] at he
      have hmade := (fresh_parts hfr).2.2.1
      have he' : State.constVersion k = name := he
      rw [← he', constVersion_made] at hmade
      cases hmade
  unfold State.constRead
  dsimp only
  have R := readInto_wf hl h1.2 (name := name) (root := State.constRootName k) (path := [])
    (fun ver _ => hn1.read ver []) (Or.inr hn1.notRead) (fun i hi => by cases hi)
  have hval := R.value (whole_isSome S.root (root_isVer h1.2 S.root))
  generalize (st.constRoot k).readInto name (State.constRootName k) [] = T at R hval ⊢
  have h2 : AddsWF st T := ⟨h1.1.trans R.quiet.adds, R.wf⟩
  split
  · next lo hi _ =>
    have b1 := addRel_wf R.wf s!"{name}:const0" .constant
      (r := .cmp .le (.lit 128 true lo) (.name (T.canon name))) (.cmp (lit_ok T _ _ _) (name_ok hval))
    have b2 := addRel_wf b1.2 s!"{name}:const1" .constant
      (r := .cmp .le (.name (T.canon name)) (.lit 128 true hi))
      (.cmp (name_ok (b1.1.kept.isVal hval)) (lit_ok _ _ _ _))
    exact h2.trans (b1.quiet.trans b2.quiet).addsWF
  · exact h2

/-! ## The formation of a reference -/

/-- A reference's node reads what its paths read. -/
theorem ref_reads {st : State σ} {ts : List RefTarget} (h : ∀ t ∈ ts, TargetOk st t) {name : String} {ty : σ.Ty} :
    ∀ y ∈ (⟨name, .val (.ref ts), ty⟩ : SNode σ).reads, st.has y = true := by
  intro y hy
  have hy' : y ∈ ts.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands) := hy
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hy'
  rcases List.mem_cons.1 hm with hm | hm
  · rw [hm]
    exact (h t ht).ver
  rcases List.mem_append.1 hm with hm | hm
  · exact (h t ht).path y hm
  · exact (h t ht).operands y hm

theorem measureRead_canon (st : State σ) (name x m : String) (y : String) :
    (st.measureRead name x m).canon y = st.canon y := by
  unfold State.measureRead
  dsimp only
  split
  · rw [canon_of_aliases (foldl_relsAdded (src := .measure) (fun s r i => ⟨_, rfl⟩) _ _).aliases, addValue_canon]
  · rfl

theorem canon_of_free {st : State σ} {x : String} (h : st.aliases.lookup x = none) : st.canon x = x := by
  unfold State.canon
  rw [h]
  rfl

/-- A reference formed at a root is a value of the state, which the read of its extent
adds to. -/
theorem formRef_added (hl : StateLaws σ) {st : State σ} (w : WF st) {name root ver : String} {path : SPath} {ty : σ.Ty}
    {extent : Option Term} (hn : VersionName st name) (hp : st.referencePath root path ty = true)
    (he : ∀ e, extent = some e → ValueTerm st e) (hv : st.rootVer root = some ver) :
    QuietWF st (st.addValue name (.ref [
        { cond := [], root, ver, path := path.canonical st.canon, projection := st.projectionOf root }]) ty) ∧
      QuietWF (st.addValue name (.ref [
        { cond := [], root, ver, path := path.canonical st.canon, projection := st.projectionOf root }]) ty)
        (st.formRef name root path ty extent) := by
  obtain ⟨hsub, ver', nm, k, t, s, target, hv', hnode, hs, _⟩ := referencePath_spec hp
  obtain rfl : ver = ver' := Option.some.inj (hv.symm.trans hv')
  clear hv'
  have hsub' := subscripts_has hsub
  have hver := has_of_isVer (root_isVer w hv)
  unfold State.formRef
  rw [hv]
  dsimp only
  have h1 := addValue_wf w (name := name) (sv := .ref [
      { cond := [], root, ver, path := path.canonical st.canon,
        projection := st.projectionOf root }]) (ty := ty) fun _ => hn.node (ref_reads fun u hu => by
    rw [List.mem_singleton.1 hu]
    refine ⟨hver, hsub', fun y hy => ?_⟩
    have hy' : y ∈ (st.projectionOf root).toList ++ choiceReads none := hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · exact has_of_isVal (projectionOf_isVal w (Option.mem_toList.1 hy'))
    · cases hy') rfl
  have hold : ∀ y, (st.addValue name (.ref [
      { cond := [], root, ver, path := path.canonical st.canon,
        projection := st.projectionOf root }]) ty).has y = true → y = name ∨ st.has y = true := fun y => addValue_has
  have hal := addValue_aliases st name (.ref [
      { cond := [], root, ver, path := path.canonical st.canon,
        projection := st.projectionOf root }]) ty
  generalize st.addValue name (.ref [
      { cond := [], root, ver, path := path.canonical st.canon,
        projection := st.projectionOf root }]) ty = W at h1 hold hal ⊢
  cases extent with
  | none => exact ⟨h1, Quiet.refl W, h1.2⟩
  | some e =>
    dsimp only
    have hbase : Plain ("target " ++ name).toList := plain_pre (pre := "target ") ⟨by decide, by decide⟩ name
    have hsel0 := versionName_unused hl st [name] hbase
    have hne := (unused_apart st ("target " ++ name) [name]).1
    have hselq : st.unused ("target " ++ name) [name] = st.formationTarget name := rfl
    rw [hselq] at hsel0 hne
    generalize st.formationTarget name = selected at hsel0 hne ⊢
    have hsel : VersionName W selected := by
      refine ⟨?_, by rw [hal]; exact hsel0.free, hsel0.noConst, hsel0.notRead⟩
      cases hh : W.has selected with
      | false => rfl
      | true =>
        rcases hold selected hh with h | h
        · exact absurd (by rw [h]; exact List.mem_singleton_self name) hne
        · rw [hsel0.new] at h
          cases h
    have hcan : W.canon = st.canon := by
      funext y
      exact canon_of_aliases hal y
    have R := readPlace_wf hl h1.2 (root := root) (path := path) hsel (fun i hi => by
      rw [hcan] at hi
      exact h1.1.adds.kept.has (hsub' i hi))
    have hval := R.value (by
      rw [h1.1.rootVer, hv]
      show ((W.tyOf ver).bind fun t => pathTy σ t path).isSome = true
      rw [h1.1.adds.kept.tyOf t (tyOf_of_node? hnode)]
      show (pathTy σ t path).isSome = true
      rw [hs]
      rfl)
    generalize W.readPlace selected root path = M at R hval ⊢
    have hlen := versionName_unused hl M [] (plain_pre (pre := "length ") ⟨by decide, by decide⟩ name)
    generalize M.unused ("length " ++ name) = len at hlen ⊢
    have L := measureRead_wf hl R.wf "len" hval hlen.free hlen.noConst hlen.notRead hlen.value
    have hl' := L.value trivial
    rw [measureRead_canon, canon_of_free hlen.free] at hl'
    have h2 : QuietWF W (M.measureRead len selected "len") :=
      QuietWF.trans (show QuietWF W M from ⟨R.quiet, R.wf⟩) ⟨L.quiet, L.wf⟩
    exact ⟨h1, h2.trans (addRel_wf h2.2 s!"{name}:formation" .formation
      (.cmp (name_ok hl') ((he e rfl).mono (h1.1.adds.trans h2.1.adds).kept))).quiet⟩

theorem formRef_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {name root : String} {path : SPath} {ty : σ.Ty}
    {extent : Option Term} (hn : VersionName st name) (hp : st.referencePath root path ty = true)
    (he : ∀ e, extent = some e → ValueTerm st e) : QuietWF st (st.formRef name root path ty extent) := by
  obtain ⟨_, ver, _, _, _, _, _, hv, _⟩ := referencePath_spec hp
  exact (formRef_added hl w hn hp he hv).1.trans (formRef_added hl w hn hp he hv).2

theorem capture_operands (f : String → String) : ∀ c : Capture, (c.canonical f).operands = c.operands.map f
  | .plain => rfl
  | .formal _ => rfl
  | .interval _ _ _ none => rfl
  | .interval _ _ _ (some _) => rfl
  | .page _ => rfl
  | .segment _ => rfl
  | .all => rfl
  | .saved _ => rfl
  | .entries _ _ => rfl
  | .element _ below => by
    show SPath.subscripts (below.canonical f) ++ [f _] = (below.subscripts ++ [_]).map f
    rw [subscripts_canonical, List.map_append]
    rfl

/-- A run's reference value, its length and the fact of its formation. -/
theorem formRun_wf {st : State σ} (w : WF st) {name length : String} {ts : List RefTarget} {ty : σ.Ty}
    {extent : Term} (hn : VersionName st name) (hlen : VersionName st length) (hne : name ≠ length)
    (hts : ∀ t ∈ ts, TargetOk st t) (he : ValueTerm st extent) :
    QuietWF st (((st.addValue name (.ref ts) ty).addValue length (.extent name) (σ.int 64 false)).addFact
      s!"{name}:formation" [] (.rel (.cmp .eq (.name length) extent)) .formation) := by
  have h1 := addValue_wf w (name := name) (sv := .ref ts) (ty := ty) fun _ => hn.node (ref_reads hts) rfl
  have hold : (st.addValue name (.ref ts) ty).has length = true → length = name ∨ st.has length = true :=
    addValue_has
  have hal := addValue_aliases st name (.ref ts) ty
  have hown := addValue_has_name st name (.ref ts) ty
  generalize st.addValue name (.ref ts) ty = W at h1 hold hal hown ⊢
  have hlen1 : VersionName W length := by
    refine ⟨?_, by rw [hal]; exact hlen.free, hlen.noConst, hlen.notRead⟩
    cases hh : W.has length with
    | false => rfl
    | true =>
      rcases hold hh with h | h
      · exact absurd h.symm hne
      · rw [hlen.new] at h
        cases h
  have h2 := h1.trans (addValue_wf h1.2 (name := length) (sv := .extent name) (ty := σ.int 64 false) fun _ =>
    hlen1.node (fun y hy => by
      have hy' : y ∈ [name] := hy
      rw [List.mem_singleton.1 hy']
      exact hown) rfl)
  exact h2.trans (addRel_wf h2.2 s!"{name}:formation" .formation
    (.cmp (name_ok (addValue_isVal hlen1.value)) (he.mono h2.1.adds.kept))).quiet

/-- A target below a root reads names of the state, where its subscripts and what it
captures do. -/
theorem rootTarget_ok {st : State σ} (w : WF st) {root ver : String} {path : SPath} {selector : Capture}
    (hv : st.rootVer root = some ver) (hsub : path.subscripts.all st.readsVal = true)
    (hops : selector.operands.all st.readsVal = true) :
    TargetOk st ⟨[], root, ver, path.canonical st.canon, selector.canonical st.canon, st.projectionOf root, none, false, false⟩ := by
  refine ⟨has_of_isVer (root_isVer w hv), subscripts_has hsub, fun y hy => ?_⟩
  have hy' : y ∈ ((selector.canonical st.canon).operands ++ (st.projectionOf root).toList) ++ choiceReads none := hy
  rcases List.mem_append.1 hy' with hy' | hy'
  · rcases List.mem_append.1 hy' with hy' | hy'
    · rw [capture_operands] at hy'
      obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hy'
      rw [← hxy]
      exact has_of_isVal (List.all_eq_true.1 hops x hx)
    · exact has_of_isVal (projectionOf_isVal w (Option.mem_toList.1 hy'))
  · cases hy'

theorem formRange_wf {st : State σ} (w : WF st) {name length root : String} {path : SPath}
    {ty : σ.Ty} {selector : Capture} {extent : Term} (hn : VersionName st name) (hlen : VersionName st length)
    (hne : name ≠ length) (hsub : path.subscripts.all st.readsVal = true)
    (hops : selector.operands.all st.readsVal = true) (he : ValueTerm st extent) :
    QuietWF st (st.formRange name length root path ty selector extent) := by
  unfold State.formRange
  cases hv : st.rootVer root with
  | none => exact ⟨Quiet.refl st, w⟩
  | some ver =>
    refine formRun_wf w hn hlen hne (fun u hu => ?_) he
    rw [List.mem_singleton.1 hu]
    exact rootTarget_ok w hv hsub hops

/-- A run taken of a target of a reference reads names of the state. -/
theorem sliceTarget_ok {st : State σ} (w : WF st) {ref lo hi : String} {mode : RangeMode} (href : st.readsVal ref = true)
    (hlo : st.readsVal lo = true) (hhi : st.readsVal hi = true) : ∀ u ∈ (st.targetsOf st.nodes.length ref).filterMap
      (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)), TargetOk st u := by
  intro u hu
  obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 hu
  unfold State.sliceTarget at hm
  obtain ⟨ver, hv, rfl⟩ := Option.map_eq_some_iff.1 hm
  have ho := targetsOf_ok w st.nodes.length ref t ht
  refine ⟨has_of_isVer (root_isVer w hv), ho.path, fun y hy => ?_⟩
  have hy' : y ∈ (([st.canon lo, st.canon hi] ++ [st.canon ref]) ++ (st.projectionOf t.root).toList) ++
    choiceReads t.choice := hy
  rcases List.mem_append.1 hy' with hy' | hy'
  · rcases List.mem_append.1 hy' with hy' | hy'
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with (rfl | rfl) | rfl
      · exact has_of_isVal hlo
      · exact has_of_isVal hhi
      · exact has_of_isVal href
    · exact has_of_isVal (projectionOf_isVal w (Option.mem_toList.1 hy'))
  · exact ho.operands y (List.mem_append_right _ hy')

theorem slice_wf {st : State σ} (w : WF st) {name length ref lo hi : String} {mode : RangeMode}
    {ty : σ.Ty} {extent : Term} (hn : VersionName st name) (hlen : VersionName st length)
    (hne : name ≠ length) (href : st.readsVal ref = true) (hlo : st.readsVal lo = true)
    (hhi : st.readsVal hi = true) (he : ValueTerm st extent) :
    QuietWF st (st.slice name length ref mode lo hi ty extent) := by
  unfold State.slice
  exact formRun_wf w hn hlen hne (sliceTarget_ok w href hlo hhi) he

theorem entriesTarget_ok {st : State σ} (w : WF st) {map set : String} (hmap : st.readsVal map = true)
    (hset : st.readsVal set = true) : ∀ u ∈ (st.targetsOf st.nodes.length map).filterMap
      (st.entriesTarget (st.canon map) (st.canon set)), TargetOk st u := by
  intro u hu
  obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 hu
  unfold State.entriesTarget at hm
  obtain ⟨ver, hv, rfl⟩ := Option.map_eq_some_iff.1 hm
  have ho := targetsOf_ok w st.nodes.length map t ht
  refine ⟨has_of_isVer (root_isVer w hv), ho.path, fun y hy => ?_⟩
  have hy' : y ∈ (([st.canon set] ++ [st.canon map]) ++ (st.projectionOf t.root).toList) ++ choiceReads t.choice := hy
  rcases List.mem_append.1 hy' with hy' | hy'
  · rcases List.mem_append.1 hy' with ys | proj
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ys
      rcases ys with rfl | rfl
      · exact has_of_isVal hset
      · exact has_of_isVal hmap
    · exact has_of_isVal (projectionOf_isVal w (Option.mem_toList.1 proj))
  · exact ho.operands y (List.mem_append_right _ hy')

theorem selectEntries_wf {st : State σ} (w : WF st) {name length map set : String} {ty : σ.Ty} {extent : Term}
    (hn : VersionName st name) (hlen : VersionName st length) (hne : name ≠ length) (hmap : st.readsVal map = true)
    (hset : st.readsVal set = true) (he : ValueTerm st extent) :
    QuietWF st (st.selectEntries name length map set ty extent) := by
  unfold State.selectEntries
  exact formRun_wf w hn hlen hne (entriesTarget_ok w hmap hset) he

/-- What a path adds to a target of a reference reads names of the state. -/
theorem partTarget_ok {st : State σ} (w : WF st) {ref : String} {path : SPath} (href : st.readsVal ref = true)
    (hsub : path.subscripts.all st.readsVal = true) : ∀ u ∈ (st.targetsOf st.nodes.length ref).filterMap
      (st.partTarget (st.canon ref) (path.canonical st.canon)), TargetOk st u := by
  intro u hu
  obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 hu
  unfold State.partTarget at hm
  obtain ⟨ver, hv, he⟩ := Option.map_eq_some_iff.1 hm
  have ho := targetsOf_ok w st.nodes.length ref t ht
  have hver := has_of_isVer (root_isVer w hv)
  have hpath : ∀ i ∈ (path.canonical st.canon).subscripts, st.has i = true := subscripts_has hsub
  have hproj : ∀ y ∈ t.projection.toList, st.has y = true := fun y hy =>
    ho.operands y (List.mem_append_left _ (List.mem_append_right _ hy))
  have joined : ∀ {c : Capture} {p : Option String}, (∀ y ∈ c.operands, st.has y = true) →
      (∀ y ∈ p.toList, st.has y = true) → ∀ y ∈ c.operands ++ p.toList ++ choiceReads t.choice, st.has y = true := by
    intro c p h1 h2 y hy
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact h1 y hy
      · exact h2 y hy
    · exact ho.operands y (List.mem_append_right _ hy)
  cases hc : t.capture with
  | plain =>
    rw [hc] at he
    dsimp only at he
    rw [← he]
    refine ⟨hver, fun i hi => ?_, joined (c := .plain) (fun _ h => nomatch h) hproj⟩
    have hi' : i ∈ SPath.subscripts (t.path ++ path.canonical st.canon) := hi
    rw [subscripts_append] at hi'
    rcases List.mem_append.1 hi' with hi' | hi'
    · exact ho.path i hi'
    · exact hpath i hi'
  | element parent below =>
    have hbelow := ho.below
    have hparent : st.has parent = true := ho.operands parent (by
      unfold RefTarget.operands
      rw [hc]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
    rw [hc] at he hbelow
    dsimp only at he
    rw [← he]
    refine ⟨hver, ho.path, joined (c := .element parent (below ++ path.canonical st.canon)) (fun y hy => ?_) hproj⟩
    have hy' : y ∈ SPath.subscripts (below ++ path.canonical st.canon) ++ [parent] := hy
    rw [subscripts_append] at hy'
    rcases List.mem_append.1 hy' with hy' | hy'
    · rcases List.mem_append.1 hy' with hy' | hy'
      · exact hbelow y hy'
      · exact hpath y hy'
    · rw [List.mem_singleton.1 hy']
      exact hparent
  | _ =>
    rw [hc] at he
    dsimp only at he
    rw [← he]
    refine ⟨hver, ho.path, joined (c := .element (st.canon ref) (path.canonical st.canon)) (fun y hy => ?_)
      (p := st.projectionOf t.root) fun y hy => has_of_isVal (projectionOf_isVal w (Option.mem_toList.1 hy))⟩
    have hy' : y ∈ SPath.subscripts (path.canonical st.canon) ++ [st.canon ref] := hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · exact hpath y hy'
    · rw [List.mem_singleton.1 hy']
      exact has_of_isVal href

theorem refPart_wf {st : State σ} (w : WF st) {name ref : String} {path : SPath} {ty : σ.Ty}
    (hn : VersionName st name) (href : st.readsVal ref = true) (hsub : path.subscripts.all st.readsVal = true) :
    QuietWF st (st.refPart name ref path ty) := by
  unfold State.refPart
  dsimp only
  exact addValue_wf w fun _ => hn.node (ref_reads (partTarget_ok w href hsub)) rfl

/-! ## Declarations and writes -/

/-- A root placed anew is no known formal's: the state has no entry version
of it. -/
theorem known_ne_of_placed {st : State σ} (w : WF st) {root : String} (h : st.placementFresh root = true) :
    ∀ e ∈ st.known, e.1 ≠ root := by
  unfold State.placementFresh at h
  simp only [Bool.and_eq_true] at h
  intro e he hr
  have h1 := has_of_isVer (w.known e he).entry
  have h2 := h.1.2
  rw [hr] at h1
  rw [h1] at h2
  cases h2

/-- A new version placed at a root. -/
theorem place_wf {st : State σ} (w : WF st) (root : String) {ver : String} {v : Ver} {ty : σ.Ty}
    (hn : VersionName st ver) (hr : ∀ y ∈ (⟨ver, .ver v, ty⟩ : SNode σ).reads, st.has y = true)
    (hk : kindOk st ⟨ver, .ver v, ty⟩ = true) :
    AddsWF st ((st.addNode ver (.ver v) ty).setRoot root ver) :=
  have h := newVersion_wf w (root := root) hn hr hk
  ⟨h.1.adds, h.2⟩

theorem declare_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {x root v ver : String} (hn : VersionName st ver)
    (hp : st.placementFresh root = true) (hv : st.readsVal v = true) : AddsWF st (st.declare x root v ver) := by
  have hv' : st.isVal (st.canon v) = true := hv
  unfold State.declare
  dsimp only
  cases ht : st.tyOf (st.canon v) with
  | none => exact ⟨Adds.refl st, w⟩
  | some ty =>
    dsimp only
    have h1 := place_wf w root (ver := ver) (v := .value (st.canon v)) (ty := ty) hn (fun y hy => by
      have hy' : y ∈ [st.canon v] := hy
      rw [List.mem_singleton.1 hy']
      exact has_of_isVal hv') (by
      show (st.isVal (st.canon v) && (st.tyOf (st.canon v)).any (σ.sameTy ty)) = true
      rw [hv', ht, Bool.true_and]
      exact hl.same_ty_refl ty)
    have hkn : ((st.addNode ver (.ver (.value (st.canon v))) ty).setRoot root ver).known = st.known :=
      addNode_known st ver _ ty
    have hnm : ((st.addNode ver (.ver (.value (st.canon v))) ty).setRoot root ver).names = st.names :=
      addNode_names st ver _ ty
    have h2 := addName_wf h1.2 x (root := root) (by rw [hkn]; exact known_ne_of_placed w hp)
    rw [hnm] at h2
    exact ⟨⟨h1.1.nodes, h1.1.kept, h1.1.facts, h1.1.joins, h1.1.carried⟩, h2⟩

theorem versionType_spec {st : State σ} {root : String} {path : SPath} {s : σ.Ty}
    (h : st.versionType root path = some s) :
    ∃ ver t, st.rootVer root = some ver ∧ st.tyOf ver = some t ∧ pathTy σ t path = some s := by
  unfold State.versionType at h
  cases hv : st.rootVer root with
  | none =>
    rw [hv] at h
    cases h
  | some ver =>
    rw [hv] at h
    have h' : (match st.node? ver with
      | some ⟨_, .ver _, t⟩ => pathTy σ t path
      | _ => none) = some s := h
    cases hn : st.node? ver with
    | none =>
      rw [hn] at h'
      cases h'
    | some n =>
      obtain ⟨nm, kind, t⟩ := n
      rw [hn] at h'
      cases kind with
      | val _ => cases h'
      | ver _ => exact ⟨ver, t, rfl, tyOf_of_node? hn, h'⟩

theorem canonWrite_reads {st : State σ} {wk : WriteKind} (h : st.writeReads wk = true) :
    ∀ x, st.canonWrite wk = .value x → st.isVal x = true := by
  intro x hx
  cases wk with
  | value y =>
    have hy : st.canon y = x := by
      have hx' : WriteKind.value (st.canon y) = .value x := hx
      injection hx'
    rw [← hy]
    exact h
  | effect => cases hx
  | consumed => cases hx

theorem write_act_wf {st : State σ} (w : WF st) {root ver : String} {place : SPath} {wk : WriteKind}
    (hn : VersionName st ver) (hsub : place.subscripts.all st.readsVal = true) (hw : st.writeReads wk = true)
    (hty : ∀ x, place = [] → wk = .value x →
      (st.versionType root []).any (fun ty => (st.tyOf (st.canon x)).any (σ.sameTy ty)) = true) :
    AddsWF st (st.write root (place.canonical st.canon) (st.canonWrite wk) ver) := by
  have h := write_wf w (root := root) (ver := ver) (place := place.canonical st.canon) (wk := st.canonWrite wk) hn
    ⟨subscripts_has hsub, fun x hx => has_of_isVal (canonWrite_reads hw x hx)⟩ (fun x hx hnil => by
      refine ⟨canonWrite_reads hw x hx, fun ty ht => ?_⟩
      have hplace : place = [] := by
        cases place with
        | nil => rfl
        | cons a l => cases hnil
      cases wk with
      | value y =>
        have hy : st.canon y = x := by
          have hx' : WriteKind.value (st.canon y) = .value x := hx
          injection hx'
        have h1 := hty y hplace rfl
        cases hs : st.versionType root [] with
        | none =>
          rw [hs] at h1
          cases h1
        | some s =>
          rw [hs] at h1
          obtain ⟨old, t, e1, e2, e3⟩ := versionType_spec hs
          have e4 : t = s := Option.some.inj e3
          rw [e1] at ht
          have ht' : st.tyOf old = some ty := ht
          rw [e2] at ht'
          rw [← Option.some.inj ht', e4, ← hy]
          exact h1
      | effect => cases hx
      | consumed => cases hx)
  exact ⟨h.1.adds, h.2⟩

/-! ## Branches and arms -/

/-- The relation a value states reads only values. -/
theorem statedBy_ok {st : State σ} (w : WF st) : ∀ (n : Nat) (c : String), st.isVal (st.canon c) = true →
    ValueRel st (st.statedBy n c)
  | 0, c, h => .isV (name_ok h) false "True"
  | n + 1, c, h => by
    have base : ValueRel st (.isV (.name (st.canon c)) false "True") := .isV (name_ok h) false "True"
    unfold State.statedBy
    dsimp only
    split
    · next nm r args ty hnode =>
      have hk : (args.all st.isVal && st.operandTypes r args) = true := w.kinds _ (node?_mem hnode).1
      rw [Bool.and_eq_true] at hk
      have hargs : ∀ a ∈ args, st.isVal a = true := List.all_eq_true.1 hk.1
      have hcan : ∀ a ∈ args, st.isVal (st.canon a) = true := by
        intro a ha
        rw [w.canon (has_of_isVal (hargs a ha))]
        exact hargs a ha
      have two : ∀ a b, args = [a, b] → st.isVal (st.canon a) = true ∧ st.isVal (st.canon b) = true := by
        intro a b he
        rw [he] at hcan
        exact ⟨hcan a List.mem_cons_self, hcan b (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      have one : ∀ a, args = [a] → st.isVal (st.canon a) = true := by
        intro a he
        rw [he] at hcan
        exact hcan a List.mem_cons_self
      have atom : ValueRel st (.bare (.row r [] (rowOperands st args))) :=
        rowAtom_ok r fun a ha => termOf_ok (hcan a ha)
      have rest : ValueRel st (if σ.rowQuery r then .bare (.row r [] (rowOperands st args))
          else .isV (.name (st.canon c)) false "True") := by
        split
        · exact atom
        · exact base
      clear hnode hargs hcan atom
      split
      all_goals first
        | exact .cmp (termOf_ok (two _ _ rfl).1) (termOf_ok (two _ _ rfl).2)
        | exact .truth1 (statedBy_ok w n _ (one _ rfl))
        | exact .truth2 (statedBy_ok w n _ (two _ _ rfl).1) (statedBy_ok w n _ (two _ _ rfl).2)
        | exact .cmp (termOf_ok (two _ _ (by assumption)).1) (termOf_ok (two _ _ (by assumption)).2)
        | exact .truth1 (statedBy_ok w n _ (one _ (by assumption)))
        | exact .truth2 (statedBy_ok w n _ (two _ _ (by assumption)).1) (statedBy_ok w n _ (two _ _ (by assumption)).2)
        | exact rest
    · exact base

theorem branch_wf {st : State σ} (w : WF st) {c : String} (truth : Bool) (site : String)
    (h : st.readsVal c = true) : QuietWF st (st.branch c truth site) := by
  have hr := statedBy_ok w st.nodes.length c h
  unfold State.branch
  refine (addRel_wf w site .branch ?_).quiet
  cases truth with
  | true => exact hr
  | false => exact .truth1 hr

theorem arm_wf {st : State σ} (w : WF st) {s : String} {arms : List ArmPattern} (k : Nat) (site : String)
    (h : st.readsVal s = true) (ha : ∀ t, .literal t ∈ arms → ValueTerm st t) :
    QuietWF st (st.arm s arms k site) := by
  have hx : ValueTerm st (.name (st.canon s)) := name_ok h
  unfold State.arm
  dsimp only
  split
  · exact (addRel_wf w site .arm (.isV hx _ _)).quiet
  · next t hk => exact (addRel_wf w site .arm (.cmp hx (ha t (mem_of_getElem? _ _ _ hk)))).quiet
  · refine (factsWF_foldl w _ fun u hu wu a hm => ?_).quiet
    obtain ⟨p, i⟩ := a
    have hp := List.mem_of_mem_take (mem_of_mem_zipIdx hm)
    have hx' := hx.mono hu.kept
    cases p with
    | variant v => exact addRel_wf wu _ .arm (.isV hx' _ _)
    | literal t => exact addRel_wf wu _ .arm (.cmp hx' ((ha t hp).mono hu.kept))
    | other => exact ⟨Facts.refl u, wu⟩
  · exact ⟨Quiet.refl st, w⟩

/-! ## An atomic statement's entry -/

theorem atomicEntry_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {root ver : String} (ty : σ.Ty) (site : String)
    (hn : VersionName st ver) (hfree : st.aliases.lookup (versionReadName ver []) = none) :
    AddsWF st (st.atomicEntry root ver ty site) := by
  have h1 := place_wf w root (ver := ver) (v := .base) (ty := ty) hn (fun y hy => by cases hy) rfl
  have hroot := setRoot_rootVer_self (st.addNode ver (.ver .base) ty) root ver
  have hal : ((st.addNode ver (.ver .base) ty).setRoot root ver).aliases = st.aliases := addNode_aliases st ver _ ty
  unfold State.atomicEntry
  dsimp only
  generalize (st.addNode ver (.ver .base) ty).setRoot root ver = S at h1 hroot hal ⊢
  have w2 : WF { S with known := S.known.filter (·.1 != root) } := by
    refine h1.2.sameNodes rfl h1.2.facts h1.2.rootsVer h1.2.carried ?_ h1.2.aliases
      fun e he => h1.2.known e (List.mem_filter.1 he).1
    rw [noRepeat_iff]
    exact (noRepeat_iff.1 h1.2.knownNodup).sublist
      ((List.filter_sublist (p := fun (e : String × FormalReads) => e.1 != root)).map _)
  have h2 : AddsWF st { S with known := S.known.filter (·.1 != root) } :=
    ⟨⟨h1.1.nodes, h1.1.kept, h1.1.facts, h1.1.joins, h1.1.carried⟩, w2⟩
  have hroot2 : ({ S with known := S.known.filter (·.1 != root) } : State σ).rootVer root = some ver := hroot
  have hproj : ({ S with known := S.known.filter (·.1 != root) } : State σ).projectionOf root = none := by
    unfold State.projectionOf
    cases hf : ({ S with known := S.known.filter (·.1 != root) } : State σ).formal? root with
    | none => rfl
    | some d =>
      have hm : (root, d) ∈ S.known.filter (·.1 != root) := known_of_formal hf
      have hc := (List.mem_filter.1 hm).2
      simp at hc
  have hal2 : ({ S with known := S.known.filter (·.1 != root) } : State σ).aliases = st.aliases := hal
  generalize ({ S with known := S.known.filter (·.1 != root) } : State σ) = U at w2 h2 hroot2 hproj hal2 ⊢
  have R := readInto_wf hl w2 (name := versionReadName ver []) (root := root) (path := []) (fun ver' hv' => by
    rw [hroot2] at hv'
    rw [← Option.some.inj hv']
    refine ⟨by rw [hal2]; exact hfree, noConst_of_space hl ?_, fun _ => rfl, w2.isVal_of_v (versionReadName_v _ _)⟩
    rw [versionReadName_toList]
    exact List.mem_cons_of_mem _ List.mem_cons_self) (Or.inl hproj) (fun i hi => by cases hi)
  generalize U.readInto (versionReadName ver []) root [] = T at R ⊢
  have h3 : AddsWF st T := ⟨h2.1.trans R.quiet.adds, R.wf⟩
  refine h3.trans (factsWF_foldl h3.2 _ fun u _ wu a _ => ?_).quiet.addsWF
  obtain ⟨c, i⟩ := a
  dsimp only
  split
  · exact addRead_wf wu _ _ _ _ none (Or.inl rfl)
  · exact ⟨Facts.refl u, wu⟩

/-! ## A counted loop's binder -/

theorem binderEdge_wf (hl : StateLaws σ) {st : State σ} (w : WF st) (x upper : String) (inside : Bool)
    (site : String) : QuietWF st (st.binderEdge x upper inside site) := by
  unfold State.binderEdge
  have h := valuesFor_inv hl w [x, upper] (fun _ => none) (some [])
  have hv := valuesFor_name_isVal hl w [x, upper] (fun _ => none) (some [])
  generalize st.valuesFor [x, upper] (fun _ => none) (some []) = r at h hv ⊢
  obtain ⟨T, m⟩ := r
  have wT : WF T := h.wf
  have h1 : QuietWF st T := ⟨h.quiet, wT⟩
  dsimp only
  split
  · next b u hb hu =>
    have tb := termOf_value_ok wT (hv x b hb)
    have tu := termOf_value_ok wT (hv upper u hu)
    refine h1.trans (addRel_wf wT site .header ?_).quiet
    cases inside with
    | true => exact .cmp tb tu
    | false => exact .cmp tb tu
  · exact h1

/-! ## The statement -/

/-- Whether an act gives no root a version and takes none. -/
def _root_.Kernel.Act.quiet : Act σ → Bool
  | .constant .. | .declare .. | .write .. | .through .. | .atomic .. | .leave _ => false
  | _ => true

/-- An act that gives no root a version only adds values and facts. -/
theorem perform_quiet (hl : StateLaws σ) {st : State σ} (w : WF st) (act : Act σ) (hf : act.formedIn st = true)
    (hq : act.quiet = true) : QuietWF st (st.perform act) := by
  cases act with
  | lit name v ty =>
    exact addValue_wf w fun _ => (fresh_name hf).node (fun y hy => by cases hy) rfl
  | read name root path =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    have R := readPlace_wf hl w (root := root) (fresh_name hf.1.1) (subscripts_has (capturePath_subscripts hf.1.2))
    exact ⟨R.quiet, R.wf⟩
  | readThrough name ref path =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    exact readThrough_wf hl w (fresh_name hf.1.1)
  | row name r args ty =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    exact applyRow_wf hl w (fresh_name hf.1.1) (List.all_eq_true.1 hf.1.2) hf.2
  | construct name tag fields ty =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    have hv : ∀ f ∈ fields, st.isVal (st.canon f.2) = true := List.all_eq_true.1 hf.2
    refine addValue_wf w fun _ => (fresh_name hf.1).node (fun y hy => ?_) ?_
    · have hy' : y ∈ (fields.map fun (s, x) => (s, st.canon x)).map (·.2) := hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy'
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 hg
      exact has_of_isVal (hv f hfm)
    · show ((fields.map fun (s, x) => (s, st.canon x)).all fun g => st.isVal g.2) = true
      rw [List.all_eq_true]
      intro g hg
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 hg
      exact hv f hfm
  | measureThrough name ref path m =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    have hn := fresh_name hf.1.1
    have hy : VersionName st (st.measuredName name) :=
      versionName_unused hl st [name] (plain_pre (pre := "measured ") ⟨by decide, by decide⟩ name)
    have hne : name ≠ st.measuredName name := fun he => (unused_apart st ("measured " ++ name) [name]).1 (by
      rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
      exact List.mem_cons_self)
    have h1 := readMeasuredThrough_wf hl w (ref := ref) (path := path) hy m
    have N := readMeasuredThrough_named hl (readable_of_wf w.wellFormed) hy.new hy.free
      (measuredName_ne_entry st name) ref path m
    refine h1.trans (measureOf_wf hl h1.2 m
      ⟨N.has hne hn.new, (N.aliases name hne).trans hn.free, hn.noConst, hn.notRead⟩ fun hx => ?_)
    rcases N.value with h | ⟨n, hnm, he, sv, hk⟩
    · obtain ⟨n, hnm, he⟩ := node_of_has hx
      exact absurd he (h n hnm)
    · rw [← he]
      exact h1.2.isVal_of_kind hnm hk
  | measureAt name root path m =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    have hn := fresh_name hf.1.1
    have hy : VersionName st (st.measuredName name) :=
      versionName_unused hl st [name] (plain_pre (pre := "measured ") ⟨by decide, by decide⟩ name)
    have hne : name ≠ st.measuredName name := fun he => (unused_apart st ("measured " ++ name) [name]).1 (by
      rw [show st.unused ("measured " ++ name) [name] = name from he.symm]
      exact List.mem_cons_self)
    have h1 := readMeasured_wf hl w (root := root) hy (subscripts_has (capturePath_subscripts hf.1.2)) m
    have N := readMeasured_named hl (readable_of_wf w.wellFormed) hy.new hy.free (measuredName_ne_entry st name)
      root path m
    refine h1.trans (measureOf_wf hl h1.2 m
      ⟨N.has hne hn.new, (N.aliases name hne).trans hn.free, hn.noConst, hn.notRead⟩ fun hx => ?_)
    rcases N.value with h | ⟨n, hnm, he, sv, hk⟩
    · obtain ⟨n, hnm, he⟩ := node_of_has hx
      exact absurd he (h n hnm)
    · rw [← he]
      exact h1.2.isVal_of_kind hnm hk
  | lengthOf name ref =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    have hn := fresh_name hf.1.1.1.1
    have R := addSame_wf w (sv := .extent (st.canon ref)) (ty := σ.int 64 false) hn (hn.node (fun y hy => by
      have hy' : y ∈ [st.canon ref] := hy
      rw [List.mem_singleton.1 hy']
      exact has_of_isVal hf.1.1.1.2) rfl)
    exact ⟨R.quiet, R.wf⟩
  | own name ty =>
    exact addValue_wf w fun _ => (fresh_name hf).node (fun y hy => by cases hy) rfl
  | form name root path ty extent =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    refine formRef_wf hl w (fresh_name hf.1.1) hf.1.2 fun e he => ?_
    have h := hf.2.1
    subst he
    exact termReads_ok h
  | formRange name len root path ty sel e =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := hf
    unfold State.referenceRange at h4
    rw [Bool.and_eq_true] at h4
    exact formRange_wf w (fresh_name h1) (fresh_name h2) (bne_iff_ne.1 h3) h4.1 h5 (termReads_ok h6)
  | refPart name ref path ty =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    exact refPart_wf w (fresh_name hf.1.1.1.1.1) hf.1.1.1.1.2 hf.1.1.1.2
  | slice name len ref mode lo hi ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩ := hf
    exact slice_wf w (fresh_name h1) (fresh_name h2) (bne_iff_ne.1 h3) h4
      (List.all_eq_true.1 h5 lo List.mem_cons_self)
      (List.all_eq_true.1 h5 hi (List.mem_cons_of_mem _ List.mem_cons_self)) (termReads_ok h6)
  | entries name len map set ty e =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩ := hf
    exact selectEntries_wf w (fresh_name h1) (fresh_name h2) (bne_iff_ne.1 h3) h4 h5 (termReads_ok h6)
  | branch c truth site => exact branch_wf w truth site hf
  | arm s arms k site =>
    simp only [Act.formedIn, Bool.and_eq_true] at hf
    exact arm_wf w k site hf.1 fun t ht => termReads_ok (List.all_eq_true.1 hf.2 _ ht)
  | binder x upper inside site => exact binderEdge_wf hl w x upper inside site
  | constant | declare | write | through | atomic | leave => simp [Act.quiet] at hq

theorem perform_addsWF (hl : StateLaws σ) {st : State σ} (w : WF st) (act : Act σ) (hf : act.formedIn st = true) :
    AddsWF st (st.perform act) := by
  cases hq : act.quiet with
  | true => exact (perform_quiet hl w act hf hq).addsWF
  | false =>
    cases act with
    | constant name k =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      exact constRead_wf hl w hf.1 hf.2
    | declare x root v ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      exact declare_wf hl w (fresh_name hf.1.1) hf.1.2 hf.2
    | write root place wk ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩ := hf
      refine write_act_wf w (fresh_name h1) (capturePath_subscripts h2) h3 fun x hp hw => ?_
      subst hp
      subst hw
      exact h4
    | through ref place wk ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, _⟩ := hf
      have hsub : place.subscripts.all st.readsVal = true := by
        cases hts : st.targetsOf st.nodes.length ref with
        | nil =>
          rw [hts] at h2
          cases h2
        | cons t ts =>
          have h6 := List.all_eq_true.1 h4 t (by rw [hts]; exact List.mem_cons_self)
          rw [Bool.and_eq_true] at h6
          have h7 := h6.1
          split at h7
          · have h8 := capturePath_subscripts h7
            rw [subscripts_append, List.all_append, Bool.and_eq_true] at h8
            exact h8.2
          · rw [Bool.and_eq_true, Bool.and_eq_true, subscripts_append, List.all_append, Bool.and_eq_true] at h7
            exact h7.1.2.2
      have h := writeThrough_wf w (ref := ref) (targets := st.targetsOf st.nodes.length ref)
        (place := place.canonical st.canon) (wk := st.canonWrite wk) (ver := ver) (region := { locs := st.locationsOf })
        (targetsOf_ok w _ ref) (fun i hi => by
          have h6 := List.all_eq_true.1 h5 i (List.mem_range.2 hi)
          rw [Bool.and_eq_true] at h6
          exact ⟨fresh_name h6.1, fresh_name h6.2⟩) (fun _ => has_of_isVal h1)
        ⟨subscripts_has hsub, fun x hx => has_of_isVal (canonWrite_reads h3 x hx)⟩ (fun row hr => by cases hr)
      exact ⟨h.1.adds, h.2⟩
    | atomic root ver ty site =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      exact atomicEntry_wf hl w ty site (fresh_name hf.1.1.1.1) (lookup_none_of_isNone hf.1.2)
    | leave root => exact leave_wf w root
    | _ => simp [Act.quiet] at hq

end Extend
end StateProof

open StateProof StateProof.Extend

theorem actsExtend : ActsExtend := by
  intro σ hl st act hw hf
  have h := perform_addsWF hl (wellFormed_iff.1 hw) act hf
  exact ⟨h.1.extends, h.2.wellFormed⟩

end Kernel
