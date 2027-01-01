module

public import Whitefoot.ObligationProblem.MeasureProof
public import Whitefoot.StateProof.Extend.Reads

/-!
# The measures a state's relations read

`State.readMeasures` ends each point's rule: a measure that a relation of the
state reads becomes a value of the state, and each relation that compares it
is stated of that value too. `measuresCover` says this keeps the state well
formed and keeps each arrival it covers covered under the same valuation. A
relation that holds has a value for each read it makes, so the value measured
has a content. `measuresTypedForward` preserves its typing under the same
valuation when the cell facts only measure the original source.
`measuresCoverOfRaw` therefore needs coverage and typing only before the read.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs
open ObligationProblem (rel_valued measure_of_defined)

variable {σ : StateSetting}

/-! ## The reads a relation makes -/

theorem valueMeasures_mem {r : Rel} {y m : String} (h : (y, m) ∈ r.valueMeasures) :
    Term.measure (.name y) m ∈ r.reads := by
  unfold Rel.valueMeasures at h
  obtain ⟨t, ht, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h
    exact ht
  · cases h

theorem link_source {link : MeasureLink} {x y : String} {r : Rel} {p : String × String}
    (mem : r ∈ link.relations (.name x) (.name y)) (read : p ∈ r.valueMeasures) : p.1 = x := by
  cases link with
  | none => cases mem
  | capacity =>
    obtain rfl := List.mem_singleton.mp mem
    change p ∈ [(x, "cap")] at read
    rw [List.mem_singleton.mp read]
  | pages =>
    simp only [MeasureLink.relations, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> change p ∈ [(x, "len")] at read <;>
      rw [List.mem_singleton.mp read]

/-- A measure of a value that a fact with no condition reads. -/
def PlainlyRead (st : State σ) (p : String × String) : Prop :=
  ∃ f ∈ st.facts, f.plain = true ∧ ∃ r, f.stated = .rel r ∧ p ∈ r.valueMeasures

theorem plainMeasures_mem {fs : List Fact} {p : String × String} (h : p ∈ plainMeasures fs) :
    ∃ f ∈ fs, f.plain = true ∧ ∃ r, f.stated = .rel r ∧ p ∈ r.valueMeasures := by
  unfold plainMeasures at h
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
  split at h
  · next hp =>
    split at h
    · next r hr => exact ⟨f, hf, hp, r, hr, h⟩
    · cases h
  · cases h

/-- A relation of a covered state's fact with no condition holds. -/
theorem plain_true {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v) {f : Fact}
    (hf : f ∈ st.facts) (hp : f.plain = true) {r : Rel} (hr : f.stated = .rel r) :
    evalRel σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) r = some true := by
  unfold Fact.plain at hp
  rw [Bool.and_eq_true] at hp
  have hcond : v.holds f.cond = true := by
    rw [List.isEmpty_iff.1 hp.1]
    rfl
  have h := (hc.2.2.2.2 f hf hcond).1 (by
    unfold Fact.Selected
    rw [Option.isNone_iff_eq_none.1 hp.2]
    trivial)
  rw [hr] at h
  exact h

/-! ## What a measure with a value measures -/

theorem measured_node {st : State σ} {y m : String} (h : st.measured y m = true) :
    ∃ n sv, n ∈ st.nodes ∧ st.node? y = some n ∧ n.name = y ∧ n.kind = .val sv ∧ σ.hasMeasure n.ty m = true ∧
      defaultHeld σ n.ty = none := by
  unfold State.measured at h
  split at h
  · next nm sv ty hnode =>
    rw [Bool.and_eq_true] at h
    have h1 := hnode
    unfold State.node? at h1
    exact ⟨_, sv, List.mem_of_find?_eq_some h1, hnode, by simpa using List.find?_some h1, rfl, h.1,
      Option.isNone_iff_eq_none.1 h.2⟩
  · cases h

/-- A measure that has a value is the measure of the content its value has. -/
theorem measure_owned {st : State σ} (w : WF st) {v : SValuation} {y m : String} {n : SNode σ} {sv : SVal}
    (hnode : st.node? y = some n) (hk : n.kind = .val sv) (hd : defaultHeld σ n.ty = none)
    {entry now : Store} {history : σ.History} {u : Val}
    (h : evalVal σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) (.measure (.name y) m) = some u) :
    ∃ c z, contentIn (evalAll σ v st) y = some (.owned c) ∧ σ.measure n.ty m c = some z ∧ u = .int z := by
  have h1 := hnode
  unfold State.node? at h1
  have hmem : n ∈ st.nodes := List.mem_of_find?_eq_some h1
  have hname : n.name = y := by simpa using List.find?_some h1
  have hconst : σ.constant y = none := by
    have := w.noConst n hmem
    rw [hname] at this
    exact Option.isNone_iff_eq_none.1 this
  have hb : List.lookup y (frameOf σ st (evalAll σ v st) entry now history).bound = none := rfl
  have hl := frame_lookup (evalAll σ v st) entry now history w.nodup y
  rw [hnode, Option.bind_some] at hl
  unfold frameEntry frameHeld at hl
  rw [hk, hname] at hl
  rw [rel_evalVal_measure] at h
  cases hc : contentIn (evalAll σ v st) y with
  | none =>
    rw [hc] at hl
    dsimp only at hl
    rw [hd, Option.map_none] at hl
    have hr : readAt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) false (.name y) = none := by
      simp only [readAt, hb, hl, constRead, hconst]
    rw [hr] at h
    cases h
  | some held =>
    rw [hc] at hl
    dsimp only at hl
    rw [Option.map_some] at hl
    have hr : readAt σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) false (.name y) =
        some (.held (.binding ([], 0) y) held, n.ty, false) := by
      simp only [readAt, hb, hl]
    rw [hr] at h
    obtain ⟨z, hz, he⟩ := rel_map_some (show (Cursor.measure σ.toRelSetting (.held (.binding ([], 0) y) held) n.ty m).map
      Val.int = some u from h)
    obtain ⟨c, hcv, hz⟩ := rel_bind_some (show (Cursor.value? (.held (.binding ([], 0) y) held)).bind
      (σ.measure n.ty m) = some z from hz)
    cases held with
    | owned c' =>
      cases hcv
      exact ⟨c, z, rfl, hz, he.symm⟩
    | ref _ _ => cases hcv
    | range _ _ _ => cases hcv

/-- The node of a measure holds the measure of the content of what it
measures, where that is one of the measure's type. -/
theorem measureNode_content {T : State σ} (w : WF T) {v : SValuation} {k y m : String} {ty : σ.Ty} {c : Owned} {z : Int}
    (hm : (⟨k, .val (.measure y m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes) (hty : T.tyOf y = some ty)
    (hc : contentIn (evalAll σ v T) y = some (.owned c)) (hz : σ.measure ty m c = some z)
    (hr : inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true) :
    contentIn (evalAll σ v T) k = some (.owned (.int 64 false z)) := by
  have h2 : contentIn (evalAll σ v T) k =
      evalNode σ v (evalAll σ v T) T.tyOf ⟨k, .val (.measure y m), σ.int 64 false⟩ :=
    node_content w.wellFormed v hm
  have h3 : nodeContent σ v (evalAll σ v T) T.tyOf ⟨k, .val (.measure y m), σ.int 64 false⟩ =
      some (.owned (.int 64 false z)) := by
    simp only [nodeContent, contentValue_of hc, hty, hz, Option.map_some]
  rw [h2, evalNode_val rfl, h3]
  exact filter_some_of hr

/-! ## The premise, and what the closure keeps -/

/-- Each value whose measure a fact with no condition reads has a content of
its type, where it has one. For a new node this can follow from `NewNodesTaken`.
An older node needs its own typing evidence from the execution prefix. -/
def MeasuresTyped (σ : StateSetting) (st : State σ) (v : SValuation) : Prop :=
  ∀ p, PlainlyRead st p → ∀ n ∈ st.nodes, n.name = p.1 → ∀ c,
    contentIn (evalAll σ v st) n.name = some (.owned c) → σ.typed c n.ty = true

/-- A cell can ask for another measure of the source. In particular it
does not ask for a measure of the newly named result. -/
def MeasureSources (σ : StateSetting) : Prop :=
  ∀ ty m (x k : String) (src : Term), (src = .name x ∨ ∃ b s z, src = .lit b s z) →
    ∀ r ∈ σ.measureFacts ty m src (.name k), ∀ y u, (y, u) ∈ r.valueMeasures → y = x

private theorem variants_no_measure (x : String) (vs : List String) (r : Rel)
    (h : r.valueMeasures = []) :
    (vs.foldl (fun a v => Rel.truth2 .bor a (.isV (.name x) false v)) r).valueMeasures = [] := by
  induction vs generalizing r with
  | nil => exact h
  | cons v vs ih =>
    apply ih
    unfold Rel.valueMeasures
    rw [Rel.reads, List.filterMap_append]
    change r.valueMeasures ++ [] = []
    rw [h]
    rfl

theorem type_no_measure {x : String} {ty : σ.Ty} {r : Rel}
    (h : Stated.rel r ∈ typeFacts σ x ty) : r.valueMeasures = [] := by
  unfold typeFacts at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Stated.rel.injEq] at h
    rcases h with rfl | rfl <;> rfl
  · next v vs _ _ =>
    simp only [List.mem_singleton, Stated.rel.injEq] at h
    subst r
    exact variants_no_measure x vs _ rfl
  · cases h

/-- A read cannot acquire a different node when the state grows. A
constant in the old fact cannot acquire a node at all. -/
private theorem typedOfEarlier {st T : State σ} (w : WF st) (wt : WF T) (q : Quiet st T)
    {v : SValuation} (ht : MeasuresTyped σ st v) {x m : String} (read : PlainlyRead st (x, m))
    {n : SNode σ} (hn : n ∈ T.nodes) (name : n.name = x) {c : Owned}
    (hc : contentIn (evalAll σ v T) n.name = some (.owned c)) : σ.typed c n.ty = true := by
  subst x
  have old : n ∈ st.nodes := by
    obtain ⟨f, hf, _, r, hr, hread⟩ := read
    have reads := (w.facts f hf).reads
    rw [hr] at reads
    have named : n.name ∈ r.names := by
      rw [Rel.names, List.mem_eraseDups, List.mem_filterMap]
      exact ⟨_, valueMeasures_mem hread, rfl⟩
    have one := List.all_eq_true.1 reads n.name named
    rw [Option.isNone_iff_eq_none.1 (wt.noConst n hn)] at one
    have val : st.isVal n.name = true := by simpa using one
    obtain ⟨a, _, ha, _⟩ := isVal_iff.1 val
    obtain ⟨mem, eq⟩ := node?_mem ha
    have found := node?_of_mem wt.nodup (q.adds.nodes a mem)
    rw [eq, node?_of_mem wt.nodup hn, Option.some.injEq] at found
    exact found.symm ▸ mem
  rw [content_sub v w.wellFormed wt.wellFormed q.adds.nodes n old] at hc
  exact ht _ read n old rfl c hc

/-- `T` is `st` with more values and facts, and covers what `st` covers. -/
structure ReadMore (st T : State σ) : Prop where
  wf : WF T
  quiet : Quiet st T
  forward : MeasureSources σ → ∀ {v}, MeasuresTyped σ st v → MeasuresTyped σ T v
  covers : ∀ {a : ArrivalAt σ} {v : SValuation}, CoversUnder σ st a v → MeasuresTyped σ T v → CoversUnder σ T a v

theorem PlainlyRead.mono {st T : State σ} (h : Quiet st T) {p : String × String} (hp : PlainlyRead st p) :
    PlainlyRead T p := by
  obtain ⟨f, hf, h1⟩ := hp
  exact ⟨f, h.adds.facts f hf, h1⟩

theorem MeasuresTyped.down {st T : State σ} (w : WF st) (h : WF T) (hq : Quiet st T) {v : SValuation}
    (ht : MeasuresTyped σ T v) : MeasuresTyped σ st v := by
  intro p hp n hn hname c hc
  refine ht p (hp.mono hq) n (hq.adds.nodes n hn) hname c ?_
  rw [content_sub v w.wellFormed h.wellFormed hq.adds.nodes n hn]
  exact hc

theorem ReadMore.refl {st : State σ} (w : WF st) : ReadMore st st := ⟨w, Quiet.refl st, fun _ _ h => h, fun hc _ => hc⟩

theorem ReadMore.trans {a b c : State σ} (h1 : ReadMore a b) (h2 : ReadMore b c) : ReadMore a c :=
  ⟨h2.wf, h1.quiet.trans h2.quiet,
    fun src _ ht => h2.forward src (h1.forward src ht), fun hc ht => h2.covers (h1.covers hc (ht.down h1.wf h2.wf h2.quiet)) ht⟩

/-! ## One read -/

theorem measure_plain (m y : String) : Plain ("measure " ++ (m ++ " of " ++ y)).toList :=
  plain_pre (pre := "measure ") ⟨by decide, by decide⟩ _

theorem measureRead_more (hl : StateLaws σ) {st : State σ} (w : WF st) {y m : String} (hr : PlainlyRead st (y, m))
    (hm : st.measured y m = true) :
    ReadMore st (st.measureRead (st.unused ("measure " ++ (m ++ " of " ++ y))) y m true (st.scalarBase y m)) := by
  obtain ⟨n, sv, hn, hnode, hname, hk, hhas, hd⟩ := measured_node hm
  have hv : st.isVal y = true := isVal_iff.2 ⟨n, sv, hnode, hk⟩
  have hcy : st.canon y = y := w.canon (has_of_isVal hv)
  have hp := plain_unused st [] (measure_plain m y)
  obtain ⟨_, h1, h2⟩ := unused_apart st ("measure " ++ (m ++ " of " ++ y)) []
  have hne : ∀ x, st.unused ("measure " ++ (m ++ " of " ++ y)) ≠ entryVerName x := by
    have hs : "measure ".toList = 'm' :: ['e', 'a', 's', 'u', 'r', 'e', ' '] := by decide
    exact unused_ne_entry st [] (c := 'm') (cs := ['e', 'a', 's', 'u', 'r', 'e', ' '] ++ (m ++ " of " ++ y).toList)
      (by rw [String.toList_append, hs]; rfl) (by decide)
  have hbase : st.isVal (st.scalarBase y m) = true := by
    rcases scalarBase_cases st y m with he | ⟨_, _, _, _, hv'⟩
    · rwa [he]
    · exact hv'
  have rd := measureReadFrom_wf hl w (name := st.unused ("measure " ++ (m ++ " of " ++ y))) (x := y) m hbase
    (by rw [hcy]; exact hv) h2 (noConst_of_space hl hp.1) (not_v_of_plain hp)
    (fun h => by rw [h1] at h; cases h)
  have sp := measureRead_spec st (st.unused ("measure " ++ (m ++ " of " ++ y))) y m h1 hne true (st.scalarBase y m)
  generalize st.unused ("measure " ++ (m ++ " of " ++ y)) = k at rd sp ⊢
  generalize st.measureRead k y m true (st.scalarBase y m) = T at rd sp ⊢
  refine ⟨rd.wf, rd.quiet, ?_, fun {a v} hc ht => ?_⟩
  · intro src v ht p hp a ha name c hc
    obtain ⟨x, u⟩ := p
    obtain ⟨f, hf, plain, r, fr, read⟩ := hp
    rcases sp.facts f hf with old | ⟨ty, _, fresh⟩
    · exact typedOfEarlier w rd.wf rd.quiet ht ⟨f, old, plain, r, fr, read⟩ ha name hc
    rw [fr] at fresh
    rcases fresh with h | ⟨rel, hm', eq, _⟩
    · rw [type_no_measure h] at read
      cases read
    cases eq
    rw [hcy] at hm'
    have same : x = y := by
      rcases List.mem_append.mp (show r ∈ σ.fullMeasureFacts ty m (.name y) (.name k) from hm') with lit | link
      · exact src ty m y k _ (.inl rfl) r lit x u read
      · exact link_source link read
    exact typedOfEarlier w rd.wf rd.quiet ht hr ha (name.trans same) hc
  refine kept_covers w.wellFormed rd.wf.wellFormed rd.quiet.adds.nodes sp.kept (fun f hf => ?_) hc
  rcases sp.facts f hf with h | ⟨ty, hty, h⟩
  · exact Or.inl h
  right
  obtain ⟨f0, hf0, hp0, r0, hr0, hm0⟩ := hr
  obtain ⟨z0, hz0⟩ := measure_of_defined (rel_valued r0 true (plain_true hc hf0 hp0 hr0) _ (valueMeasures_mem hm0))
  obtain ⟨c, z, hcy', hz, _⟩ := measure_owned w hnode hk hd hz0
  have hnT := rd.quiet.adds.nodes n hn
  have htyn : st.tyOf y = some n.ty := tyOf_of_node? hnode
  have htyT : T.tyOf n.name = some n.ty := tyOf_of_mem rd.wf.nodup hnT
  have hcT : contentIn (evalAll σ v T) n.name = some (.owned c) := by
    rw [content_sub v w.wellFormed rd.wf.wellFormed rd.quiet.adds.nodes n hn, hname]
    exact hcy'
  have htc := ht (y, m) (PlainlyRead.mono rd.quiet ⟨f0, hf0, hp0, r0, hr0, hm0⟩) n hnT hname c hcT
  obtain ⟨z', hz', hrange⟩ := hl.measure_present n.ty m c htc hhas
  rw [hz] at hz'
  cases hz'
  rw [hcy] at hty h
  rw [htyn] at hty
  cases hty
  have hmade := sp.made n.ty (by rw [hcy]; exact htyn)
  rw [← hname] at h
  have hck : contentIn (evalAll σ v T) k = some (.owned (.int 64 false z)) := by
    rcases scalarBase_cases st y m with he | ⟨x, ty, mem, _, _⟩
    · rw [he, ← hname] at hmade
      exact measureNode_content rd.wf hmade htyT hcT hz hrange
    · have mem' := rd.quiet.adds.nodes _ mem
      have cy : contentIn (evalAll σ v T) y = some (.owned c) := hname ▸ hcT
      obtain ⟨_, _, _, _, eq, _, hu, ht', hz', hb⟩ :=
        checkedMeasure_agrees rd.wf.wellFormed (v := v) mem' cy
      cases eq
      rw [hname] at htyT
      have same : n.ty = ty := Option.some.inj (htyT.symm.trans (tyOf_of_mem rd.wf.nodup mem'))
      subst ty
      rw [hz] at hz'
      cases hz'
      exact measureNode_content rd.wf hmade ht' (contentValue_some hu) hb hrange
  rcases h with type | ⟨rel, mem, stated, source⟩
  · exact typeFact_true hl rd.wf.wellFormed a hmade rfl (by rw [hck]; rfl) type
  exact relFact_true stated (by rw [source]; decide) (by rw [source]; decide)
    (hl.measures _ m _ (.name k) _ c z (evalVal_node rd.wf.wellFormed hnT hk hcT a.entry a.store a.history) hz
      (evalVal_node rd.wf.wellFormed hmade rfl hck a.entry a.store a.history) htc
      (evalVal_node_measure rd.wf.wellFormed hnT hk hcT a.entry a.store a.history) rel mem)

theorem measuresRead_more (hl : StateLaws σ) : ∀ (n : Nat) (todo : List (String × String)) (st : State σ), WF st →
    (∀ p ∈ todo, PlainlyRead st p) → ReadMore st (st.measuresRead n todo)
  | 0, _, _, w, _ => ReadMore.refl w
  | _ + 1, [], _, w, _ => ReadMore.refl w
  | n + 1, (y, m) :: todo, st, w, h => by
    unfold State.measuresRead
    have hrest : ∀ p ∈ todo, PlainlyRead st p := fun p hp => h p (List.mem_cons_of_mem _ hp)
    split
    · next hm =>
      rw [Bool.and_eq_true] at hm
      have h1 := measureRead_more hl w (h (y, m) List.mem_cons_self) hm.1
      refine h1.trans (measuresRead_more hl n _ _ h1.wf fun p hp => ?_)
      rcases List.mem_append.1 hp with hp | hp
      · exact (hrest p hp).mono h1.quiet
      · obtain ⟨f, hf, h2⟩ := plainMeasures_mem hp
        exact ⟨f, List.mem_of_mem_drop hf, h2⟩
    · exact measuresRead_more hl n todo st w hrest

/-! ## A relation stated of the measures' values -/

section Restated

variable {τ : RelSetting} {f : RelFrame τ} {φ : String → String → Option String}

/-- Each name `φ` gives a measure has the measure's value, where the measure
has one. -/
def Names (f : RelFrame τ) (φ : String → String → Option String) : Prop :=
  ∀ y m k u, φ y m = some k → evalVal τ f (.measure (.name y) m) = some u → evalVal τ f (.name k) = some u

theorem nameMeasures_val (hφ : Names f φ) : ∀ (t : Term) (u : Val), evalVal τ f t = some u →
    evalVal τ f (t.nameMeasures φ) = some u
  | .measure t m, u, h => by
    cases t with
    | name y =>
      unfold Term.nameMeasures
      split
      · next k hk => exact hφ y m k u hk h
      · exact h
    | _ => exact h
  | .add a b, u, h => by
    simp only [evalVal] at h
    split at h
    · next x y hx hy =>
      obtain ⟨p, hp, hx⟩ := rel_bind_some hx
      obtain ⟨q, hq, hy⟩ := rel_bind_some hy
      simp only [Term.nameMeasures, evalVal, nameMeasures_val hφ a p hp, nameMeasures_val hφ b q hq, Option.bind_some,
        hx, hy]
      exact h
    · cases h
  | .sub a b, u, h => by
    simp only [evalVal] at h
    split at h
    · next x y hx hy =>
      obtain ⟨p, hp, hx⟩ := rel_bind_some hx
      obtain ⟨q, hq, hy⟩ := rel_bind_some hy
      simp only [Term.nameMeasures, evalVal, nameMeasures_val hφ a p hp, nameMeasures_val hφ b q hq, Option.bind_some,
        hx, hy]
      exact h
    · cases h
  | .mul a b, u, h => by
    simp only [evalVal] at h
    split at h
    · next x y hx hy =>
      obtain ⟨p, hp, hx⟩ := rel_bind_some hx
      obtain ⟨q, hq, hy⟩ := rel_bind_some hy
      simp only [Term.nameMeasures, evalVal, nameMeasures_val hφ a p hp, nameMeasures_val hφ b q hq, Option.bind_some,
        hx, hy]
      exact h
    · cases h
  | .lit .., _, h => h
  | .flt .., _, h => h
  | .name _, _, h => h
  | .entry _, _, h => h
  | .field .., _, h => h
  | .payload .., _, h => h
  | .deref _, _, h => h
  | .index .., _, h => h
  | .row .., _, h => h

theorem nameMeasures_rel (hφ : Names f φ) : ∀ (r : Rel) (b : Bool), evalRel τ f r = some b →
    evalRel τ f (r.nameMeasures φ) = some b
  | .truth1 .bnot a, b, h => by
    simp only [evalRel] at h
    obtain ⟨p, hp, he⟩ := rel_map_some h
    simp only [Rel.nameMeasures, evalRel, nameMeasures_rel hφ a p hp, Option.map_some, he]
  | .truth1 .band _, _, h => by simp only [evalRel] at h; cases h
  | .truth1 .bor _, _, h => by simp only [evalRel] at h; cases h
  | .truth1 .bxor _, _, h => by simp only [evalRel] at h; cases h
  | .truth2 .band a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 =>
      simp only [Rel.nameMeasures, evalRel, nameMeasures_rel hφ a _ h1, nameMeasures_rel hφ c _ h2]
      exact h
    · cases h
  | .truth2 .bor a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 =>
      simp only [Rel.nameMeasures, evalRel, nameMeasures_rel hφ a _ h1, nameMeasures_rel hφ c _ h2]
      exact h
    · cases h
  | .truth2 .bxor a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 =>
      simp only [Rel.nameMeasures, evalRel, nameMeasures_rel hφ a _ h1, nameMeasures_rel hφ c _ h2]
      exact h
    · cases h
  | .truth2 .bnot _ _, _, h => by simp only [evalRel] at h; cases h
  | .cmp op a c, b, h => by
    simp only [evalRel] at h
    split at h
    · next h1 h2 =>
      simp only [Rel.nameMeasures, evalRel, nameMeasures_val hφ a _ h1, nameMeasures_val hφ c _ h2]
      exact h
    · next h1 h2 =>
      simp only [Rel.nameMeasures, evalRel, nameMeasures_val hφ a _ h1, nameMeasures_val hφ c _ h2]
      exact h
    · cases h
  | .defined .., _, h => h
  | .isV .., _, h => h
  | .paired .., _, h => h
  | .unchanged _, _, h => h
  | .bare _, _, h => h

/-- A name `φ` gives. -/
def Given (φ : String → String → Option String) (s : Term) : Prop := ∃ y m k, φ y m = some k ∧ s = .name k

theorem nameMeasures_termReads : ∀ (t : Term), ∀ s ∈ (t.nameMeasures φ).reads, s ∈ t.reads ∨ Given φ s
  | .measure t m, s, h => by
    cases t with
    | name y =>
      unfold Term.nameMeasures at h
      split at h
      · next k hk =>
        have hs : s = .name k := by simpa [Term.reads, Term.norm, Term.normAt, Term.formedReads] using h
        exact Or.inr ⟨y, m, k, hk, hs⟩
      · exact Or.inl h
    | _ => exact Or.inl h
  | .add a b, s, h => by
    have h' : s ∈ (a.nameMeasures φ).reads ++ (b.nameMeasures φ).reads := h
    rcases List.mem_append.1 h' with h' | h'
    · exact (nameMeasures_termReads a s h').imp (fun h => List.mem_append_left b.reads h) id
    · exact (nameMeasures_termReads b s h').imp (fun h => List.mem_append_right a.reads h) id
  | .sub a b, s, h => by
    have h' : s ∈ (a.nameMeasures φ).reads ++ (b.nameMeasures φ).reads := h
    rcases List.mem_append.1 h' with h' | h'
    · exact (nameMeasures_termReads a s h').imp (fun h => List.mem_append_left b.reads h) id
    · exact (nameMeasures_termReads b s h').imp (fun h => List.mem_append_right a.reads h) id
  | .mul a b, s, h => by
    have h' : s ∈ (a.nameMeasures φ).reads ++ (b.nameMeasures φ).reads := h
    rcases List.mem_append.1 h' with h' | h'
    · exact (nameMeasures_termReads a s h').imp (fun h => List.mem_append_left b.reads h) id
    · exact (nameMeasures_termReads b s h').imp (fun h => List.mem_append_right a.reads h) id
  | .lit .., _, h => Or.inl h
  | .flt .., _, h => Or.inl h
  | .name _, _, h => Or.inl h
  | .entry _, _, h => Or.inl h
  | .field .., _, h => Or.inl h
  | .payload .., _, h => Or.inl h
  | .deref _, _, h => Or.inl h
  | .index .., _, h => Or.inl h
  | .row .., _, h => Or.inl h

theorem nameMeasures_reads : ∀ (r : Rel), ∀ s ∈ (r.nameMeasures φ).reads, s ∈ r.reads ∨ Given φ s
  | .truth1 _ a, s, h => nameMeasures_reads a s h
  | .truth2 _ a b, s, h => by
    have h' : s ∈ (a.nameMeasures φ).reads ++ (b.nameMeasures φ).reads := h
    rcases List.mem_append.1 h' with h' | h'
    · exact (nameMeasures_reads a s h').imp (fun h => List.mem_append_left b.reads h) id
    · exact (nameMeasures_reads b s h').imp (fun h => List.mem_append_right a.reads h) id
  | .cmp _ a b, s, h => by
    have h' : s ∈ (a.nameMeasures φ).reads ++ (b.nameMeasures φ).reads := h
    rcases List.mem_append.1 h' with h' | h'
    · exact (nameMeasures_termReads a s h').imp (fun h => List.mem_append_left b.reads h) id
    · exact (nameMeasures_termReads b s h').imp (fun h => List.mem_append_right a.reads h) id
  | .defined .., _, h => Or.inl h
  | .isV .., _, h => Or.inl h
  | .paired .., _, h => Or.inl h
  | .unchanged _, _, h => Or.inl h
  | .bare _, _, h => Or.inl h

theorem nameMeasures_names {r : Rel} {x : String} (h : x ∈ (r.nameMeasures φ).names) :
    x ∈ r.names ∨ ∃ y m, φ y m = some x := by
  simp only [Rel.names, List.mem_eraseDups, List.mem_filterMap] at h ⊢
  obtain ⟨s, hs, hx⟩ := h
  rcases nameMeasures_reads r s hs with h1 | ⟨y, m, k, hk, rfl⟩
  · exact Or.inl ⟨s, h1, hx⟩
  · cases Option.some.inj (show some k = some x from hx)
    exact Or.inr ⟨y, m, hk⟩

theorem nameMeasures_termStable : ∀ (t : Term), t.stable = true → (t.nameMeasures φ).stable = true
  | .measure t m, h => by
    cases t with
    | name y =>
      unfold Term.nameMeasures
      split
      · rfl
      · exact h
    | _ => exact h
  | .add a b, h => by
    have h' : (a.stable && b.stable) = true := h
    rw [Bool.and_eq_true] at h'
    show ((a.nameMeasures φ).stable && (b.nameMeasures φ).stable) = true
    rw [nameMeasures_termStable a h'.1, nameMeasures_termStable b h'.2]
    rfl
  | .sub a b, h => by
    have h' : (a.stable && b.stable) = true := h
    rw [Bool.and_eq_true] at h'
    show ((a.nameMeasures φ).stable && (b.nameMeasures φ).stable) = true
    rw [nameMeasures_termStable a h'.1, nameMeasures_termStable b h'.2]
    rfl
  | .mul a b, h => by
    have h' : (a.stable && b.stable) = true := h
    rw [Bool.and_eq_true] at h'
    show ((a.nameMeasures φ).stable && (b.nameMeasures φ).stable) = true
    rw [nameMeasures_termStable a h'.1, nameMeasures_termStable b h'.2]
    rfl
  | .lit .., h => h
  | .flt .., h => h
  | .name _, h => h
  | .entry _, h => h
  | .field .., h => h
  | .payload .., h => h
  | .deref _, h => h
  | .index .., h => h
  | .row .., h => h

theorem nameMeasures_stable : ∀ (r : Rel), r.stable = true → (r.nameMeasures φ).stable = true
  | .truth1 _ a, h => nameMeasures_stable a h
  | .truth2 _ a b, h => by
    have h' : (a.stable && b.stable) = true := h
    rw [Bool.and_eq_true] at h'
    show ((a.nameMeasures φ).stable && (b.nameMeasures φ).stable) = true
    rw [nameMeasures_stable a h'.1, nameMeasures_stable b h'.2]
    rfl
  | .cmp _ a b, h => by
    have h' : (a.stable && b.stable) = true := h
    rw [Bool.and_eq_true] at h'
    show ((a.nameMeasures φ).stable && (b.nameMeasures φ).stable) = true
    rw [nameMeasures_termStable a h'.1, nameMeasures_termStable b h'.2]
    rfl
  | .defined .., h => h
  | .isV .., h => h
  | .paired .., h => h
  | .unchanged _, h => h
  | .bare _, h => h

end Restated

/-- What `State.measureValue?` finds. -/
theorem measureValue_node (hl : StateLaws σ) {st : State σ} {y m k : String} (h : st.measureValue? y m = some k) :
    (⟨k, .val (.measure y m), σ.int 64 false⟩ : SNode σ) ∈ st.nodes ∧ st.readPlain k = true := by
  unfold State.measureValue? at h
  obtain ⟨n, hn, hk⟩ := rel_map_some h
  have hmem := List.mem_of_find?_eq_some hn
  have hq := List.find?_some hn
  obtain ⟨nm, kind, ty⟩ := n
  dsimp only at hk hq
  subst hk
  split at hq
  · next x l =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
    cases h1
    cases h2
    cases hl.same_ty _ _ h3
    exact ⟨hmem, h4⟩
  · cases hq

/-- A value the state read on every path has a content. -/
theorem content_of_readPlain {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v) {k : String}
    (h : st.readPlain k = true) (hv : st.isVal k = true) : (contentIn (evalAll σ v st) k).isSome = true := by
  unfold State.readPlain at h
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold Fact.plain at h2
  rw [Bool.and_eq_true] at h2
  refine (hc.2.2.2.2 f hf ?_).2.1 (by simpa using h1) k (by simpa using h3) hv
  rw [List.isEmpty_iff.1 h2.1]
  rfl

/-- The value found for a measure is the measure's. -/
theorem measureValue_names (hl : StateLaws σ) {st s : State σ} (w : WF st) (h : ReadMore st s) {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v) :
    Names (frameOf σ s (evalAll σ v s) a.entry a.store a.history) st.measureValue? := by
  intro y m k u hk hu
  obtain ⟨hm, hp⟩ := measureValue_node hl hk
  have hms := h.quiet.adds.nodes _ hm
  have hsome := content_of_readPlain hc hp (isVal_iff.2 ⟨_, _, node?_of_mem w.nodup hm, rfl⟩)
  have hsome' : (contentIn (evalAll σ v s) k).isSome = true := by
    rw [content_sub v w.wellFormed h.wf.wellFormed h.quiet.adds.nodes _ hm]
    exact hsome
  obtain ⟨c, ty, z, hcy, hty, hz, hck⟩ := measure_content h.wf.wellFormed hms hsome'
  have hval := evalVal_node h.wf.wellFormed hms rfl hck a.entry a.store a.history
  obtain ⟨n, hnode, hnty⟩ := node?_of_tyOf hty
  have hread : evalVal σ.toRelSetting (frameOf σ s (evalAll σ v s) a.entry a.store a.history) (.measure (.name y) m) =
      some (.int z) := by
    have hn1 := hnode
    unfold State.node? at hn1
    have hname : n.name = y := by simpa using List.find?_some hn1
    have hnk : ∃ sv, n.kind = .val sv := by
      cases hkd : n.kind with
      | val sv => exact ⟨sv, rfl⟩
      | ver vk =>
        exfalso
        have hl' := frame_lookup (evalAll σ v s) a.entry a.store a.history h.wf.nodup y
        rw [hnode, Option.bind_some] at hl'
        unfold frameEntry at hl'
        rw [hkd] at hl'
        have hb : List.lookup y (frameOf σ s (evalAll σ v s) a.entry a.store a.history).bound = none := rfl
        have hcn : σ.constant y = none := by
          have := h.wf.noConst n (List.mem_of_find?_eq_some hn1)
          rw [hname] at this
          exact Option.isNone_iff_eq_none.1 this
        rw [rel_evalVal_measure] at hu
        have hr : readAt σ.toRelSetting (frameOf σ s (evalAll σ v s) a.entry a.store a.history) false (.name y) = none := by
          simp only [readAt, hb, hl', constRead, hcn]
        rw [hr] at hu
        cases hu
    obtain ⟨sv, hnk⟩ := hnk
    have hl' := frame_lookup (evalAll σ v s) a.entry a.store a.history h.wf.nodup y
    rw [hnode, Option.bind_some] at hl'
    unfold frameEntry frameHeld at hl'
    rw [hnk, hname, hcy] at hl'
    dsimp only at hl'
    rw [Option.map_some] at hl'
    have hb : List.lookup y (frameOf σ s (evalAll σ v s) a.entry a.store a.history).bound = none := rfl
    have hr : readAt σ.toRelSetting (frameOf σ s (evalAll σ v s) a.entry a.store a.history) false (.name y) =
        some (.held (.binding ([], 0) y) (.owned c), n.ty, false) := by
      simp only [readAt, hb, hl']
    rw [rel_evalVal_measure, hr, hnty]
    show (σ.measure ty m c).map Val.int = _
    rw [hz]
    rfl
  rw [hread] at hu
  cases hu
  exact hval

theorem closureValue_names (hl : StateLaws σ) {st s : State σ} (w : WF st) (h : ReadMore st s) {a : ArrivalAt σ} {v : SValuation}
    (hc : CoversUnder σ st a v) :
    Names (frameOf σ s (evalAll σ v s) a.entry a.store a.history) st.closureValue? := by
  intro y m k u hk hu
  unfold State.closureValue? at hk
  rcases scalarBase_cases st y m with he | ⟨x, t, mem, hd, _⟩
  · rw [he] at hk
    exact measureValue_names hl w h hc y m k u hk hu
  have mem' := h.quiet.adds.nodes _ mem
  obtain ⟨actual, number, cy, ha, rfl⟩ := measure_owned h.wf (node?_of_mem h.wf.nodup mem') rfl hd hu
  obtain ⟨_, _, _, _, eq, _, hv, ht, ha', hb⟩ :=
    checkedMeasure_agrees h.wf.wellFormed (v := v) mem' cy
  cases eq
  change σ.measure t m actual = some number at ha
  rw [ha] at ha'
  cases ha'
  obtain ⟨hm, hp⟩ := measureValue_node hl hk
  have hms := h.quiet.adds.nodes _ hm
  have hsome := content_of_readPlain hc hp (isVal_iff.2 ⟨_, _, node?_of_mem w.nodup hm, rfl⟩)
  have hsome' : (contentIn (evalAll σ v s) k).isSome = true := by
    rw [content_sub v w.wellFormed h.wf.wellFormed h.quiet.adds.nodes _ hm]
    exact hsome
  obtain ⟨c, ty, z, hcy, hty, hz, hck⟩ := measure_content h.wf.wellFormed hms hsome'
  have hval := evalVal_node h.wf.wellFormed hms rfl hck a.entry a.store a.history
  rw [contentValue_some hv] at hcy
  cases hcy
  rw [ht] at hty
  cases hty
  rw [hb] at hz
  cases hz
  exact hval

theorem measuresRestated_more (hl : StateLaws σ) {st : State σ} (w : WF st) : ReadMore st st.measuresRestated := by
  have key : ∀ (l : List Fact), (∀ f ∈ l, f ∈ st.facts) → ∀ s, ReadMore st s → ReadMore st (l.foldl (fun acc f =>
      match f.stated with
      | .rel r =>
        let r' := r.nameMeasures st.closureValue?
        if f.plain && f.source != FactSource.join && decide (r'.valueMeasures.length < r.valueMeasures.length) then
          acc.addFact (f.id ++ ":measured") [] (.rel r') .measure
        else acc
      | _ => acc) s) := by
    intro l
    induction l with
    | nil => exact fun _ s h => h
    | cons f l ih =>
      intro hsub s h
      rw [List.foldl_cons]
      refine ih (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) _ ?_
      have hf := hsub f List.mem_cons_self
      split
      · next r hr =>
        dsimp only
        split
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          have hplain := hcond.1.1
          have hfs := h.quiet.adds.facts f hf
          have hok := h.wf.facts f hfs
          have hstable := hok.stable
          have hreads := hok.reads
          rw [hr] at hstable hreads
          have hadd := addFact_wf h.wf (f.id ++ ":measured") [] (.rel (r.nameMeasures st.closureValue?)) .measure none
            ⟨by
              unfold State.readsValues at hreads ⊢
              rw [List.all_eq_true] at hreads ⊢
              intro x hx
              rcases nameMeasures_names (show x ∈ (r.nameMeasures st.closureValue?).names from hx) with hx | ⟨y, m, hk⟩
              · exact hreads x hx
              · have hm := h.quiet.adds.nodes _ (measureValue_node hl hk).1
                have hv : s.isVal x = true := isVal_iff.2 ⟨_, _, node?_of_mem h.wf.nodup hm, rfl⟩
                rw [hv]
                rfl,
            rfl, rfl, nameMeasures_stable r hstable, rfl⟩
          refine ⟨hadd.2, h.quiet.trans hadd.1.quiet, ?_, fun {a v} hc ht => ?_⟩
          · intro src v ht p hp n hn name c hc
            obtain ⟨x, m⟩ := p
            apply typedOfEarlier h.wf hadd.2 hadd.1.quiet (h.forward src ht) (m := m) _ hn name hc
            obtain ⟨g, hg, gp, t, gt, read⟩ := hp
            rcases addFact_mem _ _ _ _ _ _ hg with old | rfl
            · exact ⟨g, old, gp, t, gt, read⟩
            change Stated.rel (r.nameMeasures st.closureValue?) = .rel t at gt
            cases gt
            rcases nameMeasures_reads r _ (valueMeasures_mem read) with orig | ⟨_, _, _, _, bad⟩
            · exact ⟨f, hfs, hplain, r, hr, List.mem_filterMap.2 ⟨_, orig, rfl⟩⟩
            · cases bad
          have hcs := h.covers hc (ht.down h.wf hadd.2 hadd.1.quiet)
          have htrue := nameMeasures_rel (closureValue_names hl w h hc) r true (plain_true hcs hfs hplain hr)
          exact coversUnder_addFact hcs fun _ => ⟨fun _ => htrue, (fun he => by cases he), rfl⟩
        · exact h
      · exact h
  exact key st.facts (fun _ h => h) st (ReadMore.refl w)

theorem readMeasures_more (hl : StateLaws σ) {st : State σ} (w : WF st) : ReadMore st st.readMeasures := by
  unfold State.readMeasures
  split
  · exact ReadMore.refl w
  · next todo _ =>
    have h1 := measuresRead_more hl (16 * (plainMeasures st.facts).length) (plainMeasures st.facts) st w
      fun p hp => plainMeasures_mem hp
    exact h1.trans (measuresRestated_more hl h1.wf)

end Extend

theorem measuresTypedForward {σ : StateSetting} (hl : StateLaws σ) (src : Extend.MeasureSources σ)
    {st : State σ} {v : SValuation} (hw : st.WellFormed = true) (ht : Extend.MeasuresTyped σ st v) :
    Extend.MeasuresTyped σ st.readMeasures v :=
  (Extend.readMeasures_more hl (Extend.wellFormed_iff.1 hw)).forward src ht


/-- The measures a state's relations read, added as values, leave the state
well formed and extended, and leave each arrival it covers covered under the
same valuation. -/
theorem measuresCover {σ : StateSetting} (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true) :
    st.readMeasures.WellFormed = true ∧ st.Extends st.readMeasures ∧
      ∀ (a : ArrivalAt σ) (v : SValuation), CoversUnder σ st a v → Extend.MeasuresTyped σ st.readMeasures v →
        CoversUnder σ st.readMeasures a v := by
  have h := Extend.readMeasures_more hl (Extend.wellFormed_iff.1 hw)
  exact ⟨h.wf.wellFormed, h.quiet.adds.extends, fun a v hc ht => h.covers hc ht⟩

theorem measuresCoverOfRaw {σ : StateSetting} (hl : StateLaws σ) (src : Extend.MeasureSources σ)
    {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hw : st.WellFormed = true)
    (hc : CoversUnder σ st a v) (ht : Extend.MeasuresTyped σ st v) :
    CoversUnder σ st.readMeasures a v :=
  (measuresCover hl hw).2.2 a v hc (measuresTypedForward hl src hw ht)

end StateProof

/-- The measures a state's relations read, added as values
(`State.readMeasures`), leave the state well formed and extended, and leave
each arrival it covers covered under the same valuation, where each value
measured has its type (`MeasuresTyped`). -/
def MeasuresCover : Prop :=
  ∀ (σ : StateSetting) (st : State σ), StateLaws σ → st.WellFormed = true →
    st.readMeasures.WellFormed = true ∧ st.Extends st.readMeasures ∧
      ∀ (a : ArrivalAt σ) (v : SValuation), CoversUnder σ st a v →
        StateProof.Extend.MeasuresTyped σ st.readMeasures v → CoversUnder σ st.readMeasures a v

theorem measuresCover : MeasuresCover := fun _ _ hl hw => StateProof.measuresCover hl hw

end Kernel
