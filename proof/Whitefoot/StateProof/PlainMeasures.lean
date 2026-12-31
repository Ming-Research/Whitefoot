module

public import Whitefoot.StateProof.Measures
public import Whitefoot.StateProof.Extend.Acts

/-! # Typing the values measured by unconditional facts -/

@[expose] public section


namespace Kernel.StateProof.Extend

open Growing

variable {σ : StateSetting} {s t : State σ} {v w : SValuation}

/-- Only an owned content, when present, needs to be typed. -/
def TypedName (s : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ n ∈ s.nodes, n.name = x → ∀ c,
    contentIn (evalAll σ v s) n.name = some (.owned c) → σ.typed c n.ty = true

/-- A name used as a constant cannot become a node. A name already resolved
to a node still resolves to that node, even if the facts have changed. -/
theorem TypedName.inherited (hs : WF s) (ht : WF t)
    (nodes : ∀ n ∈ s.nodes, n ∈ t.nodes) (kept : KeepsInputs s v w)
    {r : Rel} (reads : s.readsValues (.rel r) = true) {p : String × String}
    (hm : p ∈ r.valueMeasures) (typed : TypedName s v p.1) : TypedName t w p.1 := by
  intro n hn name c hc
  have old : n ∈ s.nodes := by
    have mem : p.1 ∈ r.names := mem_rel_names.mpr ⟨_, valueMeasures_mem hm, rfl⟩
    have valid := List.all_eq_true.mp reads p.1 mem
    rw [Bool.or_eq_true] at valid
    rcases valid with hv | hk
    · obtain ⟨m, _, lookup, _⟩ := isVal_iff.mp hv
      have found := node?_of_mem ht.nodup hn
      rw [name, node?_cases hs.wellFormed ht.wellFormed nodes (.inl (has_of_node? lookup)), lookup] at found
      cases found
      exact (node_of_node? lookup).1
    · have none := Option.isNone_iff_eq_none.mp (ht.noConst n hn)
      rw [name] at none
      rw [Bool.and_eq_true, none] at hk
      cases hk.1
  rw [content_sub w hs.wellFormed ht.wellFormed nodes n old, ← kept n old] at hc
  exact typed n old name c hc

theorem MeasuresTyped.inherited (typed : MeasuresTyped σ s v) (hs : WF s) (ht : WF t)
    (nodes : ∀ n ∈ s.nodes, n ∈ t.nodes) (kept : KeepsInputs s v w)
    {p : String × String} (hp : PlainlyRead s p) : TypedName t w p.1 := by
  obtain ⟨f, hf, plain, r, hr, hm⟩ := hp
  have reads := (hs.facts f hf).reads
  rw [hr] at reads
  exact TypedName.inherited hs ht nodes kept (r := r) reads hm (typed p ⟨f,hf,plain,r,hr,hm⟩)

/-- A new fact can be the first use of an old name. Classify the occurrence
by its relation, independently of whether its node was allocated here. -/
theorem MeasuresTyped.of_facts (typed : MeasuresTyped σ s v) (hs : WF s) (ht : WF t)
    (nodes : ∀ n ∈ s.nodes, n ∈ t.nodes) (kept : KeepsInputs s v w)
    (added : ∀ f ∈ t.facts, f ∉ s.facts → f.plain = true → ∀ r, f.stated = .rel r →
      ∀ p ∈ r.valueMeasures, TypedName t w p.1) :
    MeasuresTyped σ t w := by
  rintro p ⟨f, hf, plain, r, hr, hm⟩
  by_cases old : f ∈ s.facts
  · exact typed.inherited hs ht nodes kept (p := p) ⟨f, old, plain, r, hr, hm⟩
  · exact added f hf old plain r hr p hm

/-- Neither a refused read nor a conditional or routed fact creates a demand. -/
theorem MeasuresTyped.addRead (typed : MeasuresTyped σ s v) (id : String) (cond : Cond)
    (body : Stated) (src : FactSource) (route : Option (String × String))
    (fresh : cond = [] → route = none → ∀ r, body = .rel r →
      ∀ p ∈ r.valueMeasures, TypedName s v p.1) :
    MeasuresTyped σ (s.addRead id cond body src route) v := by
  unfold State.addRead
  split
  · unfold State.addFact
    split
    · exact typed
    · rintro p ⟨f, hf, plain, r, hr, hm⟩
      rcases List.mem_append.mp hf with old | new
      · exact typed p ⟨f, old, plain, r, hr, hm⟩
      · obtain rfl := List.mem_singleton.mp new
        unfold Fact.plain at plain
        rw [Bool.and_eq_true] at plain
        obtain ⟨hc, hroute⟩ := plain
        exact fresh (List.isEmpty_iff.mp hc) (Option.isNone_iff_eq_none.mp hroute) r hr p hm
  · exact typed

end Kernel.StateProof.Extend
