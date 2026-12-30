import Whitefoot.ContractMeasures
import Whitefoot.StateProof.CheckedReads

/-!
# The private operands of a contract measure

The map still gives the whole actual argument. A nonempty suffix is read
from a private snapshot of that argument. The checked value has the type
of the part, and is available only for the corresponding occurrence.
-/

namespace Kernel.StateProof

open Growing

variable {σ : StateSetting}

theorem privateNode_spec (laws : StateLaws σ) (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty)
    (fresh : NameFree st (st.unused hint)) :
    let (s, y) := st.privateNode hint kind ty
    Grow st s ∧ s.facts = st.facts ∧ (⟨y, kind, ty⟩ : SNode σ) ∈ s.nodes := by
  change Grow st (st.privateNode hint kind ty).1 ∧ (st.privateNode hint kind ty).1.facts = st.facts ∧
    (⟨(st.privateNode hint kind ty).2, kind, ty⟩ : SNode σ) ∈ (st.privateNode hint kind ty).1.nodes
  unfold State.privateNode
  split
  · next n h =>
    have mem := List.mem_of_find?_eq_some h
    have same := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    refine ⟨Grow.refl st, rfl, ?_⟩
    rw [laws.same_ty _ _ same.2, ← same.1]
    exact mem
  · exact ⟨grow_addNode fresh _ _, addNode_facts _ _ _ _,
      addNode_mem (unused_apart st hint []).2.1 (Grow.refl _)⟩

/-- The operand is either the original observation or a read of a value
version of it. Reusing a node and allocating it give the same evidence. -/
def ActualPart (s : State σ) (actual x : String) (base ty : σ.Ty) (path : SPath) : Prop :=
  (path = [] ∧ x = actual) ∨ ∃ ver,
    (⟨ver, .ver (.value actual), base⟩ : SNode σ) ∈ s.nodes ∧
    (⟨x, .val (.read ver path), ty⟩ : SNode σ) ∈ s.nodes

theorem ActualPart.grow {s t : State σ} {actual x : String} {base ty : σ.Ty} {path : SPath}
    (part : ActualPart s actual x base ty path) (g : Grow s t) : ActualPart t actual x base ty path := by
  rcases part with p | ⟨ver, hv, hx⟩
  · exact .inl p
  · exact .inr ⟨ver, g.mem _ hv, g.mem _ hx⟩

theorem ActualPart.content (laws : StateLaws σ) {s : State σ} (well : s.WellFormed = true)
    {v : SValuation} {actual x : String} {base ty : σ.Ty} {path : SPath}
    (part : ActualPart s actual x base ty path) {W u : Owned} {q : Path}
    (held : contentValue (evalAll σ v s) actual = some W) (typed : σ.typed W base = true)
    (walk : walkPath σ (contentIndex (evalAll σ v s)) W base path = some (q, ty))
    (got : W.at? q = some u) :
    contentValue (evalAll σ v s) x = some u ∧ σ.typed u ty = true := by
  have fits := laws.parts _ _ _ _ _ _ _ typed walk got
  refine ⟨?_, fits⟩
  rcases part with ⟨rfl, rfl⟩ | ⟨ver, hv, hx⟩
  · simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    rw [← walk.1, Owned.at?] at got
    exact held.trans got
  · have stored : contentIn (evalAll σ v s) ver = some (.owned W) :=
      (node_content well v hv).trans (contentValue_some held)
    have read := readContent_of (contentValue_of stored) (tyOf_of_mem (wf_parts well).1 hv) walk got
    exact contentValue_of (holds1_of_node well hx rfl read (inTypeRange_of_typed laws fits)).content

theorem checkedBase_spec (laws : StateLaws σ) {st s : State σ} {versions : String → Option String}
    {ref actual m k : String} {suffix : SPath}
    (made : st.checkedBase versions ref actual suffix m = some (s, k)) :
    Grow st s ∧ s.facts = st.facts ∧ ∃ base ty sv x y,
      st.measureSource versions ref suffix m = some (ty, sv) ∧ st.tyOf actual = some base ∧
      pathTy σ base (suffix.canonical st.canon) = some ty ∧
      ActualPart s actual x base ty (suffix.canonical st.canon) ∧
      (⟨y, .val sv, ty⟩ : SNode σ) ∈ s.nodes ∧
      (⟨k, .val (.checkedMeasure x y m), ty⟩ : SNode σ) ∈ s.nodes := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, source, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨base, actualTy, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨part, pathTy', made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, same, result⟩ := Option.bind_eq_some_iff.1 made
  have eq := laws.same_ty _ _ (of_guard_some same)
  subst part
  let path := suffix.canonical st.canon
  let obs := if path.isEmpty then (st, actual) else
    let (u, ver) := st.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have observed : Grow st obs.1 ∧ obs.1.facts = st.facts ∧ ActualPart obs.1 actual obs.2 base ty path := by
    unfold obs
    split
    · next empty => exact ⟨Grow.refl _, rfl, .inl ⟨List.isEmpty_iff.1 empty, rfl⟩⟩
    · let snap := st.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
      obtain ⟨g, facts, hv⟩ := privateNode_spec laws st _ (.ver (.value actual)) base
        (nameFree_prefix st "snapshot of " actual (by decide))
      obtain ⟨h, more, hx⟩ := privateNode_spec laws snap.1 _ (.val (.read snap.2 path)) ty
        (nameFree_prefix snap.1 "part of " actual (by decide))
      exact ⟨g.trans h, more.trans facts, .inr ⟨snap.2, h.mem _ hv, hx⟩⟩
  let sel := obs.1.privateOperand ("selected for " ++ actual) sv ty
  obtain ⟨g, facts, hy⟩ := privateNode_spec laws obs.1 _ (.val sv) ty
    (nameFree_prefix obs.1 "selected for " actual (by decide))
  let out := sel.1.privateOperand ("checked " ++ m ++ " of " ++ actual) (.checkedMeasure obs.2 sel.2 m) ty
  have fresh : NameFree sel.1 (sel.1.unused ("checked " ++ m ++ " of " ++ actual)) := by
    rw [String.append_assoc, String.append_assoc]
    exact nameFree_prefix _ "checked " _ (by decide)
  obtain ⟨h, more, hk⟩ := privateNode_spec laws sel.1 _ (.val (.checkedMeasure obs.2 sel.2 m)) ty fresh
  have output : out = (s, k) := Option.some.inj result
  rw [← (Prod.mk.inj (show (out.1, out.2) = (s, k) from output)).1,
    ← (Prod.mk.inj (show (out.1, out.2) = (s, k) from output)).2]
  exact ⟨observed.1.trans (g.trans h), more.trans (facts.trans observed.2.1),
    base, ty, sv, obs.2, sel.2, source, actualTy, pathTy', observed.2.2.grow (g.trans h), h.mem _ hy, hk⟩

/-- An operand built over earlier names reads the same content after the
other private nodes of this and subsequent occurrences have been added. -/
theorem privateContent_grow {st s : State σ} (v : SValuation) (well : st.WellFormed = true)
    (later : s.WellFormed = true) (grow : Grow st s) (n : SNode σ)
    (older : ∀ y ∈ n.reads, st.has y = true) :
    nodeContent σ v (evalAll σ v s) s.tyOf n = nodeContent σ v (evalAll σ v st) st.tyOf n := by
  refine nodeContent_congr v n (fun y hy => ?_) (fun y hy => grow.tyOf later (older y hy))
  obtain ⟨p, mem, rfl⟩ := node_of_has (older y hy)
  exact content_sub v well later grow.mem p mem

/-- Once the version read has been justified at its moment, the private
nodes preserve the actual field, including its type, in any extension
with the given observation and walk. -/
theorem checkedBase_keeps (laws : StateLaws σ) {st s t : State σ} {versions : String → Option String}
    {ref actual m k : String} {suffix : SPath} {v : SValuation} {W u : Owned} {q : Path}
    {base ty : σ.Ty} (made : st.checkedBase versions ref actual suffix m = some (s, k))
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    (typeOf : st.tyOf actual = some base) (absent : defaultHeld σ ty = none)
    (actualValue : contentValue (evalAll σ v t) actual = some W) (typed : σ.typed W base = true)
    (walk : walkPath σ (contentIndex (evalAll σ v t)) W base (suffix.canonical st.canon) = some (q, ty))
    (part : W.at? q = some u)
    (selected : ∀ sv, st.measureSource versions ref suffix m = some (ty, sv) →
      ∀ n : SNode σ, n.kind = .val sv → n.ty = ty →
        (∀ y ∈ n.reads, st.has y = true) ∧
        ∀ z, σ.measure ty m u = some z →
          ∃ b, nodeContent σ v (evalAll σ v st) st.tyOf n = some (.owned b) ∧ σ.measure ty m b = some z) :
    Holds1 t v k u ty ∧ σ.typed u ty = true := by
  obtain ⟨grow, _, base', ty', sv, x, y, source, actualTy, path, obs, operand, checked⟩ :=
    checkedBase_spec laws made
  have sameBase := Option.some.inj (actualTy.symm.trans typeOf)
  subst base'
  have samePart := Option.some.inj (path.symm.trans (Writes.walk_type walk))
  subst ty'
  have declared : σ.hasMeasure ty m = true := by
    unfold State.measureSource at source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, guardOk, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨⟨_, _⟩, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    rw [← (Prod.mk.inj (Option.some.inj source)).1]
    exact of_guard_some guardOk
  obtain ⟨got, fits⟩ := (obs.grow more).content laws later actualValue typed walk part
  obtain ⟨z, value, _⟩ := laws.measure_present ty m u fits declared
  obtain ⟨older, numbers⟩ := selected sv source ⟨y, .val sv, ty⟩ rfl rfl
  obtain ⟨b, content, same⟩ := numbers z value
  have held := (privateContent_grow v well later (grow.trans more) _ older).trans content
  exact ⟨⟨⟨_, more.mem _ checked, rfl, rfl, _, rfl⟩,
    checked_part_keeps laws later (more.mem _ checked) (more.mem _ operand) absent got fits value held same⟩, fits⟩

end Kernel.StateProof

namespace Kernel.ContractMeasures

variable {τ : RelSetting} {f : RelFrame τ} {bs : List Binding}

/-- The occurrence check includes undefined reads, so it can be used in
either direction for a goal or a hypothesis. -/
def Agrees (f : RelFrame τ) (bs : List Binding) : Prop :=
  ∀ b ∈ bs, evalVal τ f (.measure (.name b.checked) b.label) =
    evalVal τ f (.measure b.base b.label)

theorem number_agrees (ok : Agrees f bs) : ∀ t, evalVal τ f (number bs t) = evalVal τ f t
  | .measure t m => by
    rw [number, lookup]
    cases found : bs.find? (fun b => b.label == m && b.base.beq t) with
    | none => rfl
    | some b =>
      have matches' := List.find?_some found
      obtain ⟨label, term⟩ := Bool.and_eq_true_iff.1 matches'
      have eq := rel_term_beq_eq b.base t term
      have same := ok b (List.mem_of_find?_eq_some found)
      rw [eq, eq_of_beq label] at same
      exact same
  | .add a b => by simp only [number, evalVal, number_agrees ok a, number_agrees ok b]
  | .sub a b => by simp only [number, evalVal, number_agrees ok a, number_agrees ok b]
  | .mul a b => by simp only [number, evalVal, number_agrees ok a, number_agrees ok b]
  | .lit .. => rfl
  | .flt .. => rfl
  | .name .. => rfl
  | .entry .. => rfl
  | .field .. => rfl
  | .payload .. => rfl
  | .index .. => rfl
  | .deref .. => rfl
  | .row .. => rfl

theorem relation_agrees (ok : Agrees f bs) :
    ∀ r, evalRel τ f (relation bs r) = evalRel τ f r
  | .truth1 k a => by cases k <;> simp [relation, evalRel, relation_agrees ok a]
  | .truth2 k a b => by cases k <;> simp [relation, evalRel, relation_agrees ok a, relation_agrees ok b]
  | .cmp k a b => by simp only [relation, evalRel, number_agrees ok]
  | .paired a b => by simp only [relation, evalRel, number_agrees ok]
  | .defined .. => rfl
  | .isV .. => rfl
  | .unchanged .. => rfl
  | .bare .. => rfl

end Kernel.ContractMeasures
