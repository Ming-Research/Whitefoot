import Whitefoot.ObligationProblem.CursorSteps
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
      Grow (st.privateOperand ("selected for " ++ actual) sv ty).1 s ∧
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
  let sel := st.privateOperand ("selected for " ++ actual) sv ty
  obtain ⟨g, facts, hy⟩ := privateNode_spec laws st _ (.val sv) ty
    (nameFree_prefix st "selected for " actual (by decide))
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have observed : Grow sel.1 obs.1 ∧ obs.1.facts = sel.1.facts ∧ ActualPart obs.1 actual obs.2 base ty path := by
    unfold obs
    split
    · next empty => exact ⟨Grow.refl _, rfl, .inl ⟨List.isEmpty_iff.1 empty, rfl⟩⟩
    · let snap := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
      obtain ⟨g, facts, hv⟩ := privateNode_spec laws sel.1 _ (.ver (.value actual)) base
        (nameFree_prefix sel.1 "snapshot of " actual (by decide))
      obtain ⟨h, more, hx⟩ := privateNode_spec laws snap.1 _ (.val (.read snap.2 path)) ty
        (nameFree_prefix snap.1 "part of " actual (by decide))
      exact ⟨g.trans h, more.trans facts, .inr ⟨snap.2, h.mem _ hv, hx⟩⟩
  let out := obs.1.privateOperand ("checked " ++ m ++ " of " ++ actual) (.checkedMeasure obs.2 sel.2 m) ty
  have fresh : NameFree obs.1 (obs.1.unused ("checked " ++ m ++ " of " ++ actual)) := by
    rw [String.append_assoc, String.append_assoc]
    exact nameFree_prefix _ "checked " _ (by decide)
  obtain ⟨h, more, hk⟩ := privateNode_spec laws obs.1 _ (.val (.checkedMeasure obs.2 sel.2 m)) ty fresh
  have output : out = (s, k) := Option.some.inj result
  rw [← (Prod.mk.inj (show (out.1, out.2) = (s, k) from output)).1,
    ← (Prod.mk.inj (show (out.1, out.2) = (s, k) from output)).2]
  exact ⟨g.trans (observed.1.trans h), more.trans (observed.2.1.trans facts),
    base, ty, sv, obs.2, sel.2, source, actualTy, pathTy', observed.2.2.grow h,
    observed.1.trans h, (observed.1.trans h).mem _ hy, hk⟩

/-- The selected operand is allocated first. Even when it reuses an old
node, all of its dependencies belong to the state before this occurrence. -/
theorem privateOperand_older {st t : State σ} {hint : String} {sv : SVal} {ty : σ.Ty}
    (later : t.WellFormed = true) (grow : Grow (st.privateOperand hint sv ty).1 t)
    (n : SNode σ) (kind : n.kind = .val sv) : ∀ y ∈ n.reads, st.has y = true := by
  obtain ⟨pre, eq⟩ := grow.nodes
  have ordered := (wf_parts later).2.1
  rw [eq] at ordered
  have prior := readsOlder_suffix pre ordered
  unfold State.privateOperand State.privateNode at prior
  intro y hy
  unfold SNode.reads at hy
  rw [kind] at hy
  split at prior
  · next old found =>
    have mem := List.mem_of_find?_eq_some found
    have same := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    have read : y ∈ old.reads := by
      unfold SNode.reads
      rw [same.1]
      exact hy
    obtain ⟨_, hm, rfl⟩ := readsOlder_mem st.nodes prior old mem y read
    exact has_of_mem hm
  · have fresh : st.has (st.unused hint) = false := (unused_apart st hint []).2.1
    unfold State.addNode at prior
    rw [fresh, if_neg Bool.false_ne_true] at prior
    have read : y ∈ (⟨st.unused hint, .val sv, ty⟩ : SNode σ).reads := hy
    obtain ⟨_, hm, rfl⟩ := (readsOlder_cons prior).1 y read
    exact has_of_mem hm

/-- An operand built over earlier names reads the same content after the
other private nodes of this and subsequent occurrences have been added. -/
theorem privateContent_grow {st s : State σ} (v : SValuation) (well : st.WellFormed = true)
    (later : s.WellFormed = true) (grow : Grow st s) (n : SNode σ)
    (older : ∀ y ∈ n.reads, st.has y = true) :
    nodeContent σ v (evalAll σ v s) s.tyOf n = nodeContent σ v (evalAll σ v st) st.tyOf n := by
  refine nodeContent_congr v n (fun y hy => ?_) (fun y hy => grow.tyOf later (older y hy))
  obtain ⟨p, mem, rfl⟩ := node_of_has (older y hy)
  exact content_sub v well later grow.mem p mem

theorem measureSource_declared {st : State σ} {versions : String → Option String}
    {ref m : String} {suffix : SPath} {ty : σ.Ty} {sv : SVal}
    (source : st.measureSource versions ref suffix m = some (ty, sv)) :
    σ.hasMeasure ty m = true := by
    unfold State.measureSource at source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, guardOk, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨⟨_, _⟩, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
    rw [← (Prod.mk.inj (Option.some.inj source)).1]
    exact of_guard_some guardOk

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
        ∀ z, σ.measure ty m u = some z →
          ∃ b, nodeContent σ v (evalAll σ v st) st.tyOf n = some (.owned b) ∧ σ.measure ty m b = some z) :
    Holds1 t v k u ty ∧ σ.typed u ty = true := by
  obtain ⟨grow, _, base', ty', sv, x, y, source, actualTy, path, obs, prior, operand, checked⟩ :=
    checkedBase_spec laws made
  have sameBase := Option.some.inj (actualTy.symm.trans typeOf)
  subst base'
  have samePart := Option.some.inj (path.symm.trans (Writes.walk_type walk))
  subst ty'
  have declared := measureSource_declared source
  obtain ⟨got, fits⟩ := (obs.grow more).content laws later actualValue typed walk part
  obtain ⟨z, value, _⟩ := laws.measure_present ty m u fits declared
  have older := privateOperand_older later (prior.trans more) ⟨y, .val sv, ty⟩ rfl
  have numbers := selected sv source ⟨y, .val sv, ty⟩ rfl rfl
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

theorem stated_holds (ok : Agrees f bs) (body : Stated) :
    Holds τ f (stated bs body) ↔ Holds τ f body := by
  cases body with
  | rel r => simp only [stated, Holds, relation_agrees ok]
  | range _ => rfl

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {m : ReadMap} {entry : String → Option String}

/-- Recover the precise input, time and normalized path of a successful
occurrence. In particular, the version map belongs to this step, even if
later occurrences extend the state again. -/
theorem prepareOne_spec {st s : State σ} {u : ReadUse} {b : Binding}
    (made : prepareOne st m entry u = some (s, b)) :
    ∃ moment ref actual path ty,
      u.selection = some moment ∧ m.length u.root = none ∧
      (∃ input, inputKey st actual = some input ∧
        (⟨input, u.root, moment⟩ : ReadInput) ∈ m.inputs) ∧
      m.name u.root = some ref ∧ u.mapped m = some actual ∧
      Term.toValues m [] u.term = .measure b.base b.label ∧
      (u.scope.any fun d => u.term.names.contains d.var) = false ∧
      pathFrom actual b.base = some path ∧ path.subscripts.all st.isVal = true ∧
      mappedIndices m path = true ∧
      ((st.tyOf actual).bind fun base => pathTy σ base (path.canonical st.canon)) = some ty ∧
      defaultHeld σ ty = none ∧
      st.checkedBase (if moment then entry else st.rootVer) ref actual path b.label =
        some (s, b.checked) := by
  unfold prepareOne at made
  obtain ⟨moment, time, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, len, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨ref, name, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨actual, mapped, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨input, key, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, valid, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨⟨n, x, a⟩, mem, same⟩ := List.any_eq_true.1 (of_guard_some valid)
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨⟨hx, ha⟩, hn⟩ := same
  subst x
  subst a
  subst n
  split at made
  · next base label term =>
    obtain ⟨_, free, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨path, found, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, indices, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, positions, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨ty, typed, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, absent, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨⟨t, k⟩, checked, made⟩ := Option.bind_eq_some_iff.1 made
    cases Option.some.inj made
    exact ⟨moment, ref, actual, path, ty, time, Option.isNone_iff_eq_none.1 (of_guard_some len),
      ⟨input, key, mem⟩, name, mapped, term, (Bool.not_eq_true' _).mp (of_guard_some free),
      found, of_guard_some indices, of_guard_some positions, typed, Option.isNone_iff_eq_none.1 (of_guard_some absent), checked⟩
  · contradiction

private theorem private_carried (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty) :
    (st.privateNode hint kind ty).1.carried = st.carried := by
  unfold State.privateNode
  split
  · rfl
  · exact Extend.addNode_carried _ _ _ _

private theorem checked_carried {st s : State σ} {ref actual label k : String} {suffix : SPath}
    (made : st.checkedBase entry ref actual suffix label = some (s, k)) :
    s.carried = st.carried := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨base, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.1 made
  let path := suffix.canonical st.canon
  let sel := st.privateOperand ("selected for " ++ actual) sv ty
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have eq : obs.1.privateOperand ("checked " ++ label ++ " of " ++ actual)
      (.checkedMeasure obs.2 sel.2 label) ty = (s, k) := Option.some.inj result
  have middle : obs.1.carried = sel.1.carried := by
    unfold obs
    split
    · rfl
    · simp only [State.privateOperand, private_carried]
  have output := congrArg (fun pair : State σ × String => pair.1.carried) eq
  exact output.symm.trans ((private_carried obs.1 ("checked " ++ label ++ " of " ++ actual)
    (.val (.checkedMeasure obs.2 sel.2 label)) ty).trans
    (middle.trans (private_carried st ("selected for " ++ actual) (.val sv) ty)))

/-- Every binding in the output comes from one particular use and has
both its input and output state embedded in the final state. -/
def Prepared (st : State σ) (m : ReadMap) (entry : String → Option String)
    (uses : List ReadUse) (out : State σ × List Binding) : Prop :=
  Grow st out.1 ∧ out.1.facts = st.facts ∧
    ∀ b ∈ out.2, ∃ u ∈ uses, ∃ before after : State σ,
      Grow st before ∧ prepareOne before m entry u = some (after, b) ∧ Grow after out.1 ∧
      before.carried = st.carried

theorem prepare_spec (laws : StateLaws σ) (st : State σ) (m : ReadMap)
    (entry : String → Option String) (uses : List ReadUse) :
    Prepared st m entry uses (prepare st m entry uses) := by
  suffices go : ∀ todo : List ReadUse, (∀ u ∈ todo, u ∈ uses) →
      ∀ acc : State σ × List Binding, acc.1.carried = st.carried → Prepared st m entry uses acc →
        Prepared st m entry uses (todo.foldl (step m entry) acc) from
    go uses (fun _ h => h) (st, []) rfl ⟨Grow.refl _, rfl, fun _ h => nomatch h⟩
  intro todo
  induction todo with
  | nil => exact fun _ _ _ h => h
  | cons u us ih =>
    intro subset acc carried prior
    rw [List.foldl_cons]
    unfold step
    cases made : prepareOne acc.1 m entry u with
    | none => exact ih (fun x hx => subset x (List.mem_cons_of_mem _ hx)) acc carried prior
    | some pair =>
      obtain ⟨s, b⟩ := pair
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
      obtain ⟨grow, facts, _⟩ := checkedBase_spec laws checked
      apply ih (fun x hx => subset x (List.mem_cons_of_mem _ hx)) (s, b :: acc.2)
        ((checked_carried checked).trans carried)
      refine ⟨prior.1.trans grow, facts.trans prior.2.1, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | old
      · exact ⟨u, subset _ (List.mem_cons_self ..), acc.1, s, prior.1, made, Grow.refl _, carried⟩
      · obtain ⟨v, hv, a, t, ha, source, ht, kept⟩ := prior.2.2 x old
        exact ⟨v, hv, a, t, ha, source, ht.trans grow, kept⟩

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof

variable {σ : StateSetting} {st s : State σ} {v : SValuation}

/-- The private name observes the owned value itself. The root assigned
to it by the frame has no effect on a numerical read. -/
theorem held_number (well : s.WellFormed = true) {y : String} {W : Owned} {ty : σ.Ty}
    (held : Holds1 s v y W ty) (entry now : Store) (hist : σ.History) (label : String) :
    evalVal σ.toRelSetting (frameOf σ s (evalAll σ v s) entry now hist)
      (.measure (.name y) label) = (σ.measure ty label W).map Val.int := by
  obtain ⟨e, lookup, content, typeOf⟩ := holds1_lookup well held entry now hist
  have empty : (frameOf σ s (evalAll σ v s) entry now hist).bound = [] := rfl
  simp only [evalVal, readAt, empty, List.lookup_nil, lookup]
  simp only [content, typeOf, Cursor.measure, Cursor.value?, Option.bind_some]

/-- Discharge a batch one occurrence at a time, in the frame in which
the clause is interpreted. The checked value has the type of the part,
which need not be the type of the original input. -/
theorem Prepared.agrees {m : ReadMap} {versions : String → Option String}
    {uses : List ReadUse} {bs : List Binding} (prepared : Prepared st m versions uses (s, bs))
    (well : s.WellFormed = true) (entry now : Store) (hist : σ.History)
    (occurrence : ∀ u ∈ uses, ∀ before after : State σ, ∀ b,
      Grow st before → prepareOne before m versions u = some (after, b) → Grow after s →
      ∃ W ty, Holds1 s v b.checked W ty ∧
        evalVal σ.toRelSetting (frameOf σ s (evalAll σ v s) entry now hist)
          (.measure b.base b.label) = (σ.measure ty b.label W).map Val.int) :
    Agrees (frameOf σ s (evalAll σ v s) entry now hist) bs := by
  intro b hb
  obtain ⟨u, hu, before, after, prior, made, later, _⟩ := prepared.2.2 b hb
  obtain ⟨W, ty, held, value⟩ := occurrence u hu before after b prior made later
  exact (held_number well held entry now hist b.label).trans value.symm

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof ObligationProblem

variable {σ : StateSetting} {idx : String → Option Int} {w : Owned} {base : σ.Ty}

/-- A successful mapped read reaches the same part as the version walk.
The initial cursor still has its root, subsequent cursors hold parts. -/
def WalkRead (σ : StateSetting) (idx : String → Option Int) (w : Owned) (base : σ.Ty)
    (path : SPath) (r : ReadSoFar σ.toRelSetting) : Prop :=
  Plain r.1 ∧ ∃ q u, walkPath σ idx w base path = some (q, r.2.1) ∧
    w.at? q = some u ∧ r.1.value? = some u

theorem WalkRead.next {path : SPath} {r r' : ReadSoFar σ.toRelSetting} {a : SStep} {o : ObservationStep}
    (prior : WalkRead σ idx w base path r)
    (atStep : Writes.stepAt idx a = some o)
    (read : stepObs σ.toRelSetting o r = some r') :
    WalkRead σ idx w base (path ++ [a]) r' := by
  obtain ⟨c, ty, e⟩ := r
  obtain ⟨d, el, e'⟩ := r'
  obtain ⟨plain, q, u, walk, part, val⟩ := prior
  obtain ⟨x, y, p, hx, hd, hp, hy⟩ := step_some (σ := σ) plain read
  have same : x = u := Option.some.inj (hx.symm.trans val)
  subst x
  subst d
  have last : walkPath σ idx u ty [a] = some (p, el) := by
    rw [DescribeProof.ReferencesSelect.walk_cons, atStep, Option.bind_some, hp, Option.bind_some]
    simp only [hy, walkPath, Option.map_some, List.append_nil]
  refine ⟨.inr ⟨y, rfl⟩, q ++ p, y, FormsProof.walk_join walk part last, ?_, rfl⟩
  rw [rel_at?_append, part, Option.bind_some, hy]

/-- Subscript agreement is required only along the given occurrence. -/
theorem pathFrom_walk {actual : String} {f : RelFrame σ.toRelSetting}
    (root : ∀ r, readAt σ.toRelSetting f false (.name actual) = some r → WalkRead σ idx w base [] r)
    (canon : String → String) :
    ∀ (t : Term) (path : SPath) (r : ReadSoFar σ.toRelSetting),
      pathFrom actual t = some path →
      (∀ i ∈ path.subscripts, ∀ z, (evalVal σ.toRelSetting f (.name i)).bind Val.asInt = some z →
        idx (canon i) = some z) →
      readAt σ.toRelSetting f false t = some r → WalkRead σ idx w base (path.canonical canon) r
  | .name y, path, r, found, _, read => by
    simp only [pathFrom] at found
    split at found
    · next h =>
      cases found
      rw [← eq_of_beq h] at read
      exact root r read
    · contradiction
  | .field t fl, path, r, found, agree, read => by
    rw [pathFrom] at found
    obtain ⟨p, hp, rfl⟩ := rel_map_some found
    rw [readAt] at read
    obtain ⟨a, ha, step⟩ := Option.bind_eq_some_iff.1 read
    have subs : (p ++ [.field fl] : SPath).subscripts = p.subscripts := by
      rw [SPath.subscripts, List.filterMap_append]
      exact List.append_nil _
    rw [subs] at agree
    have prior := pathFrom_walk root canon t p a hp agree ha
    rw [SPath.canonical, List.map_append]
    exact prior.next (a := .field fl) (o := .field fl) rfl step
  | .payload t vn fl, path, r, found, agree, read => by
    rw [pathFrom] at found
    obtain ⟨p, hp, rfl⟩ := rel_map_some found
    rw [readAt] at read
    obtain ⟨a, ha, step⟩ := Option.bind_eq_some_iff.1 read
    have subs : (p ++ [.payload vn fl] : SPath).subscripts = p.subscripts := by
      rw [SPath.subscripts, List.filterMap_append]
      exact List.append_nil _
    rw [subs] at agree
    have prior := pathFrom_walk root canon t p a hp agree ha
    rw [SPath.canonical, List.map_append]
    exact prior.next (a := .payload vn fl) (o := .payload vn fl) rfl step
  | .index t (.name i), path, r, found, agree, read => by
    rw [pathFrom] at found
    obtain ⟨p, hp, rfl⟩ := rel_map_some found
    rw [readAt] at read
    split at read
    · next z hz =>
      obtain ⟨a, ha, step⟩ := Option.bind_eq_some_iff.1 read
      have subs : (p ++ [.index i] : SPath).subscripts = p.subscripts ++ [i] := by
        rw [SPath.subscripts, List.filterMap_append]
        rfl
      rw [subs] at agree
      have prior := pathFrom_walk root canon t p a hp (fun y hy => agree y (List.mem_append_left _ hy)) ha
      have pos := agree i (List.mem_append_right _ List.mem_cons_self) z hz
      rw [SPath.canonical, List.map_append]
      exact prior.next (a := .index (canon i)) (o := .index z) (by simp [Writes.stepAt, pos]) step
    · contradiction
  | .index _ (.lit ..), _, _, h, _, _ => by cases h
  | .index _ (.flt ..), _, _, h, _, _ => by cases h
  | .index _ (.entry ..), _, _, h, _, _ => by cases h
  | .index _ (.field ..), _, _, h, _, _ => by cases h
  | .index _ (.payload ..), _, _, h, _, _ => by cases h
  | .index _ (.deref ..), _, _, h, _, _ => by cases h
  | .index _ (.index ..), _, _, h, _, _ => by cases h
  | .index _ (.measure ..), _, _, h, _, _ => by cases h
  | .index _ (.row ..), _, _, h, _, _ => by cases h
  | .index _ (.add ..), _, _, h, _, _ => by cases h
  | .index _ (.sub ..), _, _, h, _, _ => by cases h
  | .index _ (.mul ..), _, _, h, _, _ => by cases h
  | .lit .., _, _, h, _, _ | .flt .., _, _, h, _, _ | .entry .., _, _, h, _, _
  | .deref .., _, _, h, _, _ | .measure .., _, _, h, _, _ | .add .., _, _, h, _, _
  | .sub .., _, _, h, _, _ | .mul .., _, _, h, _, _ | .row .., _, _, h, _, _ => by cases h

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st s t : State σ} {v : SValuation}

/-- A mapped subscript is read from content. A default inserted into a
frame is insufficient to establish the position on the version path. -/
theorem mapped_position {entry now : Store} {history : σ.History} {i : String} {z : Int}
    (mapped : MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i)
    (pos : (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.name i)).bind Val.asInt = some z) :
    contentIndex (evalAll σ v t) i = some z := by
  obtain ⟨e, lookup, _, content⟩ := mapped
  have empty : (frameOf σ t (evalAll σ v t) entry now history).bound = [] := rfl
  simp only [evalVal, empty, List.lookup_nil, lookup] at pos
  unfold contentIndex contentValue
  rw [content]
  cases h : e.held with
  | owned w => rw [h] at pos; cases w <;> exact pos
  | ref _ _ => rw [h] at pos; cases pos
  | range _ _ _ => rw [h] at pos; cases pos

/-- A defined mapped measure has a concrete walk starting at the actual
observation. This also identifies the type at its end, independently of
the types of any hidden contents in the version. -/
theorem actual_walk {actual label : String} {W : Owned} {base : σ.Ty}
    {entry now : Store} {history : σ.History} {term : Term} {path : SPath}
    (well : t.WellFormed = true) (held : Holds1 t v actual W base)
    (found : pathFrom actual term = some path)
    (positions : ∀ i ∈ path.subscripts,
      MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i)
    (defined : (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure term label)).isSome = true) :
    ∃ q ty u, walkPath σ (contentIndex (evalAll σ v t)) W base path = some (q, ty) ∧
      W.at? q = some u ∧ evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
        (.measure term label) = (σ.measure ty label u).map Val.int := by
  let f := frameOf σ t (evalAll σ v t) entry now history
  have root : ∀ r, readAt σ.toRelSetting f false (.name actual) = some r →
      WalkRead σ (contentIndex (evalAll σ v t)) W base [] r := by
    obtain ⟨e, lookup, value, ty⟩ := holds1_lookup well held entry now history
    have empty : f.bound = [] := rfl
    change f.lookup actual = some e at lookup
    intro r read
    simp only [readAt, empty, List.lookup_nil, lookup, value, ty, Option.some.injEq] at read
    subst r
    exact ⟨.inl ⟨_, _, rfl⟩, [], W, rfl, rfl, rfl⟩
  rw [evalVal] at defined ⊢
  cases h : readAt σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history) false term with
  | none => rw [h] at defined; cases defined
  | some r =>
    obtain ⟨c, ty, flag⟩ := r
    have walk := pathFrom_walk root id term path _ found
      (fun i hi _ hz => mapped_position (positions i hi) hz) h
    rw [canonical_self (f := id) path (fun _ _ => rfl)] at walk
    obtain ⟨plain, q, u, walked, part, val⟩ := walk
    refine ⟨q, ty, u, walked, part, ?_⟩
    change c.value? = some u at val
    change (c.measure σ.toRelSetting ty label).map Val.int = _
    rcases plain with ⟨r, hd, eq⟩ | ⟨b, eq⟩
    · change c = .held r hd at eq
      subst c
      rw [Cursor.measure, val, Option.bind_some]
      intro _ _ impossible
      cases impossible
    · change c = .value b at eq
      subst c
      rw [Cursor.measure, val, Option.bind_some]
      intro _ _ impossible
      cases impossible

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st s t : State σ} {v : SValuation}

/-- The selected reference points to the place from which
the batch took its observation. Extend that path by exactly the steps
of this numerical occurrence, using the version map for its moment. -/
theorem selected_occurrence (laws : StateLaws σ)
    {entry now S : Store} {history : σ.History} {versions : String → Option String}
    {ref actual : String} {b : Binding} {suffix : SPath} {W : Owned} {src base ty : σ.Ty}
    {target : RefTarget} {p q : Place} {whole : Bool}
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    (made : st.checkedBase versions ref actual suffix b.label = some (s, b.checked))
    (found : pathFrom actual b.base = some suffix)
    (indices : suffix.subscripts.all st.isVal = true)
    (positions : ∀ i ∈ suffix.subscripts,
      MappedContent σ t v (frameOf σ t (evalAll σ v t) entry now history) i)
    (typeOf : st.tyOf actual = some base)
    (partType : pathTy σ base (suffix.canonical st.canon) = some ty)
    (absent : defaultHeld σ ty = none)
    (held : Holds1 t v actual W base) (typed : σ.typed W base = true)
    (defined : (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure b.base b.label)).isSome = true)
    (chooses : v.choosesIn st)
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [target])
    (version : ∀ ver, versions target.root = some ver →
      VersionOf st (evalAll σ v st) entry S target.root ver p whole ∧ st.tyOf ver = some src)
    (view : ∀ c, st.projectionOf target.root = some c →
      (st.tyOf c).bind σ.referent = some src)
    (place : v.place target.root = some p)
    (operands : ∀ y ∈ target.path.subscripts ++ target.operands, st.has y = true)
    {ks : List Place}
    (reference : contentIn (evalAll σ v st) (st.canon ref) = some (.ref q ks))
    (refTy : (st.tyOf (st.canon ref)).bind σ.referent = some base)
    (physical : SourceAt (evalAll σ v st) st.tyOf S (st.projectionOf target.root) p src base target (.ref q ks))
    (stored : ownedAt S q = some W) :
    ∃ u, Holds1 t v b.checked u ty ∧ σ.typed u ty = true ∧
      evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
        (.measure b.base b.label) = (σ.measure ty b.label u).map Val.int := by
  obtain ⟨r, ty', u, walk, part, number⟩ := actual_walk later held found positions defined
  have named : ∀ i ∈ suffix.subscripts, st.has i = true :=
    fun i hi => has_of_isVal (List.all_eq_true.1 indices i hi)
  have fixed := canonical_self (f := st.canon) suffix (fun i hi => canon_of_has well (named i hi))
  have canonicalType := partType
  rw [fixed] at partType
  have same := Option.some.inj ((Writes.walk_type walk).symm.trans partType)
  subst ty'
  have grow := (checkedBase_spec laws made).1.trans more
  have stable : ∀ i ∈ suffix.subscripts,
      contentIndex (evalAll σ v t) i = contentIndex (evalAll σ v st) i := by
    intro i hi
    obtain ⟨n, mem, rfl⟩ := node_of_has (named i hi)
    unfold contentIndex contentValue
    rw [content_sub v well later grow.mem n mem]
  have prior := walk
  rw [walkPath_congr W base suffix stable] at prior
  refine ⟨u, ?_⟩
  have kept : Holds1 t v b.checked u ty ∧ σ.typed u ty = true := by
    refine checkedBase_keeps laws (q := r) made well later more typeOf absent (contentValue_of held.content) typed
      (by rw [fixed]; exact walk) part ?_
    intro sv source n kind _ z value
    have selected : selectedPlace σ S (contentIndex (evalAll σ v st)) base (.ref q ks)
        (suffix.canonical st.canon) = some ⟨q.root, q.path ++ r⟩ := by
      rw [fixed]
      exact FormsProof.selected_of_walk stored prior
    have atEnd : ownedAt S ⟨q.root, q.path ++ r⟩ = some u := by
      rw [ownedAt_suffix, stored, Option.bind_some, part]
    by_cases capture : target.capture = .plain
    · rcases physical with ⟨_, ⟨_, path, sameTy⟩, parent, parentHeld, first⟩ |
        ⟨saved, _⟩ | ⟨_, other, _⟩ | ⟨_, _, _, _, element, _⟩
      · exact plain_measure_source laws well chooses one source version capture view parentHeld first
          (by rw [laws.same_ty _ _ sameTy]; exact path) selected atEnd value n kind
      · rw [capture] at saved
        cases saved
      · exact absurd capture other
      · rw [capture] at element
        cases element
    · exact captured_measure_source laws well chooses one source version capture view place operands
        reference refTy physical canonicalType (measureSource_declared source) selected atEnd value n kind
  exact ⟨kept.1, kept.2, number⟩

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {t : State σ} {v : SValuation}

/-- A missing checked operand cannot be replaced by a frame default
or a constant of the same name. -/
theorem checked_absent {k x y m : String} {ty : σ.Ty}
    (well : t.WellFormed = true)
    (node : ⟨k, .val (.checkedMeasure x y m), ty⟩ ∈ t.nodes)
    (absent : defaultHeld σ ty = none)
    (missing : contentIn (evalAll σ v t) k = none)
    (entry now : Store) (history : σ.History) :
    evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure (.name k) m) = none := by
  have noc : σ.constant k = none := Option.isNone_iff_eq_none.1 ((wf_parts well).2.2.1 _ node)
  have empty : (frameOf σ t (evalAll σ v t) entry now history).bound = [] := rfl
  have lookup : (frameOf σ t (evalAll σ v t) entry now history).lookup k = none := by
    rw [frame_lookup _ _ _ _ (wf_parts well).1]
    have found : t.node? k = some ⟨k, .val (.checkedMeasure x y m), ty⟩ :=
      node?_of_mem (wf_parts well).1 node
    simp [found, frameEntry, frameHeld, missing, absent]
  simp only [evalVal, readAt, empty, List.lookup_nil, lookup, constRead, noc]

/-- Work backwards from an actual operand in any later valuation, with
no assumption that the original batch is still supplied. -/
theorem actual_part_walk {actual x : String} {base ty : σ.Ty} {path : SPath} {u : Owned}
    (well : t.WellFormed = true) (part : ActualPart t actual x base ty path)
    (typed : pathTy σ base path = some ty)
    (got : contentValue (evalAll σ v t) x = some u) :
    ∃ W q, contentValue (evalAll σ v t) actual = some W ∧
      walkPath σ (contentIndex (evalAll σ v t)) W base path = some (q, ty) ∧ W.at? q = some u := by
  rcases part with ⟨rfl, rfl⟩ | ⟨ver, hv, hx⟩
  · cases (show some base = some ty from typed)
    exact ⟨u, [], got, rfl, rfl⟩
  · have read : readContent σ (evalAll σ v t) t.tyOf ver path = some (.owned u) :=
      val_content well hx rfl (contentValue_some got)
    obtain ⟨W, q, ty', stored, walk, selected⟩ :=
      readContent_parts (tyOf_of_mem (wf_parts well).1 hv) read
    have equal := Option.some.inj ((Writes.walk_type walk).symm.trans typed)
    subst ty'
    have snap : contentIn (evalAll σ v t) ver = contentIn (evalAll σ v t) actual :=
      node_content well v hv
    unfold contentValue at stored
    rw [snap] at stored
    exact ⟨W, q, stored, walk, selected⟩

/-- A defined numerical occurrence recovers both the actual walk and
the version number. This implication uses no execution witness. -/
theorem checked_later (laws : StateLaws σ) {st s : State σ}
    {versions : String → Option String} {ref actual m k : String} {path : SPath}
    {entry now : Store} {history : σ.History} {base ty : σ.Ty} {result : Val}
    (made : st.checkedBase versions ref actual path m = some (s, k))
    (later : t.WellFormed = true) (more : Grow s t)
    (typeOf : st.tyOf actual = some base) (partType : pathTy σ base (path.canonical st.canon) = some ty)
    (absent : defaultHeld σ ty = none)
    (defined : evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure (.name k) m) = some result) :
    ∃ W q u y sv b z, result = .int z ∧
      contentValue (evalAll σ v t) actual = some W ∧
      walkPath σ (contentIndex (evalAll σ v t)) W base (path.canonical st.canon) = some (q, ty) ∧
      W.at? q = some u ∧ Holds1 t v k u ty ∧ σ.measure ty m u = some z ∧
      st.measureSource versions ref path m = some (ty, sv) ∧
      (⟨y, .val sv, ty⟩ : SNode σ) ∈ t.nodes ∧ contentValue (evalAll σ v t) y = some b ∧
      σ.measure ty m b = some z := by
  obtain ⟨_, _, base', ty', sv, x, y, source, actualTy, pathTy', obs, _, operand, checked⟩ :=
    checkedBase_spec laws made
  have eb := Option.some.inj (actualTy.symm.trans typeOf)
  subst base'
  have et := Option.some.inj (pathTy'.symm.trans partType)
  subst ty'
  have hk := more.mem _ checked
  have hy := more.mem _ operand
  cases content : contentIn (evalAll σ v t) k with
  | none => rw [checked_absent later hk absent content entry now history] at defined; cases defined
  | some h =>
    obtain ⟨u, b, ty', z, rfl, got, sel, decl, number, same⟩ :=
      checkedMeasure_agrees later hk content
    have eq := Option.some.inj (decl.symm.trans (tyOf_of_mem (wf_parts later).1 hy))
    subst ty'
    obtain ⟨W, q, stored, walk, part⟩ := actual_part_walk later (obs.grow more) partType got
    have held : Holds1 t v k u ty := ⟨⟨_, hk, rfl, rfl, _, rfl⟩, content⟩
    rw [held_number later held entry now history m, number, Option.map_some] at defined
    exact ⟨W, q, u, y, sv, b, z, (Option.some.inj defined).symm, stored, walk, part, held,
      number, source, hy, sel, same⟩

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof ObligationProblem

variable {σ : StateSetting} {idx : String → Option Int} {w : Owned} {base : σ.Ty}
  {f : RelFrame σ.toRelSetting}

/-- The rest of a successful walk can be performed on the part at
the current cursor. Keeping the tail arbitrary lets us peel a path
from the root even though the syntax grows at the other end. -/
def ReadsPrefix (σ : StateSetting) (idx : String → Option Int) (w : Owned) (base : σ.Ty)
    (path : SPath) (read : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  ∀ (rest : SPath) (q : Path) (ty : σ.Ty) (u : Owned),
    walkPath σ idx w base (path ++ rest) = some (q, ty) → w.at? q = some u →
    ∃ c t x r, read = some (c, t, false) ∧ Plain c ∧ c.value? = some x ∧
      walkPath σ idx x t rest = some (r, ty) ∧ x.at? r = some u

theorem ReadsPrefix.next {p : SPath} {read out : Option (ReadSoFar σ.toRelSetting)} {a : SStep}
    (prior : ReadsPrefix σ idx w base p read)
    (step : ∀ o, Writes.stepAt idx a = some o → out = read.bind (stepObs σ.toRelSetting o)) :
    ReadsPrefix σ idx w base (p ++ [a]) out := by
  intro rest q ty u walk got
  rw [List.append_assoc, List.singleton_append] at walk
  obtain ⟨c, t, x, r, readAt', plain, value, tail, part⟩ := prior _ _ _ _ walk got
  rw [DescribeProof.ReferencesSelect.walk_cons] at tail
  obtain ⟨⟨pt, el⟩, atPart, tail⟩ := Option.bind_eq_some_iff.1 tail
  obtain ⟨o, atStep, selected⟩ := Option.bind_eq_some_iff.1 atPart
  dsimp only at tail
  cases child : x.at? pt with
  | none =>
    rw [child] at tail
    dsimp only at tail
    split at tail
    · cases tail
      rw [child] at part
      cases part
    · cases tail
  | some y =>
    rw [child] at tail
    obtain ⟨⟨r', ty'⟩, walk', same⟩ := Option.map_eq_some_iff.1 tail
    cases same
    rw [rel_at?_append, child, Option.bind_some] at part
    refine ⟨.value y, el, y, r', ?_, .inr ⟨y, rfl⟩, rfl, walk', part⟩
    rw [step o atStep, readAt', Option.bind_some]
    exact step_back false plain value selected child

theorem pathFrom_read {actual : String}
    (root : ReadsPrefix σ idx w base [] (readAt σ.toRelSetting f false (.name actual))) :
    ∀ (t : Term) (path : SPath), pathFrom actual t = some path →
      (∀ i ∈ path.subscripts, ∀ z, idx i = some z →
        (evalVal σ.toRelSetting f (.name i)).bind Val.asInt = some z) →
      ReadsPrefix σ idx w base path (readAt σ.toRelSetting f false t)
  | .name y, _, found, _ => by
    simp only [pathFrom] at found
    split at found
    · next h =>
      cases found
      rw [← eq_of_beq h]
      exact root
    · contradiction
  | .field t fl, _, found, agree => by
    rw [pathFrom] at found
    obtain ⟨p, hp, rfl⟩ := rel_map_some found
    rw [SPath.subscripts, List.filterMap_append] at agree
    apply (pathFrom_read root t p hp (fun y hy => agree y (List.mem_append_left _ hy))).next
    intro o ho
    cases (show some (ObservationStep.field fl) = some o from ho)
    exact rel_readAt_field _ _ _ _ _
  | .payload t vn fl, _, found, agree => by
    rw [pathFrom] at found
    obtain ⟨p, hp, rfl⟩ := rel_map_some found
    rw [SPath.subscripts, List.filterMap_append] at agree
    apply (pathFrom_read root t p hp (fun y hy => agree y (List.mem_append_left _ hy))).next
    intro o ho
    cases (show some (ObservationStep.payload vn fl) = some o from ho)
    exact rel_readAt_payload _ _ _ _ _ _
  | .index t (.name i), _, found, agree => by
    rw [pathFrom] at found
    obtain ⟨p, hp, rfl⟩ := rel_map_some found
    have subs : (p ++ [.index i] : SPath).subscripts = p.subscripts ++ [i] := by
      rw [SPath.subscripts, List.filterMap_append]
      rfl
    rw [subs] at agree
    apply (pathFrom_read root t p hp (fun y hy => agree y (List.mem_append_left _ hy))).next
    intro o ho
    obtain ⟨z, hz, rfl⟩ := rel_map_some (show (idx i).map ObservationStep.index = some o from ho)
    exact rel_readAt_index_some _ _ (agree i (List.mem_append_right _ List.mem_cons_self) z hz)
  | .index _ (.lit ..), _, h, _ => by cases h
  | .index _ (.flt ..), _, h, _ => by cases h
  | .index _ (.entry ..), _, h, _ => by cases h
  | .index _ (.field ..), _, h, _ => by cases h
  | .index _ (.payload ..), _, h, _ => by cases h
  | .index _ (.deref ..), _, h, _ => by cases h
  | .index _ (.index ..), _, h, _ => by cases h
  | .index _ (.measure ..), _, h, _ => by cases h
  | .index _ (.row ..), _, h, _ => by cases h
  | .index _ (.add ..), _, h, _ => by cases h
  | .index _ (.sub ..), _, h, _ => by cases h
  | .index _ (.mul ..), _, h, _ => by cases h
  | .lit .., _, h, _ | .flt .., _, h, _ | .entry .., _, h, _
  | .deref .., _, h, _ | .measure .., _, h, _ | .add .., _, h, _
  | .sub .., _, h, _ | .mul .., _, h, _ | .row .., _, h, _ => by cases h

end Kernel.ContractMeasures

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {st s t : State σ} {v : SValuation}

theorem position_read (well : t.WellFormed = true) {i : String} {z : Int}
    (named : t.isVal i = true) (pos : contentIndex (evalAll σ v t) i = some z)
    (entry now : Store) (history : σ.History) :
    (evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.name i)).bind Val.asInt = some z := by
  obtain ⟨n, hn, rfl, sv, kind⟩ := isVal_mem named
  unfold contentIndex at pos
  split at pos
  · next bits signed value got =>
    obtain ⟨e, lookup, held, _⟩ := value_lookup well hn kind (contentValue_some got) entry now history
    have empty : (frameOf σ t (evalAll σ v t) entry now history).bound = [] := rfl
    simp only [evalVal, empty, List.lookup_nil, lookup, held]
    exact pos
  · contradiction

/-- Any successful check also has its original numerical value. This
direction needs neither a supplied batch nor a selection witness. -/
theorem checked_original (laws : StateLaws σ) {versions : String → Option String}
    {ref actual : String} {b : Binding} {path : SPath}
    {entry now : Store} {history : σ.History} {base ty : σ.Ty} {result : Val}
    (made : st.checkedBase versions ref actual path b.label = some (s, b.checked))
    (found : pathFrom actual b.base = some path)
    (well : st.WellFormed = true) (later : t.WellFormed = true) (more : Grow s t)
    (named : st.isVal actual = true) (indices : path.subscripts.all st.isVal = true)
    (typeOf : st.tyOf actual = some base) (partType : pathTy σ base (path.canonical st.canon) = some ty)
    (absent : defaultHeld σ ty = none)
    (defined : evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure (.name b.checked) b.label) = some result) :
    evalVal σ.toRelSetting (frameOf σ t (evalAll σ v t) entry now history)
      (.measure b.base b.label) = some result := by
  obtain ⟨W, q, u, y, sv, value, z, rfl, content, walk, part, _, number, _⟩ :=
    checked_later laws made later more typeOf partType absent defined
  have grow := (checkedBase_spec laws made).1.trans more
  have has : ∀ i ∈ path.subscripts, st.isVal i = true := List.all_eq_true.1 indices
  rw [canonical_self (f := st.canon) path (fun i hi => canon_of_has well (has_of_isVal (has i hi)))] at walk
  have holds : Holds1 t v actual W base := by
    obtain ⟨n, hn, eq, val⟩ := isVal_mem named
    have decl := tyOf_of_mem (wf_parts well).1 hn
    rw [eq, typeOf] at decl
    exact ⟨⟨n, grow.mem _ hn, eq, (Option.some.inj decl).symm, val⟩, contentValue_some content⟩
  let f := frameOf σ t (evalAll σ v t) entry now history
  have root : ReadsPrefix σ (contentIndex (evalAll σ v t)) W base []
      (readAt σ.toRelSetting f false (.name actual)) := by
    obtain ⟨e, lookup, held, typed⟩ := holds1_lookup later holds entry now history
    change f.lookup actual = some e at lookup
    have empty : f.bound = [] := rfl
    intro rest r el x hw hx
    refine ⟨.held e.root (.owned W), base, W, r, ?_, .inl ⟨_, _, rfl⟩, rfl, hw, hx⟩
    simp only [readAt, empty, List.lookup_nil, lookup, held, typed]
  have pos : ∀ i ∈ path.subscripts, ∀ z, contentIndex (evalAll σ v t) i = some z →
      (evalVal σ.toRelSetting f (.name i)).bind Val.asInt = some z := by
    intro i hi _ hz
    obtain ⟨n, hn, rfl, sv, kind⟩ := isVal_mem (has i hi)
    exact position_read later (isVal_of_node (wf_parts later).1 (grow.mem _ hn) kind) hz entry now history
  obtain ⟨c, el, x, r, read, plain, val, last, lastPart⟩ :=
    pathFrom_read root b.base path found pos [] q ty u (by rw [List.append_nil]; exact walk) part
  simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at last
  obtain ⟨hr, he⟩ := last
  subst r
  subst el
  cases (show some x = some u from lastPart)
  change evalVal σ.toRelSetting f _ = _
  rw [evalVal, read]
  change (c.measure σ.toRelSetting ty b.label).map Val.int = _
  have scalar : c.measure σ.toRelSetting ty b.label = some z := by
    rcases plain with ⟨r, hd, rfl⟩ | ⟨a, rfl⟩ <;>
      simp only [Cursor.measure, val, Option.bind_some, number]
  rw [scalar]
  rfl

end Kernel.ContractMeasures
