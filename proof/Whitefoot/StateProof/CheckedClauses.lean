module

public import Whitefoot.ContractMeasures
public import Whitefoot.StateProof.ReadMap.Clause

/-!
# A clause and its checked rewrite mean the same

A checked measure stands for the measure of the mapped observation in one
frame (`Faithful`). The rewrite puts one for the other inside an operand of a
row, a domain atom, a subscript or a range clause, so the two terms have one
read and one value, and one type wherever they have a value (`Same`). A domain
atom looks at its operands' types, but it has no truth value where an operand
has none. A range clause also asks which reads are defined: a checked measure
is defined exactly where every read that forms the original one is.
-/

@[expose] public section


namespace Kernel.ContractMeasures

open RelSubst ReadMapProof

section Terms

variable {τ : RelSetting} {f : RelFrame τ} {bs : List Binding}

/-- The occurrence check includes undefined reads, so it can be used in
either direction for a goal or a hypothesis. -/
structure Faithful (f : RelFrame τ) (b : Binding) : Prop where
  number : evalVal τ f (.measure (.name b.checked) b.label) = evalVal τ f (.measure b.base b.label)
  type : (evalVal τ f (.measure b.base b.label)).isSome = true →
    typeOf τ f.tyOf (.measure (.name b.checked) b.label) = typeOf τ f.tyOf (.measure b.base b.label)
  normal : b.base.normAt false = b.base

def Agrees (f : RelFrame τ) (bs : List Binding) : Prop := ∀ b ∈ bs, Faithful f b

theorem lookup_spec {base : Term} {label checked : String} (h : lookup bs base label = some checked) :
    ∃ b ∈ bs, b.base = base ∧ b.label = label ∧ b.checked = checked := by
  unfold lookup at h
  obtain ⟨b, found, same⟩ := Option.map_eq_some_iff.1 h
  have matches' := List.find?_some found
  obtain ⟨label', term⟩ := Bool.and_eq_true_iff.1 matches'
  exact ⟨b, List.mem_of_find?_eq_some found, rel_term_beq_eq _ _ term, eq_of_beq label', same⟩

/-- A path of names has no entry former for the normal form to move. -/
theorem pathFrom_normal {actual : String} : ∀ (t : Term) (p : SPath), pathFrom actual t = some p →
    t.normAt false = t
  | .name _, _, _ => rfl
  | .field t fl, p, h => by
    rw [pathFrom] at h
    obtain ⟨q, hq, _⟩ := rel_map_some h
    exact congrArg (Term.field · fl) (pathFrom_normal t q hq)
  | .payload t v fl, p, h => by
    rw [pathFrom] at h
    obtain ⟨q, hq, _⟩ := rel_map_some h
    exact congrArg (Term.payload · v fl) (pathFrom_normal t q hq)
  | .index t (.name i), p, h => by
    rw [pathFrom] at h
    obtain ⟨q, hq, _⟩ := rel_map_some h
    exact congrArg (Term.index · (.name i)) (pathFrom_normal t q hq)
  | .index _ (.lit ..), _, h => by cases h
  | .index _ (.flt ..), _, h => by cases h
  | .index _ (.entry ..), _, h => by cases h
  | .index _ (.field ..), _, h => by cases h
  | .index _ (.payload ..), _, h => by cases h
  | .index _ (.deref ..), _, h => by cases h
  | .index _ (.index ..), _, h => by cases h
  | .index _ (.measure ..), _, h => by cases h
  | .index _ (.row ..), _, h => by cases h
  | .index _ (.add ..), _, h => by cases h
  | .index _ (.sub ..), _, h => by cases h
  | .index _ (.mul ..), _, h => by cases h
  | .lit .., _, h | .flt .., _, h | .entry .., _, h | .deref .., _, h | .measure .., _, h
  | .row .., _, h | .add .., _, h | .sub .., _, h | .mul .., _, h => by cases h

private theorem value_reads {x : Option (ReadSoFar τ)} (h : (relValueOf x).isSome = true) :
    x.isSome = true := by
  cases x with
  | none => cases h
  | some _ => rfl

private theorem measure_reads {x : Option (ReadSoFar τ)} {m : String}
    (h : (relMeasureOf τ m x).isSome = true) : x.isSome = true := by
  cases x with
  | none => cases h
  | some _ => rfl

private theorem bind_reads {α β : Type} {x : Option α} {g : α → Option β} (h : (x.bind g).isSome = true) :
    x.isSome = true := by
  cases x with
  | none => cases h
  | some _ => rfl

/-- What a term and its rewrite have in common in a frame. A type is
compared only where the original has a value or a place. -/
structure Same (f : RelFrame τ) (n' n : Term) : Prop where
  read : ∀ a, readAt τ f a n' = readAt τ f a n
  value : evalVal τ f n' = evalVal τ f n
  type : ((evalVal τ f n).isSome = true ∨ ∃ a, (readAt τ f a n).isSome = true) →
    typeOf τ f.tyOf n' = typeOf τ f.tyOf n
  row : n'.isRow = n.isRow
  reads : (∀ r ∈ n'.formedReads, r.definedIn τ f = true) ↔ ∀ r ∈ n.formedReads, r.definedIn τ f = true

/-- The same of the operands of a row. -/
structure SameEach (f : RelFrame τ) (ns' ns : Terms) : Prop where
  value : evalVals τ f ns' = evalVals τ f ns
  type : (evalVals τ f ns).isSome = true → typesOf τ f.tyOf ns' = typesOf τ f.tyOf ns
  reads : (∀ r ∈ ns'.formedReads, r.definedIn τ f = true) ↔ ∀ r ∈ ns.formedReads, r.definedIn τ f = true

theorem Same.refl (n : Term) : Same f n n := ⟨fun _ => rfl, rfl, fun _ => rfl, rfl, Iff.rfl⟩

private theorem defined_append {a b a' b' : List Term}
    (h : (∀ r ∈ a', r.definedIn τ f = true) ↔ ∀ r ∈ a, r.definedIn τ f = true)
    (k : (∀ r ∈ b', r.definedIn τ f = true) ↔ ∀ r ∈ b, r.definedIn τ f = true) :
    (∀ r ∈ a' ++ b', r.definedIn τ f = true) ↔ ∀ r ∈ a ++ b, r.definedIn τ f = true :=
  forall_append.trans ((and_congr h k).trans forall_append.symm)

private theorem defined_one {a a' : Term} (h : a'.definedIn τ f = a.definedIn τ f) :
    (∀ r ∈ [a'], r.definedIn τ f = true) ↔ ∀ r ∈ [a], r.definedIn τ f = true := by
  simp only [List.mem_singleton, forall_eq, h]

theorem Same.field {n' n : Term} (h : Same f n' n) (fl : String) : Same f (.field n' fl) (.field n fl) := by
  have r : ∀ a, readAt τ f a (.field n' fl) = readAt τ f a (.field n fl) := fun a => by
    rw [rel_readAt_field, rel_readAt_field, h.read a]
  refine ⟨r, by rw [rel_evalVal_field, rel_evalVal_field, r false], fun d => ?_, rfl,
    defined_append h.reads (defined_one (by
      show (readAt τ f false (.field n' fl)).isSome = (readAt τ f false (.field n fl)).isSome
      rw [r false]))⟩
  have place : ∃ a, (readAt τ f a (.field n fl)).isSome = true := by
    rcases d with d | d
    · rw [rel_evalVal_field] at d
      exact ⟨false, value_reads d⟩
    · exact d
  obtain ⟨a, ha⟩ := place
  rw [rel_readAt_field] at ha
  simp only [typeOf, h.type (.inr ⟨a, bind_reads ha⟩)]

theorem Same.payload {n' n : Term} (h : Same f n' n) (v fl : String) :
    Same f (.payload n' v fl) (.payload n v fl) := by
  have r : ∀ a, readAt τ f a (.payload n' v fl) = readAt τ f a (.payload n v fl) := fun a => by
    rw [rel_readAt_payload, rel_readAt_payload, h.read a]
  refine ⟨r, by rw [rel_evalVal_payload, rel_evalVal_payload, r false], fun d => ?_, rfl,
    defined_append h.reads (defined_one (by
      show (readAt τ f false (.payload n' v fl)).isSome = (readAt τ f false (.payload n v fl)).isSome
      rw [r false]))⟩
  have place : ∃ a, (readAt τ f a (.payload n v fl)).isSome = true := by
    rcases d with d | d
    · rw [rel_evalVal_payload] at d
      exact ⟨false, value_reads d⟩
    · exact d
  obtain ⟨a, ha⟩ := place
  rw [rel_readAt_payload] at ha
  simp only [typeOf, h.type (.inr ⟨a, bind_reads ha⟩)]

theorem Same.index {n' n i' i : Term} (h : Same f n' n) (k : Same f i' i) :
    Same f (.index n' i') (.index n i) := by
  have r : ∀ a, readAt τ f a (.index n' i') = readAt τ f a (.index n i) := by
    intro a
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none =>
      have hz' : (evalVal τ f i').bind Val.asInt = none := by rw [k.value, hz]
      rw [rel_readAt_index_none τ f hz', rel_readAt_index_none τ f hz]
    | some z =>
      have hz' : (evalVal τ f i').bind Val.asInt = some z := by rw [k.value, hz]
      rw [rel_readAt_index_some τ f hz', rel_readAt_index_some τ f hz, h.read a]
  refine ⟨r, by rw [rel_evalVal_index, rel_evalVal_index, r false], fun d => ?_, rfl,
    defined_append (defined_append h.reads k.reads) (defined_one (by
      show (readAt τ f false (.index n' i')).isSome = (readAt τ f false (.index n i)).isSome
      rw [r false]))⟩
  have place : ∃ a, (readAt τ f a (.index n i)).isSome = true := by
    rcases d with d | d
    · rw [rel_evalVal_index] at d
      exact ⟨false, value_reads d⟩
    · exact d
  obtain ⟨a, ha⟩ := place
  cases hz : (evalVal τ f i).bind Val.asInt with
  | none =>
    rw [rel_readAt_index_none τ f hz] at ha
    cases ha
  | some z =>
    rw [rel_readAt_index_some τ f hz] at ha
    simp only [typeOf, h.type (.inr ⟨a, bind_reads ha⟩)]

theorem Same.measure {n' n : Term} (h : Same f n' n) (m : String) :
    Same f (.measure n' m) (.measure n m) := by
  have e : evalVal τ f (.measure n' m) = evalVal τ f (.measure n m) := by
    rw [rel_evalVal_measure, rel_evalVal_measure, h.read false]
  refine ⟨fun a => by rw [rel_readAt_measure, rel_readAt_measure], e, fun d => ?_, rfl,
    defined_append h.reads (defined_one (by
      show (evalVal τ f (.measure n' m)).isSome = (evalVal τ f (.measure n m)).isSome
      rw [e]))⟩
  rcases d with d | ⟨a, d⟩
  · rw [rel_evalVal_measure] at d
    simp only [typeOf, h.type (.inr ⟨false, measure_reads d⟩)]
  · rw [rel_readAt_measure] at d
    cases d

/-- A checked measure has no step before it, so its value alone says that
the reads of the original observation are defined. -/
theorem Same.checked {b : Binding} (h : Faithful f b) :
    Same f (.measure (.name b.checked) b.label) (.measure b.base b.label) := by
  refine ⟨fun a => by rw [rel_readAt_measure, rel_readAt_measure], h.number, fun d => ?_, rfl, ?_⟩
  · rcases d with d | ⟨a, d⟩
    · exact h.type d
    · rw [rel_readAt_measure] at d
      cases d
  · have last : (evalVal τ f (.measure b.base b.label)).isSome = true ↔
        ∀ r ∈ (Term.measure b.base b.label).formedReads, r.definedIn τ f = true := by
      constructor
      · intro d
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 d
        have reads := readsDef_val f _ x hx
        rwa [show (Term.measure b.base b.label).normAt false = .measure b.base b.label from
          congrArg (Term.measure · b.label) h.normal] at reads
      · intro d
        have here := d (.measure b.base b.label) (List.mem_append_right b.base.formedReads (List.mem_singleton.2 rfl))
        exact here
    refine Iff.trans ?_ last
    rw [← h.number]
    constructor
    · intro d
      have here := d (.measure (.name b.checked) b.label)
        (List.mem_append_right [Term.name b.checked] (List.mem_singleton.2 rfl))
      exact here
    · intro d r hr
      rcases List.mem_append.1 (show r ∈ [Term.name b.checked] ++ [.measure (.name b.checked) b.label] from hr)
        with hr | hr
      · rw [List.mem_singleton.1 hr]
        rfl
      · rw [List.mem_singleton.1 hr]
        exact d

theorem SameEach.nil : SameEach f .nil .nil := ⟨rfl, fun _ => rfl, Iff.rfl⟩

theorem SameEach.cons {n' n : Term} {ns' ns : Terms} (h : Same f n' n) (k : SameEach f ns' ns) :
    SameEach f (.cons n' ns') (.cons n ns) := by
  refine ⟨by simp only [evalVals, h.value, k.value], fun d => ?_, defined_append h.reads k.reads⟩
  cases hv : evalVal τ f n with
  | none => simp [evalVals, hv] at d
  | some v =>
    cases hvs : evalVals τ f ns with
    | none => simp [evalVals, hv, hvs] at d
    | some vs => simp only [typesOf, h.type (.inl (by rw [hv]; rfl)), k.type (by rw [hvs]; rfl)]

theorem Same.rows {ns' ns : Terms} (h : SameEach f ns' ns) (q : String) (tys : List String) :
    Same f (.row q tys ns') (.row q tys ns) := by
  have none' : ∀ {ms : Terms}, evalVals τ f ms = none → evalVal τ f (.row q tys ms) = none := by
    intro ms hv
    simp only [evalVal]
    split
    · next h =>
      rw [hv] at h
      cases h
    · rfl
  have types : (evalVal τ f (.row q tys ns)).isSome = true → typesOf τ f.tyOf ns' = typesOf τ f.tyOf ns := by
    intro d
    refine h.type ?_
    cases hv : evalVals τ f ns with
    | none => rw [none' hv] at d; cases d
    | some _ => rfl
  refine ⟨fun a => by rw [rel_readAt_row, rel_readAt_row], ?_, fun d => ?_, rfl, h.reads⟩
  · cases hv : evalVals τ f ns with
    | none => rw [none' hv, none' (h.value.trans hv)]
    | some vs =>
      have t := h.type (by rw [hv]; rfl)
      simp only [evalVal, t, h.value]
  · rcases d with d | ⟨a, d⟩
    · simp only [typeOf, types d]
    · rw [rel_readAt_row] at d
      cases d

private theorem first_value {n k : Term} {g : Int → Int → Int}
    (d : (match (evalVal τ f n).bind Val.asInt, (evalVal τ f k).bind Val.asInt with
      | some x, some y => some (Val.int (g x y))
      | _, _ => none).isSome = true) : (evalVal τ f n).isSome = true := by
  cases hv : evalVal τ f n with
  | none => simp [hv] at d
  | some _ => rfl

theorem Same.add {n' n k' k : Term} (h : Same f n' n) (l : Same f k' k) : Same f (.add n' k') (.add n k) := by
  refine ⟨fun a => by rw [rel_readAt_add, rel_readAt_add], by simp only [evalVal, h.value, l.value],
    fun d => ?_, rfl, defined_append h.reads l.reads⟩
  rcases d with d | ⟨a, d⟩
  · simp only [evalVal] at d
    simp only [typeOf, h.type (.inl (first_value d))]
  · rw [rel_readAt_add] at d
    cases d

theorem Same.sub {n' n k' k : Term} (h : Same f n' n) (l : Same f k' k) : Same f (.sub n' k') (.sub n k) := by
  refine ⟨fun a => by rw [rel_readAt_sub, rel_readAt_sub], by simp only [evalVal, h.value, l.value],
    fun d => ?_, rfl, defined_append h.reads l.reads⟩
  rcases d with d | ⟨a, d⟩
  · simp only [evalVal] at d
    simp only [typeOf, h.type (.inl (first_value d))]
  · rw [rel_readAt_sub] at d
    cases d

theorem Same.mul {n' n k' k : Term} (h : Same f n' n) (l : Same f k' k) : Same f (.mul n' k') (.mul n k) := by
  refine ⟨fun a => by rw [rel_readAt_mul, rel_readAt_mul], by simp only [evalVal, h.value, l.value],
    fun d => ?_, rfl, defined_append h.reads l.reads⟩
  rcases d with d | ⟨a, d⟩
  · simp only [evalVal] at d
    simp only [typeOf, h.type (.inl (first_value d))]
  · rw [rel_readAt_mul] at d
    cases d

mutual
/-- A term and its rewrite are alike as written and in formation's form,
in which a clause's reads are listed. -/
theorem number_same (ok : Agrees f bs) : ∀ t : Term,
    Same f (number bs t) t ∧ Same f ((number bs t).normAt false) (t.normAt false)
  | .measure t m => by
    cases found : lookup bs t m with
    | none =>
      have e : number bs (.measure t m) = .measure (number bs t) m := by simp only [number, found]
      rw [e]
      exact ⟨(number_same ok t).1.measure m, (number_same ok t).2.measure m⟩
    | some c =>
      have e : number bs (.measure t m) = .measure (.name c) m := by simp only [number, found]
      rw [e]
      obtain ⟨b, hb, h1, h2, h3⟩ := lookup_spec found
      have s := Same.checked (ok b hb)
      have n := (ok b hb).normal
      rw [h1, h2, h3] at s
      rw [h1] at n
      refine ⟨s, ?_⟩
      rw [show (Term.measure t m).normAt false = .measure t m from congrArg (Term.measure · m) n]
      exact s
  | .field t fl => ⟨(number_same ok t).1.field fl, (number_same ok t).2.field fl⟩
  | .payload t v fl => ⟨(number_same ok t).1.payload v fl, (number_same ok t).2.payload v fl⟩
  | .index t i => ⟨(number_same ok t).1.index (number_same ok i).1, (number_same ok t).2.index (number_same ok i).2⟩
  | .row q tys args => ⟨.rows (numbers_same ok args).1 q tys, .rows (numbers_same ok args).2 q tys⟩
  | .add a b => ⟨(number_same ok a).1.add (number_same ok b).1, (number_same ok a).2.add (number_same ok b).2⟩
  | .sub a b => ⟨(number_same ok a).1.sub (number_same ok b).1, (number_same ok a).2.sub (number_same ok b).2⟩
  | .mul a b => ⟨(number_same ok a).1.mul (number_same ok b).1, (number_same ok a).2.mul (number_same ok b).2⟩
  | .lit .. => ⟨.refl _, .refl _⟩
  | .flt .. => ⟨.refl _, .refl _⟩
  | .name _ => ⟨.refl _, .refl _⟩
  | .entry _ => ⟨.refl _, .refl _⟩
  | .deref _ => ⟨.refl _, .refl _⟩

theorem numbers_same (ok : Agrees f bs) : ∀ ts : Terms,
    SameEach f (numbers bs ts) ts ∧ SameEach f (Terms.normAt (numbers bs ts)) (Terms.normAt ts)
  | .nil => ⟨.nil, .nil⟩
  | .cons t r => ⟨.cons (number_same ok t).1 (numbers_same ok r).1, .cons (number_same ok t).2 (numbers_same ok r).2⟩
end

theorem number_agrees (ok : Agrees f bs) (t : Term) : evalVal τ f (number bs t) = evalVal τ f t :=
  (number_same ok t).1.value

theorem int_agrees (ok : Agrees f bs) (t : Term) : evalInt τ f (number bs t) = evalInt τ f t := by
  unfold evalInt
  rw [number_agrees ok]

private theorem query_none {q : String} {tys : List τ.Ty} {ns : Terms} (h : evalVals τ f ns = none) :
    evalQuery τ f q tys ns = none := by
  unfold evalQuery
  rw [h]
  cases typesOf τ f.tyOf ns <;> rfl

/-- A row over operands with no value is no truth value, whatever their
types. -/
theorem SameEach.query {ns' ns : Terms} (h : SameEach f ns' ns) (q : String) (tys : List τ.Ty) :
    evalQuery τ f q tys ns' = evalQuery τ f q tys ns := by
  cases hv : evalVals τ f ns with
  | none => rw [query_none hv, query_none (h.value.trans hv)]
  | some vs =>
    unfold evalQuery
    rw [h.type (by rw [hv]; rfl), h.value]

private theorem defined_none {q : String} {a b : Term}
    (h : evalVals τ f (.cons a (.cons b .nil)) = none) : evalRel τ f (.defined q a b) = none := by
  simp only [evalRel]
  cases typeOf τ f.tyOf a with
  | none => rfl
  | some ty => exact query_none h

theorem Same.domain {a' a b' b : Term} (h : Same f a' a) (k : Same f b' b) (q : String) :
    evalRel τ f (.defined q a' b') = evalRel τ f (.defined q a b) := by
  have both : SameEach f (.cons a' (.cons b' .nil)) (.cons a (.cons b .nil)) := .cons h (.cons k .nil)
  cases hv : evalVals τ f (.cons a (.cons b .nil)) with
  | none => rw [defined_none hv, defined_none (both.value.trans hv)]
  | some vs =>
    have ha : (evalVal τ f a).isSome = true := by
      cases ha : evalVal τ f a with
      | none => simp [evalVals, ha] at hv
      | some _ => rfl
    simp only [evalRel, h.type (.inl ha), both.query]

private theorem variant_none {t : Term} (hr : t.isRow = true) (hv : evalVal τ f t = none) :
    variantOperand τ f t = none := by
  unfold variantOperand
  rw [ite_eq_left hr, hv]
  cases typeOf τ f.tyOf t <;> rfl

theorem Same.variant {n' n : Term} (h : Same f n' n) (neg : Bool) (v : String) :
    evalRel τ f (.isV n' neg v) = evalRel τ f (.isV n neg v) := by
  cases hr : n.isRow with
  | false => rw [evalRel_isV f n' neg v (h.row.trans hr), evalRel_isV f n neg v hr, h.read false]
  | true =>
    have operand : variantOperand τ f n' = variantOperand τ f n := by
      cases hv : evalVal τ f n with
      | none => rw [variant_none hr hv, variant_none (h.row.trans hr) (h.value.trans hv)]
      | some x =>
        unfold variantOperand
        rw [ite_eq_left (h.row.trans hr), ite_eq_left hr, h.type (.inl (by rw [hv]; rfl)), h.value]
    simp only [evalRel, operand]

theorem bare_agrees (ok : Agrees f bs) (t : Term) :
    evalRel τ f (.bare (number bs t)) = evalRel τ f (.bare t) := by
  by_cases hr : ∃ q tys args, t = .row q tys args
  · obtain ⟨q, tys, args, rfl⟩ := hr
    show evalRel τ f (.bare (.row q tys (numbers bs args))) = _
    simp only [evalRel, (numbers_same ok args).1.query]
  · have other : ∀ q tys args, t ≠ .row q tys args := fun q tys args h => hr ⟨q, tys, args, h⟩
    have kept : ∀ q tys args, number bs t ≠ .row q tys args := by
      intro q tys args h
      have row := (number_same ok t).1.row
      rw [h, Term.isRow_of_ne other] at row
      cases row
    rw [bare_none f t other, bare_none f _ kept]

theorem relation_agrees (ok : Agrees f bs) :
    ∀ r, evalRel τ f (relation bs r) = evalRel τ f r
  | .truth1 k a => by cases k <;> simp [relation, evalRel, relation_agrees ok a]
  | .truth2 k a b => by cases k <;> simp [relation, evalRel, relation_agrees ok a, relation_agrees ok b]
  | .cmp k a b => by simp only [relation, evalRel, number_agrees ok]
  | .paired a b => by simp only [relation, evalRel, number_agrees ok]
  | .defined q a b => (number_same ok a).1.domain (number_same ok b).1 q
  | .isV t neg v => (number_same ok t).1.variant neg v
  | .bare t => bare_agrees ok t
  | .unchanged .. => rfl

theorem relation_defined (ok : Agrees f bs) : ∀ r : Rel,
    (∀ x ∈ (relation bs r).reads, x.definedIn τ f = true) ↔ ∀ x ∈ r.reads, x.definedIn τ f = true
  | .truth1 _ a => relation_defined ok a
  | .truth2 _ a b => defined_append (relation_defined ok a) (relation_defined ok b)
  | .cmp _ a b => defined_append (number_same ok a).2.reads (number_same ok b).2.reads
  | .paired a b => defined_append (number_same ok a).2.reads (number_same ok b).2.reads
  | .defined _ a b => defined_append (number_same ok a).2.reads (number_same ok b).2.reads
  | .isV t _ _ => (number_same ok t).2.reads
  | .bare t => (number_same ok t).2.reads
  | .unchanged _ => Iff.rfl

/-! ## Under binders -/

theorem Faithful.bind {b : Binding} (h : Faithful f b) {x : String} (z : Int)
    (checked : x ≠ b.checked) (base : x ∉ b.base.names) : Faithful (f.bind x z) b := by
  have h1 : x ∉ Frames.occ (.measure (.name b.checked) b.label) := fun m => checked (List.mem_singleton.1 m)
  have h2 : x ∉ Frames.occ (.measure b.base b.label) := fun m => base (Frames.occ_names (t := b.base) m)
  refine ⟨?_, fun d => ?_, h.normal⟩
  · rw [evalVal_bind f x z _ h1, evalVal_bind f x z _ h2, h.number]
  · rw [evalVal_bind f x z _ h2] at d
    rw [typeOf_bind f x z _ h1, typeOf_bind f x z _ h2, h.type d]

theorem outside_free {vars : List String} {b : Binding} (h : b ∈ outside bs vars) {x : String}
    (hx : x ∈ vars) : x ≠ b.checked ∧ x ∉ b.base.names := by
  have free := List.all_eq_true.1 (List.mem_filter.1 h).2
  have here : vars.contains x = true := List.contains_iff_mem.2 hx
  refine ⟨fun e => ?_, fun m => ?_⟩
  · have no := free b.checked List.mem_cons_self
    rw [← e, here] at no
    cases no
  · have no := free x (List.mem_cons_of_mem _ m)
    rw [here] at no
    cases no

end Terms

section Clauses

variable {σ : StateSetting} {f : RelFrame σ.toRelSetting} {bs : List Binding}

/-- The ends of each binder keep their values, so both walks take the same
tuples. -/
theorem tuples_agree {P Q : RelFrame σ.toRelSetting → Prop} (leaf : ∀ g, Agrees g bs → (P g ↔ Q g)) :
    ∀ (l : List Binder) (f : RelFrame σ.toRelSetting), Agrees f bs →
      (∀ b ∈ l, ∀ c ∈ bs, b.var ≠ c.checked ∧ b.var ∉ c.base.names) →
      (eachTuple σ.toRelSetting P f (l.map (binder bs)) ↔ eachTuple σ.toRelSetting Q f l)
  | [], f, ok, _ => leaf f ok
  | b :: l, f, ok, free => by
    have lo := int_agrees ok b.lo
    have hi := int_agrees ok b.hi
    have next : ∀ z, eachTuple σ.toRelSetting P (f.bind b.var z) (l.map (binder bs)) ↔
        eachTuple σ.toRelSetting Q (f.bind b.var z) l := fun z =>
      tuples_agree leaf l (f.bind b.var z)
        (fun c hc => (ok c hc).bind z (free b List.mem_cons_self c hc).1 (free b List.mem_cons_self c hc).2)
        (fun d hd => free d (List.mem_cons_of_mem _ hd))
    constructor
    · rintro ⟨x, y, h1, h2, h3⟩
      exact ⟨x, y, lo.symm.trans h1, hi.symm.trans h2, fun z h4 h5 => (next z).1 (h3 z h4 h5)⟩
    · rintro ⟨x, y, h1, h2, h3⟩
      exact ⟨x, y, lo.trans h1, hi.trans h2, fun z h4 h5 => (next z).2 (h3 z h4 h5)⟩

theorem relation_means (ok : Agrees f bs) (r : Rel) : RelMeans f f r (relation bs r) :=
  ⟨(relation_agrees ok r).symm, (relation_defined ok r).symm⟩

private theorem within_agrees {c : RangeClause} (ok : Agrees f bs) : Agrees f (within bs c) :=
  fun b hb => ok b (List.mem_filter.1 (List.mem_filter.1 hb).1).1

private theorem clause_free (c : RangeClause) : ∀ b ∈ c.binders, ∀ d ∈ within bs c,
    b.var ≠ d.checked ∧ b.var ∉ d.base.names :=
  fun _ hb _ hd => outside_free (List.mem_filter.1 hd).1 (List.mem_map_of_mem hb)

theorem clause_holds (ok : Agrees f bs) (c : RangeClause) :
    Holds σ.toRelSetting f (.range (clause bs c)) ↔ Holds σ.toRelSetting f (.range c) := by
  refine Iff.trans (holdsFrom_each (c := clause bs c) _ f)
    (Iff.trans ?_ (holdsFrom_each (c := c) c.binders f).symm)
  refine tuples_agree (fun g okg => ?_) c.binders f (within_agrees ok) (clause_free c)
  have each : ∀ r, concludes σ.toRelSetting g c.guards r ↔ concludes σ.toRelSetting g
      (c.guards.map (relation (within bs c)))
      (relation (within bs c) r) := fun r =>
    concludes_congr (T := relation (within bs c))
      (fun x _ => relation_means okg x) (relation_means okg r)
  constructor
  · intro h r hr
    exact (each r).2 (h _ (List.mem_map_of_mem hr))
  · intro h r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact (each r).1 (h r hr)

theorem clause_owed (ok : Agrees f bs) (c : RangeClause) :
    Owed σ.toRelSetting f (clause bs c) ↔ Owed σ.toRelSetting f c := by
  refine tuples_agree (fun g okg => ?_) c.binders f (within_agrees ok) (clause_free c)
  constructor
  · intro h r hr guards
    rw [← relation_agrees okg r]
    refine h _ (List.mem_map_of_mem hr) fun x' hx' => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    rw [relation_agrees okg x]
    exact guards x hx
  · intro h r' hr' guards
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    rw [relation_agrees okg r]
    refine h r hr fun x hx => ?_
    rw [← relation_agrees okg x]
    exact guards _ (List.mem_map_of_mem hx)

theorem stated_holds (ok : Agrees f bs) (body : Stated) :
    Holds σ.toRelSetting f (stated bs body) ↔ Holds σ.toRelSetting f body := by
  cases body with
  | rel r => simp only [stated, Holds, relation_agrees ok]
  | range c => exact clause_holds ok c

end Clauses

end Kernel.ContractMeasures
