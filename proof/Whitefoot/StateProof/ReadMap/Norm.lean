import Whitefoot.StateProof.ReadMap.Source

/-!
# A clause and its form with each entry former at the root of its read

The rewrite over values takes each term in the form formation gives it (`Term.norm`), and compares
the two versions of `P unchanged` as a pair. A clause of the form of `Source.lean` has one meaning
in both (`evalRel_nf`). `RelReads.lean` gives the direction
from a term with a value; the form makes each an equality, a term with no value included.
-/

namespace Kernel
namespace ReadMapProof

open RelSubst

/-! ## Reads and values -/

section Values

variable {σ : RelSetting}

/-- A read so far under one more former `a`. -/
def orFlag (a : Bool) (r : ReadSoFar σ) : ReadSoFar σ := (r.1, r.2.1, a || r.2.2)

theorem orFlag_bind {S : ReadSoFar σ → Option (ReadSoFar σ)}
    (hS : ∀ c ty e, S (c, ty, e) = (S (c, ty, false)).map (relFlag e)) (a : Bool)
    (x : Option (ReadSoFar σ)) : (x.map (orFlag a)).bind S = (x.bind S).map (orFlag a) := by
  rcases x with _ | ⟨c, ty, e⟩
  · rfl
  · show S (c, ty, a || e) = (S (c, ty, e)).map (orFlag a)
    rw [hS c ty (a || e), hS c ty e]
    rcases S (c, ty, false) with _ | ⟨c', ty', e'⟩ <;> rfl

theorem orFlag_deref (f : RelFrame σ) (a : Bool) (x : Option (ReadSoFar σ)) :
    (x.map (orFlag a)).bind (stepDeref σ f false) = (x.bind (stepDeref σ f a)).map (orFlag a) := by
  rcases x with _ | ⟨c, ty, e⟩
  · rfl
  · show stepDeref σ f false (c, ty, a || e) = (stepDeref σ f a (c, ty, e)).map (orFlag a)
    cases c with
    | held rt hd =>
      rw [deref_held, deref_held, Bool.false_or]
      rcases derefHeld (σ := σ) (σ.refValid f.history rt) (if (a || e) = true then f.entry else f.now) hd ty
        with _ | ⟨c', ty', e'⟩ <;> rfl
    | value v =>
      rw [deref_nonHeld f false _ ty (a || e) (by intro x hd h; cases h),
        deref_nonHeld f a _ ty e (by intro x hd h; cases h)]
      rfl
    | place s p =>
      rw [deref_nonHeld f false _ ty (a || e) (by intro x hd h; cases h),
        deref_nonHeld f a _ ty e (by intro x hd h; cases h)]
      rfl
    | through s hd =>
      rw [deref_nonHeld f false _ ty (a || e) (by intro x hd h; cases h),
        deref_nonHeld f a _ ty e (by intro x hd h; cases h)]
      rfl

theorem orFlag_value (a : Bool) (x : Option (ReadSoFar σ)) : relValueOf (x.map (orFlag a)) = relValueOf x := by
  rcases x with _ | ⟨c, ty, e⟩ <;> rfl

theorem orFlag_measure (a : Bool) (m : String) (x : Option (ReadSoFar σ)) :
    relMeasureOf σ m (x.map (orFlag a)) = relMeasureOf σ m x := by
  rcases x with _ | ⟨c, ty, e⟩ <;> rfl

theorem orFlag_isV (a neg : Bool) (v : String) (x : Option (ReadSoFar σ)) :
    (x.map (orFlag a)).bind (isVOf σ neg v) = x.bind (isVOf σ neg v) := by
  rcases x with _ | ⟨c, ty, e⟩ <;> rfl

/-- What a term reads under the former `a`, its form with the former at its
root reads at the point. -/
def NormRead (f : RelFrame σ) (a : Bool) (t : Term) : Prop :=
  readAt σ f false (t.normAt a) = (readAt σ f a t).map (orFlag a)

theorem normRead_field {f : RelFrame σ} {a : Bool} {t : Term} (fl : String) (h : NormRead f a t) :
    NormRead f a (.field t fl) := by
  show readAt σ f false (.field (t.normAt a) fl) = _
  rw [rel_readAt_field, rel_readAt_field, h, orFlag_bind (rel_stepField_flagFree σ fl)]

theorem normRead_payload {f : RelFrame σ} {a : Bool} {t : Term} (v fl : String) (h : NormRead f a t) :
    NormRead f a (.payload t v fl) := by
  show readAt σ f false (.payload (t.normAt a) v fl) = _
  rw [rel_readAt_payload, rel_readAt_payload, h, orFlag_bind (rel_stepPayload_flagFree σ v fl)]

theorem normRead_deref {f : RelFrame σ} {a : Bool} {t : Term} (h : NormRead f a t) :
    NormRead f a (.deref t) := by
  show readAt σ f false (.deref (t.normAt a)) = _
  rw [rel_readAt_deref, rel_readAt_deref, h, orFlag_deref]

theorem normRead_index {f : RelFrame σ} {a : Bool} {t i : Term} (h : NormRead f a t)
    (hi : evalVal σ f (i.normAt false) = evalVal σ f i) : NormRead f a (.index t i) := by
  show readAt σ f false (.index (t.normAt a) (i.normAt false)) = _
  cases hz : (evalVal σ f i).bind Val.asInt with
  | none =>
    have hz' : (evalVal σ f (i.normAt false)).bind Val.asInt = none := by rw [hi]; exact hz
    rw [rel_readAt_index_none σ f hz, rel_readAt_index_none σ f hz']
    rfl
  | some z =>
    have hz' : (evalVal σ f (i.normAt false)).bind Val.asInt = some z := by rw [hi]; exact hz
    rw [rel_readAt_index_some σ f hz, rel_readAt_index_some σ f hz', h, orFlag_bind (rel_stepIndex_flagFree σ z)]

mutual
theorem readAt_norm (f : RelFrame σ) {V : List String} :
    ∀ (t : Term) (a : Bool), Shaped V t → NormRead f a t
  | .lit b s z, a, _ => by
    show readAt σ f false (.lit b s z) = _
    rw [rel_readAt_lit, rel_readAt_lit]
    rfl
  | .name x, a, _ => by
    cases a with
    | false =>
      show readAt σ f false (.name x) = _
      rcases readAt σ f false (.name x) with _ | ⟨c, ty, e⟩ <;> rfl
    | true =>
      show readAt σ f false (.entry (.name x)) = _
      rw [rel_readAt_entry]
      rcases readAt σ f true (.name x) with _ | ⟨c, ty, e⟩ <;> rfl
  | .entry t, a, h => by
    have ih := readAt_norm f t true h.2
    show readAt σ f false (t.normAt true) = _
    rw [ih, rel_readAt_entry]
    rcases readAt σ f true t with _ | ⟨c, ty, e⟩
    · rfl
    · cases a <;> rfl
  | .field t fl, a, h => normRead_field fl (readAt_norm f t a h)
  | .payload t v fl, a, h => normRead_payload v fl (readAt_norm f t a h)
  | .deref t, a, h => normRead_deref (readAt_norm f t a h.2)
  | .index t i, a, h => normRead_index (readAt_norm f t a h.1) (evalVal_norm f i h.2).1
  | .measure t m, a, _ => by
    show readAt σ f false (.measure (t.normAt a) m) = _
    rw [rel_readAt_measure, rel_readAt_measure]
    rfl
  | .row r tys args, a, _ => by
    show readAt σ f false (.row r tys (Terms.normAt args)) = _
    rw [rel_readAt_row, rel_readAt_row]
    rfl
  | .add x y, a, _ => by
    show readAt σ f false (.add (x.normAt a) (y.normAt a)) = _
    rw [rel_readAt_add, rel_readAt_add]
    rfl
  | .sub x y, a, _ => by
    show readAt σ f false (.sub (x.normAt a) (y.normAt a)) = _
    rw [rel_readAt_sub, rel_readAt_sub]
    rfl
  | .mul x y, a, _ => by
    show readAt σ f false (.mul (x.normAt a) (y.normAt a)) = _
    rw [rel_readAt_mul, rel_readAt_mul]
    rfl

/-- A term has the value of its form with the former at the root, and a read
under the entry former the value of its form at entry. -/
theorem evalVal_norm (f : RelFrame σ) {V : List String} :
    ∀ t : Term, Shaped V t → evalVal σ f (t.normAt false) = evalVal σ f t ∧
      (t.isRead = true → evalVal σ f (t.normAt true) = evalVal σ f (.entry t))
  | .lit .., _ => ⟨rfl, fun h => by simp [Term.isRead] at h⟩
  | .name x, _ => ⟨rfl, fun _ => rfl⟩
  | .entry t, h => by
    have ih := (evalVal_norm f t h.2).2 h.1
    refine ⟨ih, fun _ => ?_⟩
    rw [rel_evalVal_entry_entry]
    exact ih
  | .field t fl, h => by
    refine ⟨?_, fun _ => ?_⟩
    · show evalVal σ f (.field (t.normAt false) fl) = _
      rw [rel_evalVal_field, rel_evalVal_field]
      exact (congrArg relValueOf (normRead_field fl (readAt_norm f t false h))).trans (orFlag_value _ _)
    · show evalVal σ f (.field (t.normAt true) fl) = _
      rw [rel_evalVal_field, rel_evalVal_entry_field]
      exact (congrArg relValueOf (normRead_field fl (readAt_norm f t true h))).trans (orFlag_value _ _)
  | .payload t v fl, h => by
    refine ⟨?_, fun _ => ?_⟩
    · show evalVal σ f (.payload (t.normAt false) v fl) = _
      rw [rel_evalVal_payload, rel_evalVal_payload]
      exact (congrArg relValueOf (normRead_payload v fl (readAt_norm f t false h))).trans (orFlag_value _ _)
    · show evalVal σ f (.payload (t.normAt true) v fl) = _
      rw [rel_evalVal_payload, rel_evalVal_entry_payload]
      exact (congrArg relValueOf (normRead_payload v fl (readAt_norm f t true h))).trans (orFlag_value _ _)
  | .deref t, h => by
    refine ⟨?_, fun _ => ?_⟩
    · show evalVal σ f (.deref (t.normAt false)) = _
      rw [rel_evalVal_deref, rel_evalVal_deref]
      exact (congrArg relValueOf (normRead_deref (readAt_norm f t false h.2))).trans (orFlag_value _ _)
    · show evalVal σ f (.deref (t.normAt true)) = _
      rw [rel_evalVal_deref, rel_evalVal_entry_deref]
      exact (congrArg relValueOf (normRead_deref (readAt_norm f t true h.2))).trans (orFlag_value _ _)
  | .index t i, h => by
    have hi := (evalVal_norm f i h.2).1
    refine ⟨?_, fun _ => ?_⟩
    · show evalVal σ f (.index (t.normAt false) (i.normAt false)) = _
      rw [rel_evalVal_index, rel_evalVal_index]
      exact (congrArg relValueOf (normRead_index (readAt_norm f t false h.1) hi)).trans (orFlag_value _ _)
    · show evalVal σ f (.index (t.normAt true) (i.normAt false)) = _
      rw [rel_evalVal_index, rel_evalVal_entry_index]
      exact (congrArg relValueOf (normRead_index (readAt_norm f t true h.1) hi)).trans (orFlag_value _ _)
  | .measure t m, h => by
    refine ⟨?_, fun _ => ?_⟩
    · show evalVal σ f (.measure (t.normAt false) m) = _
      rw [rel_evalVal_measure, rel_evalVal_measure]
      exact (congrArg (relMeasureOf σ m) (readAt_norm f t false h)).trans (orFlag_measure _ _ _)
    · show evalVal σ f (.measure (t.normAt true) m) = _
      rw [rel_evalVal_measure, rel_evalVal_entry_measure]
      exact (congrArg (relMeasureOf σ m) (readAt_norm f t true h)).trans (orFlag_measure _ _ _)
  | .row r tys args, h => by
    refine ⟨?_, fun h => by simp [Term.isRead] at h⟩
    have ih := evalVals_norm f args h
    show evalVal σ f (.row r tys (Terms.normAt args)) = _
    simp only [evalVal, ih, rel_typesOf_norm f.tyOf args]
  | .add a b, h => by
    refine ⟨?_, fun h => by simp [Term.isRead] at h⟩
    show evalVal σ f (.add (a.normAt false) (b.normAt false)) = _
    simp only [evalVal, (evalVal_norm f a h.1).1, (evalVal_norm f b h.2).1]
  | .sub a b, h => by
    refine ⟨?_, fun h => by simp [Term.isRead] at h⟩
    show evalVal σ f (.sub (a.normAt false) (b.normAt false)) = _
    simp only [evalVal, (evalVal_norm f a h.1).1, (evalVal_norm f b h.2).1]
  | .mul a b, h => by
    refine ⟨?_, fun h => by simp [Term.isRead] at h⟩
    show evalVal σ f (.mul (a.normAt false) (b.normAt false)) = _
    simp only [evalVal, (evalVal_norm f a h.1).1, (evalVal_norm f b h.2).1]

theorem evalVals_norm (f : RelFrame σ) {V : List String} :
    ∀ ts : Terms, ShapedTs V ts → evalVals σ f (Terms.normAt ts) = evalVals σ f ts
  | .nil, _ => rfl
  | .cons t r, h => by
    show evalVals σ f (.cons (t.normAt false) (Terms.normAt r)) = _
    simp only [evalVals, (evalVal_norm f t h.1).1, evalVals_norm f r h.2]
end

/-! ## The two versions of `P unchanged` as a pair -/

/-- A read of a referent whose last step is no measure has the value of what
it reads, at the point and at entry. -/
theorem read_value (f : RelFrame σ) :
    ∀ t : Term, t.isRead = true → t.selectsReferent = true → t.endsInMeasure = false →
      evalVal σ f t = relValueOf (readAt σ f false t) ∧
        evalVal σ f (.entry t) = relValueOf (readAt σ f true t)
  | .entry t, h1, h2, h3 => by
    have ih := (read_value f t h1 h2 h3).2
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_entry, rel_relValueOf_flag]
      exact ih
    · rw [rel_evalVal_entry_entry, rel_readAt_entry, rel_relValueOf_flag]
      exact ih
  | .field t fl, _, _, _ => ⟨rel_evalVal_field σ f t fl, rel_evalVal_entry_field σ f t fl⟩
  | .payload t v fl, _, _, _ => ⟨rel_evalVal_payload σ f t v fl, rel_evalVal_entry_payload σ f t v fl⟩
  | .deref t, _, _, _ => ⟨rel_evalVal_deref σ f t, rel_evalVal_entry_deref σ f t⟩
  | .index t i, _, _, _ => ⟨rel_evalVal_index σ f t i, rel_evalVal_entry_index σ f t i⟩
  | .name _, _, h, _ => by simp [Term.selectsReferent] at h
  | .measure .., _, _, h => by simp [Term.endsInMeasure] at h
  | .lit .., h, _, _ => by simp [Term.isRead] at h
  | .row .., h, _, _ => by simp [Term.isRead] at h
  | .add .., h, _, _ => by simp [Term.isRead] at h
  | .sub .., h, _, _ => by simp [Term.isRead] at h
  | .mul .., h, _, _ => by simp [Term.isRead] at h

theorem relMeasureOf_int (m : String) (x : Option (ReadSoFar σ)) :
    ∃ o : Option Int, relMeasureOf σ m x = o.map Val.int := by
  rcases x with _ | ⟨c, ty, e⟩
  · exact ⟨none, rfl⟩
  · exact ⟨c.measure σ ty m, rfl⟩

/-- A read that ends in a measure has an integer value or none. -/
theorem measure_value (f : RelFrame σ) :
    ∀ t : Term, t.endsInMeasure = true →
      (∃ o : Option Int, evalVal σ f t = o.map Val.int) ∧ ∃ o : Option Int, evalVal σ f (.entry t) = o.map Val.int
  | .entry t, h => by
    have ih := (measure_value f t h).2
    refine ⟨ih, ?_⟩
    rw [rel_evalVal_entry_entry]
    exact ih
  | .measure t m, _ => by
    refine ⟨?_, ?_⟩
    · rw [rel_evalVal_measure]
      exact relMeasureOf_int m _
    · rw [rel_evalVal_entry_measure]
      exact relMeasureOf_int m _
  | .name _, h => by simp [Term.endsInMeasure] at h
  | .field .., h => by simp [Term.endsInMeasure] at h
  | .payload .., h => by simp [Term.endsInMeasure] at h
  | .deref _, h => by simp [Term.endsInMeasure] at h
  | .index .., h => by simp [Term.endsInMeasure] at h
  | .lit .., h => by simp [Term.endsInMeasure] at h
  | .row .., h => by simp [Term.endsInMeasure] at h
  | .add .., h => by simp [Term.endsInMeasure] at h
  | .sub .., h => by simp [Term.endsInMeasure] at h
  | .mul .., h => by simp [Term.endsInMeasure] at h

/-- Whether two values are the same, as `Rel.paired` compares them. -/
def pairOf : Option Val → Option Val → Option Bool
  | some (.int x), some (.int y) => some (x == y)
  | some (.other x), some (.other y) => some (x.same y)
  | some _, some _ => some false
  | _, _ => none

theorem evalRel_paired (f : RelFrame σ) (a b : Term) :
    evalRel σ f (.paired a b) = pairOf (evalVal σ f a) (evalVal σ f b) := by
  simp only [evalRel]
  rcases evalVal σ f a with _ | (x | x) <;> rcases evalVal σ f b with _ | (y | y) <;> rfl

theorem pairOf_owned (x y : Option Owned) :
    pairOf (x.map Val.ofOwned) (y.map Val.ofOwned) = sameOf x y := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · rfl
  · cases x <;> rfl
  · cases x <;> cases y <;> simp [Val.ofOwned, pairOf, sameOf, Owned.same]

theorem relValueOf_cur (x : Option (ReadSoFar σ)) : relValueOf x = (x.bind curVal).map Val.ofOwned := by
  rcases x with _ | ⟨c, ty, e⟩ <;> rfl

/-- `P unchanged` of a read of a referent compares the read's value with its
value at entry. -/
theorem evalRel_unchanged (f : RelFrame σ) (t : Term) (h1 : t.isRead = true) (h2 : t.selectsReferent = true) :
    evalRel σ f (.unchanged t) = pairOf (evalVal σ f t) (evalVal σ f (.entry t)) := by
  cases hm : t.endsInMeasure with
  | true =>
    obtain ⟨⟨o, ho⟩, o', ho'⟩ := measure_value f t hm
    rw [evalRel_unchanged_measure f t hm]
    unfold evalInt
    rw [ho, ho']
    rcases o with _ | x <;> rcases o' with _ | y <;> rfl
  | false =>
    obtain ⟨hv, hv'⟩ := read_value f t h1 h2 hm
    rw [evalRel_unchanged_plain f t hm, hv, hv', relValueOf_cur, relValueOf_cur, pairOf_owned]

/-! ## Relations -/

/-- A relation with each term in formation's form, `P unchanged` as the pair
of its two versions. -/
def nf : Rel → Rel
  | .truth1 k a => .truth1 k (nf a)
  | .truth2 k a b => .truth2 k (nf a) (nf b)
  | .cmp op a b => .cmp op a.norm b.norm
  | .defined q a b => .defined q a.norm b.norm
  | .isV t neg v => .isV t.norm neg v
  | .unchanged t => .paired (t.normAt false) (t.normAt true)
  | .paired a b => .paired a.norm b.norm
  | .bare t => .bare t.norm

theorem evalRel_nf (f : RelFrame σ) {V : List String} :
    ∀ R : Rel, RelShaped V R → evalRel σ f (nf R) = evalRel σ f R
  | .truth1 k a, h => by
    have ih := evalRel_nf f a h
    simp only [nf]
    cases k <;> first | rfl | simp only [evalRel, ih]
  | .truth2 k a b, h => by
    have iha := evalRel_nf f a h.1
    have ihb := evalRel_nf f b h.2
    simp only [nf]
    cases k <;> first | rfl | simp only [evalRel, iha, ihb]
  | .cmp op a b, h => by
    simp only [nf, evalRel, Term.norm, (evalVal_norm f a h.1).1, (evalVal_norm f b h.2).1]
  | .paired a b, h => by
    simp only [nf, evalRel_paired, Term.norm, (evalVal_norm f a h.1).1, (evalVal_norm f b h.2).1]
  | .defined q a b, h => by
    simp only [nf, evalRel, evalQuery, evalVals, typesOf, Term.norm, rel_typeOf_norm,
      (evalVal_norm f a h.1).1, (evalVal_norm f b h.2).1]
  | .isV t neg v, h => by
    have hr : readAt σ f false t.norm = _ := readAt_norm f t false h
    simp only [nf]
    rw [evalRel_isV, evalRel_isV, hr, orFlag_isV]
  | .unchanged t, h => by
    obtain ⟨hv, he⟩ := evalVal_norm f t h.2.2
    simp only [nf]
    rw [evalRel_paired, evalRel_unchanged f t h.1 h.2.1, hv, he h.1]
  | .bare t, h => by
    cases ht : t.isRead with
    | true =>
      simp only [nf]
      rw [evalRel_bare_read f t ht, evalRel_bare_read f t.norm (isRead_normAt false t ht)]
    | false =>
      cases t with
      | row q tys args =>
        have ih := evalVals_norm f args h
        simp only [nf, Term.norm, Term.normAt, evalRel, evalQuery, ih, rel_typesOf_norm]
      | lit _ _ _ => rfl
      | add _ _ => rfl
      | sub _ _ => rfl
      | mul _ _ => rfl
      | entry t => have h' : t.isRead = true := h.1; rw [Term.isRead, h'] at ht; cases ht
      | name _ => simp [Term.isRead] at ht
      | field t fl =>
        simp only [nf, Term.norm, Term.normAt]
        first | rfl | simp [evalRel]
      | payload t v fl =>
        simp only [nf, Term.norm, Term.normAt]
        first | rfl | simp [evalRel]
      | deref t =>
        simp only [nf, Term.norm, Term.normAt]
        first | rfl | simp [evalRel]
      | index t i =>
        simp only [nf, Term.norm, Term.normAt]
        first | rfl | simp [evalRel]
      | measure t m =>
        simp only [nf, Term.norm, Term.normAt]
        first | rfl | simp [evalRel]

end Values

/-! ## The form of terms in formation's form -/

mutual
theorem norm_norm : ∀ (t : Term) (a : Bool), (t.normAt a).normAt false = t.normAt a
  | .lit .., _ => rfl
  | .name _, false => rfl
  | .name _, true => rfl
  | .entry t, _ => norm_norm t true
  | .field t _, a => by simp only [Term.normAt, norm_norm t a]
  | .payload t _ _, a => by simp only [Term.normAt, norm_norm t a]
  | .deref t, a => by simp only [Term.normAt, norm_norm t a]
  | .index t i, a => by simp only [Term.normAt, norm_norm t a, norm_norm i false]
  | .measure t _, a => by simp only [Term.normAt, norm_norm t a]
  | .row _ _ args, _ => by simp only [Term.normAt, normTs_norm args]
  | .add x y, a => by simp only [Term.normAt, norm_norm x a, norm_norm y a]
  | .sub x y, a => by simp only [Term.normAt, norm_norm x a, norm_norm y a]
  | .mul x y, a => by simp only [Term.normAt, norm_norm x a, norm_norm y a]

theorem normTs_norm : ∀ ts : Terms, Terms.normAt (Terms.normAt ts) = Terms.normAt ts
  | .nil => rfl
  | .cons t r => by simp only [Terms.normAt, norm_norm t false, normTs_norm r]
end

mutual
/-- A term whose entry formers each enclose a name is in formation's form. -/
theorem norm_of_normal : ∀ t : Term, EntryNormal t → t.normAt false = t
  | .lit .., _ => rfl
  | .name _, _ => rfl
  | .entry t, h => by
    obtain ⟨x, rfl⟩ := h
    rfl
  | .field t _, h => by simp only [Term.normAt, norm_of_normal t h]
  | .payload t _ _, h => by simp only [Term.normAt, norm_of_normal t h]
  | .deref t, h => by simp only [Term.normAt, norm_of_normal t h]
  | .index t i, h => by simp only [Term.normAt, norm_of_normal t h.1, norm_of_normal i h.2]
  | .measure t _, h => by simp only [Term.normAt, norm_of_normal t h]
  | .row _ _ args, h => by simp only [Term.normAt, normTs_of_normal args h]
  | .add a b, h => by simp only [Term.normAt, norm_of_normal a h.1, norm_of_normal b h.2]
  | .sub a b, h => by simp only [Term.normAt, norm_of_normal a h.1, norm_of_normal b h.2]
  | .mul a b, h => by simp only [Term.normAt, norm_of_normal a h.1, norm_of_normal b h.2]

theorem normTs_of_normal : ∀ ts : Terms, EntryNormalTs ts → Terms.normAt ts = ts
  | .nil, _ => rfl
  | .cons t r, h => by simp only [Terms.normAt, norm_of_normal t h.1, normTs_of_normal r h.2]
end

theorem bareName_norm : ∀ (t : Term) (a : Bool), bareName (t.normAt a) = bareName t
  | .name _, false => rfl
  | .name _, true => rfl
  | .entry t, _ => bareName_norm t true
  | .lit .., _ => rfl
  | .field .., _ => rfl
  | .payload .., _ => rfl
  | .deref _, _ => rfl
  | .index .., _ => rfl
  | .measure .., _ => rfl
  | .row .., _ => rfl
  | .add .., _ => rfl
  | .sub .., _ => rfl
  | .mul .., _ => rfl

mutual
theorem shaped_norm {V : List String} : ∀ (t : Term) (a : Bool), Shaped V t → Shaped V (t.normAt a)
  | .lit .., _, _ => trivial
  | .name _, false, _ => trivial
  | .name _, true, _ => ⟨rfl, trivial⟩
  | .entry t, _, h => shaped_norm t true h.2
  | .field t _, a, h => shaped_norm t a h
  | .payload t _ _, a, h => shaped_norm t a h
  | .deref t, a, h => ⟨fun x hx => h.1 x (by rw [← bareName_norm t a]; exact hx), shaped_norm t a h.2⟩
  | .index t i, a, h => ⟨shaped_norm t a h.1, shaped_norm i false h.2⟩
  | .measure t _, a, h => shaped_norm t a h
  | .row _ _ args, _, h => shapedTs_norm args h
  | .add x y, a, h => ⟨shaped_norm x a h.1, shaped_norm y a h.2⟩
  | .sub x y, a, h => ⟨shaped_norm x a h.1, shaped_norm y a h.2⟩
  | .mul x y, a, h => ⟨shaped_norm x a h.1, shaped_norm y a h.2⟩

theorem shapedTs_norm {V : List String} : ∀ ts : Terms, ShapedTs V ts → ShapedTs V (Terms.normAt ts)
  | .nil, _ => trivial
  | .cons t r, h => ⟨shaped_norm t false h.1, shapedTs_norm r h.2⟩
end

mutual
/-- A renaming keeps formation's form. -/
theorem norm_rename {φ : String → Term} (hφ : ∀ y, ∃ v, φ y = .name v) :
    ∀ (t : Term) (a : Bool), (mapT φ t).normAt a = mapT φ (t.normAt a)
  | .lit .., _ => rfl
  | .name y, a => by
    obtain ⟨v, hv⟩ := hφ y
    cases a <;> simp [mapT, Term.normAt, hv]
  | .entry t, _ => norm_rename hφ t true
  | .field t _, a => by simp only [mapT, Term.normAt, norm_rename hφ t a]
  | .payload t _ _, a => by simp only [mapT, Term.normAt, norm_rename hφ t a]
  | .deref t, a => by simp only [mapT, Term.normAt, norm_rename hφ t a]
  | .index t i, a => by simp only [mapT, Term.normAt, norm_rename hφ t a, norm_rename hφ i false]
  | .measure t _, a => by simp only [mapT, Term.normAt, norm_rename hφ t a]
  | .row _ _ args, _ => by simp only [mapT, Term.normAt, normTs_rename hφ args]
  | .add x y, a => by simp only [mapT, Term.normAt, norm_rename hφ x a, norm_rename hφ y a]
  | .sub x y, a => by simp only [mapT, Term.normAt, norm_rename hφ x a, norm_rename hφ y a]
  | .mul x y, a => by simp only [mapT, Term.normAt, norm_rename hφ x a, norm_rename hφ y a]

theorem normTs_rename {φ : String → Term} (hφ : ∀ y, ∃ v, φ y = .name v) :
    ∀ ts : Terms, Terms.normAt (mapTs φ ts) = mapTs φ (Terms.normAt ts)
  | .nil => rfl
  | .cons t r => by simp only [mapTs, Terms.normAt, norm_rename hφ t false, normTs_rename hφ r]
end

mutual
theorem occ_norm : ∀ (t : Term) (a : Bool), Frames.occ (t.normAt a) = Frames.occ t
  | .lit .., _ => rfl
  | .name _, false => rfl
  | .name _, true => rfl
  | .entry t, _ => occ_norm t true
  | .field t _, a => occ_norm t a
  | .payload t _ _, a => occ_norm t a
  | .deref t, a => occ_norm t a
  | .index t i, a => by simp only [Term.normAt, Frames.occ, occ_norm t a, occ_norm i false]
  | .measure t _, a => occ_norm t a
  | .row _ _ args, _ => occs_norm args
  | .add x y, a => by simp only [Term.normAt, Frames.occ, occ_norm x a, occ_norm y a]
  | .sub x y, a => by simp only [Term.normAt, Frames.occ, occ_norm x a, occ_norm y a]
  | .mul x y, a => by simp only [Term.normAt, Frames.occ, occ_norm x a, occ_norm y a]

theorem occs_norm : ∀ ts : Terms, Frames.occs (Terms.normAt ts) = Frames.occs ts
  | .nil => rfl
  | .cons t r => by simp only [Terms.normAt, Frames.occs, occ_norm t false, occs_norm r]
end

end ReadMapProof
end Kernel
