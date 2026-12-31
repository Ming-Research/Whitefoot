module

public import Whitefoot.RelStatements

/-!
# The read lemmas of part L7

Each step of a read and each arm of a term's value, restated in terms of a
few functions of a read so far (`relFlag`, `relValueOf`, `relMeasureOf`), so
that the proofs of `RelProofs.lean` reason about reads rather than about the
arms of `readAt` and `evalVal`; the steps keep the entry flag and take parts,
a referent selection read through `relDerefAt` and a subscript split into
its two arms (`relIndexValue` and a range reference's referent); and a read
with its entry former moved to its root (`Term.normAt`) reads the same
place.
-/

@[expose] public section


namespace Kernel

/-! ## Options and the reads so far -/

theorem rel_bind_some {α β : Type} {x : Option α} {g : α → Option β} {b : β}
    (h : x.bind g = some b) : ∃ a, x = some a ∧ g a = some b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

theorem rel_map_some {α β : Type} {x : Option α} {g : α → β} {b : β}
    (h : x.map g = some b) : ∃ a, x = some a ∧ g a = b := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- A read so far with its entry flag set to `e`. -/
def relFlag {σ : RelSetting} (e : Bool) : ReadSoFar σ → ReadSoFar σ
  | (c, ty, _) => (c, ty, e)

/-- The value a read gives, as a relation reads it, from its read so far. -/
def relValueOf {σ : RelSetting} (x : Option (ReadSoFar σ)) : Option Val :=
  (x.bind fun (c, _, _) => c.value?).map Val.ofOwned

/-- A measure's value, from the read so far of what it measures. -/
def relMeasureOf (σ : RelSetting) (m : String) (x : Option (ReadSoFar σ)) : Option Val :=
  match x with
  | some (c, ty, _) => (c.measure σ ty m).map Val.int
  | none => none

theorem rel_map_flag_flag {σ : RelSetting} (x : Option (ReadSoFar σ)) (e e' : Bool) :
    (x.map (relFlag e)).map (relFlag e') = x.map (relFlag e') := by
  cases x with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, k⟩ := r
    rfl

theorem rel_relValueOf_flag {σ : RelSetting} (x : Option (ReadSoFar σ)) (e : Bool) :
    relValueOf (x.map (relFlag e)) = relValueOf x := by
  cases x with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, k⟩ := r
    rfl

theorem rel_relMeasureOf_flag {σ : RelSetting} (m : String) (x : Option (ReadSoFar σ)) (e : Bool) :
    relMeasureOf σ m (x.map (relFlag e)) = relMeasureOf σ m x := by
  cases x with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, k⟩ := r
    rfl

/-! ## Each step of a read, and each arm of a term's value -/

section Steps

variable (σ : RelSetting) (f : RelFrame σ)

theorem rel_readAt_entry (a : Bool) (t : Term) :
    readAt σ f a (.entry t) = (readAt σ f true t).map (relFlag true) := by
  first
  | rfl
  | (simp only [readAt]
     cases readAt σ f true t with
     | none => rfl
     | some r => obtain ⟨c, ty, e⟩ := r; rfl)

theorem rel_readAt_field (a : Bool) (t : Term) (fl : String) :
    readAt σ f a (.field t fl) = (readAt σ f a t).bind (stepField σ fl) := by
  first | rfl | simp only [readAt]

theorem rel_readAt_payload (a : Bool) (t : Term) (v fl : String) :
    readAt σ f a (.payload t v fl) = (readAt σ f a t).bind (stepPayload σ v fl) := by
  first | rfl | simp only [readAt]

theorem rel_readAt_deref (a : Bool) (t : Term) :
    readAt σ f a (.deref t) = (readAt σ f a t).bind (stepDeref σ f a) := by
  first | rfl | simp only [readAt]

theorem rel_readAt_index_some {a : Bool} {t i : Term} {z : Int}
    (hz : (evalVal σ f i).bind Val.asInt = some z) :
    readAt σ f a (.index t i) = (readAt σ f a t).bind (stepIndex σ z) := by
  simp only [readAt, hz]

theorem rel_readAt_index_none {a : Bool} {t i : Term}
    (hz : (evalVal σ f i).bind Val.asInt = none) : readAt σ f a (.index t i) = none := by
  simp only [readAt, hz]

theorem rel_readAt_lit (a : Bool) (b : Nat) (s : Bool) (z : Int) :
    readAt σ f a (.lit b s z) = none := by
  first | rfl | simp [readAt]

theorem rel_readAt_flt (a : Bool) (w b : Nat) :
    readAt σ f a (.flt w b) = none := by
  first | rfl | simp [readAt]

theorem rel_readAt_measure (a : Bool) (t : Term) (m : String) :
    readAt σ f a (.measure t m) = none := by
  first | rfl | simp [readAt]

theorem rel_readAt_row (a : Bool) (r : String) (tys : List String) (args : Terms) :
    readAt σ f a (.row r tys args) = none := by
  first | rfl | simp [readAt]

theorem rel_readAt_add (a : Bool) (x y : Term) : readAt σ f a (.add x y) = none := by
  first | rfl | simp [readAt]

theorem rel_readAt_sub (a : Bool) (x y : Term) : readAt σ f a (.sub x y) = none := by
  first | rfl | simp [readAt]

theorem rel_readAt_mul (a : Bool) (x y : Term) : readAt σ f a (.mul x y) = none := by
  first | rfl | simp [readAt]

theorem rel_evalVal_field (t : Term) (fl : String) :
    evalVal σ f (.field t fl) = relValueOf (readAt σ f false (.field t fl)) := by
  first | rfl | (simp only [evalVal, readAt]; rfl)

theorem rel_evalVal_payload (t : Term) (v fl : String) :
    evalVal σ f (.payload t v fl) = relValueOf (readAt σ f false (.payload t v fl)) := by
  first | rfl | (simp only [evalVal, readAt]; rfl)

theorem rel_evalVal_deref (t : Term) :
    evalVal σ f (.deref t) = relValueOf (readAt σ f false (.deref t)) := by
  first | rfl | (simp only [evalVal, readAt]; rfl)

theorem rel_evalVal_index (t i : Term) :
    evalVal σ f (.index t i) = relValueOf (readAt σ f false (.index t i)) := by
  cases hz : (evalVal σ f i).bind Val.asInt with
  | none =>
    rw [rel_readAt_index_none σ f hz]
    (simp only [evalVal, hz]) <;> rfl
  | some z =>
    rw [rel_readAt_index_some σ f hz]
    (simp only [evalVal, hz]) <;> rfl

theorem rel_evalVal_measure (t : Term) (m : String) :
    evalVal σ f (.measure t m) = relMeasureOf σ m (readAt σ f false t) := by
  first | rfl | (simp only [evalVal]; rfl)

theorem rel_evalVal_entry_entry (t : Term) :
    evalVal σ f (.entry (.entry t)) = evalVal σ f (.entry t) := by
  first | rfl | simp only [evalVal]

theorem rel_evalVal_entry_measure (t : Term) (m : String) :
    evalVal σ f (.entry (.measure t m)) = relMeasureOf σ m (readAt σ f true t) := by
  first | rfl | (simp only [evalVal]; rfl)

theorem rel_evalVal_entry_field (t : Term) (fl : String) :
    evalVal σ f (.entry (.field t fl)) = relValueOf (readAt σ f true (.field t fl)) := by
  first | rfl | (simp [evalVal]; rfl)

theorem rel_evalVal_entry_payload (t : Term) (v fl : String) :
    evalVal σ f (.entry (.payload t v fl)) = relValueOf (readAt σ f true (.payload t v fl)) := by
  first | rfl | (simp [evalVal]; rfl)

theorem rel_evalVal_entry_deref (t : Term) :
    evalVal σ f (.entry (.deref t)) = relValueOf (readAt σ f true (.deref t)) := by
  first | rfl | (simp [evalVal]; rfl)

theorem rel_evalVal_entry_index (t i : Term) :
    evalVal σ f (.entry (.index t i)) = relValueOf (readAt σ f true (.index t i)) := by
  first | rfl | (simp [evalVal]; rfl)

theorem rel_evalVal_entry_lit (b : Nat) (s : Bool) (z : Int) :
    evalVal σ f (.entry (.lit b s z)) = none := by
  first | rfl | simp [evalVal, readAt]

theorem rel_evalVal_entry_flt (w b : Nat) :
    evalVal σ f (.entry (.flt w b)) = none := by
  first | rfl | simp [evalVal, readAt]

theorem rel_evalVal_entry_row (r : String) (tys : List String) (args : Terms) :
    evalVal σ f (.entry (.row r tys args)) = none := by
  first | rfl | simp [evalVal, readAt]

theorem rel_evalVal_entry_add (x y : Term) : evalVal σ f (.entry (.add x y)) = none := by
  first | rfl | simp [evalVal, readAt]

theorem rel_evalVal_entry_sub (x y : Term) : evalVal σ f (.entry (.sub x y)) = none := by
  first | rfl | simp [evalVal, readAt]

theorem rel_evalVal_entry_mul (x y : Term) : evalVal σ f (.entry (.mul x y)) = none := by
  first | rfl | simp [evalVal, readAt]

end Steps

/-! ## The steps keep the entry flag and take parts -/

theorem rel_stepField_flagFree (σ : RelSetting) (fl : String) :
    ∀ c ty e, stepField σ fl (c, ty, e) = (stepField σ fl (c, ty, false)).map (relFlag e) := by
  intro c ty e
  cases hfl : σ.field ty fl with
  | none => simp [stepField, hfl]
  | some p =>
    obtain ⟨i, ty'⟩ := p
    cases hp : c.part i with
    | none => simp [stepField, hfl, hp]
    | some c' => simp [stepField, hfl, hp, relFlag]

/-- A subscript of a cursor other than a range reference's referent: TYPE-12's
slot map selects one of the parts of the value it holds. -/
def relIndexValue (σ : RelSetting) (z : Int) (c : Cursor) (ty : σ.Ty) (e : Bool) :
    Option (ReadSoFar σ) :=
  match σ.element ty, c.value? with
  | some ty', some w =>
    match σ.slot ty w z with
    | some k => (c.part k (σ.slotsPath ty)).map fun c' => (c', ty', e)
    | none => none
  | _, _ => none

theorem rel_stepIndex_value {σ : RelSetting} {z : Int} {c : Cursor} (ty : σ.Ty) (e : Bool)
    (hc : ∀ s hd, c ≠ .through s hd) : stepIndex σ z (c, ty, e) = relIndexValue σ z c ty e := by
  cases c with
  | through s hd => exact (hc s hd rfl).elim
  | held rt hd => rfl
  | value v => rfl
  | place s p => rfl

theorem rel_indexValue_flagFree (σ : RelSetting) (z : Int) (c : Cursor) (ty : σ.Ty) (e : Bool) :
    relIndexValue σ z c ty e = (relIndexValue σ z c ty false).map (relFlag e) := by
  cases hel : σ.element ty with
  | none => simp [relIndexValue, hel]
  | some ty' =>
    cases hv : c.value? with
    | none => simp [relIndexValue, hel, hv]
    | some w =>
      cases hs : σ.slot ty w z with
      | none => simp [relIndexValue, hel, hv, hs]
      | some k =>
        cases hp : c.part k (σ.slotsPath ty) with
        | none => simp [relIndexValue, hel, hv, hs, hp]
        | some c' => simp [relIndexValue, hel, hv, hs, hp, relFlag]

theorem rel_stepIndex_flagFree (σ : RelSetting) (z : Int) :
    ∀ c ty e, stepIndex σ z (c, ty, e) = (stepIndex σ z (c, ty, false)).map (relFlag e) := by
  intro c ty e
  by_cases hth : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hth
    cases hel : σ.element ty with
    | none => simp [stepIndex, hel]
    | some ty' =>
      cases hx : derefStep hd (.index z.toNat) with
      | none => simp [stepIndex, hel, hx]
      | some x =>
        cases x with
        | inr k => simp [stepIndex, hel, hx]
        | inl p =>
          by_cases hz : 0 ≤ z <;> cases hg : (s.get? p).isSome <;>
            simp [stepIndex, hel, hx, hz, hg, relFlag]
  · have hc : ∀ s hd, c ≠ .through s hd := fun s hd h => hth ⟨s, hd, h⟩
    rw [rel_stepIndex_value ty e hc, rel_stepIndex_value ty false hc]
    exact rel_indexValue_flagFree σ z c ty e

theorem rel_stepPayload_flagFree (σ : RelSetting) (v fl : String) :
    ∀ c ty e, stepPayload σ v fl (c, ty, e) = (stepPayload σ v fl (c, ty, false)).map (relFlag e) := by
  intro c ty e
  cases h1 : σ.variants ty with
  | none => simp [stepPayload, h1]
  | some vs =>
    cases h2 : c.value? with
    | none => simp [stepPayload, h1, h2]
    | some w =>
      cases h3 : indexIn v vs with
      | none => simp [stepPayload, h1, h2, h3]
      | some n =>
        cases h4 : w.tag? with
        | none => simp [stepPayload, h1, h2, h3, h4]
        | some tag =>
          cases h5 : σ.payloadField ty v fl with
          | none => simp [stepPayload, h1, h2, h3, h4, h5]
          | some p =>
            obtain ⟨i, ty'⟩ := p
            cases h6 : c.part i with
            | none => simp [stepPayload, h1, h2, h3, h4, h5, h6]
            | some c' =>
              by_cases h7 : tag = n
              · simp [stepPayload, h1, h2, h3, h4, h5, h6, h7, relFlag]
              · simp [stepPayload, h1, h2, h3, h4, h5, h7]

/-- Where a step that keeps the entry flag gives a read, it gives the same
read with any other flag. -/
theorem rel_flagFree_some {σ : RelSetting} {S : ReadSoFar σ → Option (ReadSoFar σ)}
    (hS : ∀ c ty e, S (c, ty, e) = (S (c, ty, false)).map (relFlag e))
    {c c' : Cursor} {ty ty' : σ.Ty} {e e' : Bool} (h : S (c, ty, e) = some (c', ty', e')) :
    e' = e ∧ ∀ k, S (c, ty, k) = some (c', ty', k) := by
  rw [hS] at h
  obtain ⟨⟨c1, ty1, e1⟩, h1, h2⟩ := rel_map_some h
  have h3 : (c1, ty1, e) = (c', ty', e') := h2
  cases h3
  exact ⟨rfl, fun k => by rw [hS, h1] <;> rfl⟩

theorem rel_bind_flag {σ : RelSetting} {S : ReadSoFar σ → Option (ReadSoFar σ)}
    (hS : ∀ c ty e, S (c, ty, e) = (S (c, ty, false)).map (relFlag e))
    (x : Option (ReadSoFar σ)) (k : Bool) :
    (x.map (relFlag k)).bind S = (x.bind S).map (relFlag k) := by
  cases x with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, e⟩ := r
    show S (c, ty, k) = (S (c, ty, e)).map (relFlag k)
    rw [hS c ty k, hS c ty e, rel_map_flag_flag]

/-! ## A referent selection -/

theorem rel_derefStep_owned (v : Owned) : derefStep (.owned v) .whole = none := rfl

theorem rel_derefStep_ref (p : Place) (keys : List Place) : derefStep (.ref p keys) .whole = some (.inl p) := rfl

theorem rel_derefStep_range (b : RunBase) (es keys : List Place) :
    derefStep (.range b es keys) .whole = none := rfl

/-- The cursor a valid reference's referent selection reaches in the store `s`:
the place a plain reference names, or the referent of a range reference. -/
def relDerefAt (s : Store) : Held → Option Cursor
  | .owned _ => none
  | .ref p _ => some (.place s p)
  | .range b es ks => some (.through s (.range b es ks))

theorem rel_stepDeref_noReferent {σ : RelSetting} {f : RelFrame σ} {a : Bool} {rt : Root}
    {hd : Held} {ty : σ.Ty} {e : Bool} (h : σ.referent ty = none) :
    stepDeref σ f a (.held rt hd, ty, e) = none := by
  simp [stepDeref, h]

theorem rel_stepDeref_invalid {σ : RelSetting} {f : RelFrame σ} {a : Bool} {rt : Root}
    {hd : Held} {ty : σ.Ty} {e : Bool} (h : σ.refValid f.history rt = false) :
    stepDeref σ f a (.held rt hd, ty, e) = none := by
  cases hty : σ.referent ty <;> simp [stepDeref, hty, h]

theorem rel_stepDeref_valid {σ : RelSetting} {f : RelFrame σ} {a : Bool} {rt : Root}
    {hd : Held} {ty ty' : σ.Ty} {e : Bool} (h1 : σ.referent ty = some ty')
    (h2 : σ.refValid f.history rt = true) :
    stepDeref σ f a (.held rt hd, ty, e) =
      (relDerefAt (if a || e then f.entry else f.now) hd).map fun c => (c, ty', e) := by
  cases hd <;>
    simp [stepDeref, h1, h2, relDerefAt, rel_derefStep_owned, rel_derefStep_ref,
      rel_derefStep_range]

theorem rel_bind_deref_flag {σ : RelSetting} (f : RelFrame σ) (a : Bool) (x : Option (ReadSoFar σ)) :
    (x.map (relFlag true)).bind (stepDeref σ f a) = (x.bind (stepDeref σ f true)).map (relFlag true) := by
  cases x with
  | none => rfl
  | some r =>
    obtain ⟨c, ty, e⟩ := r
    show stepDeref σ f a (c, ty, true) = (stepDeref σ f true (c, ty, e)).map (relFlag true)
    cases c with
    | held rt hd =>
      cases hty : σ.referent ty with
      | none =>
        rw [rel_stepDeref_noReferent hty, rel_stepDeref_noReferent hty]
        all_goals rfl
      | some ty' =>
        cases hv : σ.refValid f.history rt with
        | false =>
          rw [rel_stepDeref_invalid hv, rel_stepDeref_invalid hv]
          all_goals rfl
        | true =>
          rw [rel_stepDeref_valid hty hv, rel_stepDeref_valid hty hv]
          cases a <;> cases hd <;> rfl
    | value v => rfl
    | place s p => rfl
    | through s hd => rfl

/-- A referent selection from a read with its entry flag `e`, under a former
`a`, is the selection at the point from the same read with the flag `a || e`. -/
theorem rel_stepDeref_norm {σ : RelSetting} {f : RelFrame σ} {a e0 e : Bool} {c0 c : Cursor}
    {ty0 ty : σ.Ty} (h : stepDeref σ f a (c0, ty0, e0) = some (c, ty, e)) :
    stepDeref σ f false (c0, ty0, a || e0) = some (c, ty, a || e) := by
  cases c0 with
  | held rt hd =>
    cases hty : σ.referent ty0 with
    | none =>
      rw [rel_stepDeref_noReferent hty] at h
      cases h
    | some ty' =>
      cases hv : σ.refValid f.history rt with
      | false =>
        rw [rel_stepDeref_invalid hv] at h
        cases h
      | true =>
        rw [rel_stepDeref_valid hty hv] at h
        rw [rel_stepDeref_valid hty hv]
        obtain ⟨c1, h1, h2⟩ := rel_map_some h
        cases h2
        rw [show ∀ b : Bool, (false || b) = b from fun _ => rfl, h1]
        all_goals rfl
  | value v => simp [stepDeref] at h
  | place s p => simp [stepDeref] at h
  | through s hd => simp [stepDeref] at h

/-- Two frames that give one referent selection at the point from a read with
the flag `a || e` give one selection under the former `a` from it with `e`. -/
theorem rel_stepDeref_agree {σ : RelSetting} {f g : RelFrame σ} (a e : Bool) (c : Cursor) (ty : σ.Ty)
    (H : stepDeref σ f false (c, ty, a || e) = stepDeref σ g false (c, ty, a || e)) :
    stepDeref σ f a (c, ty, e) = stepDeref σ g a (c, ty, e) := by
  cases c with
  | held rt hd =>
    cases hty : σ.referent ty with
    | none => rw [rel_stepDeref_noReferent hty, rel_stepDeref_noReferent hty]
    | some ty' =>
      cases hv : σ.refValid f.history rt <;> cases hw : σ.refValid g.history rt
      · rw [rel_stepDeref_invalid hv, rel_stepDeref_invalid hw]
      · rw [rel_stepDeref_invalid hv, rel_stepDeref_valid hty hw] at H ⊢
        cases hd <;> simp [relDerefAt] at H ⊢
      · rw [rel_stepDeref_valid hty hv, rel_stepDeref_invalid hw] at H ⊢
        cases hd <;> simp [relDerefAt] at H ⊢
      · rw [rel_stepDeref_valid hty hv, rel_stepDeref_valid hty hw] at H ⊢
        cases hd <;> simp [relDerefAt] at H ⊢ <;> first | exact H | simp_all
  | value v => rfl
  | place s p => rfl
  | through s hd => rfl

/-! ## A read with its entry former moved to its root (`Term.normAt`) -/

/-- What a defined read gives, under the former `a`, its form with the former
moved to its root gives at the point, with the flag `a || e`. -/
def RelNormRead (σ : RelSetting) (f : RelFrame σ) (a : Bool) (t : Term) : Prop :=
  ∀ c ty e, readAt σ f a t = some (c, ty, e) → readAt σ f false (t.normAt a) = some (c, ty, a || e)

theorem rel_normRead_name {σ : RelSetting} (f : RelFrame σ) (a : Bool) (x : String) :
    RelNormRead σ f a (.name x) := by
  intro c ty e h
  cases a with
  | false =>
    show readAt σ f false (.name x) = some (c, ty, e)
    exact h
  | true =>
    show readAt σ f false (.entry (.name x)) = some (c, ty, true)
    rw [rel_readAt_entry, h] <;> rfl

theorem rel_normRead_entry {σ : RelSetting} {f : RelFrame σ} {a : Bool} {t : Term}
    (ih : RelNormRead σ f true t) : RelNormRead σ f a (.entry t) := by
  intro c ty e h
  rw [rel_readAt_entry] at h
  obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_map_some h
  have h2 : (c0, ty0, true) = (c, ty, e) := h1
  cases h2
  show readAt σ f false (t.normAt true) = _
  rw [ih _ _ _ h0]
  simp

theorem rel_normRead_field {σ : RelSetting} {f : RelFrame σ} {a : Bool} {t : Term} (fl : String)
    (ih : RelNormRead σ f a t) : RelNormRead σ f a (.field t fl) := by
  intro c ty e h
  rw [rel_readAt_field] at h
  obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
  have hS := rel_flagFree_some (rel_stepField_flagFree σ fl) h1
  show readAt σ f false (.field (t.normAt a) fl) = some (c, ty, a || e)
  rw [rel_readAt_field, ih c0 ty0 e0 h0, hS.1]
  exact hS.2 (a || e0)

theorem rel_normRead_payload {σ : RelSetting} {f : RelFrame σ} {a : Bool} {t : Term} (v fl : String)
    (ih : RelNormRead σ f a t) : RelNormRead σ f a (.payload t v fl) := by
  intro c ty e h
  rw [rel_readAt_payload] at h
  obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
  have hS := rel_flagFree_some (rel_stepPayload_flagFree σ v fl) h1
  show readAt σ f false (.payload (t.normAt a) v fl) = some (c, ty, a || e)
  rw [rel_readAt_payload, ih c0 ty0 e0 h0, hS.1]
  exact hS.2 (a || e0)

theorem rel_normRead_deref {σ : RelSetting} {f : RelFrame σ} {a : Bool} {t : Term}
    (ih : RelNormRead σ f a t) : RelNormRead σ f a (.deref t) := by
  intro c ty e h
  rw [rel_readAt_deref] at h
  obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
  show readAt σ f false (.deref (t.normAt a)) = some (c, ty, a || e)
  rw [rel_readAt_deref, ih c0 ty0 e0 h0]
  exact rel_stepDeref_norm h1

theorem rel_normRead_index {σ : RelSetting} {f : RelFrame σ} {a : Bool} {t i : Term}
    (ih : RelNormRead σ f a t)
    (hi : ∀ v, evalVal σ f i = some v → evalVal σ f (i.normAt false) = some v) :
    RelNormRead σ f a (.index t i) := by
  intro c ty e h
  cases hz : (evalVal σ f i).bind Val.asInt with
  | none =>
    rw [rel_readAt_index_none σ f hz] at h
    cases h
  | some z =>
    rw [rel_readAt_index_some σ f hz] at h
    obtain ⟨⟨c0, ty0, e0⟩, h0, h1⟩ := rel_bind_some h
    have hS := rel_flagFree_some (rel_stepIndex_flagFree σ z) h1
    obtain ⟨vi, hvi, hzi⟩ := rel_bind_some hz
    have hz2 : (evalVal σ f (i.normAt false)).bind Val.asInt = some z := by
      rw [hi vi hvi]
      exact hzi
    show readAt σ f false (.index (t.normAt a) (i.normAt false)) = some (c, ty, a || e)
    rw [rel_readAt_index_some σ f hz2, ih c0 ty0 e0 h0, hS.1]
    exact hS.2 (a || e0)

theorem rel_normRead_none {σ : RelSetting} {f : RelFrame σ} {a : Bool} {t : Term}
    (h0 : readAt σ f a t = none) : RelNormRead σ f a t := by
  intro c ty e h
  rw [h0] at h
  cases h

mutual
/-- A term has the same type in the form formation gives it: the form moves
a former to its root, and a former leaves the type unchanged. -/
theorem rel_typeOf_norm {σ : RelSetting} (ty : String → Option σ.Ty) :
    ∀ (t : Term) (e : Bool), typeOf σ ty (t.normAt e) = typeOf σ ty t
  | .lit _ _ _, _ => by simp only [Term.normAt]
  | .flt _ _, _ => by simp only [Term.normAt]
  | .name x, e => by cases e <;> simp [Term.normAt, typeOf]
  | .entry t, _ => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty t true]
  | .field t _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty t e]
  | .payload t _ _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty t e]
  | .deref t, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty t e]
  | .index t _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty t e]
  | .measure t _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty t e]
  | .row _ _ args, _ => by simp only [Term.normAt, typeOf, rel_typesOf_norm ty args]
  | .add a _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty a e]
  | .sub a _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty a e]
  | .mul a _, e => by simp only [Term.normAt, typeOf, rel_typeOf_norm ty a e]

/-- Operands have the same types in the form formation gives them. -/
theorem rel_typesOf_norm {σ : RelSetting} (ty : String → Option σ.Ty) :
    ∀ (ts : Terms), typesOf σ ty (Terms.normAt ts) = typesOf σ ty ts
  | .nil => by simp only [Terms.normAt]
  | .cons t r => by simp only [Terms.normAt, typesOf, rel_typeOf_norm ty t false, rel_typesOf_norm ty r]
end

mutual
/-- A defined read is its form with the former moved to its root. -/
theorem rel_normRead {σ : RelSetting} (f : RelFrame σ) :
    ∀ (t : Term) (a : Bool), RelNormRead σ f a t
  | .name x, a => rel_normRead_name f a x
  | .entry t, _ => rel_normRead_entry (rel_normRead f t true)
  | .field t fl, a => rel_normRead_field fl (rel_normRead f t a)
  | .payload t v fl, a => rel_normRead_payload v fl (rel_normRead f t a)
  | .deref t, a => rel_normRead_deref (rel_normRead f t a)
  | .index t i, a => rel_normRead_index (rel_normRead f t a) (rel_evalVal_norm f i)
  | .lit b s z, a => rel_normRead_none (rel_readAt_lit σ f a b s z)
  | .flt b p, a => rel_normRead_none (rel_readAt_flt σ f a b p)
  | .measure t m, a => rel_normRead_none (rel_readAt_measure σ f a t m)
  | .row r tys args, a => rel_normRead_none (rel_readAt_row σ f a r tys args)
  | .add x y, a => rel_normRead_none (rel_readAt_add σ f a x y)
  | .sub x y, a => rel_normRead_none (rel_readAt_sub σ f a x y)
  | .mul x y, a => rel_normRead_none (rel_readAt_mul σ f a x y)

/-- A term that has a value has the same value in the form formation gives it. -/
theorem rel_evalVal_norm {σ : RelSetting} (f : RelFrame σ) :
    ∀ (t : Term) (v : Val), evalVal σ f t = some v → evalVal σ f (t.normAt false) = some v
  | .lit _ _ _, _, h => h
  | .flt _ _, _, h => h
  | .name x, v, h => by simpa [Term.normAt] using h
  | .entry t, v, h => rel_evalVal_entry_norm f t v h
  | .field t fl, v, h => by
    rw [rel_evalVal_field] at h
    cases hr : readAt σ f false (.field t fl) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.field (t.normAt false) fl) = some (c, ty, false || e) :=
        rel_normRead_field fl (rel_normRead f t false) c ty e hr
      show evalVal σ f (.field (t.normAt false) fl) = some v
      rw [rel_evalVal_field, hn]
      exact h
  | .payload t w fl, v, h => by
    rw [rel_evalVal_payload] at h
    cases hr : readAt σ f false (.payload t w fl) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.payload (t.normAt false) w fl) = some (c, ty, false || e) :=
        rel_normRead_payload w fl (rel_normRead f t false) c ty e hr
      show evalVal σ f (.payload (t.normAt false) w fl) = some v
      rw [rel_evalVal_payload, hn]
      exact h
  | .deref t, v, h => by
    rw [rel_evalVal_deref] at h
    cases hr : readAt σ f false (.deref t) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.deref (t.normAt false)) = some (c, ty, false || e) :=
        rel_normRead_deref (rel_normRead f t false) c ty e hr
      show evalVal σ f (.deref (t.normAt false)) = some v
      rw [rel_evalVal_deref, hn]
      exact h
  | .index t i, v, h => by
    rw [rel_evalVal_index] at h
    cases hr : readAt σ f false (.index t i) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.index (t.normAt false) (i.normAt false)) = some (c, ty, false || e) :=
        rel_normRead_index (rel_normRead f t false) (rel_evalVal_norm f i) c ty e hr
      show evalVal σ f (.index (t.normAt false) (i.normAt false)) = some v
      rw [rel_evalVal_index, hn]
      exact h
  | .measure t m, v, h => by
    rw [rel_evalVal_measure] at h
    cases hr : readAt σ f false t with
    | none => rw [hr] at h; simp [relMeasureOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn := rel_normRead f t false c ty e hr
      show evalVal σ f (.measure (t.normAt false) m) = some v
      rw [rel_evalVal_measure, hn]
      exact h
  | .row r tys args, v, h => by
    cases hts : tys.mapM σ.named with
    | none => simp [evalVal, hts] at h
    | some ts =>
      cases hats : typesOf σ f.tyOf args with
      | none => simp [evalVal, hts, hats] at h
      | some ats =>
        cases hvs : evalVals σ f args with
        | none => simp [evalVal, hts, hats, hvs] at h
        | some vs =>
          simp only [evalVal, hts, hats, hvs] at h
          show evalVal σ f (.row r tys (Terms.normAt args)) = some v
          simp only [evalVal, hts, rel_typesOf_norm f.tyOf args, hats, rel_evalVals_norm f args vs hvs]
          exact h
  | .add x y, v, h => by
    cases hx : (evalVal σ f x).bind Val.asInt with
    | none => simp [evalVal, hx] at h
    | some zx =>
      cases hy : (evalVal σ f y).bind Val.asInt with
      | none => simp [evalVal, hx, hy] at h
      | some zy =>
        simp only [evalVal, hx, hy] at h
        obtain ⟨vx, hvx, hzx⟩ := rel_bind_some hx
        obtain ⟨vy, hvy, hzy⟩ := rel_bind_some hy
        have hx' : (evalVal σ f (x.normAt false)).bind Val.asInt = some zx := by
          rw [rel_evalVal_norm f x vx hvx]
          exact hzx
        have hy' : (evalVal σ f (y.normAt false)).bind Val.asInt = some zy := by
          rw [rel_evalVal_norm f y vy hvy]
          exact hzy
        show evalVal σ f (.add (x.normAt false) (y.normAt false)) = some v
        simp only [evalVal, hx', hy']
        exact h
  | .sub x y, v, h => by
    cases hx : (evalVal σ f x).bind Val.asInt with
    | none => simp [evalVal, hx] at h
    | some zx =>
      cases hy : (evalVal σ f y).bind Val.asInt with
      | none => simp [evalVal, hx, hy] at h
      | some zy =>
        simp only [evalVal, hx, hy] at h
        obtain ⟨vx, hvx, hzx⟩ := rel_bind_some hx
        obtain ⟨vy, hvy, hzy⟩ := rel_bind_some hy
        have hx' : (evalVal σ f (x.normAt false)).bind Val.asInt = some zx := by
          rw [rel_evalVal_norm f x vx hvx]
          exact hzx
        have hy' : (evalVal σ f (y.normAt false)).bind Val.asInt = some zy := by
          rw [rel_evalVal_norm f y vy hvy]
          exact hzy
        show evalVal σ f (.sub (x.normAt false) (y.normAt false)) = some v
        simp only [evalVal, hx', hy']
        exact h
  | .mul x y, v, h => by
    cases hx : (evalVal σ f x).bind Val.asInt with
    | none => simp [evalVal, hx] at h
    | some zx =>
      cases hy : (evalVal σ f y).bind Val.asInt with
      | none => simp [evalVal, hx, hy] at h
      | some zy =>
        simp only [evalVal, hx, hy] at h
        obtain ⟨vx, hvx, hzx⟩ := rel_bind_some hx
        obtain ⟨vy, hvy, hzy⟩ := rel_bind_some hy
        have hx' : (evalVal σ f (x.normAt false)).bind Val.asInt = some zx := by
          rw [rel_evalVal_norm f x vx hvx]
          exact hzx
        have hy' : (evalVal σ f (y.normAt false)).bind Val.asInt = some zy := by
          rw [rel_evalVal_norm f y vy hvy]
          exact hzy
        show evalVal σ f (.mul (x.normAt false) (y.normAt false)) = some v
        simp only [evalVal, hx', hy']
        exact h

/-- A read under the entry former that has a value has the same value in the
form formation gives it. -/
theorem rel_evalVal_entry_norm {σ : RelSetting} (f : RelFrame σ) :
    ∀ (t : Term) (v : Val), evalVal σ f (.entry t) = some v → evalVal σ f (t.normAt true) = some v
  | .lit b s z, v, h => by rw [rel_evalVal_entry_lit] at h; cases h
  | .flt b p, v, h => by rw [rel_evalVal_entry_flt] at h; cases h
  | .name _, _, h => h
  | .entry t, v, h => by
    rw [rel_evalVal_entry_entry] at h
    exact rel_evalVal_entry_norm f t v h
  | .field t fl, v, h => by
    rw [rel_evalVal_entry_field] at h
    cases hr : readAt σ f true (.field t fl) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.field (t.normAt true) fl) = some (c, ty, true || e) :=
        rel_normRead_field fl (rel_normRead f t true) c ty e hr
      show evalVal σ f (.field (t.normAt true) fl) = some v
      rw [rel_evalVal_field, hn]
      exact h
  | .payload t w fl, v, h => by
    rw [rel_evalVal_entry_payload] at h
    cases hr : readAt σ f true (.payload t w fl) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.payload (t.normAt true) w fl) = some (c, ty, true || e) :=
        rel_normRead_payload w fl (rel_normRead f t true) c ty e hr
      show evalVal σ f (.payload (t.normAt true) w fl) = some v
      rw [rel_evalVal_payload, hn]
      exact h
  | .deref t, v, h => by
    rw [rel_evalVal_entry_deref] at h
    cases hr : readAt σ f true (.deref t) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.deref (t.normAt true)) = some (c, ty, true || e) :=
        rel_normRead_deref (rel_normRead f t true) c ty e hr
      show evalVal σ f (.deref (t.normAt true)) = some v
      rw [rel_evalVal_deref, hn]
      exact h
  | .index t i, v, h => by
    rw [rel_evalVal_entry_index] at h
    cases hr : readAt σ f true (.index t i) with
    | none => rw [hr] at h; simp [relValueOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn : readAt σ f false (.index (t.normAt true) (i.normAt false)) = some (c, ty, true || e) :=
        rel_normRead_index (rel_normRead f t true) (rel_evalVal_norm f i) c ty e hr
      show evalVal σ f (.index (t.normAt true) (i.normAt false)) = some v
      rw [rel_evalVal_index, hn]
      exact h
  | .measure t m, v, h => by
    rw [rel_evalVal_entry_measure] at h
    cases hr : readAt σ f true t with
    | none => rw [hr] at h; simp [relMeasureOf] at h
    | some r =>
      obtain ⟨c, ty, e⟩ := r
      rw [hr] at h
      have hn := rel_normRead f t true c ty e hr
      show evalVal σ f (.measure (t.normAt true) m) = some v
      rw [rel_evalVal_measure, hn]
      exact h
  | .row r tys args, v, h => by rw [rel_evalVal_entry_row] at h; cases h
  | .add x y, v, h => by rw [rel_evalVal_entry_add] at h; cases h
  | .sub x y, v, h => by rw [rel_evalVal_entry_sub] at h; cases h
  | .mul x y, v, h => by rw [rel_evalVal_entry_mul] at h; cases h

/-- Operands that have values have the same values in the form formation
gives them. -/
theorem rel_evalVals_norm {σ : RelSetting} (f : RelFrame σ) :
    ∀ (ts : Terms) (vs : List Val), evalVals σ f ts = some vs → evalVals σ f (Terms.normAt ts) = some vs
  | .nil, _, h => h
  | .cons t r, vs, h => by
    cases ht : evalVal σ f t with
    | none => simp [evalVals, ht] at h
    | some v =>
      cases hr : evalVals σ f r with
      | none => simp [evalVals, ht, hr] at h
      | some vs' =>
        simp only [evalVals, ht, hr] at h
        show evalVals σ f (.cons (t.normAt false) (Terms.normAt r)) = some vs
        simp only [evalVals, rel_evalVal_norm f t v ht, rel_evalVals_norm f r vs' hr]
        exact h
end

/-! ## What a variant atom tests -/

theorem Term.isRow_of_isRead {t : Term} (h : t.isRead = true) : t.isRow = false := by
  cases t <;> first | rfl | (simp [Term.isRead] at h)

theorem Term.isRow_of_isOperand {t : Term} (h : t.isOperand = true) : t.isRow = false := by
  cases t <;> first | rfl | (simp [Term.isOperand, Term.isRead] at h)

theorem Term.isOperand_of_isRead {t : Term} (h : t.isRead = true) : t.isOperand = true := by
  cases t <;> first | rfl | exact h

theorem Term.isRow_of_ne {t : Term} (h : ∀ q tys args, t ≠ .row q tys args) : t.isRow = false := by
  cases t <;> first | rfl | exact absurd rfl (h _ _ _)

/-- Terms of one kind with one type, one value and one read have one operand
of a variant atom. -/
theorem variantOperand_congr {σ : RelSetting} {f g : RelFrame σ} {t u : Term} (hk : t.isRow = u.isRow)
    (ht : typeOf σ f.tyOf t = typeOf σ g.tyOf u) (hv : evalVal σ f t = evalVal σ g u)
    (hr : readAt σ f false t = readAt σ g false u) : variantOperand σ f t = variantOperand σ g u := by
  simp only [variantOperand, hk, ht, hv, hr]

/-- Of a term that is no row, the read alone decides the operand. -/
theorem variantOperand_read {σ : RelSetting} {f g : RelFrame σ} {t u : Term}
    (hr : readAt σ f false t = readAt σ g false u) (ht : t.isRow = false) (hu : u.isRow = false) :
    variantOperand σ f t = variantOperand σ g u := by
  simp only [variantOperand, ht, hu, hr, Bool.false_eq_true, ↓reduceIte]

end Kernel
