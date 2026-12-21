import Whitefoot.StateProof.Basics

/-!
# A routed postcondition read through its route's payload (#903)

Piece 10 of part L8 reads a routed postcondition in two frames: the frame of
the return with each of the route's field binders a root of its own holding
that field of the result's payload, where the exit's state derives it, and
the frame of the return alone, where `Ensures.atResult` reads each binder as
the payload read `r.V.f` of the result. The two frames share their stores and
history, so this simulation needs neither the formation of the clause nor
any premise on the setting: a name and its image are read alike when they
read one place, or one value, which a binder and the payload read are
(`RR`). Each name a term contains read alike as its image (`NRT`), the term
and its image are read alike, in the form formation gives them too
(`sim1`, `sim2`); the reads the image forms are defined only where the term's
are (`defT`); a relation has one truth value (`simR`); and a range clause,
its bound variables renamed apart from the substitution as `Stated.substMany`
renames them, holds in the second frame where it holds in the first
(`walkR`, `holds_subst`). The renaming lemmas are part L7's
(`RelSubstitution.lean`).
-/

namespace Kernel
namespace RouteSubst

open RelSubst

variable {σ : RelSetting}

/-! ## Reads so far that read one value -/

/-- A cursor that reads the value `w` and no place: a part of a value, or a
root holding the value. -/
abbrev OwnedAt (c : Cursor) (w : Owned) : Prop := c = .value w ∨ ∃ r, c = .held r (.owned w)

theorem ownedAt_value {c : Cursor} {w : Owned} (h : OwnedAt c w) : c.value? = some w := by
  rcases h with rfl | ⟨r, rfl⟩ <;> rfl

theorem ownedAt_part {c : Cursor} {w : Owned} (h : OwnedAt c w) (i : Nat) (pre : Path) :
    c.part i pre = (w.at? (pre ++ [i])).map Cursor.value := by
  rcases h with rfl | ⟨r, rfl⟩ <;> rfl

theorem ownedAt_measure {c : Cursor} {w : Owned} (h : OwnedAt c w) (ty : σ.Ty) (m : String) :
    c.measure σ ty m = σ.measure ty m w := by
  rcases h with rfl | ⟨r, rfl⟩
  · first | rfl | simp [Cursor.measure, Cursor.value?]
  · first | rfl | simp [Cursor.measure, Cursor.value?]

theorem ownedAt_noThrough {c : Cursor} {w : Owned} (h : OwnedAt c w) : ∀ s hd, c ≠ .through s hd :=
  noThrough_of_value (ownedAt_value h)

/-- A referent selection from a value reads nothing. -/
theorem own_deref (F : RelFrame σ) (a : Bool) {c : Cursor} {w : Owned} (h : OwnedAt c w) (ty : σ.Ty)
    (e : Bool) : stepDeref σ F a (c, ty, e) = none := by
  rcases h with rfl | ⟨r, rfl⟩
  · simp [stepDeref]
  · cases hty : σ.referent ty with
    | none => exact rel_stepDeref_noReferent hty
    | some ty' =>
      cases hv : σ.refValid F.history r with
      | false => exact rel_stepDeref_invalid hv
      | true =>
        rw [rel_stepDeref_valid hty hv]
        rfl

/-- Two reads so far read alike: one read, or each reading the same value
and no place, with one type and one entry flag. -/
abbrev RR (o1 o2 : Option (ReadSoFar σ)) : Prop :=
  o1 = o2 ∨ ∃ c1 c2 ty e w, o1 = some (c1, ty, e) ∧ o2 = some (c2, ty, e) ∧ OwnedAt c1 w ∧ OwnedAt c2 w

theorem rr_partStep (parents : σ.Ty → Path) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (partStep parents sel)) (o2.bind (partStep parents sel)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · exact Or.inl rfl
  · refine Or.inl ?_
    show partStep parents sel (c1, ty, e) = partStep parents sel (c2, ty, e)
    simp only [partStep, ownedAt_value h1, ownedAt_value h2, ownedAt_part h1, ownedAt_part h2]

theorem rr_field (fl : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (stepField σ fl)) (o2.bind (stepField σ fl)) := by
  rw [stepField_eq]
  exact rr_partStep _ _ h

theorem rr_payload (v fl : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (stepPayload σ v fl)) (o2.bind (stepPayload σ v fl)) := by
  rw [stepPayload_eq]
  exact rr_partStep _ _ h

theorem rr_index (z : Int) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.bind (stepIndex σ z)) (o2.bind (stepIndex σ z)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · exact Or.inl rfl
  · refine Or.inl ?_
    show stepIndex σ z (c1, ty, e) = stepIndex σ z (c2, ty, e)
    rw [stepIndex_plain z c1 ty e (ownedAt_noThrough h1), stepIndex_plain z c2 ty e (ownedAt_noThrough h2),
      plainIndex_eq]
    simp only [partStep, ownedAt_value h1, ownedAt_value h2, ownedAt_part h1, ownedAt_part h2]

/-- Two frames with one store at entry, one at the point and one history. -/
structure Same (F1 F2 : RelFrame σ) : Prop where
  entry : F1.entry = F2.entry
  now : F1.now = F2.now
  history : F1.history = F2.history

theorem Same.bind {F1 F2 : RelFrame σ} (h : Same F1 F2) (x v : String) (z : Int) :
    Same (F1.bind x z) (F2.bind v z) :=
  ⟨h.entry, h.now, h.history⟩

theorem Same.deref {F1 F2 : RelFrame σ} (h : Same F1 F2) (a : Bool) (r : ReadSoFar σ) :
    stepDeref σ F1 a r = stepDeref σ F2 a r := by
  obtain ⟨c, ty, e⟩ := r
  simp only [stepDeref, h.entry, h.now, h.history]

theorem rr_deref {F1 F2 : RelFrame σ} (hs : Same F1 F2) (a : Bool) {o1 o2 : Option (ReadSoFar σ)}
    (h : RR o1 o2) : RR (o1.bind (stepDeref σ F1 a)) (o2.bind (stepDeref σ F2 a)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · refine Or.inl ?_
    cases o1 with
    | none => rfl
    | some r => exact hs.deref a r
  · refine Or.inl ?_
    show stepDeref σ F1 a (c1, ty, e) = stepDeref σ F2 a (c2, ty, e)
    rw [own_deref F1 a h1, own_deref F2 a h2]

theorem rr_flag (k : Bool) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    RR (o1.map (relFlag k)) (o2.map (relFlag k)) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c1, c2, ty, k, w, rfl, rfl, h1, h2⟩

theorem rr_isSome {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) : o1.isSome = o2.isSome := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, -, -⟩ <;> rfl

theorem rr_value {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) : relValueOf o1 = relValueOf o2 := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · have e1 : relValueOf (some (c1, ty, e)) = (c1.value?).map Val.ofOwned := rfl
    have e2 : relValueOf (some (c2, ty, e)) = (c2.value?).map Val.ofOwned := rfl
    rw [e1, e2, ownedAt_value h1, ownedAt_value h2]

theorem rr_curV {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    o1.bind (fun r => r.1.value?) = o2.bind (fun r => r.1.value?) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · show c1.value? = c2.value?
    rw [ownedAt_value h1, ownedAt_value h2]

theorem rr_measure (m : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    relMeasureOf σ m o1 = relMeasureOf σ m o2 := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · have e1 : relMeasureOf σ m (some (c1, ty, e)) = (c1.measure σ ty m).map Val.int := rfl
    have e2 : relMeasureOf σ m (some (c2, ty, e)) = (c2.measure σ ty m).map Val.int := rfl
    rw [e1, e2, ownedAt_measure h1, ownedAt_measure h2]

theorem rr_isV (neg : Bool) (v : String) {o1 o2 : Option (ReadSoFar σ)} (h : RR o1 o2) :
    o1.bind (isVOf σ neg v) = o2.bind (isVOf σ neg v) := by
  rcases h with rfl | ⟨c1, c2, ty, e, w, rfl, rfl, h1, h2⟩
  · rfl
  · show isVOf σ neg v (c1, ty, e) = isVOf σ neg v (c2, ty, e)
    simp only [isVOf, ownedAt_value h1, ownedAt_value h2]

theorem rr_readIndex {F1 F2 : RelFrame σ} {a : Bool} {u u' i i' : Term}
    (hu : RR (readAt σ F1 a u) (readAt σ F2 a u')) (hi : evalVal σ F1 i = evalVal σ F2 i') :
    RR (readAt σ F1 a (.index u i)) (readAt σ F2 a (.index u' i')) := by
  cases hz : (evalVal σ F1 i).bind Val.asInt with
  | none =>
    have hz2 : (evalVal σ F2 i').bind Val.asInt = none := by rw [← hi]; exact hz
    rw [rel_readAt_index_none σ F1 hz, rel_readAt_index_none σ F2 hz2]
    exact Or.inl rfl
  | some z =>
    have hz2 : (evalVal σ F2 i').bind Val.asInt = some z := by rw [← hi]; exact hz
    rw [rel_readAt_index_some σ F1 hz, rel_readAt_index_some σ F2 hz2]
    exact rr_index z hu

/-! ## A name read alike as its image -/

/-- The name `y` read in the first frame as the term `u` is read in the
second: one type, reads read alike under each former, one value, and the
same in the form formation gives them; `u` is a name or a payload read of
one. -/
structure NRT (F1 F2 : RelFrame σ) (y : String) (u : Term) : Prop where
  ty : F1.tyOf y = typeOf σ F2.tyOf u
  rd : ∀ a, RR (readAt σ F1 a (.name y)) (readAt σ F2 a u)
  val : evalVal σ F1 (.name y) = evalVal σ F2 u
  ent : evalVal σ F1 (.entry (.name y)) = evalVal σ F2 (.entry u)
  nrd : ∀ e, RR (readAt σ F1 false ((Term.name y).normAt e)) (readAt σ F2 false (u.normAt e))
  nval : ∀ e, evalVal σ F1 ((Term.name y).normAt e) = evalVal σ F2 (u.normAt e)
  shape : (∃ x, u = .name x) ∨ (∃ x v fl, u = .payload (.name x) v fl)

theorem nrt_congr {F1 F2 : RelFrame σ} {y : String} {u u' : Term} (he : u = u') (h : NRT F1 F2 y u') :
    NRT F1 F2 y u := by
  rw [he]
  exact h

theorem isRead_shape {u : Term} (h : (∃ x, u = .name x) ∨ (∃ x v fl, u = .payload (.name x) v fl)) :
    u.isRead = true := by
  rcases h with ⟨x, rfl⟩ | ⟨x, v, fl, rfl⟩ <;> rfl

theorem ends_shape {u : Term} (h : (∃ x, u = .name x) ∨ (∃ x v fl, u = .payload (.name x) v fl)) :
    u.endsInMeasure = false := by
  rcases h with ⟨x, rfl⟩ | ⟨x, v, fl, rfl⟩ <;> rfl

/-! ## The simulation -/

mutual
/-- A term whose names are each read alike as their images is read alike as
its image: its reads under each former, its value, and its value under the
entry former. -/
theorem sim1 {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ t : Term, (∀ y ∈ Frames.occ t, NRT F1 F2 y (φ y)) →
      (∀ a, RR (readAt σ F1 a t) (readAt σ F2 a (mapT φ t))) ∧
      evalVal σ F1 t = evalVal σ F2 (mapT φ t) ∧
      evalVal σ F1 (.entry t) = evalVal σ F2 (.entry (mapT φ t))
  | .lit b s z, _ => by
    simp only [mapT]
    refine ⟨fun a => ?_, rfl, ?_⟩
    · rw [rel_readAt_lit, rel_readAt_lit]
      exact Or.inl rfl
    · rw [rel_evalVal_entry_lit, rel_evalVal_entry_lit]
  | .name y, hN => by
    have h := hN y (by simp [Frames.occ])
    exact ⟨h.rd, h.val, h.ent⟩
  | .entry u, hN => by
    obtain ⟨ihr, -, ihe⟩ := sim1 hs u hN
    simp only [mapT]
    refine ⟨fun a => ?_, ihe, ?_⟩
    · rw [rel_readAt_entry, rel_readAt_entry]
      exact rr_flag true (ihr true)
    · rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
      exact ihe
  | .field u fl, hN => by
    obtain ⟨ihr, -, -⟩ := sim1 hs u hN
    simp only [mapT]
    have hr : ∀ a, RR (readAt σ F1 a (.field u fl)) (readAt σ F2 a (.field (mapT φ u) fl)) := by
      intro a
      rw [rel_readAt_field, rel_readAt_field]
      exact rr_field fl (ihr a)
    refine ⟨hr, ?_, ?_⟩
    · rw [rel_evalVal_field, rel_evalVal_field]
      exact rr_value (hr false)
    · rw [rel_evalVal_entry_field, rel_evalVal_entry_field]
      exact rr_value (hr true)
  | .payload u v fl, hN => by
    obtain ⟨ihr, -, -⟩ := sim1 hs u hN
    simp only [mapT]
    have hr : ∀ a, RR (readAt σ F1 a (.payload u v fl)) (readAt σ F2 a (.payload (mapT φ u) v fl)) := by
      intro a
      rw [rel_readAt_payload, rel_readAt_payload]
      exact rr_payload v fl (ihr a)
    refine ⟨hr, ?_, ?_⟩
    · rw [rel_evalVal_payload, rel_evalVal_payload]
      exact rr_value (hr false)
    · rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload]
      exact rr_value (hr true)
  | .deref u, hN => by
    obtain ⟨ihr, -, -⟩ := sim1 hs u hN
    simp only [mapT]
    have hr : ∀ a, RR (readAt σ F1 a (.deref u)) (readAt σ F2 a (.deref (mapT φ u))) := by
      intro a
      rw [rel_readAt_deref, rel_readAt_deref]
      exact rr_deref hs a (ihr a)
    refine ⟨hr, ?_, ?_⟩
    · rw [rel_evalVal_deref, rel_evalVal_deref]
      exact rr_value (hr false)
    · rw [rel_evalVal_entry_deref, rel_evalVal_entry_deref]
      exact rr_value (hr true)
  | .index u i, hN => by
    obtain ⟨ihr, -, -⟩ := sim1 hs u (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, ihv, -⟩ := sim1 hs i (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT]
    have hr : ∀ a, RR (readAt σ F1 a (.index u i)) (readAt σ F2 a (.index (mapT φ u) (mapT φ i))) :=
      fun a => rr_readIndex (ihr a) ihv
    refine ⟨hr, ?_, ?_⟩
    · rw [rel_evalVal_index, rel_evalVal_index]
      exact rr_value (hr false)
    · rw [rel_evalVal_entry_index, rel_evalVal_entry_index]
      exact rr_value (hr true)
  | .measure u m, hN => by
    obtain ⟨ihr, -, -⟩ := sim1 hs u hN
    simp only [mapT]
    refine ⟨fun a => ?_, ?_, ?_⟩
    · rw [rel_readAt_measure, rel_readAt_measure]
      exact Or.inl rfl
    · rw [rel_evalVal_measure, rel_evalVal_measure]
      exact rr_measure m (ihr false)
    · rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure]
      exact rr_measure m (ihr true)
  | .row r tys args, hN => by
    have hargs := sim1s hs args hN
    have hts : typesOf σ F1.tyOf args = typesOf σ F2.tyOf (mapTs φ args) :=
      typesOf_map φ args (fun y hy => (hN y hy).ty)
    simp only [mapT]
    refine ⟨fun a => ?_, ?_, ?_⟩
    · rw [rel_readAt_row, rel_readAt_row]
      exact Or.inl rfl
    · simp only [evalVal, hargs, hts]
    · rw [rel_evalVal_entry_row, rel_evalVal_entry_row]
  | .add a b, hN => by
    obtain ⟨-, ha, -⟩ := sim1 hs a (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb, -⟩ := sim1 hs b (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [rel_readAt_add, rel_readAt_add]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
    · rw [rel_evalVal_entry_add, rel_evalVal_entry_add]
  | .sub a b, hN => by
    obtain ⟨-, ha, -⟩ := sim1 hs a (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb, -⟩ := sim1 hs b (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [rel_readAt_sub, rel_readAt_sub]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
    · rw [rel_evalVal_entry_sub, rel_evalVal_entry_sub]
  | .mul a b, hN => by
    obtain ⟨-, ha, -⟩ := sim1 hs a (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb, -⟩ := sim1 hs b (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT]
    refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [rel_readAt_mul, rel_readAt_mul]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
    · rw [rel_evalVal_entry_mul, rel_evalVal_entry_mul]

/-- The same, for operands' values. -/
theorem sim1s {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ ts : Terms, (∀ y ∈ Frames.occs ts, NRT F1 F2 y (φ y)) →
      evalVals σ F1 ts = evalVals σ F2 (mapTs φ ts)
  | .nil, _ => rfl
  | .cons t r, hN => by
    obtain ⟨-, ht, -⟩ := sim1 hs t (fun y hy => hN y (by simp [Frames.occs, hy]))
    have hr := sim1s hs r (fun y hy => hN y (by simp [Frames.occs, hy]))
    simp only [mapTs, evalVals, ht, hr]
end

mutual
/-- The same, in the form formation gives the term and its image: their
reads at the point and their values. -/
theorem sim2 {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ (t : Term) (e : Bool), (∀ y ∈ Frames.occ t, NRT F1 F2 y (φ y)) →
      RR (readAt σ F1 false (t.normAt e)) (readAt σ F2 false ((mapT φ t).normAt e)) ∧
      evalVal σ F1 (t.normAt e) = evalVal σ F2 ((mapT φ t).normAt e)
  | .lit b s z, e, _ => by
    simp only [mapT, Term.normAt]
    refine ⟨?_, rfl⟩
    rw [rel_readAt_lit, rel_readAt_lit]
    exact Or.inl rfl
  | .name y, e, hN => by
    have h := hN y (by simp [Frames.occ])
    exact ⟨h.nrd e, h.nval e⟩
  | .entry u, _, hN => by
    simp only [mapT, Term.normAt]
    exact sim2 hs u true hN
  | .field u fl, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.field (u.normAt e) fl))
        (readAt σ F2 false (.field ((mapT φ u).normAt e) fl)) := by
      rw [rel_readAt_field, rel_readAt_field]
      exact rr_field fl ihr
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_field, rel_evalVal_field]
    exact rr_value hr
  | .payload u v fl, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.payload (u.normAt e) v fl))
        (readAt σ F2 false (.payload ((mapT φ u).normAt e) v fl)) := by
      rw [rel_readAt_payload, rel_readAt_payload]
      exact rr_payload v fl ihr
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_payload, rel_evalVal_payload]
    exact rr_value hr
  | .deref u, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.deref (u.normAt e)))
        (readAt σ F2 false (.deref ((mapT φ u).normAt e))) := by
      rw [rel_readAt_deref, rel_readAt_deref]
      exact rr_deref hs false ihr
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_deref, rel_evalVal_deref]
    exact rr_value hr
  | .index u i, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, ihv⟩ := sim2 hs i false (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    have hr : RR (readAt σ F1 false (.index (u.normAt e) (i.normAt false)))
        (readAt σ F2 false (.index ((mapT φ u).normAt e) ((mapT φ i).normAt false))) :=
      rr_readIndex ihr ihv
    refine ⟨hr, ?_⟩
    rw [rel_evalVal_index, rel_evalVal_index]
    exact rr_value hr
  | .measure u m, e, hN => by
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_measure, rel_readAt_measure]
      exact Or.inl rfl
    · rw [rel_evalVal_measure, rel_evalVal_measure]
      exact rr_measure m ihr
  | .row r tys args, e, hN => by
    have hargs := sim2s hs args hN
    have hts : typesOf σ F1.tyOf (Terms.normAt args) = typesOf σ F2.tyOf (Terms.normAt (mapTs φ args)) := by
      rw [rel_typesOf_norm, rel_typesOf_norm]
      exact typesOf_map φ args (fun y hy => (hN y hy).ty)
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_row, rel_readAt_row]
      exact Or.inl rfl
    · simp only [evalVal, hargs, hts]
  | .add a b, e, hN => by
    obtain ⟨-, ha⟩ := sim2 hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb⟩ := sim2 hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_add, rel_readAt_add]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
  | .sub a b, e, hN => by
    obtain ⟨-, ha⟩ := sim2 hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb⟩ := sim2 hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_sub, rel_readAt_sub]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]
  | .mul a b, e, hN => by
    obtain ⟨-, ha⟩ := sim2 hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
    obtain ⟨-, hb⟩ := sim2 hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
    simp only [mapT, Term.normAt]
    refine ⟨?_, ?_⟩
    · rw [rel_readAt_mul, rel_readAt_mul]
      exact Or.inl rfl
    · simp only [evalVal, ha, hb]

/-- The same, for operands' values. -/
theorem sim2s {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ ts : Terms, (∀ y ∈ Frames.occs ts, NRT F1 F2 y (φ y)) →
      evalVals σ F1 (Terms.normAt ts) = evalVals σ F2 (Terms.normAt (mapTs φ ts))
  | .nil, _ => rfl
  | .cons t r, hN => by
    obtain ⟨-, ht⟩ := sim2 hs t false (fun y hy => hN y (by simp [Frames.occs, hy]))
    have hr := sim2s hs r (fun y hy => hN y (by simp [Frames.occs, hy]))
    simp only [mapTs, Terms.normAt, evalVals, ht, hr]
end

/-! ## The reads a term forms are defined where its image's are -/

theorem definedIn_step (F : RelFrame σ) (t : Term) (hs : t.hasStep = true) (hm : t.endsInMeasure = false) :
    t.definedIn σ F = (readAt σ F false t).isSome := by
  simp [Term.definedIn, hs, hm]

theorem definedIn_meas (F : RelFrame σ) (t : Term) (hs : t.hasStep = true) (hm : t.endsInMeasure = true) :
    t.definedIn σ F = (evalVal σ F t).isSome := by
  simp [Term.definedIn, hs, hm]

mutual
/-- Each read a term forms, in the form formation gives it, is defined in
the first frame where each read its image forms is defined in the second. -/
theorem defT {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ (t : Term) (e : Bool), (∀ y ∈ Frames.occ t, NRT F1 F2 y (φ y)) →
      (∀ r ∈ ((mapT φ t).normAt e).formedReads, r.definedIn σ F2 = true) →
      ∀ r ∈ (t.normAt e).formedReads, r.definedIn σ F1 = true
  | .lit .., _, _, _ => by
    intro r hr
    simp [Term.normAt, Term.formedReads] at hr
  | .name y, e, _, _ => by
    intro r hr
    cases e
    · simp [Term.normAt, Term.formedReads] at hr
      subst hr
      exact definedIn_noStep F1 (.name y) rfl
    · simp [Term.normAt, Term.formedReads] at hr
      subst hr
      exact definedIn_noStep F1 (.entry (.name y)) rfl
  | .entry u, _, hN, h => by
    simp only [mapT, Term.normAt] at h ⊢
    exact defT hs u true hN h
  | .field u fl, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.field ((mapT φ u).normAt e) fl) rfl rfl, rel_readAt_field] at hd
      rw [definedIn_step F1 (.field (u.normAt e) fl) rfl rfl, rel_readAt_field, rr_isSome (rr_field fl ihr)]
      exact hd
  | .payload u v fl, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.payload ((mapT φ u).normAt e) v fl) rfl rfl, rel_readAt_payload] at hd
      rw [definedIn_step F1 (.payload (u.normAt e) v fl) rfl rfl, rel_readAt_payload,
        rr_isSome (rr_payload v fl ihr)]
      exact hd
  | .deref u, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.deref ((mapT φ u).normAt e)) rfl rfl, rel_readAt_deref] at hd
      rw [definedIn_step F1 (.deref (u.normAt e)) rfl rfl, rel_readAt_deref,
        rr_isSome (rr_deref hs false ihr)]
      exact hd
  | .index u i, e, hN, h => by
    intro r hr
    have hNu : ∀ y ∈ Frames.occ u, NRT F1 F2 y (φ y) := fun y hy => hN y (by simp [Frames.occ, hy])
    have hNi : ∀ y ∈ Frames.occ i, NRT F1 F2 y (φ y) := fun y hy => hN y (by simp [Frames.occ, hy])
    obtain ⟨ihr, -⟩ := sim2 hs u e hNu
    obtain ⟨-, ihv⟩ := sim2 hs i false hNi
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact defT hs u e hNu
          (fun r' hr' => h r' (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hr'))))) r hr
      · exact defT hs i false hNi
          (fun r' hr' => h r' (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hr'))))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_step F2 (.index ((mapT φ u).normAt e) ((mapT φ i).normAt false)) rfl rfl] at hd
      rw [definedIn_step F1 (.index (u.normAt e) (i.normAt false)) rfl rfl,
        rr_isSome (rr_readIndex ihr ihv)]
      exact hd
  | .measure u m, e, hN, h => by
    intro r hr
    obtain ⟨ihr, -⟩ := sim2 hs u e hN
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs u e hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · rw [List.mem_singleton] at hr
      subst hr
      have hd := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
      rw [definedIn_meas F2 (.measure ((mapT φ u).normAt e) m) rfl rfl, rel_evalVal_measure] at hd
      rw [definedIn_meas F1 (.measure (u.normAt e) m) rfl rfl, rel_evalVal_measure, rr_measure m ihr]
      exact hd
  | .row q tys args, _, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    exact defTs hs args hN h r hr
  | .add a b, e, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .sub a b, e, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .mul a b, e, hN, h => by
    intro r hr
    simp only [mapT, Term.normAt, Term.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b e (fun y hy => hN y (by simp [Frames.occ, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr

/-- The same, for operands. -/
theorem defTs {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ ts : Terms, (∀ y ∈ Frames.occs ts, NRT F1 F2 y (φ y)) →
      (∀ r ∈ (Terms.normAt (mapTs φ ts)).formedReads, r.definedIn σ F2 = true) →
      ∀ r ∈ (Terms.normAt ts).formedReads, r.definedIn σ F1 = true
  | .nil, _, _ => by
    intro r hr
    simp [Terms.normAt, Terms.formedReads] at hr
  | .cons t rest, hN, h => by
    intro r hr
    simp only [mapTs, Terms.normAt, Terms.formedReads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs t false (fun y hy => hN y (by simp [Frames.occs, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defTs hs rest (fun y hy => hN y (by simp [Frames.occs, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
end

/-- The same, for the reads a relation forms. -/
theorem defR {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ R : Rel, (∀ y ∈ relNames R, NRT F1 F2 y (φ y)) →
      (∀ r ∈ (mapR φ R).reads, r.definedIn σ F2 = true) → ∀ r ∈ R.reads, r.definedIn σ F1 = true
  | .truth1 _ a, hN, h => defR hs a hN h
  | .truth2 _ a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defR hs a (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defR hs b (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .cmp _ a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .paired a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .defined _ a b, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs a false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs b false (fun y hy => hN y (by simp [relNames, hy]))
        (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .isV t _ _, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    exact defT hs t false hN h r hr
  | .unchanged t, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm, Term.normAt] at h hr
    rcases List.mem_append.1 hr with hr | hr
    · exact defT hs t false hN (fun r' hr' => h r' (List.mem_append.2 (Or.inl hr'))) r hr
    · exact defT hs t true hN (fun r' hr' => h r' (List.mem_append.2 (Or.inr hr'))) r hr
  | .bare t, hN, h => by
    intro r hr
    simp only [mapR, Rel.reads, Term.reads, Term.norm] at h hr
    exact defT hs t false hN h r hr

/-! ## Relations -/

/-- `sameOf` and `eqOf`: the two arms of `P unchanged`, by its last step. -/
def sameOf : Option Owned → Option Owned → Option Bool
  | some v, some v' => some (v.same v')
  | _, _ => none

def eqOf : Option Int → Option Int → Option Bool
  | some x, some y => some (x == y)
  | _, _ => none

theorem evalRel_unchanged_plain (F : RelFrame σ) (t : Term) (hm : t.endsInMeasure = false) :
    evalRel σ F (.unchanged t) =
      sameOf ((readAt σ F false t).bind fun r => r.1.value?) ((readAt σ F true t).bind fun r => r.1.value?) := by
  rcases h1 : readAt σ F false t with _ | ⟨c1, ty1, e1⟩ <;>
    rcases h2 : readAt σ F true t with _ | ⟨c2, ty2, e2⟩
  · simp [evalRel, hm, h1, h2, sameOf]
  · simp [evalRel, hm, h1, h2, sameOf]
  · simp [evalRel, hm, h1, h2, sameOf]
  · rcases h3 : c1.value? with _ | v1 <;> rcases h4 : c2.value? with _ | v2 <;>
      simp [evalRel, hm, h1, h2, h3, h4, sameOf]

theorem evalRel_unchanged_measure (F : RelFrame σ) (t : Term) (hm : t.endsInMeasure = true) :
    evalRel σ F (.unchanged t) = eqOf (evalInt σ F t) (evalInt σ F (.entry t)) := by
  cases h1 : evalInt σ F t <;> cases h2 : evalInt σ F (.entry t) <;> simp [evalRel, hm, h1, h2, eqOf]

theorem ends_map {F1 F2 : RelFrame σ} {φ : String → Term} :
    ∀ t : Term, (∀ y ∈ Frames.occ t, NRT F1 F2 y (φ y)) → (mapT φ t).endsInMeasure = t.endsInMeasure
  | .name y, hN => ends_shape (hN y (by simp [Frames.occ])).shape
  | .entry u, hN => by
    simp only [mapT, Term.endsInMeasure]
    exact ends_map u hN
  | .lit .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .field .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .payload .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .deref _, _ => by first | rfl | (simp only [mapT]; rfl)
  | .index .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .measure .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .row .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .add .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .sub .., _ => by first | rfl | (simp only [mapT]; rfl)
  | .mul .., _ => by first | rfl | (simp only [mapT]; rfl)

/-- A relation whose names are each read alike as their images has the
truth value of its image. -/
theorem simR {F1 F2 : RelFrame σ} {φ : String → Term} (hs : Same F1 F2) :
    ∀ R : Rel, (∀ y ∈ relNames R, NRT F1 F2 y (φ y)) → evalRel σ F1 R = evalRel σ F2 (mapR φ R)
  | .truth1 k a, hN => by
    have ha := simR hs a hN
    simp only [mapR]
    cases k <;> first | rfl | simp only [evalRel, ha]
  | .truth2 k a b, hN => by
    have ha := simR hs a (fun y hy => hN y (by simp [relNames, hy]))
    have hb := simR hs b (fun y hy => hN y (by simp [relNames, hy]))
    simp only [mapR]
    cases k <;> first | rfl | simp only [evalRel, ha, hb]
  | .paired a b, hN => by
    obtain ⟨-, ha, -⟩ := sim1 hs a (fun y hy => hN y (by simp [relNames, hy]))
    obtain ⟨-, hb, -⟩ := sim1 hs b (fun y hy => hN y (by simp [relNames, hy]))
    simp only [mapR, evalRel, ha, hb]
  | .cmp op a b, hN => by
    obtain ⟨-, ha, -⟩ := sim1 hs a (fun y hy => hN y (by simp [relNames, hy]))
    obtain ⟨-, hb, -⟩ := sim1 hs b (fun y hy => hN y (by simp [relNames, hy]))
    simp only [mapR, evalRel, ha, hb]
  | .defined q a b, hN => by
    obtain ⟨-, ha, -⟩ := sim1 hs a (fun y hy => hN y (by simp [relNames, hy]))
    obtain ⟨-, hb, -⟩ := sim1 hs b (fun y hy => hN y (by simp [relNames, hy]))
    have ht : typeOf σ F1.tyOf a = typeOf σ F2.tyOf (mapT φ a) :=
      typeOf_map φ a (fun y hy => (hN y (by simp [relNames, hy])).ty)
    have htb : typeOf σ F1.tyOf b = typeOf σ F2.tyOf (mapT φ b) :=
      typeOf_map φ b (fun y hy => (hN y (by simp [relNames, hy])).ty)
    simp only [mapR, evalRel, evalQuery, evalVals, typesOf, ha, hb, ht, htb]
  | .isV t neg v, hN => by
    obtain ⟨hr, -, -⟩ := sim1 hs t hN
    simp only [mapR]
    rw [RelSubst.evalRel_isV, RelSubst.evalRel_isV]
    exact rr_isV neg v (hr false)
  | .unchanged t, hN => by
    obtain ⟨hr, hv, he⟩ := sim1 hs t hN
    have hm := ends_map t hN
    simp only [mapR]
    cases hmt : t.endsInMeasure with
    | true =>
      rw [evalRel_unchanged_measure F1 t hmt, evalRel_unchanged_measure F2 _ (hm.trans hmt),
        evalInt_of_val hv, evalInt_of_val he]
    | false =>
      rw [evalRel_unchanged_plain F1 t hmt, evalRel_unchanged_plain F2 _ (hm.trans hmt),
        rr_curV (hr false), rr_curV (hr true)]
  | .bare t, hN => by
    cases t with
    | row q tys args =>
      have hargs := sim1s hs args hN
      have hts : typesOf σ F1.tyOf args = typesOf σ F2.tyOf (mapTs φ args) :=
        typesOf_map φ args (fun y hy => (hN y hy).ty)
      simp only [mapR, mapT, evalRel, evalQuery, hargs, hts]
    | name y =>
      simp only [mapR, mapT]
      rw [evalRel_bare_read F1 _ rfl,
        evalRel_bare_read F2 _ (isRead_shape (hN y (by simp [relNames, Frames.occ])).shape)]
    | lit _ _ _ => rfl
    | entry _ => rfl
    | field _ _ => rfl
    | payload _ _ _ => rfl
    | deref _ => rfl
    | index _ _ => rfl
    | measure _ _ => rfl
    | add _ _ => rfl
    | sub _ _ => rfl
    | mul _ _ => rfl

/-! ## Binding a range clause's bound variables -/

theorem lookup_bind_ne {g : RelFrame σ} {x y : String} {z : Int} (h : y ≠ x) :
    List.lookup y (g.bind x z).bound = List.lookup y g.bound :=
  lookup_cons_ne h

theorem evalVal_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (hx : x ∉ Frames.occ t) :
    evalVal σ (g.bind x z) t = evalVal σ g t :=
  Frames.evalVal_agree (g.bind x z) g.bound t fun y hy => lookup_bind_ne (fun he => hx (he ▸ hy))

theorem evalVal_entry_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (hx : x ∉ Frames.occ t) :
    evalVal σ (g.bind x z) (.entry t) = evalVal σ g (.entry t) :=
  Frames.evalVal_entry_agree (g.bind x z) g.bound t fun y hy => lookup_bind_ne (fun he => hx (he ▸ hy))

theorem typeOf_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (hx : x ∉ Frames.occ t) :
    typeOf σ (g.bind x z).tyOf t = typeOf σ g.tyOf t :=
  Frames.typeOf_agree (g.bind x z) g.bound t fun y hy => lookup_bind_ne (fun he => hx (he ▸ hy))

theorem not_occ_norm {x : String} {u : Term} (h : x ∉ Frames.occ u) (e : Bool) : x ∉ Frames.occ (u.normAt e) :=
  fun hx => h (StateProof.occ_normAt u e x hx)

/-- A name other than a bound variable, whose image holds no name the second
frame binds, is read alike after both frames bind. -/
theorem nrt_bind {F1 F2 : RelFrame σ} {y x v : String} {u : Term} (z : Int) (h : NRT F1 F2 y u)
    (hyx : y ≠ x) (hv : v ∉ Frames.occ u) : NRT (F1.bind x z) (F2.bind v z) y u := by
  have hxy : x ∉ Frames.occ (.name y) := by
    simp only [Frames.occ, List.mem_singleton]
    exact fun he => hyx he.symm
  refine ⟨?_, fun a => ?_, ?_, ?_, fun e => ?_, fun e => ?_, h.shape⟩
  · rw [tyOf_bind_ne F1 z hyx, typeOf_bind F2 v z u hv]
    exact h.ty
  · rw [Frames.readAt_bind F1 x z _ a hxy, Frames.readAt_bind F2 v z u a hv]
    exact h.rd a
  · rw [evalVal_bind F1 x z _ hxy, evalVal_bind F2 v z u hv]
    exact h.val
  · rw [evalVal_entry_bind F1 x z _ hxy, evalVal_entry_bind F2 v z u hv]
    exact h.ent
  · rw [Frames.readAt_bind F1 x z _ false (not_occ_norm hxy e),
      Frames.readAt_bind F2 v z _ false (not_occ_norm hv e)]
    exact h.nrd e
  · rw [evalVal_bind F1 x z _ (not_occ_norm hxy e), evalVal_bind F2 v z _ (not_occ_norm hv e)]
    exact h.nval e

theorem readAt_bound (g : RelFrame σ) (x : String) (z : Int) (a : Bool) :
    readAt σ (g.bind x z) a (.name x) = none := by
  have hl : List.lookup x (g.bind x z).bound = some z := lookup_cons_eq
  simp only [readAt, hl]

theorem evalVal_bound (g : RelFrame σ) (x : String) (z : Int) :
    evalVal σ (g.bind x z) (.name x) = some (.int z) := by
  have hl : List.lookup x (g.bind x z).bound = some z := lookup_cons_eq
  simp only [evalVal, hl]

theorem evalVal_entry_bound (g : RelFrame σ) (x : String) (z : Int) :
    evalVal σ (g.bind x z) (.entry (.name x)) = none := by
  rw [Frames.evalVal_entry_name, readAt_bound]
  rfl

theorem tyOf_bound (g : RelFrame σ) (x : String) (z : Int) :
    (g.bind x z).tyOf x = some (σ.int 64 true) := by
  have hl : List.lookup x (g.bind x z).bound = some z := lookup_cons_eq
  simp only [RelFrame.tyOf, hl]

/-- A bound variable is read alike as the bound variable its renaming gives
it. -/
theorem nrt_bound (F1 F2 : RelFrame σ) (x v : String) (z : Int) :
    NRT (F1.bind x z) (F2.bind v z) x (.name v) := by
  refine ⟨?_, fun a => ?_, ?_, ?_, fun e => ?_, fun e => ?_, Or.inl ⟨v, rfl⟩⟩
  · show (F1.bind x z).tyOf x = (F2.bind v z).tyOf v
    rw [tyOf_bound, tyOf_bound]
  · rw [readAt_bound, readAt_bound]
    exact Or.inl rfl
  · rw [evalVal_bound, evalVal_bound]
  · rw [evalVal_entry_bound, evalVal_entry_bound]
  · cases e
    · show RR (readAt σ (F1.bind x z) false (.name x)) (readAt σ (F2.bind v z) false (.name v))
      rw [readAt_bound, readAt_bound]
      exact Or.inl rfl
    · show RR (readAt σ (F1.bind x z) false (.entry (.name x))) (readAt σ (F2.bind v z) false (.entry (.name v)))
      rw [rel_readAt_entry, rel_readAt_entry, readAt_bound, readAt_bound]
      exact Or.inl rfl
  · cases e
    · show evalVal σ (F1.bind x z) (.name x) = evalVal σ (F2.bind v z) (.name v)
      rw [evalVal_bound, evalVal_bound]
    · show evalVal σ (F1.bind x z) (.entry (.name x)) = evalVal σ (F2.bind v z) (.entry (.name v))
      rw [evalVal_entry_bound, evalVal_entry_bound]

/-! ## A range clause, binder by binder

The first frame binds each bound variable under its own name, and the second
under the name the renaming gives it; each name the rest of the clause may
read is read alike as its image under the renaming and the substitution. -/

theorem walkR (m : List (String × Term)) (c c2 : RangeClause) (renF : List (String × Term))
    (hc2g : c2.guards = c.guards.map (mapR (comp m renF)))
    (hc2c : c2.concl = c.concl.map (mapR (comp m renF))) :
    ∀ (bs : List Binder) (ren : List (String × Term)) (used : List String) (F1 F2 : RelFrame σ),
      (∀ b ∈ bs, b ∈ c.binders) →
      (∀ w ∈ usedOf (avoidOf m) c, w ∈ used) →
      (∀ y w, w ∈ Frames.occ (comp m ren y) →
        w ∈ avoidOf m ∨ w = y ∨ (w ∈ used ∧ w ∉ usedOf (avoidOf m) c)) →
      (∀ y ∈ usedOf (avoidOf m) c, NRT F1 F2 y (comp m ren y)) →
      Same F1 F2 →
      (renameBinders (avoidOf m) ren used bs).2 = renF →
      holdsFrom σ c F1 bs →
      holdsFrom σ c2 F2 ((renameBinders (avoidOf m) ren used bs).1.map (substB m))
  | [], ren, _, F1, F2, _, _, _, hA, hs, hfin, H => by
    have hren : ren = renF := hfin
    rw [← hren] at hc2g hc2c
    have hN : ∀ R ∈ c.guards ++ c.concl, ∀ y ∈ relNames R, NRT F1 F2 y (comp m ren y) :=
      fun R hR y hy => hA y (used_guard hR hy)
    have hrel : ∀ R ∈ c.guards ++ c.concl, evalRel σ F1 R = evalRel σ F2 (mapR (comp m ren) R) :=
      fun R hR => simR hs R (hN R hR)
    have Hc : ∀ r ∈ c.concl, concludes σ F1 c.guards r := H
    show ∀ r2 ∈ c2.concl, concludes σ F2 c2.guards r2
    rw [hc2g, hc2c]
    intro r2 hr2 hdef hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr2
    have hrin : r ∈ c.guards ++ c.concl := List.mem_append.2 (Or.inr hr)
    rw [← hrel r hrin]
    refine Hc r hr ?_ ?_
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨g, hgm, htg⟩ := List.mem_flatMap.1 ht
        have hgin : g ∈ c.guards ++ c.concl := List.mem_append.2 (Or.inl hgm)
        exact defR hs g (hN g hgin)
          (fun s hs' => hdef s (List.mem_append.2 (Or.inl (List.mem_flatMap.2
            ⟨mapR (comp m ren) g, List.mem_map.2 ⟨g, hgm, rfl⟩, hs'⟩)))) t htg
      · exact defR hs r (hN r hrin) (fun s hs' => hdef s (List.mem_append.2 (Or.inr hs'))) t ht
    · intro g hgm
      rw [hrel g (List.mem_append.2 (Or.inl hgm))]
      exact hg _ (List.mem_map.2 ⟨g, hgm, rfl⟩)
  | b :: bs, ren, used, F1, F2, hsub, hused, hJ, hA, hs, hfin, H => by
    have hbmem : b ∈ c.binders := hsub b List.mem_cons_self
    have hxu0 : b.var ∈ usedOf (avoidOf m) c := used_var hbmem
    have hav : ∀ w ∈ avoidOf m, w ∈ used := fun w hw => hused w (used_avoid hw)
    -- The name the binder takes in the substituted clause.
    have hvfacts : rv (avoidOf m) used b ∉ avoidOf m ∧
        (rv (avoidOf m) used b = b.var ∨ rv (avoidOf m) used b ∉ used) := by
      by_cases hc : (avoidOf m).contains b.var = true
      · rw [show rv (avoidOf m) used b = freshName used b.var from ite_eq_left hc]
        have hf := freshName_not_mem used b.var
        exact ⟨fun h => hf (hav _ h), Or.inr hf⟩
      · rw [show rv (avoidOf m) used b = b.var from ite_eq_right hc]
        have hc' : (avoidOf m).contains b.var = false := by
          cases h : (avoidOf m).contains b.var with
          | false => rfl
          | true => exact absurd h hc
        exact ⟨contains_false hc', Or.inl rfl⟩
    obtain ⟨hvA, hvB⟩ := hvfacts
    have hvkeys : rv (avoidOf m) used b ∉ m.map (·.1) := fun h => hvA (List.mem_append.2 (Or.inl h))
    have hfresh : ∀ y ∈ usedOf (avoidOf m) c, y ≠ b.var →
        rv (avoidOf m) used b ∉ Frames.occ (comp m ren y) := by
      intro y hy hyx hw
      rcases hJ y _ hw with h | h | ⟨h1, h2⟩
      · exact hvA h
      · rcases hvB with h' | h'
        · exact hyx (h.symm.trans h')
        · exact h' (by rw [h]; exact hused y hy)
      · rcases hvB with h' | h'
        · exact h2 (by rw [h']; exact hxu0)
        · exact h' h1
    have hfin' : (renameBinders (avoidOf m) (rren ren b.var (rv (avoidOf m) used b))
        (rv (avoidOf m) used b :: used) bs).2 = renF := by
      rw [renameBinders_cons] at hfin
      exact hfin
    have H' : ∃ lo hi, evalInt σ F1 b.lo = some lo ∧ evalInt σ F1 b.hi = some hi ∧
        ∀ z, lo ≤ z → z < hi → holdsFrom σ c (F1.bind b.var z) bs := H
    obtain ⟨lo, hi, hlo1, hhi1, hz⟩ := H'
    have hNlo : ∀ y ∈ Frames.occ b.lo, NRT F1 F2 y (comp m ren y) := fun y hy => hA y (used_lo hbmem hy)
    have hNhi : ∀ y ∈ Frames.occ b.hi, NRT F1 F2 y (comp m ren y) := fun y hy => hA y (used_hi hbmem hy)
    have hused' : ∀ w ∈ usedOf (avoidOf m) c, w ∈ rv (avoidOf m) used b :: used :=
      fun w hw => List.mem_cons_of_mem _ (hused w hw)
    have hJ' : ∀ y w, w ∈ Frames.occ (comp m (rren ren b.var (rv (avoidOf m) used b)) y) →
        w ∈ avoidOf m ∨ w = y ∨
          (w ∈ rv (avoidOf m) used b :: used ∧ w ∉ usedOf (avoidOf m) c) := by
      intro y w hw
      by_cases hyx : y = b.var
      · rw [hyx, comp_rren_self m ren b.var _ hvkeys] at hw
        have hw' : w = rv (avoidOf m) used b := by simpa [Frames.occ] using hw
        rcases hvB with h' | h'
        · exact Or.inr (Or.inl (by rw [hw', h', hyx]))
        · exact Or.inr (Or.inr ⟨List.mem_cons.2 (Or.inl hw'),
            fun h0 => h' (by rw [← hw']; exact hused w h0)⟩)
      · rw [comp_rren_ne m ren hyx] at hw
        rcases hJ y w hw with h | h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩)
    have hA' : ∀ z : Int, ∀ y ∈ usedOf (avoidOf m) c,
        NRT (F1.bind b.var z) (F2.bind (rv (avoidOf m) used b) z) y
          (comp m (rren ren b.var (rv (avoidOf m) used b)) y) := by
      intro z y hy0
      by_cases hyx : y = b.var
      · rw [hyx, comp_rren_self m ren b.var (rv (avoidOf m) used b) hvkeys]
        exact nrt_bound F1 F2 b.var (rv (avoidOf m) used b) z
      · rw [comp_rren_ne m ren hyx]
        exact nrt_bind z (hA y hy0) hyx (hfresh y hy0 hyx)
    rw [renameBinders_cons]
    show ∃ lo hi, evalInt σ F2 ((b.lo.substMany ren).substMany m) = some lo ∧
        evalInt σ F2 ((b.hi.substMany ren).substMany m) = some hi ∧
        ∀ z, lo ≤ z → z < hi → holdsFrom σ c2 (F2.bind (rv (avoidOf m) used b) z)
          ((renameBinders (avoidOf m) (rren ren b.var (rv (avoidOf m) used b))
            (rv (avoidOf m) used b :: used) bs).1.map (substB m))
    refine ⟨lo, hi, ?_, ?_, fun z h1 h2 => ?_⟩
    · have hv := (sim1 hs b.lo hNlo).2.1
      rw [subst_subst]
      exact (evalInt_of_val hv).symm.trans hlo1
    · have hv := (sim1 hs b.hi hNhi).2.1
      rw [subst_subst]
      exact (evalInt_of_val hv).symm.trans hhi1
    · exact walkR m c c2 renF hc2g hc2c bs (rren ren b.var (rv (avoidOf m) used b))
        (rv (avoidOf m) used b :: used) (F1.bind b.var z) (F2.bind (rv (avoidOf m) used b) z)
        (fun b0 hb0 => hsub b0 (List.mem_cons_of_mem _ hb0)) hused' hJ' (hA' z) (hs.bind _ _ z) hfin'
        (hz z h1 h2)

theorem comp_nil (m : List (String × Term)) (y : String) : comp m [] y = img m y := rfl

/-- A clause holds in the second frame with each name the substitution maps
replaced, where it holds in the first and each name is read in the first as
its image is in the second. -/
theorem holds_subst {F1 F2 : RelFrame σ} (hs : Same F1 F2) (m : List (String × Term))
    (hN : ∀ y, NRT F1 F2 y (img m y)) : ∀ s : Stated, Holds σ F1 s → Holds σ F2 (s.substMany m)
  | .rel R, h => by
    show evalRel σ F2 (R.substMany m) = some true
    rw [substR_eq_map, ← simR hs R (fun y _ => hN y)]
    exact h
  | .range cl, h => by
    show holdsFrom σ (callerClause m cl) F2 (callerClause m cl).binders
    rw [callerClause_binders]
    exact walkR m cl (callerClause m cl) _ (callerClause_guards m cl) (callerClause_concl m cl)
      cl.binders [] (usedOf (avoidOf m) cl) F1 F2 (fun b hb => hb) (fun w hw => hw)
      (fun y w hw => by
        rw [comp_nil] at hw
        rcases img_names m y w hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
      (fun y _ => by rw [comp_nil]; exact hN y) hs rfl h

/-! ## The two kinds of name a routed postcondition reads -/

/-- A name the first frame's roots give as the second's do. -/
theorem nrt_same (F : RelFrame σ) (rs : List (RootEntry σ)) (y : String) (hy : StateProof.RootsAgree F rs y) :
    NRT { F with roots := rs } F y (.name y) := by
  have hocc : ∀ (e : Bool), ∀ w ∈ Frames.occ ((Term.name y).normAt e), StateProof.RootsAgree F rs w := by
    intro e w hw
    have : w ∈ Frames.occ (Term.name y) := StateProof.occ_normAt _ e w hw
    simp only [Frames.occ, List.mem_singleton] at this
    rw [this]
    exact hy
  have hname : ∀ w ∈ Frames.occ (Term.name y), StateProof.RootsAgree F rs w := by
    intro w hw
    simp only [Frames.occ, List.mem_singleton] at hw
    rw [hw]
    exact hy
  refine ⟨?_, fun a => ?_, ?_, ?_, fun e => ?_, fun e => ?_, Or.inl ⟨y, rfl⟩⟩
  · exact (StateProof.tyOf_roots F rs y hy).symm
  · exact Or.inl (StateProof.readAt_name_roots F rs y a hy).symm
  · exact (StateProof.evalVal_roots F rs (.name y) hname).symm
  · exact (StateProof.evalVal_entry_roots F rs (.name y) hname).symm
  · exact Or.inl (StateProof.readAt_roots F rs _ false (hocc e)).symm
  · exact (StateProof.evalVal_roots F rs _ (hocc e)).symm

theorem readAt_root {F : RelFrame σ} {x : String} {e : RootEntry σ} (hb : List.lookup x F.bound = none)
    (hl : F.lookup x = some e) (a : Bool) : readAt σ F a (.name x) = some (.held e.root e.held, e.ty, false) := by
  simp only [readAt, hb, hl]

theorem held_part_value {r : Root} {h : Held} {i : Nat} {pre : Path} {c : Cursor}
    (hp : (Cursor.held r h).part i pre = some c) : ∃ w, c = .value w := by
  cases h with
  | owned v =>
    simp only [Cursor.part] at hp
    obtain ⟨w, -, hw⟩ := rel_map_some hp
    exact ⟨w, hw.symm⟩
  | ref p => simp [Cursor.part] at hp
  | range b es => simp [Cursor.part] at hp

theorem payload_ownedAt {v fl : String} {r : Root} {h : Held} {ty0 ty : σ.Ty} {e0 e : Bool} {c : Cursor}
    {w : Owned} (hp : stepPayload σ v fl (.held r h, ty0, e0) = some (c, ty, e)) (hc : c.value? = some w) :
    OwnedAt c w := by
  have hp' := hp
  rw [stepPayload_eq] at hp'
  simp only [partStep] at hp'
  obtain ⟨⟨k, t'⟩, -, h2⟩ := rel_bind_some hp'
  obtain ⟨c', hc', h3⟩ := rel_map_some h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, -, -⟩ := h3
  obtain ⟨w', rfl⟩ := held_part_value hc'
  have : w' = w := Option.some.inj hc
  subst this
  exact Or.inl rfl

/-- A root holding the payload field the second frame's payload read gives
is read alike as that read. -/
theorem nrt_payload {F1 F2 : RelFrame σ} {y x v fl : String} {r : Root} {w : Owned} {ty : σ.Ty}
    {e : RootEntry σ} {c : Cursor}
    (hb1 : List.lookup y F1.bound = none) (hl1 : F1.lookup y = some ⟨y, r, .owned w, ty⟩)
    (hb2 : List.lookup x F2.bound = none) (hl2 : F2.lookup x = some e)
    (hp : stepPayload σ v fl (.held e.root e.held, e.ty, false) = some (c, ty, false))
    (hc : c.value? = some w) : NRT F1 F2 y (.payload (.name x) v fl) := by
  have hown : OwnedAt c w := payload_ownedAt hp hc
  have hheld : OwnedAt (.held r (.owned w)) w := Or.inr ⟨r, rfl⟩
  have hp1 : stepPayload σ v fl (.held e.root e.held, e.ty, true) = some (c, ty, true) := by
    rw [rel_stepPayload_flagFree σ v fl, hp] <;> rfl
  have r1 : ∀ a, readAt σ F1 a (.name y) = some (.held r (.owned w), ty, false) :=
    fun a => readAt_root hb1 hl1 a
  have r2 : ∀ a, readAt σ F2 a (.payload (.name x) v fl) = some (c, ty, false) := by
    intro a
    rw [rel_readAt_payload, readAt_root hb2 hl2 a]
    exact hp
  have r1e : readAt σ F1 false (.entry (.name y)) = some (.held r (.owned w), ty, true) := by
    rw [rel_readAt_entry, r1 true] <;> rfl
  have r2e : readAt σ F2 false (.payload (.entry (.name x)) v fl) = some (c, ty, true) := by
    rw [rel_readAt_payload, rel_readAt_entry, readAt_root hb2 hl2 true]
    exact hp1
  have hval : ∀ {o : Option (ReadSoFar σ)} {c' : Cursor} {k : Bool}, o = some (c', ty, k) → c'.value? = some w →
      relValueOf o = some (Val.ofOwned w) := by
    intro o c' k ho hv
    rw [ho]
    show (c'.value?).map Val.ofOwned = some (Val.ofOwned w)
    simp [hv]
  have v1 : evalVal σ F1 (.name y) = some (Val.ofOwned w) := by
    simp only [evalVal, hb1, hl1]
  have v1e : evalVal σ F1 (.entry (.name y)) = some (Val.ofOwned w) := by
    rw [Frames.evalVal_entry_name]
    exact hval (r1 true) rfl
  have v2 : evalVal σ F2 (.payload (.name x) v fl) = some (Val.ofOwned w) := by
    rw [rel_evalVal_payload]
    exact hval (r2 false) hc
  have v2e : evalVal σ F2 (.entry (.payload (.name x) v fl)) = some (Val.ofOwned w) := by
    rw [rel_evalVal_entry_payload]
    exact hval (r2 true) hc
  have v2n : evalVal σ F2 (.payload (.entry (.name x)) v fl) = some (Val.ofOwned w) := by
    rw [rel_evalVal_payload]
    exact hval r2e hc
  refine ⟨?_, fun a => ?_, v1.trans v2.symm, v1e.trans v2e.symm, fun e' => ?_, fun e' => ?_,
    Or.inr ⟨x, v, fl, rfl⟩⟩
  · have hp' := hp
    rw [stepPayload_eq] at hp'
    obtain ⟨k, hk⟩ := partStep_ty hp'
    have hpf := selPayload_ty hk
    have ht1 : F1.tyOf y = some ty := by simp only [RelFrame.tyOf, hb1, hl1]
    have ht2 : F2.tyOf x = some e.ty := by simp only [RelFrame.tyOf, hb2, hl2]
    rw [ht1]
    show some ty = (F2.tyOf x).bind fun t => (σ.payloadField t v fl).map (·.2)
    rw [ht2]
    simp [hpf]
  · rw [r1 a, r2 a]
    exact Or.inr ⟨_, c, ty, false, w, rfl, rfl, hheld, hown⟩
  · cases e'
    · show RR (readAt σ F1 false (.name y)) (readAt σ F2 false (.payload (.name x) v fl))
      rw [r1 false, r2 false]
      exact Or.inr ⟨_, c, ty, false, w, rfl, rfl, hheld, hown⟩
    · show RR (readAt σ F1 false (.entry (.name y))) (readAt σ F2 false (.payload (.entry (.name x)) v fl))
      rw [r1e, r2e]
      exact Or.inr ⟨_, c, ty, true, w, rfl, rfl, hheld, hown⟩
  · cases e'
    · show evalVal σ F1 (.name y) = evalVal σ F2 (.payload (.name x) v fl)
      exact v1.trans v2.symm
    · show evalVal σ F1 (.entry (.name y)) = evalVal σ F2 (.payload (.entry (.name x)) v fl)
      exact v1e.trans v2n.symm

end RouteSubst
end Kernel
