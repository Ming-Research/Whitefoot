module

public import Whitefoot.RelReads

/-!
# The proofs of part L7

Six of the nine statements of `RelStatements.lean`: what a relation means
is fixed by the reads it forms, a defined read reaches a place the machine
holds, constants fold exactly, the entry former's two spellings are one read,
a range clause decided over its finite ranges is its meaning, and a routed
postcondition is owed only where its variant may be held. The two substitution
statements and `FormalBindingRefines` are in `RelSubstitution.lean`.
The read lemmas they use are in `RelReads.lean`.
-/

@[expose] public section


namespace Kernel

/-! ## ReadsDetermineMeaning -/

/-- Two frames agree on reads: each read gives the same value and the same
read so far at the point in both. -/
def RelAgree (σ : RelSetting) (f g : RelFrame σ) (L : List Term) : Prop :=
  ∀ u ∈ L, evalVal σ f u = evalVal σ g u ∧ readAt σ f false u = readAt σ g false u

theorem RelAgree.left {σ : RelSetting} {f g : RelFrame σ} {L₁ L₂ : List Term}
    (h : RelAgree σ f g (L₁ ++ L₂)) : RelAgree σ f g L₁ :=
  fun u hu => h u (List.mem_append.2 (Or.inl hu))

theorem RelAgree.right {σ : RelSetting} {f g : RelFrame σ} {L₁ L₂ : List Term}
    (h : RelAgree σ f g (L₁ ++ L₂)) : RelAgree σ f g L₂ :=
  fun u hu => h u (List.mem_append.2 (Or.inr hu))

theorem RelAgree.last {σ : RelSetting} {f g : RelFrame σ} {L : List Term} {u : Term}
    (h : RelAgree σ f g (L ++ [u])) :
    evalVal σ f u = evalVal σ g u ∧ readAt σ f false u = readAt σ g false u :=
  h u (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))

theorem rel_readAt_name_cases {σ : RelSetting} (f : RelFrame σ) (a : Bool) (x : String) :
    readAt σ f a (.name x) = none ∨
      (∃ e : RootEntry σ, readAt σ f a (.name x) = some (.held e.root e.held, e.ty, false)) ∨
      readAt σ f a (.name x) = constRead σ f a x := by
  cases hb : List.lookup x f.bound with
  | some z => exact Or.inl (by simp [readAt, hb])
  | none =>
    cases hl : f.lookup x with
    | some e => exact Or.inr (Or.inl ⟨e, by simp [readAt, hb, hl]⟩)
    | none => exact Or.inr (Or.inr (by simp [readAt, hb, hl]))

theorem rel_constRead_shape {σ : RelSetting} {f : RelFrame σ} {a : Bool} {x : String}
    {r : ReadSoFar σ} (h : constRead σ f a x = some r) :
    r.1 = .place (if a then f.entry else f.now) ⟨.constant x, []⟩ ∧ r.2.2 = false := by
  cases hc : σ.constant x with
  | none => simp [constRead, hc] at h
  | some p =>
    obtain ⟨ty, k⟩ := p
    cases a with
    | false =>
      cases hs : (f.now.get? ⟨.constant x, []⟩).isSome with
      | false => simp [constRead, hc, hs] at h
      | true =>
        simp [constRead, hc, hs] at h
        subst h
        simp
    | true =>
      cases hs : (f.entry.get? ⟨.constant x, []⟩).isSome with
      | false => simp [constRead, hc, hs] at h
      | true =>
        simp [constRead, hc, hs] at h
        subst h
        simp

theorem rel_readAt_name_flag {σ : RelSetting} {f : RelFrame σ} {a : Bool} {x : String}
    {r : ReadSoFar σ} (h : readAt σ f a (.name x) = some r) : r.2.2 = false := by
  rcases rel_readAt_name_cases f a x with h1 | ⟨e, h1⟩ | h1
  · rw [h1] at h
    cases h
  · rw [h1] at h
    cases h
    rfl
  · rw [h1] at h
    exact (rel_constRead_shape h).2

/-- Two frames that agree on the read `entry(x)` agree on `x` read under the
former: a root's read so far has no entry flag, so the flag the former sets
loses nothing. -/
theorem rel_readAt_name_inj {σ : RelSetting} (f g : RelFrame σ) (x : String)
    (h : readAt σ f false (.entry (.name x)) = readAt σ g false (.entry (.name x))) :
    readAt σ f true (.name x) = readAt σ g true (.name x) := by
  rw [rel_readAt_entry, rel_readAt_entry] at h
  cases hf : readAt σ f true (.name x) with
  | none =>
    cases hg : readAt σ g true (.name x) with
    | none => rfl
    | some r =>
      rw [hf, hg] at h
      simp at h
  | some r =>
    obtain ⟨c, ty, e⟩ := r
    cases hg : readAt σ g true (.name x) with
    | none =>
      rw [hf, hg] at h
      simp at h
    | some r' =>
      obtain ⟨c', ty', e'⟩ := r'
      have e1 : e = false := rel_readAt_name_flag hf
      have e2 : e' = false := rel_readAt_name_flag hg
      subst e1
      subst e2
      rw [hf, hg] at h
      have h' : (c, ty, true) = (c', ty', true) := Option.some.inj h
      cases h'
      rfl

mutual
/-- Two frames that agree on the reads a term forms, in the form formation
gives it under the former `a`, give it the same read so far, and the same
value at the point or under the former. -/
theorem rel_reads_agree_term {σ : RelSetting} (f g : RelFrame σ) (hty : ∀ x, f.tyOf x = g.tyOf x) :
    ∀ (t : Term) (a : Bool), RelAgree σ f g (t.normAt a).formedReads →
      readAt σ f a t = readAt σ g a t ∧
      (a = false → evalVal σ f t = evalVal σ g t) ∧
      (a = true → evalVal σ f (.entry t) = evalVal σ g (.entry t))
  | .lit b s z, a, _ =>
    ⟨by rw [rel_readAt_lit, rel_readAt_lit], fun _ => rfl,
      fun _ => by rw [rel_evalVal_entry_lit, rel_evalVal_entry_lit]⟩
  | .flt b p, a, _ =>
    ⟨by rw [rel_readAt_flt, rel_readAt_flt], fun _ => rfl,
      fun _ => by rw [rel_evalVal_entry_flt, rel_evalVal_entry_flt]⟩
  | .name x, false, h => by
    have hx := h (.name x) (by simp [Term.normAt, Term.formedReads])
    exact ⟨hx.2, fun _ => hx.1, fun hf => by cases hf⟩
  | .name x, true, h => by
    have hx := h (.entry (.name x)) (by simp [Term.normAt, Term.formedReads])
    exact ⟨rel_readAt_name_inj f g x hx.2, (fun hf => by cases hf), fun _ => hx.1⟩
  | .entry t, a, h => by
    have ih := rel_reads_agree_term f g hty t true h
    refine ⟨?_, fun _ => ih.2.2 rfl, fun _ => ?_⟩
    · rw [rel_readAt_entry, rel_readAt_entry, ih.1]
    · rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
      exact ih.2.2 rfl
  | .field t fl, a, h => by
    have h' : RelAgree σ f g ((t.normAt a).formedReads ++ [.field (t.normAt a) fl]) := h
    have ih := (rel_reads_agree_term f g hty t a (RelAgree.left h')).1
    have h1 : readAt σ f a (.field t fl) = readAt σ g a (.field t fl) := by
      rw [rel_readAt_field, rel_readAt_field, ih]
    refine ⟨h1, fun ha => ?_, fun ha => ?_⟩
    · subst ha
      rw [rel_evalVal_field, rel_evalVal_field, h1]
    · subst ha
      rw [rel_evalVal_entry_field, rel_evalVal_entry_field, h1]
  | .payload t v fl, a, h => by
    have h' : RelAgree σ f g ((t.normAt a).formedReads ++ [.payload (t.normAt a) v fl]) := h
    have ih := (rel_reads_agree_term f g hty t a (RelAgree.left h')).1
    have h1 : readAt σ f a (.payload t v fl) = readAt σ g a (.payload t v fl) := by
      rw [rel_readAt_payload, rel_readAt_payload, ih]
    refine ⟨h1, fun ha => ?_, fun ha => ?_⟩
    · subst ha
      rw [rel_evalVal_payload, rel_evalVal_payload, h1]
    · subst ha
      rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload, h1]
  | .deref t, a, h => by
    have h' : RelAgree σ f g ((t.normAt a).formedReads ++ [.deref (t.normAt a)]) := h
    have ih := (rel_reads_agree_term f g hty t a (RelAgree.left h')).1
    have hu := (RelAgree.last h').2
    have h1 : readAt σ f a (.deref t) = readAt σ g a (.deref t) := by
      rw [rel_readAt_deref, rel_readAt_deref, ← ih]
      cases hr : readAt σ f a t with
      | none => rfl
      | some r =>
        obtain ⟨c0, ty0, e0⟩ := r
        have nf := rel_normRead f t a c0 ty0 e0 hr
        have ng := rel_normRead g t a c0 ty0 e0 (by rw [← ih]; exact hr)
        rw [rel_readAt_deref, rel_readAt_deref, nf, ng] at hu
        exact rel_stepDeref_agree a e0 c0 ty0 hu
    refine ⟨h1, fun ha => ?_, fun ha => ?_⟩
    · subst ha
      rw [rel_evalVal_deref, rel_evalVal_deref, h1]
    · subst ha
      rw [rel_evalVal_entry_deref, rel_evalVal_entry_deref, h1]
  | .index t i, a, h => by
    have h' : RelAgree σ f g ((t.normAt a).formedReads ++ (i.normAt false).formedReads ++
        [.index (t.normAt a) (i.normAt false)]) := h
    have ih := (rel_reads_agree_term f g hty t a (RelAgree.left (RelAgree.left h'))).1
    have hi := (rel_reads_agree_term f g hty i false (RelAgree.right (RelAgree.left h'))).2.1 rfl
    have h1 : readAt σ f a (.index t i) = readAt σ g a (.index t i) := by
      cases hz : (evalVal σ f i).bind Val.asInt with
      | none =>
        have hz' : (evalVal σ g i).bind Val.asInt = none := by
          rw [← hi]
          exact hz
        rw [rel_readAt_index_none σ f hz, rel_readAt_index_none σ g hz']
      | some z =>
        have hz' : (evalVal σ g i).bind Val.asInt = some z := by
          rw [← hi]
          exact hz
        rw [rel_readAt_index_some σ f hz, rel_readAt_index_some σ g hz', ih]
    refine ⟨h1, fun ha => ?_, fun ha => ?_⟩
    · subst ha
      rw [rel_evalVal_index, rel_evalVal_index, h1]
    · subst ha
      rw [rel_evalVal_entry_index, rel_evalVal_entry_index, h1]
  | .measure t m, a, h => by
    have h' : RelAgree σ f g ((t.normAt a).formedReads ++ [.measure (t.normAt a) m]) := h
    have ih := (rel_reads_agree_term f g hty t a (RelAgree.left h')).1
    refine ⟨by rw [rel_readAt_measure, rel_readAt_measure], fun ha => ?_, fun ha => ?_⟩
    · subst ha
      rw [rel_evalVal_measure, rel_evalVal_measure, ih]
    · subst ha
      rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure, ih]
  | .row r tys args, a, h => by
    have hs := rel_reads_agree_terms f g hty args h
    have ht : f.tyOf = g.tyOf := funext hty
    exact ⟨by rw [rel_readAt_row, rel_readAt_row], fun _ => by simp only [evalVal, hs, ht],
      fun _ => by rw [rel_evalVal_entry_row, rel_evalVal_entry_row]⟩
  | .add x y, a, h => by
    have h' : RelAgree σ f g ((x.normAt a).formedReads ++ (y.normAt a).formedReads) := h
    refine ⟨by rw [rel_readAt_add, rel_readAt_add], fun ha => ?_,
      fun _ => by rw [rel_evalVal_entry_add, rel_evalVal_entry_add]⟩
    subst ha
    have hx := (rel_reads_agree_term f g hty x false (RelAgree.left h')).2.1 rfl
    have hy := (rel_reads_agree_term f g hty y false (RelAgree.right h')).2.1 rfl
    simp only [evalVal, hx, hy]
  | .sub x y, a, h => by
    have h' : RelAgree σ f g ((x.normAt a).formedReads ++ (y.normAt a).formedReads) := h
    refine ⟨by rw [rel_readAt_sub, rel_readAt_sub], fun ha => ?_,
      fun _ => by rw [rel_evalVal_entry_sub, rel_evalVal_entry_sub]⟩
    subst ha
    have hx := (rel_reads_agree_term f g hty x false (RelAgree.left h')).2.1 rfl
    have hy := (rel_reads_agree_term f g hty y false (RelAgree.right h')).2.1 rfl
    simp only [evalVal, hx, hy]
  | .mul x y, a, h => by
    have h' : RelAgree σ f g ((x.normAt a).formedReads ++ (y.normAt a).formedReads) := h
    refine ⟨by rw [rel_readAt_mul, rel_readAt_mul], fun ha => ?_,
      fun _ => by rw [rel_evalVal_entry_mul, rel_evalVal_entry_mul]⟩
    subst ha
    have hx := (rel_reads_agree_term f g hty x false (RelAgree.left h')).2.1 rfl
    have hy := (rel_reads_agree_term f g hty y false (RelAgree.right h')).2.1 rfl
    simp only [evalVal, hx, hy]

/-- Two frames that agree on the reads operands form give them the same
values. -/
theorem rel_reads_agree_terms {σ : RelSetting} (f g : RelFrame σ) (hty : ∀ x, f.tyOf x = g.tyOf x) :
    ∀ (ts : Terms), RelAgree σ f g (Terms.normAt ts).formedReads → evalVals σ f ts = evalVals σ g ts
  | .nil, _ => rfl
  | .cons t r, h => by
    have h' : RelAgree σ f g ((t.normAt false).formedReads ++ (Terms.normAt r).formedReads) := h
    have ht := (rel_reads_agree_term f g hty t false (RelAgree.left h')).2.1 rfl
    have hr := rel_reads_agree_terms f g hty r (RelAgree.right h')
    simp only [evalVals, ht, hr]
end

/-- Two frames that agree on the reads a relation forms and on the roots'
types give it the same truth value. -/
theorem rel_evalRel_agree {σ : RelSetting} (f g : RelFrame σ) (hty : ∀ x, f.tyOf x = g.tyOf x) :
    ∀ (r : Rel), RelAgree σ f g r.reads → evalRel σ f r = evalRel σ g r
  | .truth1 k a, h => by
    have ih := rel_evalRel_agree f g hty a h
    cases k with
    | bnot => simp only [evalRel, ih]
    | _ => rfl
  | .truth2 k a b, h => by
    have h' : RelAgree σ f g (a.reads ++ b.reads) := h
    have iha := rel_evalRel_agree f g hty a (RelAgree.left h')
    have ihb := rel_evalRel_agree f g hty b (RelAgree.right h')
    cases k with
    | bnot => rfl
    | _ => simp only [evalRel, iha, ihb]
  | .paired a b, h => by
    have h' : RelAgree σ f g ((a.normAt false).formedReads ++ (b.normAt false).formedReads) := h
    have ha := (rel_reads_agree_term f g hty a false (RelAgree.left h')).2.1 rfl
    have hb := (rel_reads_agree_term f g hty b false (RelAgree.right h')).2.1 rfl
    simp only [evalRel, ha, hb]
  | .cmp op a b, h => by
    have h' : RelAgree σ f g ((a.normAt false).formedReads ++ (b.normAt false).formedReads) := h
    have ha := (rel_reads_agree_term f g hty a false (RelAgree.left h')).2.1 rfl
    have hb := (rel_reads_agree_term f g hty b false (RelAgree.right h')).2.1 rfl
    simp only [evalRel, ha, hb]
  | .defined q a b, h => by
    have h' : RelAgree σ f g ((a.normAt false).formedReads ++ (b.normAt false).formedReads) := h
    have ha := (rel_reads_agree_term f g hty a false (RelAgree.left h')).2.1 rfl
    have hb := (rel_reads_agree_term f g hty b false (RelAgree.right h')).2.1 rfl
    have ht : f.tyOf = g.tyOf := funext hty
    simp only [evalRel, evalQuery, evalVals, ha, hb, ht]
  | .isV t neg v, h => by
    have hs := rel_reads_agree_term f g hty t false h
    have ht : f.tyOf = g.tyOf := funext hty
    simp only [evalRel]
    rw [variantOperand_congr rfl (by rw [ht]) (hs.2.1 rfl) hs.1]
  | .unchanged t, h => by
    have h' : RelAgree σ f g ((t.normAt false).formedReads ++ (t.normAt true).formedReads) := h
    have h1 := rel_reads_agree_term f g hty t false (RelAgree.left h')
    have h2 := rel_reads_agree_term f g hty t true (RelAgree.right h')
    simp only [evalRel, evalInt, h1.1, h1.2.1 rfl, h2.1, h2.2.2 rfl]
  | .bare t, h => by
    cases t with
    | row q tys args =>
      have hs := rel_reads_agree_terms f g hty args h
      have ht : f.tyOf = g.tyOf := funext hty
      simp only [evalRel, evalQuery, hs, ht]
    | _ => rfl

/-- REL-2, last bullet. -/
theorem readsDetermineMeaning : ReadsDetermineMeaning := by
  intro σ f g r h hty
  exact rel_evalRel_agree f g hty r (fun u hu => ⟨(h u hu).1, (h u hu).2.1⟩)

/-! ## DefinedReadIsMachineRead -/

/-- A cursor that is a place, or a range reference's referent, lies in the
store at the function's entry or in the store at the point. -/
def RelCursorOK {σ : RelSetting} (f : RelFrame σ) : Cursor → Prop
  | .place s _ => s = f.entry ∨ s = f.now
  | .through s _ => s = f.entry ∨ s = f.now
  | _ => True

theorem rel_part_ok {σ : RelSetting} {f : RelFrame σ} {c c' : Cursor} {i : Nat} {pre : Path}
    (hc : RelCursorOK f c) (h : c.part i pre = some c') : RelCursorOK f c' := by
  cases c with
  | held r hd =>
    cases hd with
    | owned v =>
      obtain ⟨w, _, rfl⟩ := rel_map_some (show (v.at? (pre ++ [i])).map Cursor.value = some c' from h)
      exact True.intro
    | ref p => first | (simp [Cursor.part] at h; done) | cases h
    | range b es => first | (simp [Cursor.part] at h; done) | cases h
  | value v =>
    obtain ⟨w, _, rfl⟩ := rel_map_some (show (v.at? (pre ++ [i])).map Cursor.value = some c' from h)
    exact True.intro
  | place s p =>
    have h' : (if (s.get? ⟨p.root, p.path ++ (pre ++ [i])⟩).isSome then
        some (Cursor.place s ⟨p.root, p.path ++ (pre ++ [i])⟩) else none) = some c' := h
    split at h'
    · cases h'
      exact hc
    · cases h'
  | through s hd => first | (simp [Cursor.part] at h; done) | cases h

theorem rel_stepField_part {σ : RelSetting} {fl : String} :
    ∀ (r r' : ReadSoFar σ), stepField σ fl r = some r' → ∃ i, r.1.part i = some r'.1 := by
  intro ⟨c, ty, e⟩ r' h
  cases hfl : σ.field ty fl with
  | none => simp [stepField, hfl] at h
  | some p =>
    obtain ⟨i, ty'⟩ := p
    cases hp : c.part i with
    | none => simp [stepField, hfl, hp] at h
    | some c' =>
      simp [stepField, hfl, hp] at h
      subst h
      exact ⟨i, hp⟩

theorem rel_indexValue_part {σ : RelSetting} {z : Int} {c : Cursor} {ty : σ.Ty} {e : Bool}
    {r' : ReadSoFar σ} (h : relIndexValue σ z c ty e = some r') : ∃ i, c.part i (σ.slotsPath ty) = some r'.1 := by
  cases hel : σ.element ty with
  | none => simp [relIndexValue, hel] at h
  | some ty' =>
    cases hv : c.value? with
    | none => simp [relIndexValue, hel, hv] at h
    | some w =>
      cases hs : σ.slot ty w z with
      | none => simp [relIndexValue, hel, hv, hs] at h
      | some k =>
        cases hp : c.part k (σ.slotsPath ty) with
        | none => simp [relIndexValue, hel, hv, hs, hp] at h
        | some c' =>
          simp [relIndexValue, hel, hv, hs, hp] at h
          subst h
          exact ⟨k, hp⟩

/-- A subscript keeps a read in the frame's stores: of a value, it takes one
of its parts; through a range reference's referent, it selects an element in
the referent's store. -/
theorem rel_stepIndex_ok {σ : RelSetting} {f : RelFrame σ} {z : Int} :
    ∀ (r r' : ReadSoFar σ), RelCursorOK f r.1 → stepIndex σ z r = some r' → RelCursorOK f r'.1 := by
  intro ⟨c, ty, e⟩ r' hc h
  by_cases hth : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hth
    cases hel : σ.element ty with
    | none => simp [stepIndex, hel] at h
    | some ty' =>
      cases hx : derefStep hd (.index z.toNat) with
      | none => simp [stepIndex, hel, hx] at h
      | some x =>
        cases x with
        | inr k => simp [stepIndex, hel, hx] at h
        | inl p =>
          by_cases hz : 0 ≤ z <;> cases hg : (s.get? p).isSome <;>
            simp [stepIndex, hel, hx, hz, hg] at h
          subst h
          exact hc
  · rw [rel_stepIndex_value ty e (fun s hd h' => hth ⟨s, hd, h'⟩)] at h
    obtain ⟨i, hi⟩ := rel_indexValue_part h
    exact rel_part_ok hc hi

theorem rel_stepPayload_part {σ : RelSetting} {v fl : String} :
    ∀ (r r' : ReadSoFar σ), stepPayload σ v fl r = some r' → ∃ i, r.1.part i = some r'.1 := by
  intro ⟨c, ty, e⟩ r' h
  cases h1 : σ.variants ty with
  | none => simp [stepPayload, h1] at h
  | some vs =>
    cases h2 : c.value? with
    | none => simp [stepPayload, h1, h2] at h
    | some w =>
      cases h3 : indexIn v vs with
      | none => simp [stepPayload, h1, h2, h3] at h
      | some n =>
        cases h4 : w.tag? with
        | none => simp [stepPayload, h1, h2, h3, h4] at h
        | some tag =>
          cases h5 : σ.payloadField ty v fl with
          | none => simp [stepPayload, h1, h2, h3, h4, h5] at h
          | some p =>
            obtain ⟨i, ty'⟩ := p
            cases h6 : c.part i with
            | none => simp [stepPayload, h1, h2, h3, h4, h5, h6] at h
            | some c' =>
              by_cases h7 : tag = n
              · simp [stepPayload, h1, h2, h3, h4, h5, h6, h7] at h
                subst h
                exact ⟨i, h6⟩
              · simp [stepPayload, h1, h2, h3, h4, h5, h7] at h

theorem rel_relDerefAt_ok {σ : RelSetting} {f : RelFrame σ} {b : Bool} {hd : Held} {c : Cursor}
    (h : relDerefAt (if b then f.entry else f.now) hd = some c) : RelCursorOK f c := by
  cases hd with
  | owned v => simp [relDerefAt] at h
  | ref p =>
    simp only [relDerefAt, Option.some.injEq] at h
    subst h
    cases b <;> simp [RelCursorOK]
  | range bs es =>
    simp only [relDerefAt, Option.some.injEq] at h
    subst h
    cases b <;> simp [RelCursorOK]

theorem rel_stepDeref_ok {σ : RelSetting} {f : RelFrame σ} {a : Bool} {r r' : ReadSoFar σ}
    (h : stepDeref σ f a r = some r') : RelCursorOK f r'.1 := by
  obtain ⟨c, ty, e⟩ := r
  cases c with
  | held rt hd =>
    cases hty : σ.referent ty with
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
        obtain ⟨c', hc', rfl⟩ := rel_map_some h
        exact rel_relDerefAt_ok hc'
  | value v => simp [stepDeref] at h
  | place s p => simp [stepDeref] at h
  | through s hd => simp [stepDeref] at h

/-- Every place a read reaches, and every range reference's referent, lies
in one of the frame's two stores. -/
theorem rel_readAt_store {σ : RelSetting} (f : RelFrame σ) :
    ∀ (t : Term) (a : Bool) (r : ReadSoFar σ), readAt σ f a t = some r → RelCursorOK f r.1
  | .name x, a, r, h => by
    rcases rel_readAt_name_cases f a x with h1 | ⟨e, h1⟩ | h1
    · rw [h1] at h
      cases h
    · rw [h1] at h
      cases h
      exact True.intro
    · rw [h1] at h
      rw [(rel_constRead_shape h).1]
      cases a <;> simp [RelCursorOK]
  | .entry t, a, r, h => by
    rw [rel_readAt_entry] at h
    obtain ⟨⟨c, ty, e⟩, h0, h1⟩ := rel_map_some h
    subst h1
    exact rel_readAt_store f t true (c, ty, e) h0
  | .field t fl, a, r, h => by
    rw [rel_readAt_field] at h
    obtain ⟨r0, h0, h1⟩ := rel_bind_some h
    obtain ⟨i, hi⟩ := rel_stepField_part r0 r h1
    exact rel_part_ok (rel_readAt_store f t a r0 h0) hi
  | .payload t v fl, a, r, h => by
    rw [rel_readAt_payload] at h
    obtain ⟨r0, h0, h1⟩ := rel_bind_some h
    obtain ⟨i, hi⟩ := rel_stepPayload_part r0 r h1
    exact rel_part_ok (rel_readAt_store f t a r0 h0) hi
  | .deref t, a, r, h => by
    rw [rel_readAt_deref] at h
    obtain ⟨r0, _, h1⟩ := rel_bind_some h
    exact rel_stepDeref_ok h1
  | .index t i, a, r, h => by
    cases hz : (evalVal σ f i).bind Val.asInt with
    | none =>
      rw [rel_readAt_index_none σ f hz] at h
      cases h
    | some z =>
      rw [rel_readAt_index_some σ f hz] at h
      obtain ⟨r0, h0, h1⟩ := rel_bind_some h
      exact rel_stepIndex_ok r0 r (rel_readAt_store f t a r0 h0) h1
  | .lit b s z, a, r, h => by
    rw [rel_readAt_lit] at h
    cases h
  | .flt b p, a, r, h => by
    rw [rel_readAt_flt] at h
    cases h
  | .measure t m, a, r, h => by
    rw [rel_readAt_measure] at h
    cases h
  | .row q tys args, a, r, h => by
    rw [rel_readAt_row] at h
    cases h
  | .add x y, a, r, h => by
    rw [rel_readAt_add] at h
    cases h
  | .sub x y, a, r, h => by
    rw [rel_readAt_sub] at h
    cases h
  | .mul x y, a, r, h => by
    rw [rel_readAt_mul] at h
    cases h

theorem rel_at?_append : ∀ (v : Owned) (l₁ l₂ : Path),
    v.at? (l₁ ++ l₂) = (v.at? l₁).bind (fun w => w.at? l₂)
  | v, [], l₂ => by simp [Owned.at?]
  | v, i :: l₁, l₂ => by
    cases v with
    | agg h t ps =>
      simp only [List.cons_append, Owned.at?]
      cases hp : ps.get? i with
      | none => simp
      | some o =>
        cases o with
        | none => simp
        | some w => exact rel_at?_append w l₁ l₂
    | keyed s =>
      simp only [List.cons_append, Owned.at?]
      cases h : s.get i with
      | none => rfl
      | some w => exact rel_at?_append w l₁ l₂
    | int b s z => simp [Owned.at?]
    | float w x => simp [Owned.at?]
    | unit => simp [Owned.at?]
    | handle o => simp [Owned.at?]

theorem rel_get?_part (s : Store) (p : Place) (w : Owned) (i : Nat) (pre : Path) (h : s.get? p = some (.owned w)) :
    s.get? ⟨p.root, p.path ++ (pre ++ [i])⟩ = (w.at? (pre ++ [i])).map Held.owned := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    simp [Store.get?] at h
    cases pre <;> simp [Store.get?, h]
  | cons j rest =>
    rcases hr : s.root? r with _ | (v | ⟨q, _⟩ | ⟨b, es, _⟩)
    · simp [Store.get?, hr] at h
    · simp [Store.get?, hr] at h ⊢
      have := rel_at?_append v (j :: rest) (pre ++ [i])
      simp [h] at this
      simp [this]
    · simp [Store.get?, hr] at h
    · simp [Store.get?, hr] at h

theorem rel_part_value (c : Cursor) (w : Owned) (i : Nat) (pre : Path) (h : c.value? = some w) :
    (c.part i pre).map Cursor.value? = (w.at? (pre ++ [i])).map some := by
  cases c with
  | held x hd =>
    cases hd with
    | owned v =>
      simp only [Cursor.value?, Option.some.injEq] at h
      subst h
      simp only [Cursor.part]
      rcases v.at? (pre ++ [i]) with _ | u <;> rfl
    | ref p => simp [Cursor.value?] at h
    | range b es => simp [Cursor.value?] at h
  | value v =>
    simp only [Cursor.value?, Option.some.injEq] at h
    subst h
    simp only [Cursor.part]
    rcases v.at? (pre ++ [i]) with _ | u <;> rfl
  | place s p =>
    have hg : s.get? p = some (.owned w) := by
      simp only [Cursor.value?] at h
      split at h <;> simp_all
    have hq := rel_get?_part s p w i pre hg
    rcases hw : w.at? (pre ++ [i]) with _ | u
    · simp [Cursor.part, hq, hw]
    · simp [Cursor.part, Cursor.value?, hq, hw]
  | through s hd => simp [Cursor.value?] at h

theorem rel_parts_get?_lt : ∀ (ps : Parts) (i : Nat) (o : Option Owned), ps.get? i = some o → i < ps.length
  | .nil, i, o, h => by simp [Parts.get?] at h
  | .vacant r, 0, _, _ => by simp [Parts.length]
  | .full v r, 0, _, _ => by simp [Parts.length]
  | .vacant r, i + 1, o, h => by
    have := rel_parts_get?_lt r i o (by simpa [Parts.get?] using h)
    simp only [Parts.length]
    omega
  | .full v r, i + 1, o, h => by
    have := rel_parts_get?_lt r i o (by simpa [Parts.get?] using h)
    simp only [Parts.length]
    omega

theorem rel_get?_owned {s : Store} {r : Root} {path : Path} {v : Owned}
    (h : s.get? ⟨r, path⟩ = some (.owned v)) :
    ∃ v0, s.root? r = some (.owned v0) ∧ v0.at? path = some v := by
  cases path with
  | nil => exact ⟨v, h, rfl⟩
  | cons i rest =>
    cases hr : s.root? r with
    | none => simp [Store.get?, hr] at h
    | some hd =>
      cases hd with
      | ref q => simp [Store.get?, hr] at h
      | range b es => simp [Store.get?, hr] at h
      | owned v0 =>
        refine ⟨v0, rfl, ?_⟩
        simp only [Store.get?, hr] at h
        obtain ⟨w, hw, hwv⟩ := rel_map_some h
        cases hwv
        exact hw

theorem rel_get?_of_root {s : Store} {r : Root} {v0 w : Owned} {path : Path}
    (h0 : s.root? r = some (.owned v0)) (h : v0.at? path = some w) :
    s.get? ⟨r, path⟩ = some (.owned w) := by
  cases path with
  | nil =>
    have hvw : v0 = w := by simpa [Owned.at?] using h
    subst hvw
    exact h0
  | cons i rest => simp [Store.get?, h0, h]

theorem rel_nil_or_snoc : ∀ (l : Path), l = [] ∨ ∃ q i, l = q ++ [i]
  | [] => .inl rfl
  | a :: l => by
    rcases rel_nil_or_snoc l with h | ⟨q, i, h⟩
    · exact .inr ⟨[], a, by simp [h]⟩
    · exact .inr ⟨a :: q, i, by simp [h]⟩

theorem rel_snoc_last (q : Path) (i : Nat) :
    (q ++ [i]).getLast? = some i ∧ (q ++ [i]).dropLast = q := by
  simp

/-- A place that holds a value and whose root exists exists and holds a
value. -/
theorem rel_placeExists_of_root {s : Store} {p : Place} {v : Owned} (hre : s.rootExists p.root = true)
    (h : s.get? p = some (.owned v)) : s.placeExists p = true ∧ s.holds p = true := by
  obtain ⟨r, path⟩ := p
  obtain ⟨v0, h0, hv⟩ := rel_get?_owned h
  refine ⟨?_, by simp [Store.holds, h]⟩
  have hre : s.rootExists r = true := hre
  have hpre : ((List.range path.length).all fun n => s.holds ⟨r, path.take n⟩) = true := by
    rw [List.all_eq_true]
    intro n _
    have e := List.take_append_drop n path
    have hv' : v0.at? (path.take n ++ path.drop n) = some v := by
      rw [e]
      exact hv
    rw [rel_at?_append] at hv'
    cases hw : v0.at? (path.take n) with
    | none =>
      rw [hw] at hv'
      simp at hv'
    | some w => simp [Store.holds, rel_get?_of_root h0 hw]
  unfold Store.placeExists
  simp only [Bool.and_eq_true]
  refine ⟨⟨hre, hpre⟩, ?_⟩
  rcases rel_nil_or_snoc path with hp | ⟨q, i, hp⟩
  · subst hp
    rfl
  · subst hp
    rw [rel_at?_append] at hv
    cases hw : v0.at? q with
    | none =>
      rw [hw] at hv
      simp at hv
    | some w =>
      rw [hw] at hv
      have hv2 : w.at? [i] = some v := hv
      cases w with
      | agg hh t ps =>
        have hw' := rel_get?_of_root h0 hw
        cases hg : ps.get? i with
        | none => simp [Owned.at?, hg] at hv2
        | some o =>
          have hlt := rel_parts_get?_lt ps i o hg
          rw [(rel_snoc_last q i).1, (rel_snoc_last q i).2]
          simp [hw', hlt]
      | keyed s =>
        have hw' := rel_get?_of_root h0 hw
        rw [(rel_snoc_last q i).1, (rel_snoc_last q i).2]
        simp [hw']
      | int b s z => simp [Owned.at?] at hv2
      | float w x => simp [Owned.at?] at hv2
      | unit => simp [Owned.at?] at hv2
      | handle o => simp [Owned.at?] at hv2

/-- A place that holds a value in a store whose every root exists exists and
holds a value. -/
theorem rel_placeExists_of_get {s : Store} {p : Place} {v : Owned}
    (hroot : ∀ r, (s.root? r).isSome = true → s.rootExists r = true)
    (h : s.get? p = some (.owned v)) : s.placeExists p = true ∧ s.holds p = true := by
  obtain ⟨v0, h0, _⟩ := rel_get?_owned h
  exact rel_placeExists_of_root (hroot _ (by simp [h0])) h

/-- REL-4 against the machine. -/
theorem definedReadIsMachineRead : DefinedReadIsMachineRead := by
  intro σ f atEntry t s p ty e hE hN h hv
  have hs : s = f.entry ∨ s = f.now := rel_readAt_store f t atEntry _ h
  refine ⟨hs, ?_⟩
  have hroot : ∀ r, (s.root? r).isSome = true → s.rootExists r = true := by
    rcases hs with rfl | rfl
    · exact hE
    · exact hN
  cases hg : s.get? p with
  | none => simp [Cursor.value?, hg] at hv
  | some hd =>
    cases hd with
    | ref q => simp [Cursor.value?, hg] at hv
    | range b es => simp [Cursor.value?, hg] at hv
    | owned w => exact rel_placeExists_of_get hroot hg

/-! ## ConstantsFoldExactly -/

theorem rel_foldConst_eval {σ : RelSetting} {f : RelFrame σ}
    (hc : ∀ x, (σ.constant x).isSome = true → List.lookup x f.bound = none ∧ f.lookup x = none)
    (hs : ConstantsInStore σ f) :
    ∀ (t : Term) (z : Int), t.foldConst σ = some z → evalInt σ f t = some z
  | .lit _ _ z', z, h => by
    have hz : z' = z := by simpa [Term.foldConst] using h
    subst hz
    rfl
  | .name x, z, h => by
    cases hx : σ.constant x with
    | none => simp [Term.foldConst, hx] at h
    | some p =>
      obtain ⟨ty, k⟩ := p
      have hk : k = some z := by simpa [Term.foldConst, hx] using h
      obtain ⟨hb, hl⟩ := hc x (by simp [hx])
      obtain ⟨_, hst⟩ := hs x ty k hx
      cases hg : f.now.get? ⟨.constant x, []⟩ with
      | none => simp [evalInt, evalVal, hb, hl, constRead, hx, hg, hk, Val.asInt]
      | some hd =>
        obtain ⟨b, sg, rfl⟩ := hst z hd hk hg
        simp [evalInt, evalVal, hb, hl, constRead, hx, hg, Cursor.value?, Val.ofOwned, Val.asInt]
  | .add a b, z, h => by
    have key : Term.foldConst σ (.add a b) =
        (a.foldConst σ).bind fun x => (b.foldConst σ).bind fun y => some (x + y) := rfl
    cases ha : a.foldConst σ with
    | none =>
      rw [key, ha] at h
      simp at h
    | some x =>
      cases hb : b.foldConst σ with
      | none =>
        rw [key, ha, hb] at h
        simp at h
      | some y =>
        rw [key, ha, hb] at h
        have hz : x + y = z := Option.some.inj h
        have iha := rel_foldConst_eval hc hs a x ha
        have ihb := rel_foldConst_eval hc hs b y hb
        simp only [evalInt] at iha ihb ⊢
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .sub a b, z, h => by
    have key : Term.foldConst σ (.sub a b) =
        (a.foldConst σ).bind fun x => (b.foldConst σ).bind fun y => some (x - y) := rfl
    cases ha : a.foldConst σ with
    | none =>
      rw [key, ha] at h
      simp at h
    | some x =>
      cases hb : b.foldConst σ with
      | none =>
        rw [key, ha, hb] at h
        simp at h
      | some y =>
        rw [key, ha, hb] at h
        have hz : x - y = z := Option.some.inj h
        have iha := rel_foldConst_eval hc hs a x ha
        have ihb := rel_foldConst_eval hc hs b y hb
        simp only [evalInt] at iha ihb ⊢
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .mul a b, z, h => by
    have key : Term.foldConst σ (.mul a b) =
        (a.foldConst σ).bind fun x => (b.foldConst σ).bind fun y => some (x * y) := rfl
    cases ha : a.foldConst σ with
    | none =>
      rw [key, ha] at h
      simp at h
    | some x =>
      cases hb : b.foldConst σ with
      | none =>
        rw [key, ha, hb] at h
        simp at h
      | some y =>
        rw [key, ha, hb] at h
        have hz : x * y = z := Option.some.inj h
        have iha := rel_foldConst_eval hc hs a x ha
        have ihb := rel_foldConst_eval hc hs b y hb
        simp only [evalInt] at iha ihb ⊢
        simp [evalVal, iha, ihb, Val.asInt, hz]
  | .entry _, _, h => by simp [Term.foldConst] at h
  | .field .., _, h => by simp [Term.foldConst] at h
  | .payload .., _, h => by simp [Term.foldConst] at h
  | .deref _, _, h => by simp [Term.foldConst] at h
  | .index .., _, h => by simp [Term.foldConst] at h
  | .measure .., _, h => by simp [Term.foldConst] at h
  | .row .., _, h => by simp [Term.foldConst] at h

/-- REL-2, first bullet. -/
theorem constantsFoldExactly : ConstantsFoldExactly := by
  intro σ f t z hc hs h
  exact rel_foldConst_eval hc hs t z h

/-! ## EntryFormerOneRead -/

/-- MSR-3, second bullet. -/
theorem entryFormerOneRead : EntryFormerOneRead := by
  intro σ f p m
  rw [rel_evalVal_entry_measure, rel_evalVal_measure, rel_readAt_deref, rel_readAt_deref,
    rel_readAt_entry, rel_bind_deref_flag, rel_relMeasureOf_flag]

/-! ## RangeDecided -/

theorem rel_decideConclusion_iff {σ : RelSetting} (f : RelFrame σ) (gs : List Rel) (c : Rel) :
    decideConclusion σ f gs c = true ↔ concludes σ f gs c := by
  have hA : (∀ t ∈ gs.flatMap Rel.reads ++ c.reads, t.definedIn σ f = true) ↔
      ((gs.flatMap Rel.reads ++ c.reads).all fun t => t.definedIn σ f) = true :=
    List.all_eq_true.symm
  have hB : (∀ g ∈ gs, evalRel σ f g = some true) ↔
      (gs.all fun g => evalRel σ f g == some true) = true := by
    simp only [List.all_eq_true, beq_iff_eq]
  have hC : evalRel σ f c = some true ↔ (evalRel σ f c == some true) = true := beq_iff_eq.symm
  unfold decideConclusion concludes
  rw [hA, hB, hC]
  generalize ((gs.flatMap Rel.reads ++ c.reads).all fun t => t.definedIn σ f) = A
  generalize (gs.all fun g => evalRel σ f g == some true) = B
  generalize (evalRel σ f c == some true) = C
  cases A <;> cases B <;> cases C <;> decide

theorem rel_decideFrom_iff (σ : RelSetting) (c : RangeClause) :
    ∀ (bs : List Binder) (f : RelFrame σ), decideFrom σ c f bs = true ↔ holdsFrom σ c f bs
  | [], f => by
    simp only [decideFrom, holdsFrom, List.all_eq_true]
    constructor
    · intro h r hr
      exact (rel_decideConclusion_iff f c.guards r).1 (h r hr)
    · intro h r hr
      exact (rel_decideConclusion_iff f c.guards r).2 (h r hr)
  | b :: bs, f => by
    simp only [decideFrom, holdsFrom]
    cases hlo : evalInt σ f b.lo with
    | none => simp
    | some lo =>
      cases hhi : evalInt σ f b.hi with
      | none => simp
      | some hi =>
        simp only [List.all_eq_true, List.mem_range]
        constructor
        · intro h
          refine ⟨lo, hi, rfl, rfl, fun z hz1 hz2 => ?_⟩
          have h0 : (((z - lo).toNat : Nat) : Int) = z - lo := Int.toNat_of_nonneg (by omega)
          have hk := h (z - lo).toNat (by first | omega | exact Int.lt_toNat.2 (by omega))
          have e : lo + (((z - lo).toNat : Nat) : Int) = z := by omega
          rw [e] at hk
          exact (rel_decideFrom_iff σ c bs _).1 hk
        · rintro ⟨lo', hi', h1, h2, h⟩ k hk
          cases h1
          cases h2
          have hk' : (k : Int) < hi - lo := by first | omega | exact Int.lt_toNat.1 hk
          exact (rel_decideFrom_iff σ c bs _).2 (h _ (by omega) (by omega))

/-- REL-1 and REL-4. -/
theorem rangeDecided : RangeDecided := fun σ f c => rel_decideFrom_iff σ c c.binders f

/-! ## RoutedOwedOnlyOnVariant -/

@[simp] theorem scopedRead_ne_routed (k : PlaceKind) (j : Nat) (r : ScopedRead)
    (i n : Nat) (s : Stated) : r.obligation k j ≠ .routed i n s := by
  unfold ScopedRead.obligation
  split <;> simp

theorem rel_routed_go (ex : ExitInfo) (variantOf : Route → Option Nat) (i n : Nat) (s : Stated) :
    ∀ (es : List Ensures) (j : Nat),
      Obligation.routed i n s ∈ owedAtExit.go (ex := ex) (variantOf := variantOf) j es →
      ex.selects (some n) = true
  | [], j, h => by simp [owedAtExit.go] at h
  | e :: rest, j, h => by
    simp only [owedAtExit.go, List.mem_append] at h
    rcases h with h | h
    · cases hr : e.route with
      | none => simp [hr] at h
      | some rt =>
        cases hv : variantOf rt with
        | none => simp [hr, hv] at h
        | some m =>
          by_cases hs : ex.selects (some m) = true
          · simp [hr, hv, hs] at h
            obtain ⟨_, rfl, _⟩ := h
            exact hs
          · simp [hr, hv, hs] at h
    · exact rel_routed_go ex variantOf i n s rest (j + 1) h

/-- REL-6, second bullet. -/
theorem routedOwedOnlyOnVariant : RoutedOwedOnlyOnVariant := by
  intro c ex variantOf i n s h
  exact rel_routed_go ex variantOf i n s c.ensures 0 (by simpa [owedAtExit] using h)

/-! ## Terms compared as written -/

mutual
theorem rel_term_beq_eq : ∀ (a b : Term), Term.beq a b = true → a = b
  | .lit x1 y1 z1, b, h => by
    cases b with
    | lit x2 y2 z2 =>
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl
    | _ => simp [Term.beq] at h
  | .flt w1 b1, b, h => by
    cases b with
    | flt w2 b2 =>
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | _ => simp [Term.beq] at h
  | .name x, b, h => by
    cases b with
    | name y =>
      simp only [Term.beq, beq_iff_eq] at h
      rw [h]
    | _ => simp [Term.beq] at h
  | .entry t, b, h => by
    cases b with
    | entry t' =>
      simp only [Term.beq] at h
      rw [rel_term_beq_eq t t' h]
    | _ => simp [Term.beq] at h
  | .field t x, b, h => by
    cases b with
    | field t' x' =>
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [rel_term_beq_eq t t' h1]
    | _ => simp [Term.beq] at h
  | .payload t v x, b, h => by
    cases b with
    | payload t' v' x' =>
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
      rw [rel_term_beq_eq t t' h1]
    | _ => simp [Term.beq] at h
  | .deref t, b, h => by
    cases b with
    | deref t' =>
      simp only [Term.beq] at h
      rw [rel_term_beq_eq t t' h]
    | _ => simp [Term.beq] at h
  | .index t i, b, h => by
    cases b with
    | index t' i' =>
      simp only [Term.beq, Bool.and_eq_true] at h
      rw [rel_term_beq_eq t t' h.1, rel_term_beq_eq i i' h.2]
    | _ => simp [Term.beq] at h
  | .measure t m, b, h => by
    cases b with
    | measure t' m' =>
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [rel_term_beq_eq t t' h1]
    | _ => simp [Term.beq] at h
  | .row r tys args, b, h => by
    cases b with
    | row r' tys' args' =>
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
      rw [rel_terms_beq_eq args args' h3]
    | _ => simp [Term.beq] at h
  | .add x y, b, h => by
    cases b with
    | add x' y' =>
      simp only [Term.beq, Bool.and_eq_true] at h
      rw [rel_term_beq_eq x x' h.1, rel_term_beq_eq y y' h.2]
    | _ => simp [Term.beq] at h
  | .sub x y, b, h => by
    cases b with
    | sub x' y' =>
      simp only [Term.beq, Bool.and_eq_true] at h
      rw [rel_term_beq_eq x x' h.1, rel_term_beq_eq y y' h.2]
    | _ => simp [Term.beq] at h
  | .mul x y, b, h => by
    cases b with
    | mul x' y' =>
      simp only [Term.beq, Bool.and_eq_true] at h
      rw [rel_term_beq_eq x x' h.1, rel_term_beq_eq y y' h.2]
    | _ => simp [Term.beq] at h

theorem rel_terms_beq_eq : ∀ (a b : Terms), Terms.beq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [Terms.beq] at h
  | .cons _ _, .nil, h => by simp [Terms.beq] at h
  | .cons t r, .cons t' r', h => by
    simp only [Terms.beq, Bool.and_eq_true] at h
    rw [rel_term_beq_eq t t' h.1, rel_terms_beq_eq r r' h.2]
end

theorem rel_ofOwned_int {w : Owned} {z : Int} (h : Val.ofOwned w = .int z) : ∃ b s, w = .int b s z := by
  cases w with
  | int b s z' =>
    have hz : z' = z := by simpa [Val.ofOwned] using h
    exact ⟨b, s, by rw [hz]⟩
  | _ => simp [Val.ofOwned] at h

/-! ## The formation of a range clause -/

section RangeFormation

variable {σ : RelSetting} {ctx : PlaceCtx σ} {k : PlaceKind} {B : List String}

/-- What a range clause's formation gives: its ranges' ends formed in order,
and each guard and conclusion formed with every bound variable in scope. -/
theorem rangeFailure_none {c : RangeClause} (h : rangeFailure σ ctx k B c = none) :
    rangesFailure σ ctx k B c.binders = none ∧
      ∀ g ∈ c.guards ++ c.concl, relFailure σ ctx k (c.binders.map (·.var) ++ B) g = none := by
  simp only [rangeFailure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hr : rangesFailure σ ctx k B c.binders with
      | some e =>
        rw [hr] at h
        cases h
      | none =>
        rw [hr] at h
        refine ⟨rfl, ?_⟩
        cases hs : (c.guards ++ c.concl).findSome? (relFailure σ ctx k (c.binders.map (·.var) ++ B)) with
        | some e =>
          rw [hs] at h
          cases h
        | none => exact List.findSome?_eq_none_iff.1 hs

/-- The first range of formed ranges has formed ends, and the rest are formed
with its variable in scope. -/
theorem rangesFailure_cons {b : Binder} {bs : List Binder}
    (h : rangesFailure σ ctx k B (b :: bs) = none) :
    termFailure σ ctx k B b.lo = none ∧ termFailure σ ctx k B b.hi = none ∧
      rangesFailure σ ctx k (b.var :: B) bs = none := by
  simp only [rangesFailure] at h
  cases hl : termFailure σ ctx k B b.lo with
  | some e => simp [hl] at h
  | none =>
    cases hh : termFailure σ ctx k B b.hi with
    | some e => simp [hl, hh] at h
    | none =>
      simp only [hl, hh] at h
      exact ⟨rfl, rfl, h⟩

end RangeFormation

end Kernel
