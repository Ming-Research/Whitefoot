module

public import Whitefoot.RelReads

/-!
# Frames that agree on the names a term holds (part L7)

A read, a term's type and its value look a frame's bound variables up only
at the names the term holds (`occ`): its roots, its subscripts' names and its
operands'. Each such name is one the term reads (`occ_names`). So two frames
that differ only in their bound variables, and agree on those names, give
the term one read, one type and one value (`readAt_agree`, `typeOf_agree`,
`evalVal_agree`), and binding a name the term does not hold leaves its read
as it was (`readAt_bind`).
Part L11's proofs read a carried invariant's part this way; the helpers are
in namespace `Kernel.Frames`.
-/

@[expose] public section


namespace Kernel
namespace Frames

mutual
/-- The names a term holds, at any place in it. -/
def occ : Term → List String
  | .lit .. => []
  | .flt .. => []
  | .name x => [x]
  | .entry t => occ t
  | .field t _ => occ t
  | .payload t _ _ => occ t
  | .deref t => occ t
  | .index t i => occ t ++ occ i
  | .measure t _ => occ t
  | .row _ _ args => occs args
  | .add a b => occ a ++ occ b
  | .sub a b => occ a ++ occ b
  | .mul a b => occ a ++ occ b

/-- The names operands hold. -/
def occs : Terms → List String
  | .nil => []
  | .cons t r => occ t ++ occs r
end

/-! ## Each name a term holds is a name it reads -/

mutual
/-- Each name a term holds is the root of a read that takes no step. -/
theorem occ_root : ∀ (t : Term) (e : Bool) (x : String), x ∈ occ t →
    ∃ r ∈ (t.normAt e).formedReads, (r = .name x ∨ r = .entry (.name x))
  | .lit .., _, _, h => by simp [occ] at h
  | .flt .., _, _, h => by simp [occ] at h
  | .name y, e, x, h => by
    have hx : x = y := by simpa [occ] using h
    subst hx
    cases e
    · exact ⟨.name x, by simp [Term.normAt, Term.formedReads], Or.inl rfl⟩
    · exact ⟨.entry (.name x), by simp [Term.normAt, Term.formedReads], Or.inr rfl⟩
  | .entry t, _, x, h => by
    obtain ⟨r, hr, hx⟩ := occ_root t true x h
    exact ⟨r, hr, hx⟩
  | .field t fl, e, x, h => by
    obtain ⟨r, hr, hx⟩ := occ_root t e x h
    exact ⟨r, show r ∈ (t.normAt e).formedReads ++ [Term.field (t.normAt e) fl] by simp [hr], hx⟩
  | .payload t v fl, e, x, h => by
    obtain ⟨r, hr, hx⟩ := occ_root t e x h
    exact ⟨r, show r ∈ (t.normAt e).formedReads ++ [Term.payload (t.normAt e) v fl] by simp [hr], hx⟩
  | .deref t, e, x, h => by
    obtain ⟨r, hr, hx⟩ := occ_root t e x h
    exact ⟨r, show r ∈ (t.normAt e).formedReads ++ [Term.deref (t.normAt e)] by simp [hr], hx⟩
  | .measure t m, e, x, h => by
    obtain ⟨r, hr, hx⟩ := occ_root t e x h
    exact ⟨r, show r ∈ (t.normAt e).formedReads ++ [Term.measure (t.normAt e) m] by simp [hr], hx⟩
  | .index t i, e, x, h => by
    have h' : x ∈ occ t ∨ x ∈ occ i := by simpa [occ] using h
    rcases h' with h' | h'
    · obtain ⟨r, hr, hx⟩ := occ_root t e x h'
      exact ⟨r, show r ∈ (t.normAt e).formedReads ++ (i.normAt false).formedReads ++
        [Term.index (t.normAt e) (i.normAt false)] by simp [hr], hx⟩
    · obtain ⟨r, hr, hx⟩ := occ_root i false x h'
      exact ⟨r, show r ∈ (t.normAt e).formedReads ++ (i.normAt false).formedReads ++
        [Term.index (t.normAt e) (i.normAt false)] by simp [hr], hx⟩
  | .row r tys args, _, x, h => by
    obtain ⟨u, hu, hx⟩ := occs_root args x h
    exact ⟨u, hu, hx⟩
  | .add a b, e, x, h => by
    have h' : x ∈ occ a ∨ x ∈ occ b := by simpa [occ] using h
    rcases h' with h' | h'
    · obtain ⟨r, hr, hx⟩ := occ_root a e x h'
      exact ⟨r, show r ∈ (a.normAt e).formedReads ++ (b.normAt e).formedReads by simp [hr], hx⟩
    · obtain ⟨r, hr, hx⟩ := occ_root b e x h'
      exact ⟨r, show r ∈ (a.normAt e).formedReads ++ (b.normAt e).formedReads by simp [hr], hx⟩
  | .sub a b, e, x, h => by
    have h' : x ∈ occ a ∨ x ∈ occ b := by simpa [occ] using h
    rcases h' with h' | h'
    · obtain ⟨r, hr, hx⟩ := occ_root a e x h'
      exact ⟨r, show r ∈ (a.normAt e).formedReads ++ (b.normAt e).formedReads by simp [hr], hx⟩
    · obtain ⟨r, hr, hx⟩ := occ_root b e x h'
      exact ⟨r, show r ∈ (a.normAt e).formedReads ++ (b.normAt e).formedReads by simp [hr], hx⟩
  | .mul a b, e, x, h => by
    have h' : x ∈ occ a ∨ x ∈ occ b := by simpa [occ] using h
    rcases h' with h' | h'
    · obtain ⟨r, hr, hx⟩ := occ_root a e x h'
      exact ⟨r, show r ∈ (a.normAt e).formedReads ++ (b.normAt e).formedReads by simp [hr], hx⟩
    · obtain ⟨r, hr, hx⟩ := occ_root b e x h'
      exact ⟨r, show r ∈ (a.normAt e).formedReads ++ (b.normAt e).formedReads by simp [hr], hx⟩

/-- The same, for operands. -/
theorem occs_root : ∀ (ts : Terms) (x : String), x ∈ occs ts →
    ∃ r ∈ Terms.formedReads (Terms.normAt ts), (r = .name x ∨ r = .entry (.name x))
  | .nil, _, h => by simp [occs] at h
  | .cons t rest, x, h => by
    have h' : x ∈ occ t ∨ x ∈ occs rest := by simpa [occs] using h
    rcases h' with h' | h'
    · obtain ⟨r, hr, hx⟩ := occ_root t false x h'
      exact ⟨r, show r ∈ (t.normAt false).formedReads ++ Terms.formedReads (Terms.normAt rest) by
        simp [hr], hx⟩
    · obtain ⟨r, hr, hx⟩ := occs_root rest x h'
      exact ⟨r, show r ∈ (t.normAt false).formedReads ++ Terms.formedReads (Terms.normAt rest) by
        simp [hr], hx⟩
end

theorem occ_formed (t : Term) (e : Bool) (x : String) (h : x ∈ occ t) :
    ∃ r ∈ (t.normAt e).formedReads, r.root? = some x := by
  obtain ⟨r, hr, hx⟩ := occ_root t e x h
  refine ⟨r, hr, ?_⟩
  rcases hx with hx | hx <;> rw [hx] <;> rfl

/-- A name's membership in the names a term reads: a root of one of the reads
it forms. -/
theorem mem_names_iff {t : Term} {x : String} :
    x ∈ t.names ↔ ∃ r ∈ (t.normAt false).formedReads, r.root? = some x := by
  rw [Term.names, List.mem_eraseDups, List.mem_filterMap] <;> rfl

/-- Each name a term holds is a name it reads. -/
theorem occ_names {t : Term} {x : String} (h : x ∈ occ t) : x ∈ t.names :=
  mem_names_iff.2 (occ_formed t false x h)

/-! ## Frames that agree on the names a term holds -/

variable {σ : RelSetting}

theorem readAt_index_agree {f g : RelFrame σ} {a : Bool} {t i : Term}
    (hi : evalVal σ f i = evalVal σ g i) (ht : readAt σ f a t = readAt σ g a t) :
    readAt σ f a (.index t i) = readAt σ g a (.index t i) := by
  cases hz : (evalVal σ g i).bind Val.asInt with
  | none =>
    rw [rel_readAt_index_none σ f (by rw [hi]; exact hz), rel_readAt_index_none σ g hz]
  | some z =>
    rw [rel_readAt_index_some σ f (by rw [hi]; exact hz), rel_readAt_index_some σ g hz, ht]

theorem evalVal_entry_name (f : RelFrame σ) (x : String) :
    evalVal σ f (.entry (.name x)) = relValueOf (readAt σ f true (.name x)) := by
  first | rfl | (simp [evalVal]; rfl)

theorem readAt_name_agree (f : RelFrame σ) (b : List (String × Int)) (x : String) (a : Bool)
    (hx : List.lookup x f.bound = List.lookup x b) :
    readAt σ f a (.name x) = readAt σ { f with bound := b } a (.name x) := by
  simp only [readAt, hx] <;> rfl

/-- A name's type reads the bound variables only at that name. -/
theorem tyOf_agree (f : RelFrame σ) (b : List (String × Int)) (x : String)
    (hx : List.lookup x f.bound = List.lookup x b) :
    f.tyOf x = ({ f with bound := b } : RelFrame σ).tyOf x := by
  first
  | (simp only [RelFrame.tyOf, hx] <;> rfl)
  | (unfold RelFrame.tyOf; rw [hx]; rfl)

mutual
/-- Two frames that differ only in their bound variables, and agree on the
names a term holds, give it one type. -/
theorem typeOf_agree (f : RelFrame σ) (b : List (String × Int)) :
    ∀ (t : Term), (∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b) →
      typeOf σ f.tyOf t = typeOf σ ({ f with bound := b } : RelFrame σ).tyOf t
  | .lit .., _ => by simp only [typeOf]
  | .flt .., _ => by simp only [typeOf]
  | .name x, h => by
    simp only [typeOf]
    exact tyOf_agree f b x (h x (by simp [occ]))
  | .entry t, h => by simp only [typeOf, typeOf_agree f b t h]
  | .field t _, h => by simp only [typeOf, typeOf_agree f b t h]
  | .payload t _ _, h => by simp only [typeOf, typeOf_agree f b t h]
  | .deref t, h => by simp only [typeOf, typeOf_agree f b t h]
  | .index t _, h => by
    simp only [typeOf, typeOf_agree f b t fun y hy => h y (by simp [occ, hy])]
  | .measure t _, h => by simp only [typeOf, typeOf_agree f b t h]
  | .row _ _ args, h => by simp only [typeOf, typesOf_agree f b args h]
  | .add x _, h => by
    simp only [typeOf, typeOf_agree f b x fun y hy => h y (by simp [occ, hy])]
  | .sub x _, h => by
    simp only [typeOf, typeOf_agree f b x fun y hy => h y (by simp [occ, hy])]
  | .mul x _, h => by
    simp only [typeOf, typeOf_agree f b x fun y hy => h y (by simp [occ, hy])]

/-- The same, for operands' types. -/
theorem typesOf_agree (f : RelFrame σ) (b : List (String × Int)) :
    ∀ (ts : Terms), (∀ y ∈ occs ts, List.lookup y f.bound = List.lookup y b) →
      typesOf σ f.tyOf ts = typesOf σ ({ f with bound := b } : RelFrame σ).tyOf ts
  | .nil, _ => by simp only [typesOf]
  | .cons t r, h => by
    simp only [typesOf, typeOf_agree f b t fun y hy => h y (by simp [occs, hy]),
      typesOf_agree f b r fun y hy => h y (by simp [occs, hy])]
end

mutual
/-- Two frames that differ only in their bound variables, and agree on the
names a term holds, give it one read. -/
theorem readAt_agree (f : RelFrame σ) (b : List (String × Int)) :
    ∀ (t : Term) (a : Bool), (∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b) →
      readAt σ f a t = readAt σ { f with bound := b } a t
  | .name x, a, h => readAt_name_agree f b x a (h x (by simp [occ]))
  | .entry t, _, h => by
    rw [rel_readAt_entry, rel_readAt_entry, readAt_agree f b t true h]
  | .field t fl, a, h => by
    rw [rel_readAt_field, rel_readAt_field, readAt_agree f b t a h]
  | .payload t v fl, a, h => by
    rw [rel_readAt_payload, rel_readAt_payload, readAt_agree f b t a h]
  | .deref t, a, h => by
    rw [rel_readAt_deref, rel_readAt_deref, readAt_agree f b t a h] <;> rfl
  | .index t i, a, h => by
    have ht : ∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b :=
      fun y hy => h y (by simp [occ, hy])
    have hi : ∀ y ∈ occ i, List.lookup y f.bound = List.lookup y b :=
      fun y hy => h y (by simp [occ, hy])
    exact readAt_index_agree (evalVal_agree f b i hi) (readAt_agree f b t a ht)
  | .lit .., _, _ => by simp only [rel_readAt_lit]
  | .flt .., _, _ => by simp only [rel_readAt_flt]
  | .measure .., _, _ => by simp only [rel_readAt_measure]
  | .row .., _, _ => by simp only [rel_readAt_row]
  | .add .., _, _ => by simp only [rel_readAt_add]
  | .sub .., _, _ => by simp only [rel_readAt_sub]
  | .mul .., _, _ => by simp only [rel_readAt_mul]

/-- The same, for a term's value. -/
theorem evalVal_agree (f : RelFrame σ) (b : List (String × Int)) :
    ∀ (t : Term), (∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b) →
      evalVal σ f t = evalVal σ { f with bound := b } t
  | .lit .., _ => rfl
  | .flt .., _ => rfl
  | .name x, h => by
    have hx : List.lookup x f.bound = List.lookup x b := h x (by simp [occ])
    simp only [evalVal, hx] <;> rfl
  | .entry t, h => evalVal_entry_agree f b t h
  | .field t fl, h => by
    rw [rel_evalVal_field, rel_evalVal_field, rel_readAt_field, rel_readAt_field,
      readAt_agree f b t false h]
  | .payload t v fl, h => by
    rw [rel_evalVal_payload, rel_evalVal_payload, rel_readAt_payload, rel_readAt_payload,
      readAt_agree f b t false h]
  | .deref t, h => by
    rw [rel_evalVal_deref, rel_evalVal_deref, rel_readAt_deref, rel_readAt_deref,
      readAt_agree f b t false h] <;> rfl
  | .index t i, h => by
    have ht : ∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b :=
      fun y hy => h y (by simp [occ, hy])
    have hi : ∀ y ∈ occ i, List.lookup y f.bound = List.lookup y b :=
      fun y hy => h y (by simp [occ, hy])
    rw [rel_evalVal_index, rel_evalVal_index,
      readAt_index_agree (evalVal_agree f b i hi) (readAt_agree f b t false ht)]
  | .measure t m, h => by
    rw [rel_evalVal_measure, rel_evalVal_measure, readAt_agree f b t false h]
  | .row r tys args, h => by
    have hv := evalVals_agree f b args h
    have ht := typesOf_agree f b args h
    simp only [evalVal, hv, ht]
  | .add x y, h => by
    have hx := evalVal_agree f b x fun z hz => h z (by simp [occ, hz])
    have hy := evalVal_agree f b y fun z hz => h z (by simp [occ, hz])
    simp only [evalVal, hx, hy]
  | .sub x y, h => by
    have hx := evalVal_agree f b x fun z hz => h z (by simp [occ, hz])
    have hy := evalVal_agree f b y fun z hz => h z (by simp [occ, hz])
    simp only [evalVal, hx, hy]
  | .mul x y, h => by
    have hx := evalVal_agree f b x fun z hz => h z (by simp [occ, hz])
    have hy := evalVal_agree f b y fun z hz => h z (by simp [occ, hz])
    simp only [evalVal, hx, hy]

/-- The same, for a value under the entry former. -/
theorem evalVal_entry_agree (f : RelFrame σ) (b : List (String × Int)) :
    ∀ (t : Term), (∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b) →
      evalVal σ f (.entry t) = evalVal σ { f with bound := b } (.entry t)
  | .entry t, h => by
    rw [rel_evalVal_entry_entry, rel_evalVal_entry_entry]
    exact evalVal_entry_agree f b t h
  | .measure t m, h => by
    rw [rel_evalVal_entry_measure, rel_evalVal_entry_measure, readAt_agree f b t true h]
  | .name x, h => by
    rw [evalVal_entry_name, evalVal_entry_name,
      readAt_name_agree f b x true (h x (by simp [occ]))]
  | .field t fl, h => by
    rw [rel_evalVal_entry_field, rel_evalVal_entry_field, rel_readAt_field, rel_readAt_field,
      readAt_agree f b t true h]
  | .payload t v fl, h => by
    rw [rel_evalVal_entry_payload, rel_evalVal_entry_payload, rel_readAt_payload,
      rel_readAt_payload, readAt_agree f b t true h]
  | .deref t, h => by
    rw [rel_evalVal_entry_deref, rel_evalVal_entry_deref, rel_readAt_deref, rel_readAt_deref,
      readAt_agree f b t true h] <;> rfl
  | .index t i, h => by
    have ht : ∀ y ∈ occ t, List.lookup y f.bound = List.lookup y b :=
      fun y hy => h y (by simp [occ, hy])
    have hi : ∀ y ∈ occ i, List.lookup y f.bound = List.lookup y b :=
      fun y hy => h y (by simp [occ, hy])
    rw [rel_evalVal_entry_index, rel_evalVal_entry_index,
      readAt_index_agree (evalVal_agree f b i hi) (readAt_agree f b t true ht)]
  | .lit .., _ => by simp only [rel_evalVal_entry_lit]
  | .flt .., _ => by simp only [rel_evalVal_entry_flt]
  | .row .., _ => by simp only [rel_evalVal_entry_row]
  | .add .., _ => by simp only [rel_evalVal_entry_add]
  | .sub .., _ => by simp only [rel_evalVal_entry_sub]
  | .mul .., _ => by simp only [rel_evalVal_entry_mul]

/-- The same, for operands. -/
theorem evalVals_agree (f : RelFrame σ) (b : List (String × Int)) :
    ∀ (ts : Terms), (∀ y ∈ occs ts, List.lookup y f.bound = List.lookup y b) →
      evalVals σ f ts = evalVals σ { f with bound := b } ts
  | .nil, _ => rfl
  | .cons t rest, h => by
    have ht := evalVal_agree f b t fun z hz => h z (by simp [occs, hz])
    have hr := evalVals_agree f b rest fun z hz => h z (by simp [occs, hz])
    simp only [evalVals, ht, hr]
end

/-- Binding a name the term does not hold leaves its read as it was. -/
theorem readAt_bind (g : RelFrame σ) (x : String) (z : Int) (t : Term) (a : Bool)
    (hx : x ∉ occ t) : readAt σ (g.bind x z) a t = readAt σ g a t :=
  readAt_agree (g.bind x z) g.bound t a fun y hy => by
    have hne : y ≠ x := fun he => hx (he ▸ hy)
    show List.lookup y ((x, z) :: g.bound) = List.lookup y g.bound
    rw [List.lookup_cons]
    cases hb : y == x
    · rfl
    · exact absurd (beq_iff_eq.1 hb) hne

/-- A bound variable's value is the integer it is bound to. -/
theorem evalVal_bind_name (g : RelFrame σ) (x : String) (z : Int) :
    (evalVal σ (g.bind x z) (.name x)).bind Val.asInt = some z := by
  have hl : List.lookup x (g.bind x z).bound = some z := by
    show List.lookup x ((x, z) :: g.bound) = some z
    simp
  simp only [evalVal, hl] <;> rfl

end Frames
end Kernel
