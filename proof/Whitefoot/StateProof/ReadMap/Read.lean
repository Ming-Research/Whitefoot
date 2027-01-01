module

public import Whitefoot.StateProof.ReadMap.Norm

/-!
# A term and its rewrite over values

A term in formation's form, read in the source's frame, and its rewrite over values, read in the
frame of the values, have one value and one type, and form reads that are all defined in both
frames or in neither (`Means`). Each frame binds a range clause's bound variables, the first under
their own names and the second under the names the clause's renaming gives them.

One induction (`core`) follows a read from its root to its last step. Each read use of the source
agrees at its root (`UseOk`), and what the root's agreement states of the steps after it is the
rest of the use's observation, so the reads so far are alike along the steps that remain
(`Alike`), or are a range's referent and its private vector, which only a subscript follows
(`Slot`).
-/

@[expose] public section


namespace Kernel
namespace ReadMapProof

open RelSubst

variable {σ : StateSetting}

/-! ## The rewrite of a term -/

/-- A term renamed and then rewritten over values. -/
abbrev tv (m : ReadMap) (bd : List String) (φ : String → Term) (t : Term) : Term :=
  Term.toValues m bd (mapT φ t)

/-- Operands renamed and then rewritten over values. -/
abbrev tvs (m : ReadMap) (bd : List String) (φ : String → Term) (ts : Terms) : Terms :=
  Terms.toValues m bd (mapTs φ ts)

/-- The referent selection of a name, at entry or at the point. -/
def selTerm (x : String) : Bool → Term
  | false => .deref (.name x)
  | true => .deref (.entry (.name x))

/-- What the map reads a referent selection as. -/
def _root_.Kernel.ReadMap.sel (m : ReadMap) (x : String) (a : Bool) : Option String :=
  if a then m.entryDeref x else m.deref x

mutual
/-- A term in formation's form whose referent selections each begin at a
name that is none of the bound variables `V`. -/
def Good (V : List String) : Term → Prop
  | .lit .. => True
  | .flt .. => True
  | .name _ => True
  | .entry t => ∃ x, t = .name x
  | .field t _ => Good V t
  | .payload t _ _ => Good V t
  | .deref t => ∃ x, x ∉ V ∧ (t = .name x ∨ t = .entry (.name x))
  | .index t i => Good V t ∧ Good V i
  | .measure t _ => Good V t
  | .row _ _ args => GoodTs V args
  | .add a b => Good V a ∧ Good V b
  | .sub a b => Good V a ∧ Good V b
  | .mul a b => Good V a ∧ Good V b

/-- The same of operands. -/
def GoodTs (V : List String) : Terms → Prop
  | .nil => True
  | .cons t r => Good V t ∧ GoodTs V r
end

/-- A renaming of the bound variables `V`: each name is read as a name, and
each that is none of them as itself. -/
structure Rename (V : List String) (φ : String → Term) : Prop where
  name : ∀ y, ∃ v, φ y = .name v
  keep : ∀ y, y ∉ V → φ y = .name y

section Rewrite

variable {m : ReadMap} {bd V : List String} {φ : String → Term}

theorem tv_name (hφ : Rename V φ) (x : String) : ∃ v, tv m bd φ (.name x) = .name v := by
  obtain ⟨u, hu⟩ := hφ.name x
  show ∃ v, Term.toValues m bd (φ x) = .name v
  rw [hu]
  simp only [Term.toValues]
  split
  · exact ⟨u, rfl⟩
  · cases m.name u with
    | none => exact ⟨u, rfl⟩
    | some v => exact ⟨v, rfl⟩

theorem tv_sel {x : String} (h : φ x = .name x) (a : Bool) :
    tv m bd φ (selTerm x a) = ((m.sel x a).map Term.name).getD (selTerm x a) := by
  cases a
  · show Term.toValues m bd (.deref (φ x)) = _
    rw [h]
    first | rfl | simp [Term.toValues, ReadMap.sel, selTerm]
  · show Term.toValues m bd (.deref (.entry (φ x))) = _
    rw [h]
    first | rfl | simp [Term.toValues, ReadMap.sel, selTerm]

/-- A measure of a selection is the range's captured length, or a measure of
what the selection is read as. -/
theorem tv_measure_sel {x : String} (h : φ x = .name x) (a : Bool) (k : String) :
    tv m bd φ (.measure (selTerm x a) k) =
      if k = "len" then ((m.length x).map Term.name).getD (.measure (tv m bd φ (selTerm x a)) "len")
      else .measure (tv m bd φ (selTerm x a)) k := by
  rw [tv_sel h]
  cases a
  · show Term.toValues m bd (.measure (.deref (φ x)) k) = _
    rw [h]
    by_cases hk : k = "len"
    · subst hk
      simp [Term.toValues, ReadMap.sel, selTerm]
    · simp [Term.toValues, ReadMap.sel, selTerm, hk]
  · show Term.toValues m bd (.measure (.deref (.entry (φ x))) k) = _
    rw [h]
    by_cases hk : k = "len"
    · subst hk
      simp [Term.toValues, ReadMap.sel, selTerm]
    · simp [Term.toValues, ReadMap.sel, selTerm, hk]

theorem tv_measure_other (hφ : Rename V φ) (k : String) :
    ∀ t : Term, (∀ u, t ≠ .deref u) → tv m bd φ (.measure t k) = .measure (tv m bd φ t) k
  | .name x, _ => by
    obtain ⟨u, hu⟩ := hφ.name x
    show Term.toValues m bd (.measure (φ x) k) = .measure (Term.toValues m bd (φ x)) k
    rw [hu]
    first | rfl | simp [Term.toValues]
  | .deref u, h => absurd rfl (h u)
  | .entry _, _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .field .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .payload .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .index .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .measure .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .lit .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .flt .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .row .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .add .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .sub .., _ => by first | rfl | simp [tv, mapT, Term.toValues]
  | .mul .., _ => by first | rfl | simp [tv, mapT, Term.toValues]

/-- A referent selection of formation's form that is not of a root is
rewritten as a referent selection, and so is one a measure reads. -/
theorem deref_other {u : Term} (hn : EntryNormal u) (h : ∀ x, u ≠ .name x ∧ u ≠ .entry (.name x)) :
    tv m bd φ (.deref u) = .deref (tv m bd φ u) ∧
      ∀ k, tv m bd φ (.measure (.deref u) k) = .measure (.deref (tv m bd φ u)) k := by
  cases u with
  | name x => exact absurd rfl (h x).1
  | entry t =>
    obtain ⟨x, rfl⟩ := hn
    exact absurd rfl (h x).2
  | _ =>
    refine ⟨?_, fun k => ?_⟩
    · first | rfl | simp [tv, mapT, Term.toValues]
    · first | rfl | simp [tv, mapT, Term.toValues]

theorem good_deref {u : Term} (hn : EntryNormal u) (hs : Shaped V (.deref u))
    (h : tv m bd φ (.deref u) = .deref (tv m bd φ u) → False) : Good V (.deref u) := by
  cases u with
  | name x => exact ⟨x, hs.1 x rfl, Or.inl rfl⟩
  | entry t =>
    obtain ⟨x, rfl⟩ := hn
    exact ⟨x, hs.1 x rfl, Or.inr rfl⟩
  | _ => exact (h (deref_other hn (fun x => ⟨by simp, by simp⟩)).1).elim

mutual
/-- A term of the form whose rewrite selects no referent is one whose
referent selections each begin at a root. -/
theorem good_of (hφ : Rename V φ) :
    ∀ n : Term, EntryNormal n → Shaped V n → (tv m bd φ n).stable = true → Good V n
  | .lit .., _, _, _ => trivial
  | .flt .., _, _, _ => trivial
  | .name _, _, _, _ => trivial
  | .entry _, hn, _, _ => hn
  | .field t _, hn, hs, hst => good_of hφ t hn hs hst
  | .payload t _ _, hn, hs, hst => good_of hφ t hn hs hst
  | .deref u, hn, hs, hst => good_deref hn hs (fun h => by
      rw [h] at hst
      cases hst)
  | .index t i, hn, hs, hst => by
    have h' : ((tv m bd φ t).stable && (tv m bd φ i).stable) = true := hst
    rw [Bool.and_eq_true] at h'
    exact ⟨good_of hφ t hn.1 hs.1 h'.1, good_of hφ i hn.2 hs.2 h'.2⟩
  | .measure t k, hn, hs, hst => by
    by_cases hd : ∃ u, t = .deref u
    · obtain ⟨u, rfl⟩ := hd
      show Good V (.deref u)
      by_cases hr : ∃ x, u = .name x ∨ u = .entry (.name x)
      · obtain ⟨x, hx⟩ := hr
        refine ⟨x, hs.1 x ?_, hx⟩
        rcases hx with rfl | rfl <;> rfl
      · exfalso
        have h1 := (deref_other (m := m) (bd := bd) (φ := φ) (u := u) hn
          (fun x => ⟨fun h => hr ⟨x, Or.inl h⟩, fun h => hr ⟨x, Or.inr h⟩⟩)).2 k
        rw [h1] at hst
        cases hst
    · have h1 := tv_measure_other (m := m) (bd := bd) hφ k t (fun u h => hd ⟨u, h⟩)
      rw [h1] at hst
      exact good_of hφ t hn hs hst
  | .row _ _ args, hn, hs, hst => goodTs_of hφ args hn hs hst
  | .add a b, hn, hs, hst => by
    have h' : ((tv m bd φ a).stable && (tv m bd φ b).stable) = true := hst
    rw [Bool.and_eq_true] at h'
    exact ⟨good_of hφ a hn.1 hs.1 h'.1, good_of hφ b hn.2 hs.2 h'.2⟩
  | .sub a b, hn, hs, hst => by
    have h' : ((tv m bd φ a).stable && (tv m bd φ b).stable) = true := hst
    rw [Bool.and_eq_true] at h'
    exact ⟨good_of hφ a hn.1 hs.1 h'.1, good_of hφ b hn.2 hs.2 h'.2⟩
  | .mul a b, hn, hs, hst => by
    have h' : ((tv m bd φ a).stable && (tv m bd φ b).stable) = true := hst
    rw [Bool.and_eq_true] at h'
    exact ⟨good_of hφ a hn.1 hs.1 h'.1, good_of hφ b hn.2 hs.2 h'.2⟩

theorem goodTs_of (hφ : Rename V φ) :
    ∀ ts : Terms, EntryNormalTs ts → ShapedTs V ts → (tvs m bd φ ts).stable = true → GoodTs V ts
  | .nil, _, _, _ => trivial
  | .cons t r, hn, hs, hst => by
    have h' : ((tv m bd φ t).stable && (tvs m bd φ r).stable) = true := hst
    rw [Bool.and_eq_true] at h'
    exact ⟨good_of hφ t hn.1 hs.1 h'.1, goodTs_of hφ r hn.2 hs.2 h'.2⟩
end

theorem sel_cases {t : Term} (h : Good V (.deref t)) : ∃ x a, x ∉ V ∧ Term.deref t = selTerm x a := by
  obtain ⟨x, hx, rfl | rfl⟩ := h
  · exact ⟨x, false, hx, rfl⟩
  · exact ⟨x, true, hx, rfl⟩

/-- The rewrite of a measure is a name or a measure of the rewrite. -/
theorem tv_measure (hφ : Rename V φ) {t : Term} (hg : Good V t) (k : String) :
    (∃ v, tv m bd φ (.measure t k) = .name v) ∨ tv m bd φ (.measure t k) = .measure (tv m bd φ t) k := by
  by_cases hd : ∃ u, t = .deref u
  · obtain ⟨u, rfl⟩ := hd
    obtain ⟨x, a, hx, he⟩ := sel_cases hg
    rw [he, tv_measure_sel (hφ.keep x hx)]
    by_cases hk : k = "len"
    · rw [ite_eq_left hk, hk]
      cases m.length x with
      | none => exact Or.inr rfl
      | some v => exact Or.inl ⟨v, rfl⟩
    · rw [ite_eq_right hk]
      exact Or.inr rfl
  · exact Or.inr (tv_measure_other hφ k t (fun u h => hd ⟨u, h⟩))

mutual
theorem tv_normal (hφ : Rename V φ) : ∀ n : Term, Good V n → EntryNormal (tv m bd φ n)
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name x, _ => by
    obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
    rw [hv]
    trivial
  | .entry t, h => by
    obtain ⟨x, rfl⟩ := h
    exact tv_name hφ x
  | .field t _, h => tv_normal hφ t h
  | .payload t _ _, h => tv_normal hφ t h
  | .deref t, h => by
    obtain ⟨x, a, hx, he⟩ := sel_cases h
    rw [he, tv_sel (hφ.keep x hx)]
    cases m.sel x a with
    | some v => trivial
    | none =>
      cases a
      · trivial
      · exact ⟨x, rfl⟩
  | .index t i, h => ⟨tv_normal hφ t h.1, tv_normal hφ i h.2⟩
  | .measure t k, h => by
    rcases tv_measure (m := m) (bd := bd) hφ (t := t) h k with ⟨v, hv⟩ | hv
    · rw [hv]
      trivial
    · rw [hv]
      exact tv_normal hφ t h
  | .row _ _ args, h => tvs_normal hφ args h
  | .add a b, h => ⟨tv_normal hφ a h.1, tv_normal hφ b h.2⟩
  | .sub a b, h => ⟨tv_normal hφ a h.1, tv_normal hφ b h.2⟩
  | .mul a b, h => ⟨tv_normal hφ a h.1, tv_normal hφ b h.2⟩

theorem tvs_normal (hφ : Rename V φ) : ∀ ts : Terms, GoodTs V ts → EntryNormalTs (tvs m bd φ ts)
  | .nil, _ => trivial
  | .cons t r, h => ⟨tv_normal hφ t h.1, tvs_normal hφ r h.2⟩
end

/-- A read or a step, whose own definedness is one of the reads it forms. -/
def Stepped (n : Term) : Prop := n.isRead = true ∨ n.hasStep = true

theorem tv_stepped (hφ : Rename V φ) : ∀ n : Term, Good V n → Stepped n → Stepped (tv m bd φ n)
  | .name x, _, _ => by
    obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
    rw [hv]
    exact Or.inl rfl
  | .entry t, h, _ => by
    obtain ⟨x, rfl⟩ := h
    obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
    show Stepped (Term.entry (tv m bd φ (.name x)))
    rw [hv]
    exact Or.inl rfl
  | .field .., _, _ => Or.inr rfl
  | .payload .., _, _ => Or.inr rfl
  | .deref t, h, _ => by
    obtain ⟨x, a, hx, he⟩ := sel_cases h
    rw [he, tv_sel (hφ.keep x hx)]
    cases m.sel x a with
    | some v => exact Or.inl rfl
    | none => cases a <;> exact Or.inr rfl
  | .index .., _, _ => Or.inr rfl
  | .measure t k, h, _ => by
    rcases tv_measure (m := m) (bd := bd) hφ (t := t) h k with ⟨v, hv⟩ | hv
    · rw [hv]
      exact Or.inl rfl
    · rw [hv]
      exact Or.inr rfl
  | .lit .., _, h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .flt .., _, h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .row .., _, h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .add .., _, h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .sub .., _, h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .mul .., _, h => by simp [Stepped, Term.isRead, Term.hasStep] at h

/-- Where a selection a measure reads is of no range, the measure is
rewritten as a measure. -/
theorem tv_measure_plain (hφ : Rename V φ) {t : Term} (hg : Good V t)
    (h : ∀ x a, t = selTerm x a → m.length x = none) (k : String) :
    tv m bd φ (.measure t k) = .measure (tv m bd φ t) k := by
  by_cases hd : ∃ u, t = .deref u
  · obtain ⟨u, rfl⟩ := hd
    obtain ⟨x, a, hx, he⟩ := sel_cases hg
    have hl := h x a he
    rw [he, tv_measure_sel (hφ.keep x hx), hl]
    by_cases hk : k = "len"
    · rw [ite_eq_left hk, hk]
      rfl
    · rw [ite_eq_right hk]
  · exact tv_measure_other hφ k t (fun u h => hd ⟨u, h⟩)

mutual
theorem good_normal : ∀ n : Term, Good V n → EntryNormal n
  | .lit .., _ => trivial
  | .flt .., _ => trivial
  | .name _, _ => trivial
  | .entry _, h => h
  | .field t _, h => good_normal t h
  | .payload t _ _, h => good_normal t h
  | .deref t, h => by
    obtain ⟨x, -, rfl | rfl⟩ := h
    · trivial
    · exact ⟨x, rfl⟩
  | .index t i, h => ⟨good_normal t h.1, good_normal i h.2⟩
  | .measure t _, h => good_normal t h
  | .row _ _ args, h => goodTs_normal args h
  | .add a b, h => ⟨good_normal a h.1, good_normal b h.2⟩
  | .sub a b, h => ⟨good_normal a h.1, good_normal b h.2⟩
  | .mul a b, h => ⟨good_normal a h.1, good_normal b h.2⟩

theorem goodTs_normal : ∀ ts : Terms, GoodTs V ts → EntryNormalTs ts
  | .nil, _ => trivial
  | .cons t r, h => ⟨good_normal t h.1, goodTs_normal r h.2⟩
end

end Rewrite

/-! ## The reads a read forms -/

theorem mem_formed : ∀ n : Term, Stepped n → n ∈ n.formedReads
  | .name _, _ => by simp [Term.formedReads]
  | .entry _, _ => by simp [Term.formedReads]
  | .field .., _ => by simp [Term.formedReads]
  | .payload .., _ => by simp [Term.formedReads]
  | .deref _, _ => by simp [Term.formedReads]
  | .index .., _ => by simp [Term.formedReads]
  | .measure .., _ => by simp [Term.formedReads]
  | .lit .., h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .flt .., h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .row .., h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .add .., h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .sub .., h => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .mul .., h => by simp [Stepped, Term.isRead, Term.hasStep] at h

theorem formed_noStep : ∀ n : Term, Stepped n → n.hasStep = false → n.formedReads = [n]
  | .name _, _, _ => rfl
  | .entry _, _, _ => rfl
  | .field .., _, h => by simp [Term.hasStep] at h
  | .payload .., _, h => by simp [Term.hasStep] at h
  | .deref _, _, h => by simp [Term.hasStep] at h
  | .index .., _, h => by simp [Term.hasStep] at h
  | .measure .., _, h => by simp [Term.hasStep] at h
  | .lit .., h, _ => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .flt .., h, _ => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .row .., h, _ => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .add .., h, _ => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .sub .., h, _ => by simp [Stepped, Term.isRead, Term.hasStep] at h
  | .mul .., h, _ => by simp [Stepped, Term.isRead, Term.hasStep] at h

/-- A read in formation's form is defined exactly where every read it forms
is. -/
theorem defined_read {τ : RelSetting} (f : RelFrame τ) {n : Term} (hn : EntryNormal n) (hr : Stepped n) :
    (∀ r ∈ n.formedReads, r.definedIn τ f = true) ↔ n.definedIn τ f = true := by
  refine ⟨fun h => h n (mem_formed n hr), fun hd => ?_⟩
  cases hs : n.hasStep with
  | false =>
    rw [formed_noStep n hr hs]
    intro r h
    rw [List.mem_singleton.1 h]
    exact hd
  | true =>
    cases hm : n.endsInMeasure with
    | true =>
      rw [definedIn_meas f n hs hm] at hd
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd
      have := readsDef_val f n v hv
      rwa [norm_of_normal n hn] at this
    | false =>
      rw [definedIn_step f n hs hm] at hd
      obtain ⟨r, hv⟩ := Option.isSome_iff_exists.1 hd
      have := readsDef_read f n false r hv
      rwa [norm_of_normal n hn] at this

/-! ## Reads so far at the end of a read -/

/-- Two reads so far alike along the steps `rest`. -/
def ReadAlike (rest : ObservationPath) (o1 o2 : Option (ReadSoFar σ.toRelSetting)) : Prop :=
  VRel o1 o2 ∨ ∃ path ty, ObsRel rest path ty o1 o2

theorem relValueOf_cvo (o : Option (ReadSoFar σ.toRelSetting)) : relValueOf o = (cvo o).map Val.ofOwned := by
  rcases o with _ | ⟨c, ty, e⟩ <;> rfl

theorem alike_end {o1 o2 : Option (ReadSoFar σ.toRelSetting)} (h : ReadAlike [] o1 o2) :
    relValueOf o1 = relValueOf o2 ∧ o1.isSome = o2.isSome ∧
      ∀ neg v, o1.bind (isVOf σ.toRelSetting neg v) = o2.bind (isVOf σ.toRelSetting neg v) := by
  rcases h with h | ⟨path, ty, h⟩
  · obtain ⟨hv, hs⟩ := vRel_value h
    refine ⟨by rw [relValueOf_cvo, relValueOf_cvo, hv], hs, fun neg v => ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨c1, c2, ty, e1, e2, rfl, rfl, hc, -⟩
    · rfl
    · show isVOf σ.toRelSetting neg v (c1, ty, e1) = isVOf σ.toRelSetting neg v (c2, ty, e2)
      simp only [isVOf, hc]
  · obtain ⟨hv, hs⟩ := obs_end h
    refine ⟨by rw [relValueOf_cvo, relValueOf_cvo, hv], hs, fun neg v => ?_⟩
    obtain ⟨h1, h2, -⟩ := h
    rcases o1 with _ | ⟨c1, t1, e1⟩ <;> rcases o2 with _ | ⟨c2, t2, e2⟩
    · rfl
    · cases hs
    · cases hs
    · obtain ⟨ht1, -⟩ := h1 c1 t1 e1 rfl
      obtain ⟨ht2, -⟩ := h2 c2 t2 e2 rfl
      have hc : c1.value? = c2.value? := hv
      show isVOf σ.toRelSetting neg v (c1, t1, e1) = isVOf σ.toRelSetting neg v (c2, t2, e2)
      simp only [isVOf, hc, ht1, ht2]

/-- Two reads so far alike along a step to a payload answer each variant atom alike: the
tag alone decides one. -/
theorem alike_tag {u f : String} {rest : ObservationPath} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : ReadAlike (.payload u f :: rest) o1 o2) :
    o1.isSome = o2.isSome ∧
      ∀ neg v, o1.bind (isVOf σ.toRelSetting neg v) = o2.bind (isVOf σ.toRelSetting neg v) := by
  rcases h with h | ⟨path, ty, h1, h2, h3⟩
  · exact (alike_end (Or.inl h)).2
  · obtain ⟨tag, some_⟩ := op_tag h3
    have hs : o1.isSome = o2.isSome := by rw [vl_isSome h1, vl_isSome h2, some_]
    refine ⟨hs, fun neg v => ?_⟩
    rcases o1 with _ | ⟨c1, t1, e1⟩ <;> rcases o2 with _ | ⟨c2, t2, e2⟩
    · rfl
    · cases hs
    · cases hs
    · obtain ⟨ht1, w1, hw1⟩ := h1 c1 t1 e1 rfl
      obtain ⟨ht2, w2, hw2⟩ := h2 c2 t2 e2 rfl
      have tag : w1.tag? = w2.tag? := by
        have at_ : c1.value?.bind Owned.tag? = c2.value?.bind Owned.tag? := tag
        rw [hw1, hw2] at at_
        exact at_
      show isVOf σ.toRelSetting neg v (c1, t1, e1) = isVOf σ.toRelSetting neg v (c2, t2, e2)
      simp only [isVOf, hw1, hw2, ht1, ht2]
      cases σ.variants ty with
      | none => rfl
      | some vs =>
        dsimp only
        rw [tag]

theorem alike_measure {k : String} {rest : ObservationPath} {o1 o2 : Option (ReadSoFar σ.toRelSetting)}
    (h : ReadAlike (.measure k :: rest) o1 o2) :
    relMeasureOf σ.toRelSetting k o1 = relMeasureOf σ.toRelSetting k o2 := by
  rcases h with h | ⟨path, ty, h⟩
  · exact vRel_measure k h
  · have hm := obs_measure h
    have e : ∀ o : Option (ReadSoFar σ.toRelSetting), relMeasureOf σ.toRelSetting k o =
        (o.bind fun r => r.1.measure σ.toRelSetting r.2.1 k).map Val.int := by
      intro o
      rcases o with _ | ⟨c, t, e⟩ <;> rfl
    rw [e, e, hm]

theorem vRel_flag {o1 o2 : Option (ReadSoFar σ.toRelSetting)} (h : VRel o1 o2) :
    VRel (o1.map (relFlag true)) (o2.map (relFlag true)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨c1, c2, ty, e1, e2, rfl, rfl, hr⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨c1, c2, ty, true, true, rfl, rfl, hr⟩

/-! ## The root of a read -/

/-- A frame with its bound variables. -/
abbrev fr (F : RelFrame σ.toRelSetting) (b : List (String × Int)) : RelFrame σ.toRelSetting :=
  { F with bound := b }

/-- The step an observation takes at a subscript, read in a frame. -/
def posOf (f : RelFrame σ.toRelSetting) (t : Term) : ObservationStep :=
  ((evalInt σ.toRelSetting f t).map ObservationStep.index).getD .missing

theorem posOf_step (f : RelFrame σ.toRelSetting) (t : Term) : TermStep (posOf f t) = true := by
  unfold posOf
  cases evalInt σ.toRelSetting f t <;> rfl

/-- What a term's read of a use needs at a tuple: the use's root is no bound
variable, in either frame, and is read as itself; what it is read as is no
bound variable of the second frame; and the two frames agree at the use,
with the tuple one its binders reach. -/
structure UseOk (m : ReadMap) (F G : RelFrame σ.toRelSetting) (fb gb : List (String × Int))
    (φ : String → Term) (bd : List String) (u : ReadUse) : Prop where
  img : φ u.root = .name u.root
  free : bd.contains u.root = false
  src : List.lookup u.root fb = none
  tgt : List.lookup u.root gb = none
  map : ∀ y, u.mapped m = some y → List.lookup y gb = none
  agrees : u.Agrees σ m F G
  reach : ∀ P : RelFrame σ.toRelSetting → Prop, underBinders σ.toRelSetting P F u.scope → P (fr F fb)

/-- Each bound variable has one value in the two frames, in the second under
the name it is renamed to. -/
def Bnd (bs : List Binder) (fb gb : List (String × Int)) (φ : String → Term) (bd : List String) : Prop :=
  ∀ x, bs.any (·.var == x) = true → ∃ z v, φ x = .name v ∧ bd.contains v = true ∧
    List.lookup x fb = some z ∧ List.lookup v gb = some z

theorem agrees_const {m : ReadMap} {F G : RelFrame σ.toRelSetting} {u : ReadUse} (h1 : u.selection = none)
    (h2 : u.mapped m = none) (h : u.Agrees σ m F G) :
    F.lookup u.root = none ∧ G.lookup u.root = none ∧
      F.now.get? ⟨.constant u.root, []⟩ = G.now.get? ⟨.constant u.root, []⟩ ∧
      F.entry.get? ⟨.constant u.root, []⟩ = G.entry.get? ⟨.constant u.root, []⟩ := by
  unfold ReadUse.Agrees at h
  rw [h1, h2] at h
  exact h.2

theorem agrees_name {m : ReadMap} {F G : RelFrame σ.toRelSetting} {u : ReadUse} {y : String}
    (h1 : u.selection = none) (h2 : u.mapped m = some y) (h : u.Agrees σ m F G) :
    ∃ e e', F.lookup u.root = some e ∧ G.lookup y = some e' ∧ e'.held = e.held ∧ e'.ty = e.ty := by
  unfold ReadUse.Agrees at h
  rw [h1, h2] at h
  obtain ⟨e, e', h3, h4, h5, h6, -⟩ := h
  exact ⟨e, e', h3, h4, h5, h6⟩

theorem agrees_sel {m : ReadMap} {F G : RelFrame σ.toRelSetting} {u : ReadUse} {a : Bool}
    (h1 : u.selection = some a) (h : u.Agrees σ m F G) :
    ∃ y e ty e', u.mapped m = some y ∧ F.lookup u.root = some e ∧
      σ.refValid F.history e.root = true ∧ σ.referent e.ty = some ty ∧ G.lookup y = some e' ∧
      u.selectionAgrees σ m F (if a then F.entry else F.now) ty e.held e' := by
  cases h2 : u.mapped m with
  | none =>
    unfold ReadUse.Agrees at h
    rw [h1, h2] at h
    exact h.elim
  | some y =>
    unfold ReadUse.Agrees at h
    rw [h1, h2] at h
    obtain ⟨e, ty, e', h3⟩ := h
    exact ⟨y, e, ty, e', rfl, h3⟩

/-- What a mapped selection is read as: what the map gives the selection, or,
for a range, its captured length where the read is that length. -/
theorem mapped_sel {m : ReadMap} {u : ReadUse} {a : Bool} {y : String} (h1 : u.selection = some a)
    (h : u.mapped m = some y) :
    ∃ d, m.sel u.root a = some d ∧
      ((m.length u.root = none ∧ y = d) ∨ ∃ n, m.length u.root = some n ∧
        (((∃ t, u.term = .measure (.deref t) "len") ∧ y = n) ∨ (u.term.belowSlot = true ∧ y = d))) := by
  unfold ReadUse.mapped at h
  rw [h1] at h
  obtain ⟨_, -, h⟩ := rel_bind_some h
  have h' : (m.sel u.root a).bind (fun d =>
      match m.length u.root, u.term with
      | none, _ => some d
      | some n, .measure (.deref _) "len" => some n
      | some _, t => if t.belowSlot then some d else none) = some y := by
    cases a <;> first | exact h | simpa [ReadMap.sel] using h
  clear h
  obtain ⟨d, hd, h⟩ := rel_bind_some h'
  clear h'
  refine ⟨d, hd, ?_⟩
  cases hl : m.length u.root with
  | none =>
    rw [hl] at h
    exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | some n =>
    refine Or.inr ⟨n, rfl, ?_⟩
    rw [hl] at h
    revert h
    cases u.term with
    | measure t k =>
      cases t with
      | deref t =>
        by_cases hk : k = "len"
        · subst hk
          intro h
          first
            | exact Or.inl ⟨⟨t, rfl⟩, (Option.some.inj h).symm⟩
            | (simp at h; exact Or.inl ⟨⟨t, rfl⟩, h.symm⟩)
        · intro h
          first
            | (simp [hk, Term.belowSlot] at h; done)
            | (split at h <;> simp_all [Term.belowSlot])
      | _ =>
        intro h
        refine Or.inr ?_
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        exact ⟨h.1, h.2.symm⟩
    | _ =>
      intro h
      refine Or.inr ?_
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact ⟨h.1, h.2.symm⟩

section Root

variable {τ : RelSetting}

theorem readAt_free {f : RelFrame τ} {x : String} (hb : List.lookup x f.bound = none)
    (hl : f.lookup x = none) (a : Bool) : readAt τ f a (.name x) = constRead τ f a x := by
  simp only [readAt, hb, hl]

theorem readAt_boundName {f : RelFrame τ} {x : String} {z : Int} (hb : List.lookup x f.bound = some z)
    (a : Bool) : readAt τ f a (.name x) = none := by
  simp only [readAt, hb]

theorem evalVal_boundName {f : RelFrame τ} {x : String} {z : Int} (hb : List.lookup x f.bound = some z) :
    evalVal τ f (.name x) = some (.int z) := by
  simp only [evalVal, hb]

theorem type_name {f : RelFrame τ} {x : String} {e : RootEntry τ} (hb : List.lookup x f.bound = none)
    (hl : f.lookup x = some e) : typeOf τ f.tyOf (.name x) = some e.ty := by
  simp only [typeOf, RelFrame.tyOf, hb, hl]

theorem value_name {f : RelFrame τ} {x : String} {e : RootEntry τ} (hb : List.lookup x f.bound = none)
    (hl : f.lookup x = some e) : evalVal τ f (.name x) = relValueOf (readAt τ f false (.name x)) := by
  rw [readAt_root hb hl]
  cases hh : e.held <;> simp [evalVal, hb, hl, hh, relValueOf, Cursor.value?]

end Root

/-- A constant with one content in the two frames is read alike. -/
theorem const_alike {f g : RelFrame σ.toRelSetting} {x : String}
    (h1 : f.now.get? ⟨.constant x, []⟩ = g.now.get? ⟨.constant x, []⟩)
    (h2 : f.entry.get? ⟨.constant x, []⟩ = g.entry.get? ⟨.constant x, []⟩) (a : Bool) :
    (constRead σ.toRelSetting f a x = none ∧ constRead σ.toRelSetting g a x = none) ∨
      ∃ s s' p ty, constRead σ.toRelSetting f a x = some (.place s p, ty, false) ∧
        constRead σ.toRelSetting g a x = some (.place s' p, ty, false) ∧ s.get? p = s'.get? p := by
  cases hc : σ.constant x with
  | none => exact Or.inl ⟨by simp [constRead, hc], by simp [constRead, hc]⟩
  | some q =>
    obtain ⟨ty, k⟩ := q
    cases a with
    | false =>
      cases hg : f.now.get? ⟨.constant x, []⟩ with
      | none =>
        have hg' := h1.symm.trans hg
        exact Or.inl ⟨by simp [constRead, hc, hg], by simp [constRead, hc, hg']⟩
      | some v =>
        have hg' := h1.symm.trans hg
        exact Or.inr ⟨f.now, g.now, _, ty, by simp [constRead, hc, hg], by simp [constRead, hc, hg'], h1⟩
    | true =>
      cases hg : f.entry.get? ⟨.constant x, []⟩ with
      | none =>
        have hg' := h2.symm.trans hg
        exact Or.inl ⟨by simp [constRead, hc, hg], by simp [constRead, hc, hg']⟩
      | some v =>
        have hg' := h2.symm.trans hg
        exact Or.inr ⟨f.entry, g.entry, _, ty, by simp [constRead, hc, hg], by simp [constRead, hc, hg'], h2⟩

section Core

variable {m : ReadMap} {F G : RelFrame σ.toRelSetting} {fb gb : List (String × Int)} {φ : String → Term}
  {bd V : List String} {bs : List Binder}

/-- A name read whole, or a constant, and what it is read as. -/
theorem root_free {x : String} {whole : Term} (h : UseOk m F G fb gb φ bd ⟨bs, x, whole, none⟩) :
    (∀ a, VRel (readAt σ.toRelSetting (fr F fb) a (.name x)) (readAt σ.toRelSetting (fr G gb) a (tv m bd φ (.name x)))) ∧
      evalVal σ.toRelSetting (fr F fb) (.name x) = evalVal σ.toRelSetting (fr G gb) (tv m bd φ (.name x)) ∧
      typeOf σ.toRelSetting (fr F fb).tyOf (.name x) = typeOf σ.toRelSetting (fr G gb).tyOf (tv m bd φ (.name x)) := by
  obtain ⟨himg, hfree, hsrc, htgt, hmap, hagr, -⟩ := h
  have himg' : φ x = .name x := himg
  have hfree' : bd.contains x = false := hfree
  have hb : List.lookup x (fr F fb).bound = none := hsrc
  have hb' : List.lookup x (fr G gb).bound = none := htgt
  have ht : tv m bd φ (.name x) = ((m.name x).map Term.name).getD (.name x) := by
    show Term.toValues m bd (φ x) = _
    rw [himg']
    simp only [Term.toValues, hfree', Bool.false_eq_true, ↓reduceIte]
  cases hm : m.name x with
  | none =>
    obtain ⟨h1, h2, h3, h4⟩ := agrees_const (u := ⟨bs, x, whole, none⟩) rfl hm hagr
    have hl : (fr F fb).lookup x = none := h1
    have hl' : (fr G gb).lookup x = none := h2
    have hk := const_alike (σ := σ) (f := fr F fb) (g := fr G gb) (x := x) h3 h4
    rw [ht, hm]
    simp only [Option.map_none, Option.getD_none]
    refine ⟨fun a => ?_, ?_, by simp only [typeOf, RelFrame.tyOf, hb, hb', hl, hl']⟩
    · rw [readAt_free hb hl, readAt_free hb' hl']
      rcases hk a with ⟨k1, k2⟩ | ⟨s, s', p, ty, k1, k2, k3⟩
      · exact Or.inl ⟨k1, k2⟩
      · refine Or.inr ⟨.place s p, .place s' p, ty, false, false, k1, k2, ?_, partless_place s p,
          partless_place s' p, fun _ _ => nofun, fun _ _ => nofun⟩
        simp only [Cursor.value?, k3]
    · rcases hk false with ⟨k1, k2⟩ | ⟨s, s', p, ty, k1, k2, k3⟩
      · simp only [evalVal, hb, hb', hl, hl', k1, k2]
      · simp only [evalVal, hb, hb', hl, hl', k1, k2, Cursor.value?, k3]
  | some y =>
    obtain ⟨e, e', h1, h2, h3, h4⟩ := agrees_name (u := ⟨bs, x, whole, none⟩) (y := y) rfl hm hagr
    have hl : (fr F fb).lookup x = some e := h1
    have hl' : (fr G gb).lookup y = some e' := h2
    have hby : List.lookup y (fr G gb).bound = none := hmap y hm
    rw [ht, hm]
    simp only [Option.map_some, Option.getD_some]
    have hr : ∀ a, VRel (readAt σ.toRelSetting (fr F fb) a (.name x)) (readAt σ.toRelSetting (fr G gb) a (.name y)) := by
      intro a
      rw [readAt_root hb hl, readAt_root hby hl', h3, h4]
      exact Or.inr ⟨_, _, _, _, _, rfl, rfl, held_value _ _ _, partless_held _ _, partless_held _ _,
        fun _ _ => nofun, fun _ _ => nofun⟩
    refine ⟨hr, ?_, by rw [type_name hb hl, type_name hby hl', h4]⟩
    rw [value_name hb hl, value_name hby hl', relValueOf_cvo, relValueOf_cvo, (vRel_value (hr false)).1]

/-- A bound variable and the name it is renamed to. -/
theorem root_bound (h : Bnd bs fb gb φ bd) {x : String} (hx : bs.any (·.var == x) = true) :
    (∀ a, readAt σ.toRelSetting (fr F fb) a (.name x) = none ∧
      readAt σ.toRelSetting (fr G gb) a (tv m bd φ (.name x)) = none) ∧
      evalVal σ.toRelSetting (fr F fb) (.name x) = evalVal σ.toRelSetting (fr G gb) (tv m bd φ (.name x)) ∧
      typeOf σ.toRelSetting (fr F fb).tyOf (.name x) = typeOf σ.toRelSetting (fr G gb).tyOf (tv m bd φ (.name x)) := by
  obtain ⟨z, v, himg, hbd, hs, ht⟩ := h x hx
  have hb : List.lookup x (fr F fb).bound = some z := hs
  have hb' : List.lookup v (fr G gb).bound = some z := ht
  have htv : tv m bd φ (.name x) = .name v := by
    show Term.toValues m bd (φ x) = _
    rw [himg]
    simp only [Term.toValues, hbd, ↓reduceIte]
  rw [htv]
  exact ⟨fun a => ⟨readAt_boundName hb a, readAt_boundName hb' a⟩,
    by rw [evalVal_boundName hb, evalVal_boundName hb'], by simp only [typeOf, RelFrame.tyOf, hb, hb']⟩

/-- A name at the root of a read, bound or not. -/
theorem root_name (hB : Bnd bs fb gb φ bd) {x : String} {whole : Term}
    (hu : ∀ u ∈ Term.usesIn bs whole (.name x), UseOk m F G fb gb φ bd u) :
    (∀ a, VRel (readAt σ.toRelSetting (fr F fb) a (.name x)) (readAt σ.toRelSetting (fr G gb) a (tv m bd φ (.name x)))) ∧
      evalVal σ.toRelSetting (fr F fb) (.name x) = evalVal σ.toRelSetting (fr G gb) (tv m bd φ (.name x)) ∧
      typeOf σ.toRelSetting (fr F fb).tyOf (.name x) = typeOf σ.toRelSetting (fr G gb).tyOf (tv m bd φ (.name x)) := by
  cases hx : bs.any (·.var == x) with
  | true =>
    obtain ⟨h1, h2⟩ := root_bound (m := m) (F := F) (G := G) hB hx
    exact ⟨fun a => Or.inl (h1 a), h2⟩
  | false =>
    exact root_free (hu ⟨bs, x, whole, none⟩ (by simp [Term.usesIn, hx]))

/-- A selection of a valid reference reads what the reference's content
selects in its store. -/
theorem read_sel {x : String} {e : RootEntry σ.toRelSetting} (hb : List.lookup x fb = none)
    (hl : F.lookup x = some e) (hv : σ.refValid F.history e.root = true) (a : Bool) :
    readAt σ.toRelSetting (fr F fb) false (selTerm x a) =
      (derefHeld (σ := σ.toRelSetting) true (if a then F.entry else F.now) e.held e.ty).map (relFlag a) := by
  have hr : ∀ b, readAt σ.toRelSetting (fr F fb) b (.name x) = some (.held e.root e.held, e.ty, false) :=
    readAt_root (F := fr F fb) hb hl
  cases a with
  | false =>
    show readAt σ.toRelSetting (fr F fb) false (.deref (.name x)) = _
    rw [rel_readAt_deref, hr]
    show stepDeref σ.toRelSetting (fr F fb) false (.held e.root e.held, e.ty, false) = _
    rw [deref_held]
    show (derefHeld (σ := σ.toRelSetting) (σ.refValid F.history e.root) F.now e.held e.ty).map (relFlag false) = _
    rw [hv]
    rfl
  | true =>
    show readAt σ.toRelSetting (fr F fb) false (.deref (.entry (.name x))) = _
    rw [rel_readAt_deref, rel_readAt_entry, hr]
    show stepDeref σ.toRelSetting (fr F fb) false (.held e.root e.held, e.ty, true) = _
    rw [deref_held]
    show (derefHeld (σ := σ.toRelSetting) (σ.refValid F.history e.root) F.entry e.held e.ty).map (relFlag true) = _
    rw [hv]
    rfl

/-- A referent selection and what it is read as: a plain referent and its
value, alike along the steps after the selection; a range's referent and its
private vector, where a subscript follows; or a range's referent whose
length the read is. -/
inductive SelRoot (m : ReadMap) (f g : RelFrame σ.toRelSetting) (x : String) (a : Bool) (whole : Term)
    (rest : ObservationPath) : Prop where
  | plain (y : String) (ty : σ.Ty) (hlen : m.length x = none) (hsel : m.sel x a = some y)
      (hobs : ObsRel rest [] ty (readAt σ.toRelSetting f false (selTerm x a)) (readAt σ.toRelSetting g false (.name y)))
      (hsome : (readAt σ.toRelSetting f false (selTerm x a)).isSome = true)
      (hty : typeOf σ.toRelSetting f.tyOf (selTerm x a) = some ty)
      (hty' : typeOf σ.toRelSetting g.tyOf (.name y) = some ty)
      (hval : evalVal σ.toRelSetting g (.name y) = relValueOf (readAt σ.toRelSetting g false (.name y)))
  | slot (y : String) (ty : σ.Ty) (hbelow : whole.belowSlot = true) (hsel : m.sel x a = some y)
      (hrel : RangeRel rest ty (readAt σ.toRelSetting f false (selTerm x a)) (readAt σ.toRelSetting g false (.name y)))
      (hty : typeOf σ.toRelSetting f.tyOf (selTerm x a) = some ty)
      (hty' : typeOf σ.toRelSetting g.tyOf (.name y) = some (σ.projectionTy ty))
  | len (t : Term) (z : String) (ty : σ.Ty) (s : Store) (b : RunBase) (es ks : List Place)
      (hwhole : whole = .measure (.deref t) "len") (hlen : m.length x = some z)
      (hread : readAt σ.toRelSetting f false (selTerm x a) = some (.through s (.range b es ks), ty, a))
      (hty : typeOf σ.toRelSetting f.tyOf (selTerm x a) = some ty) (hm : σ.hasMeasure ty "len" = true)
      (hval : evalVal σ.toRelSetting g (.name z) = some (.int es.length))
      (hread' : ∃ r t, readAt σ.toRelSetting g false (.name z) =
        some (.held r (.owned (.int 64 false (Int.ofNat es.length))), t, false))
      (hty' : typeOf σ.toRelSetting g.tyOf (.name z) = some (σ.int 64 false))

theorem sel_root (hL : StateLaws σ) {x : String} {a : Bool} {whole : Term} {rest : ObservationPath}
    (h : UseOk m F G fb gb φ bd ⟨bs, x, whole, some a⟩)
    (hobs : whole.observation (posOf (fr F fb)) = rest) : SelRoot m (fr F fb) (fr G gb) x a whole rest := by
  obtain ⟨-, -, hsrc, -, hmap, hagr, hreach⟩ := h
  obtain ⟨y, e, ty, e', hm, hl, hv, hrf, hl', hsel⟩ := agrees_sel (u := ⟨bs, x, whole, some a⟩) rfl hagr
  obtain ⟨d, hd, hcase⟩ := mapped_sel (u := ⟨bs, x, whole, some a⟩) (a := a) rfl hm
  have hb : List.lookup x fb = none := hsrc
  have hby : List.lookup y (fr G gb).bound = none := hmap y hm
  have hlF : F.lookup x = some e := hl
  have hlG : (fr G gb).lookup y = some e' := hl'
  have hr := read_sel (σ := σ) (F := F) hb hlF hv a
  have hr' : readAt σ.toRelSetting (fr G gb) false (.name y) = some (.held e'.root e'.held, e'.ty, false) :=
    readAt_root hby hlG false
  have hty : typeOf σ.toRelSetting (fr F fb).tyOf (selTerm x a) = some ty := by
    have h1 : typeOf σ.toRelSetting (fr F fb).tyOf (.name x) = some e.ty :=
      type_name (f := fr F fb) hb hlF
    cases a <;> simp only [selTerm, typeOf] at h1 ⊢ <;> rw [h1] <;> exact hrf
  have hty' := type_name hby hlG
  have hval := value_name hby hlG
  generalize (if a then F.entry else F.now) = S at hr hsel
  cases hh : e.held with
  | owned w =>
    rw [hh] at hsel
    exact hsel.elim
  | ref p =>
    rw [hh] at hsel hr
    obtain ⟨hlen, hety, w, w', hw, hw', hsame⟩ := hsel
    have hyd : y = d := by
      rcases hcase with ⟨-, h1⟩ | ⟨n, h1, -⟩
      · exact h1
      · rw [hlen] at h1
        cases h1
    subst hyd
    have hobs' : observePath σ (fun _ => none) (whole.observation (posOf (fr F fb))) [] ty (some w) false =
        observePath σ (fun _ => none) (whole.observation (posOf (fr F fb))) [] ty (some w') false :=
      (hreach _ hsame).2
    rw [hobs] at hobs'
    have hr1 : readAt σ.toRelSetting (fr F fb) false (selTerm x a) = some (.place S p, ty, a) := by
      rw [hr]
      simp [derefHeld, hrf, derefStep, relFlag]
    have hval1 : (Cursor.place S p).value? = some w := by simp [Cursor.value?, hw]
    rw [hety] at hr' hty'
    refine .plain y ty hlen hd ⟨?_, ?_, ?_⟩ (by rw [hr1]; rfl) hty hty' hval
    · intro c t e0 hc
      rw [hr1] at hc
      cases hc
      exact ⟨rfl, w, hval1⟩
    · intro c t e0 hc
      rw [hr', hw'] at hc
      cases hc
      exact ⟨rfl, w', rfl⟩
    · have c1 : cvo (readAt σ.toRelSetting (fr F fb) false (selTerm x a)) = some w := by
        rw [hr1]
        exact hval1
      have c2 : cvo (readAt σ.toRelSetting (fr G gb) false (.name y)) = some w' := by
        rw [hr', hw']
        rfl
      rw [c1, c2]
      exact hobs'
  | range b es ks =>
    rw [hh] at hsel hr
    obtain ⟨hel, hlen, hrest⟩ := hsel
    have hr1 : readAt σ.toRelSetting (fr F fb) false (selTerm x a) = some (.through S (.range b es ks), ty, a) := by
      rw [hr]
      simp [derefHeld, hrf, derefStep, relFlag]
    obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 hel
    have hcase' : ∃ n, m.length x = some n ∧
        (((∃ t, whole = .measure (.deref t) "len") ∧ y = n) ∨ (whole.belowSlot = true ∧ y = d)) := by
      rcases hcase with ⟨h1, -⟩ | h1
      · rw [h1] at hlen
        cases hlen
      · exact h1
    obtain ⟨n, hn, hc⟩ := hcase'
    by_cases hw : ∃ t, whole = .measure (.deref t) "len"
    · obtain ⟨t, rfl⟩ := hw
      have hyn : y = n := by
        rcases hc with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact h1
        · simp [Term.belowSlot] at h1
      subst hyn
      obtain ⟨ht1, ht2⟩ := hrest
      refine .len t y ty S b es ks rfl hn hr1 hty (hL.element_len ty el hel) ?_ ⟨_, _, by rw [hr', ht2]⟩
        (by rw [hty', ht1])
      rw [hval, hr', ht2]
      rfl
    · have hb1 : whole.belowSlot = true ∧ y = d := hc.resolve_left (fun h1 => hw h1.1)
      obtain ⟨hbelow, rfl⟩ := hb1
      have hrest' : es.Nodup ∧ (∀ p ∈ es, (S.get? p).isSome = (ownedAt S p).isSome) ∧
          whole.belowSlot = true ∧ e'.ty = σ.projectionTy ty ∧
          ∃ ps : Parts, e'.held = .owned (.agg false 0 ps) ∧ ps.length = es.length ∧
            ReadUse.sameObservation σ ⟨bs, x, whole, some a⟩ ty F (projectRange S es) (.agg false 0 ps) true := by
        revert hrest
        dsimp only
        split
        · rename_i t
          exact absurd ⟨t, rfl⟩ hw
        · exact id
      obtain ⟨-, hown, -, ht1, ps, hps, hpl, hsame⟩ := hrest'
      have hobs' : observePath σ (fun _ => none) (whole.observation (posOf (fr F fb))) [] ty
          (some (projectRange S es)) true =
          observePath σ (fun _ => none) (whole.observation (posOf (fr F fb))) [] ty
            (some (.agg false 0 ps)) true := (hreach _ hsame).2
      rw [hobs] at hobs'
      refine .slot y ty hbelow hd ⟨S, b, es, ks, ps, e'.root, a, false, el, hr1, ?_, hel, hpl, hown, hobs'⟩ hty
        (by rw [hty', ht1])
      rw [hr', hps, ht1]

theorem typeOf_measure {τ : RelSetting} (T : String → Option τ.Ty) (t : Term) (k : String) :
    typeOf τ T (.measure t k) =
      (typeOf τ T t).bind fun ty => if τ.hasMeasure ty k then some (τ.int 64 false) else none := by
  simp only [typeOf]

/-- An integer holds no variant. -/
theorem isV_int (neg : Bool) (v : String) (r : Root) (b : Nat) (s : Bool) (z : Int) (t : σ.Ty) (e : Bool) :
    isVOf σ.toRelSetting neg v (.held r (.owned (.int b s z)), t, e) = none := by
  cases h1 : σ.variants t with
  | none => simp [isVOf, h1]
  | some vs => cases h2 : indexIn v vs <;> simp [isVOf, h1, h2, Cursor.value?, Owned.tag?]

/-! ## One read, and one term -/

/-- A read so far and its rewrite, alike along the steps `rest`, of one type.
A selection among them is of no range. -/
structure Alike (m : ReadMap) (f g : RelFrame σ.toRelSetting) (rest : ObservationPath) (n n' : Term) : Prop where
  read : ReadAlike rest (readAt σ.toRelSetting f false n) (readAt σ.toRelSetting g false n')
  type : typeOf σ.toRelSetting f.tyOf n = typeOf σ.toRelSetting g.tyOf n'
  len : ∀ x a, n = selTerm x a → m.length x = none

/-- A range's referent and its private vector, alike along the steps `rest`. -/
def Slot (f g : RelFrame σ.toRelSetting) (rest : ObservationPath) (n n' : Term) : Prop :=
  ∃ ty, RangeRel rest ty (readAt σ.toRelSetting f false n) (readAt σ.toRelSetting g false n') ∧
    typeOf σ.toRelSetting f.tyOf n = some ty ∧ typeOf σ.toRelSetting g.tyOf n' = some (σ.projectionTy ty)

/-- A term and its rewrite have one value and one type, answer a variant atom
alike, and form reads all defined in both frames or in neither. -/
structure Means (f g : RelFrame σ.toRelSetting) (n n' : Term) : Prop where
  value : evalVal σ.toRelSetting f n = evalVal σ.toRelSetting g n'
  type : typeOf σ.toRelSetting f.tyOf n = typeOf σ.toRelSetting g.tyOf n'
  variant : ∀ neg v, (readAt σ.toRelSetting f false n).bind (isVOf σ.toRelSetting neg v) =
    (readAt σ.toRelSetting g false n').bind (isVOf σ.toRelSetting neg v)
  reads : (∀ r ∈ n.formedReads, r.definedIn σ.toRelSetting f = true) ↔
    ∀ r ∈ n'.formedReads, r.definedIn σ.toRelSetting g = true

/-- The claim of one read `n` on the spine of a read `whole`, with the steps
`rest` after it. `under` says a subscript of `n` is the next step. -/
def Spine (m : ReadMap) (F G : RelFrame σ.toRelSetting) (fb gb : List (String × Int)) (φ : String → Term)
    (bd : List String) (bs : List Binder) (n : Term) : Prop :=
  ∀ (under : Bool) (whole : Term) (rest : ObservationPath),
    (∀ u ∈ Term.usesIn bs whole n, UseOk m F G fb gb φ bd u) →
    whole.observation (posOf (fr F fb)) = n.observation (posOf (fr F fb)) ++ rest →
    (∀ s ∈ rest, TermStep s = true) →
    (∀ t, whole ≠ .measure (.deref t) "len") →
    ((under = true ∧ ∃ t, n = .deref t) ∨ whole.belowSlot = n.belowSlot) →
    Alike m (fr F fb) (fr G gb) rest n (tv m bd φ n) ∨
      (under = true ∧ Slot (fr F fb) (fr G gb) rest n (tv m bd φ n))

theorem means_read (hφ : Rename V φ) {n : Term} (hg : Good V n) (hr : Stepped n)
    (hs : Spine m F G fb gb φ bd bs n) (hu : ∀ u ∈ Term.usesIn bs n n, UseOk m F G fb gb φ bd u)
    (hne : ∀ t, n ≠ .measure (.deref t) "len")
    (hval : relValueOf (readAt σ.toRelSetting (fr F fb) false n) =
        relValueOf (readAt σ.toRelSetting (fr G gb) false (tv m bd φ n)) →
      evalVal σ.toRelSetting (fr F fb) n = evalVal σ.toRelSetting (fr G gb) (tv m bd φ n))
    (hdef : (readAt σ.toRelSetting (fr F fb) false n).isSome =
        (readAt σ.toRelSetting (fr G gb) false (tv m bd φ n)).isSome →
      n.definedIn σ.toRelSetting (fr F fb) = (tv m bd φ n).definedIn σ.toRelSetting (fr G gb)) :
    Means (fr F fb) (fr G gb) n (tv m bd φ n) := by
  rcases hs false n [] hu (List.append_nil _).symm (fun _ h => by simp at h) hne (Or.inr rfl) with h | ⟨h, -⟩
  · obtain ⟨h1, h2, h3⟩ := alike_end h.read
    refine ⟨hval h1, h.type, h3, ?_⟩
    rw [defined_read _ (good_normal n hg) hr, defined_read _ (tv_normal hφ n hg) (tv_stepped hφ n hg hr), hdef h2]
  · cases h

theorem means_measure (hφ : Rename V φ) {t : Term} {k : String} (hg : Good V t)
    (hv : evalVal σ.toRelSetting (fr F fb) (.measure t k) =
      evalVal σ.toRelSetting (fr G gb) (tv m bd φ (.measure t k)))
    (hty : typeOf σ.toRelSetting (fr F fb).tyOf (.measure t k) =
      typeOf σ.toRelSetting (fr G gb).tyOf (tv m bd φ (.measure t k)))
    (h : (tv m bd φ (.measure t k) = .measure (tv m bd φ t) k) ∨
      ((∃ v, tv m bd φ (.measure t k) = .name v) ∧
        (evalVal σ.toRelSetting (fr F fb) (.measure t k)).isSome = true ∧
        ∀ neg v, (readAt σ.toRelSetting (fr G gb) false (tv m bd φ (.measure t k))).bind
          (isVOf σ.toRelSetting neg v) = none)) :
    Means (fr F fb) (fr G gb) (.measure t k) (tv m bd φ (.measure t k)) := by
  have hg' : Good V (.measure t k) := hg
  have hr' : Stepped (Term.measure t k) := Or.inr rfl
  refine ⟨hv, hty, fun neg v => ?_, ?_⟩
  · rw [rel_readAt_measure]
    rcases h with h | ⟨-, -, h⟩
    · rw [h, rel_readAt_measure]
    · rw [h]
      rfl
  · rw [defined_read _ (good_normal _ hg') hr', defined_read _ (tv_normal hφ _ hg') (tv_stepped hφ _ hg' hr'),
      definedIn_meas _ _ rfl rfl]
    rcases h with h | ⟨⟨v, h1⟩, h2, -⟩
    · rw [hv, h, definedIn_meas _ _ rfl rfl]
    · rw [h1, h2, definedIn_noStep _ _ rfl]

theorem forall_append {τ : Type} {p : τ → Prop} {a b : List τ} :
    (∀ x ∈ a ++ b, p x) ↔ (∀ x ∈ a, p x) ∧ ∀ x ∈ b, p x := by
  constructor
  · exact fun h => ⟨fun x hx => h x (List.mem_append.2 (Or.inl hx)), fun x hx => h x (List.mem_append.2 (Or.inr hx))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem spine_none {n n' : Term} {rest : ObservationPath} {f g : RelFrame σ.toRelSetting}
    (h1 : readAt σ.toRelSetting f false n = none) (h2 : readAt σ.toRelSetting g false n' = none)
    (hty : typeOf σ.toRelSetting f.tyOf n = typeOf σ.toRelSetting g.tyOf n')
    (hlen : ∀ x a, n ≠ selTerm x a) : Alike m f g rest n n' :=
  ⟨Or.inl (Or.inl ⟨h1, h2⟩), hty, fun x a h => absurd h (hlen x a)⟩

theorem sel_uses {x : String} {a : Bool} {whole : Term} :
    (⟨bs, x, whole, some a⟩ : ReadUse) ∈ Term.usesIn bs whole (selTerm x a) := by
  cases a <;> simp [selTerm, Term.usesIn]

theorem sel_obs (x : String) (a : Bool) (pos : Term → ObservationStep) : (selTerm x a).observation pos = [] := by
  cases a <;> rfl

/-- A referent selection on a read's spine. -/
theorem spine_sel (hL : StateLaws σ) (hφ : Rename V φ) {x : String} {a : Bool} (hx : x ∉ V) :
    Spine m F G fb gb φ bd bs (selTerm x a) := by
  intro under whole rest hu hobs _ hne hunder
  rw [sel_obs, List.nil_append] at hobs
  have hb : (selTerm x a).belowSlot = false := by cases a <;> rfl
  rcases sel_root hL (hu _ sel_uses) hobs with
    ⟨y, ty, hlen, hsel, hrel, -, hty, hty', -⟩ | ⟨y, ty, hbelow, hsel, hrel, hty, hty'⟩ | ⟨t, z, ty, s, b, es, ks, hw, -⟩
  · left
    rw [tv_sel (hφ.keep x hx), hsel]
    refine ⟨Or.inr ⟨[], ty, hrel⟩, hty.trans hty'.symm, fun x' a' he => ?_⟩
    have : x = x' := by
      cases a <;> cases a' <;> simp [selTerm] at he <;> exact he
    rw [← this]
    exact hlen
  · right
    rw [tv_sel (hφ.keep x hx), hsel]
    refine ⟨?_, ty, hrel, hty, hty'⟩
    rcases hunder with ⟨h1, -⟩ | h1
    · exact h1
    · rw [hbelow, hb] at h1
      cases h1
  · exact absurd hw (hne t)

theorem steps_cons {s : ObservationStep} {rest : ObservationPath} (h : TermStep s = true)
    (hT : ∀ s ∈ rest, TermStep s = true) : ∀ s' ∈ s :: rest, TermStep s' = true := by
  intro s' hs'
  rcases List.mem_cons.1 hs' with rfl | hs'
  · exact h
  · exact hT s' hs'

mutual
/-- Each read on a spine is alike its rewrite, and each term means what its
rewrite means. -/
theorem core (hL : StateLaws σ) (hφ : Rename V φ) (hB : Bnd bs fb gb φ bd) :
    ∀ n : Term, Good V n → Spine m F G fb gb φ bd bs n ∧
      ((∀ u ∈ Term.usesIn bs n n, UseOk m F G fb gb φ bd u) →
        Means (fr F fb) (fr G gb) n (tv m bd φ n))
  | .lit b s z, _ => by
    refine ⟨fun _ _ _ _ _ _ _ _ => Or.inl (spine_none (rel_readAt_lit _ _ _ _ _ _) (rel_readAt_lit _ _ _ _ _ _)
      (by simp only [tv, mapT, Term.toValues, typeOf]) (fun _ a h => by cases a <;> cases h)), fun _ => ?_⟩
    refine ⟨rfl, by simp only [tv, mapT, Term.toValues, typeOf], fun _ _ => ?_, ?_⟩
    · show (readAt _ _ _ (.lit b s z)).bind _ = (readAt _ _ _ (.lit b s z)).bind _
      rw [rel_readAt_lit, rel_readAt_lit]
    · simp [tv, mapT, Term.toValues, Term.formedReads]
  | .flt b p, _ => by
    refine ⟨fun _ _ _ _ _ _ _ _ => Or.inl (spine_none (rel_readAt_flt _ _ _ _ _) (rel_readAt_flt _ _ _ _ _)
      (by simp only [tv, mapT, Term.toValues, typeOf]) (fun _ a h => by cases a <;> cases h)), fun _ => ?_⟩
    refine ⟨rfl, by simp only [tv, mapT, Term.toValues, typeOf], fun _ _ => ?_, ?_⟩
    · show (readAt _ _ _ (.flt b p)).bind _ = (readAt _ _ _ (.flt b p)).bind _
      rw [rel_readAt_flt, rel_readAt_flt]
    · simp [tv, mapT, Term.toValues, Term.formedReads]
  | .name x, hg => by
    have hS : Spine m F G fb gb φ bd bs (.name x) := by
      intro _ whole _ hu _ _ _ _
      obtain ⟨h1, -, h3⟩ := root_name hB hu
      exact Or.inl ⟨Or.inl (h1 false), h3, fun _ a h => by cases a <;> cases h⟩
    refine ⟨hS, fun hu => ?_⟩
    obtain ⟨-, h2, -⟩ := root_name hB hu
    refine means_read hφ hg (Or.inl rfl) hS hu (fun _ h => by cases h) (fun _ => h2) (fun _ => ?_)
    obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
    rw [hv, definedIn_noStep _ _ rfl, definedIn_noStep _ _ rfl]
  | .entry t, hg => by
    obtain ⟨x, rfl⟩ := hg
    have ht : tv m bd φ (.entry (.name x)) = .entry (tv m bd φ (.name x)) := rfl
    have hS : Spine m F G fb gb φ bd bs (.entry (.name x)) := by
      intro _ whole _ hu _ _ _ _
      obtain ⟨h1, -, h3⟩ := root_name hB (x := x) (whole := whole) hu
      refine Or.inl ⟨Or.inl ?_, ?_, fun _ a h => by cases a <;> cases h⟩
      · rw [ht, rel_readAt_entry, rel_readAt_entry]
        exact vRel_flag (h1 true)
      · rw [ht]
        simp only [typeOf] at h3 ⊢
        exact h3
    refine ⟨hS, fun hu => ?_⟩
    refine means_read hφ ⟨x, rfl⟩ (Or.inl rfl) hS hu (fun _ h => by cases h) (fun h => ?_) (fun _ => ?_)
    · obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
      rw [ht, hv] at h ⊢
      rw [rel_readAt_entry, rel_readAt_entry, rel_relValueOf_flag, rel_relValueOf_flag] at h
      exact h
    · obtain ⟨v, hv⟩ := tv_name (m := m) (bd := bd) hφ x
      rw [ht, hv, definedIn_noStep _ _ rfl, definedIn_noStep _ _ rfl]
  | .field t fl, hg => by
    have hS : Spine m F G fb gb φ bd bs (.field t fl) := by
      intro under whole rest hu hobs hT hne hunder
      have hb : whole.belowSlot = t.belowSlot := by
        rcases hunder with ⟨-, _, h⟩ | h
        · cases h
        · exact h
      have ho : whole.observation (posOf (fr F fb)) = t.observation (posOf (fr F fb)) ++ (.field fl :: rest) := by
        rw [hobs]
        simp only [Term.observation, List.append_assoc, List.singleton_append]
      rcases (core hL hφ hB t hg).1 false whole _ hu ho (steps_cons rfl hT) hne (Or.inr hb) with h | ⟨h, -⟩
      · left
        refine ⟨?_, ?_, fun _ a h => by cases a <;> cases h⟩
        · show ReadAlike rest (readAt _ _ _ (.field t fl)) (readAt _ _ _ (.field (tv m bd φ t) fl))
          rw [rel_readAt_field, rel_readAt_field]
          rcases h.read with h1 | ⟨path, ty, h1⟩
          · exact Or.inl (vRel_field fl h1)
          · exact Or.inr (obs_field hT h1)
        · show typeOf _ _ (.field t fl) = typeOf _ _ (.field (tv m bd φ t) fl)
          simp only [typeOf, h.type]
      · cases h
    refine ⟨hS, fun hu => ?_⟩
    refine means_read hφ hg (Or.inr rfl) hS hu (fun _ h => by cases h) (fun h => ?_) (fun h => ?_)
    · show evalVal _ _ (.field t fl) = evalVal _ _ (.field (tv m bd φ t) fl)
      rw [rel_evalVal_field, rel_evalVal_field]
      exact h
    · rw [definedIn_step _ _ rfl rfl, h]
      exact (definedIn_step _ (.field (tv m bd φ t) fl) rfl rfl).symm
  | .payload t v fl, hg => by
    have hS : Spine m F G fb gb φ bd bs (.payload t v fl) := by
      intro under whole rest hu hobs hT hne hunder
      have hb : whole.belowSlot = t.belowSlot := by
        rcases hunder with ⟨-, _, h⟩ | h
        · cases h
        · exact h
      have ho : whole.observation (posOf (fr F fb)) = t.observation (posOf (fr F fb)) ++ (.payload v fl :: rest) := by
        rw [hobs]
        simp only [Term.observation, List.append_assoc, List.singleton_append]
      rcases (core hL hφ hB t hg).1 false whole _ hu ho (steps_cons rfl hT) hne (Or.inr hb) with h | ⟨h, -⟩
      · left
        refine ⟨?_, ?_, fun _ a h => by cases a <;> cases h⟩
        · show ReadAlike rest (readAt _ _ _ (.payload t v fl)) (readAt _ _ _ (.payload (tv m bd φ t) v fl))
          rw [rel_readAt_payload, rel_readAt_payload]
          rcases h.read with h1 | ⟨path, ty, h1⟩
          · exact Or.inl (vRel_payload v fl h1)
          · exact Or.inr (obs_payload h1)
        · show typeOf _ _ (.payload t v fl) = typeOf _ _ (.payload (tv m bd φ t) v fl)
          simp only [typeOf, h.type]
      · cases h
    refine ⟨hS, fun hu => ?_⟩
    refine means_read hφ hg (Or.inr rfl) hS hu (fun _ h => by cases h) (fun h => ?_) (fun h => ?_)
    · show evalVal _ _ (.payload t v fl) = evalVal _ _ (.payload (tv m bd φ t) v fl)
      rw [rel_evalVal_payload, rel_evalVal_payload]
      exact h
    · rw [definedIn_step _ _ rfl rfl, h]
      exact (definedIn_step _ (.payload (tv m bd φ t) v fl) rfl rfl).symm
  | .index t i, hg => by
    have hty : ∀ {rest' : ObservationPath}, (Alike m (fr F fb) (fr G gb) rest' t (tv m bd φ t) ∨
        ((true = true) ∧ Slot (fr F fb) (fr G gb) rest' t (tv m bd φ t))) →
        typeOf σ.toRelSetting (fr F fb).tyOf (.index t i) =
          typeOf σ.toRelSetting (fr G gb).tyOf (.index (tv m bd φ t) (tv m bd φ i)) := by
      intro rest' h
      simp only [typeOf]
      rcases h with h | ⟨-, ty, ⟨_, _, _, _, _, _, _, _, el, -, -, hel, -⟩, h1, h2⟩
      · rw [h.type]
      · rw [h1, h2]
        exact hel.trans (hL.projection_slots ty el hel).1.symm
    have hS : Spine m F G fb gb φ bd bs (.index t i) := by
      intro under whole rest hu hobs hT hne hunder
      have hb : whole.belowSlot = (Term.index t i).belowSlot := by
        rcases hunder with ⟨-, _, h⟩ | h
        · cases h
        · exact h
      have hu' : ∀ u ∈ Term.usesIn bs whole t ++ Term.usesIn bs i i, UseOk m F G fb gb φ bd u := hu
      have hi := ((core hL hφ hB i hg.2).2 (fun u h => hu' u (List.mem_append.2 (Or.inr h)))).value
      have ho : whole.observation (posOf (fr F fb)) =
          t.observation (posOf (fr F fb)) ++ (posOf (fr F fb) i :: rest) := by
        rw [hobs]
        simp only [Term.observation, List.append_assoc, List.singleton_append]
      have hunder' : (true = true ∧ ∃ u, t = .deref u) ∨ whole.belowSlot = t.belowSlot := by
        cases t with
        | deref u => exact Or.inl ⟨rfl, u, rfl⟩
        | _ => exact Or.inr hb
      have h := (core hL hφ hB t hg.1).1 true whole _ (fun u h => hu' u (List.mem_append.2 (Or.inl h))) ho
        (steps_cons (posOf_step _ _) hT) hne hunder'
      left
      show Alike m (fr F fb) (fr G gb) rest (.index t i) (.index (tv m bd φ t) (tv m bd φ i))
      refine ⟨?_, hty h, fun _ a h => by cases a <;> cases h⟩
      cases hz : (evalVal σ.toRelSetting (fr F fb) i).bind Val.asInt with
      | none =>
        have hz' : (evalVal σ.toRelSetting (fr G gb) (tv m bd φ i)).bind Val.asInt = none := by
          rw [← hi]
          exact hz
        rw [rel_readAt_index_none _ _ hz, rel_readAt_index_none _ _ hz']
        exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      | some z =>
        have hz' : (evalVal σ.toRelSetting (fr G gb) (tv m bd φ i)).bind Val.asInt = some z := by
          rw [← hi]
          exact hz
        have hp : posOf (fr F fb) i = .index z := by
          unfold posOf evalInt
          rw [hz]
          rfl
        rw [hp] at h
        rw [rel_readAt_index_some _ _ hz, rel_readAt_index_some _ _ hz']
        rcases h with h | ⟨-, ty, h, -⟩
        · rcases h.read with h1 | ⟨path, ty, h1⟩
          · exact Or.inl (vRel_index z h1)
          · exact Or.inr (obs_index h1)
        · exact Or.inr (range_index hL h)
    refine ⟨hS, fun hu => ?_⟩
    refine means_read hφ hg (Or.inr rfl) hS hu (fun _ h => by cases h) (fun h => ?_) (fun h => ?_)
    · show evalVal _ _ (.index t i) = evalVal _ _ (.index (tv m bd φ t) (tv m bd φ i))
      rw [rel_evalVal_index, rel_evalVal_index]
      exact h
    · rw [definedIn_step _ _ rfl rfl, h]
      exact (definedIn_step _ (.index (tv m bd φ t) (tv m bd φ i)) rfl rfl).symm
  | .measure t k, hg => by
    have hS : Spine m F G fb gb φ bd bs (.measure t k) := by
      intro under whole rest hu hobs hT hne hunder
      have hb : whole.belowSlot = t.belowSlot := by
        rcases hunder with ⟨-, _, h⟩ | h
        · cases h
        · exact h
      have ho : whole.observation (posOf (fr F fb)) = t.observation (posOf (fr F fb)) ++ (.measure k :: rest) := by
        rw [hobs]
        simp only [Term.observation, List.append_assoc, List.singleton_append]
      rcases (core hL hφ hB t hg).1 false whole _ hu ho (steps_cons rfl hT) hne (Or.inr hb) with h | ⟨h, -⟩
      · left
        rw [tv_measure_plain (t := t) hφ hg h.len k]
        exact spine_none (rel_readAt_measure _ _ _ _ _) (rel_readAt_measure _ _ _ _ _)
          (by rw [typeOf_measure, typeOf_measure, h.type]) (fun _ a h => by cases a <;> cases h)
      · cases h
    refine ⟨hS, fun hu => ?_⟩
    by_cases hd : (∃ u, t = .deref u) ∧ k = "len"
    · obtain ⟨⟨u, rfl⟩, rfl⟩ := hd
      obtain ⟨x, a, hx, he⟩ := sel_cases hg
      rw [he] at hu hg ⊢
      have hw : (Term.measure (selTerm x a) "len").observation (posOf (fr F fb)) = [.measure "len"] := by
        show (selTerm x a).observation _ ++ [ObservationStep.measure "len"] = _
        rw [sel_obs]
        rfl
      have hbs : (Term.measure (selTerm x a) "len").belowSlot = false := by cases a <;> rfl
      rcases sel_root hL (hu ⟨bs, x, _, some a⟩ (by
          show _ ∈ Term.usesIn bs _ (selTerm x a)
          exact sel_uses)) hw with
        ⟨y, ty, hlen, hsel, hrel, -, hty, hty', -⟩ | ⟨y, ty, hbelow, -⟩ |
          ⟨t, z, ty, s, b, es, ks, -, hlen, hread, hty, hm, hval, hread', hty'⟩
      · have htv := tv_measure_plain (m := m) (bd := bd) (t := selTerm x a) hφ hg (fun x' a' h' => by
          have : x = x' := by
            cases a <;> cases a' <;> simp [selTerm] at h' <;> exact h'
          rw [← this]
          exact hlen) "len"
        have hy : tv m bd φ (selTerm x a) = .name y := by
          rw [tv_sel (hφ.keep x hx), hsel]
          rfl
        refine means_measure hφ hg ?_ ?_ (Or.inl htv)
        · rw [htv, hy, rel_evalVal_measure, rel_evalVal_measure]
          exact alike_measure (Or.inr ⟨[], ty, hrel⟩)
        · rw [htv, hy, typeOf_measure, typeOf_measure, hty, hty']
      · rw [hbelow] at hbs
        cases hbs
      · have htv : tv m bd φ (.measure (selTerm x a) "len") = .name z := by
          rw [tv_measure_sel (hφ.keep x hx), ite_eq_left rfl, hlen]
          rfl
        have hv : evalVal σ.toRelSetting (fr F fb) (.measure (selTerm x a) "len") = some (.int es.length) := by
          rw [rel_evalVal_measure, hread]
          rfl
        refine means_measure hφ hg ?_ ?_ (Or.inr ⟨⟨z, htv⟩, by rw [hv]; rfl, fun neg v => ?_⟩)
        · rw [htv, hv, hval]
        · rw [htv, typeOf_measure, hty, hty']
          show (if σ.hasMeasure ty "len" = true then some (σ.int 64 false) else none) = _
          rw [ite_eq_left hm]
        · obtain ⟨r, t', hr⟩ := hread'
          rw [htv, hr]
          exact isV_int neg v r _ _ _ t' _
    · have hne : ∀ u, Term.measure t k ≠ .measure (.deref u) "len" := by
        intro u h
        cases h
        exact hd ⟨⟨u, rfl⟩, rfl⟩
      rcases (core hL hφ hB t hg).1 false (.measure t k) [.measure k] hu rfl (steps_cons rfl (fun _ h => by simp at h))
          hne (Or.inr rfl) with h | ⟨h, -⟩
      · have htv := tv_measure_plain (m := m) (bd := bd) (t := t) hφ hg h.len k
        refine means_measure hφ hg ?_ ?_ (Or.inl htv)
        · rw [htv, rel_evalVal_measure, rel_evalVal_measure]
          exact alike_measure h.read
        · rw [htv, typeOf_measure, typeOf_measure, h.type]
      · cases h
  | .deref t, hg => by
    obtain ⟨x, a, hx, he⟩ := sel_cases hg
    rw [he] at hg ⊢
    have hS : Spine m F G fb gb φ bd bs (selTerm x a) := spine_sel hL hφ hx
    refine ⟨hS, fun hu => ?_⟩
    have hbs : (selTerm x a).belowSlot = false := by cases a <;> rfl
    have hev : evalVal σ.toRelSetting (fr F fb) (selTerm x a) =
        relValueOf (readAt σ.toRelSetting (fr F fb) false (selTerm x a)) := by
      cases a <;> exact rel_evalVal_deref _ _ _
    have hdf : (selTerm x a).definedIn σ.toRelSetting (fr F fb) =
        (readAt σ.toRelSetting (fr F fb) false (selTerm x a)).isSome := by
      cases a <;> exact definedIn_step _ _ rfl rfl
    rcases sel_root hL (hu _ sel_uses) (sel_obs x a _) with
      ⟨y, ty, hlen, hsel, hrel, hsome, hty, hty', hval⟩ | ⟨y, ty, hbelow, -⟩ | ⟨t, z, ty, s, b, es, ks, hw, -⟩
    · have hy : tv m bd φ (selTerm x a) = .name y := by
        rw [tv_sel (hφ.keep x hx), hsel]
        rfl
      refine means_read hφ hg (by cases a <;> exact Or.inr rfl) hS hu (fun _ h => by cases a <;> cases h)
        (fun h => ?_) (fun _ => ?_)
      · rw [hy] at h ⊢
        rw [hev, h, hval]
      · rw [hy, hdf, hsome, definedIn_noStep _ _ rfl]
    · rw [hbelow] at hbs
      cases hbs
    · cases a <;> cases hw
  | .row r tys args, hg => by
    have htv : tv m bd φ (.row r tys args) = .row r tys (tvs m bd φ args) := rfl
    rw [htv]
    refine ⟨fun _ whole _ hu _ _ _ _ => ?_, fun hu => ?_⟩
    · obtain ⟨-, h2, -⟩ := cores hL hφ hB args hg hu
      exact Or.inl (spine_none (rel_readAt_row _ _ _ _ _ _) (rel_readAt_row _ _ _ _ _ _)
        (by rw [htv]; simp only [typeOf, h2]) (fun _ a h => by cases a <;> cases h))
    · obtain ⟨h1, h2, h3⟩ := cores hL hφ hB args hg hu
      refine ⟨by simp only [evalVal, h1, h2], by simp only [typeOf, h2], fun _ _ => ?_, h3⟩
      rw [rel_readAt_row, rel_readAt_row]
  | .add a b, hg => by
    have htv : tv m bd φ (.add a b) = .add (tv m bd φ a) (tv m bd φ b) := rfl
    rw [htv]
    refine ⟨fun _ whole _ hu _ _ _ _ => ?_, fun hu => ?_⟩
    · have hu' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseOk m F G fb gb φ bd u := hu
      have ha := (core hL hφ hB a hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      exact Or.inl (spine_none (rel_readAt_add _ _ _ _ _) (rel_readAt_add _ _ _ _ _)
        (by rw [htv]; simp only [typeOf, ha.type]) (fun _ a h => by cases a <;> cases h))
    · have hu' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseOk m F G fb gb φ bd u := hu
      have ha := (core hL hφ hB a hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      have hb := (core hL hφ hB b hg.2).2 (fun u h => hu' u (List.mem_append.2 (Or.inr h)))
      refine ⟨by simp only [evalVal, ha.value, hb.value], by simp only [typeOf, ha.type], fun _ _ => ?_, ?_⟩
      · rw [rel_readAt_add, rel_readAt_add]
      · exact forall_append.trans ((and_congr ha.reads hb.reads).trans forall_append.symm)
  | .sub a b, hg => by
    have htv : tv m bd φ (.sub a b) = .sub (tv m bd φ a) (tv m bd φ b) := rfl
    rw [htv]
    refine ⟨fun _ whole _ hu _ _ _ _ => ?_, fun hu => ?_⟩
    · have hu' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseOk m F G fb gb φ bd u := hu
      have ha := (core hL hφ hB a hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      exact Or.inl (spine_none (rel_readAt_sub _ _ _ _ _) (rel_readAt_sub _ _ _ _ _)
        (by rw [htv]; simp only [typeOf, ha.type]) (fun _ a h => by cases a <;> cases h))
    · have hu' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseOk m F G fb gb φ bd u := hu
      have ha := (core hL hφ hB a hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      have hb := (core hL hφ hB b hg.2).2 (fun u h => hu' u (List.mem_append.2 (Or.inr h)))
      refine ⟨by simp only [evalVal, ha.value, hb.value], by simp only [typeOf, ha.type], fun _ _ => ?_, ?_⟩
      · rw [rel_readAt_sub, rel_readAt_sub]
      · exact forall_append.trans ((and_congr ha.reads hb.reads).trans forall_append.symm)
  | .mul a b, hg => by
    have htv : tv m bd φ (.mul a b) = .mul (tv m bd φ a) (tv m bd φ b) := rfl
    rw [htv]
    refine ⟨fun _ whole _ hu _ _ _ _ => ?_, fun hu => ?_⟩
    · have hu' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseOk m F G fb gb φ bd u := hu
      have ha := (core hL hφ hB a hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      exact Or.inl (spine_none (rel_readAt_mul _ _ _ _ _) (rel_readAt_mul _ _ _ _ _)
        (by rw [htv]; simp only [typeOf, ha.type]) (fun _ a h => by cases a <;> cases h))
    · have hu' : ∀ u ∈ Term.usesIn bs a a ++ Term.usesIn bs b b, UseOk m F G fb gb φ bd u := hu
      have ha := (core hL hφ hB a hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
      have hb := (core hL hφ hB b hg.2).2 (fun u h => hu' u (List.mem_append.2 (Or.inr h)))
      refine ⟨by simp only [evalVal, ha.value, hb.value], by simp only [typeOf, ha.type], fun _ _ => ?_, ?_⟩
      · rw [rel_readAt_mul, rel_readAt_mul]
      · exact forall_append.trans ((and_congr ha.reads hb.reads).trans forall_append.symm)

theorem cores (hL : StateLaws σ) (hφ : Rename V φ) (hB : Bnd bs fb gb φ bd) :
    ∀ ts : Terms, GoodTs V ts → (∀ u ∈ Terms.usesIn bs ts, UseOk m F G fb gb φ bd u) →
      evalVals σ.toRelSetting (fr F fb) ts = evalVals σ.toRelSetting (fr G gb) (tvs m bd φ ts) ∧
        typesOf σ.toRelSetting (fr F fb).tyOf ts = typesOf σ.toRelSetting (fr G gb).tyOf (tvs m bd φ ts) ∧
        ((∀ r ∈ ts.formedReads, r.definedIn σ.toRelSetting (fr F fb) = true) ↔
          ∀ r ∈ (tvs m bd φ ts).formedReads, r.definedIn σ.toRelSetting (fr G gb) = true)
  | .nil, _, _ => ⟨rfl, rfl, by simp [tvs, mapTs, Terms.toValues, Terms.formedReads]⟩
  | .cons t r, hg, hu => by
    have hu' : ∀ u ∈ Term.usesIn bs t t ++ Terms.usesIn bs r, UseOk m F G fb gb φ bd u := hu
    have ht := (core hL hφ hB t hg.1).2 (fun u h => hu' u (List.mem_append.2 (Or.inl h)))
    obtain ⟨h1, h2, h3⟩ := cores hL hφ hB r hg.2 (fun u h => hu' u (List.mem_append.2 (Or.inr h)))
    have htv : tvs m bd φ (.cons t r) = .cons (tv m bd φ t) (tvs m bd φ r) := rfl
    rw [htv]
    refine ⟨by simp only [evalVals, ht.value, h1], by simp only [typesOf, ht.type, h2], ?_⟩
    exact forall_append.trans ((and_congr ht.reads h3).trans forall_append.symm)
end

/-- What a variant atom takes of a term: its type, whether it is the variant, and a row's
value, with the reads it forms all defined in both frames or in neither. -/
structure TagMeans (f g : RelFrame σ.toRelSetting) (n n' : Term) : Prop where
  type : typeOf σ.toRelSetting f.tyOf n = typeOf σ.toRelSetting g.tyOf n'
  variant : ∀ neg v, (readAt σ.toRelSetting f false n).bind (isVOf σ.toRelSetting neg v) =
    (readAt σ.toRelSetting g false n').bind (isVOf σ.toRelSetting neg v)
  row : n.isRow = true → evalVal σ.toRelSetting f n = evalVal σ.toRelSetting g n'
  reads : (∀ r ∈ n.formedReads, r.definedIn σ.toRelSetting f = true) ↔
    ∀ r ∈ n'.formedReads, r.definedIn σ.toRelSetting g = true

theorem Means.tag {f g : RelFrame σ.toRelSetting} {n n' : Term} (h : Means f g n n') : TagMeans f g n n' :=
  ⟨h.type, h.variant, fun _ => h.value, h.reads⟩

/-- The tag alone decides a variant atom: where the two frames agree on the uses of the
read of the tag, the atom's term is alike in the two, whatever else its value holds. -/
theorem tag_means (hL : StateLaws σ) (hφ : Rename V φ) (hB : Bnd bs fb gb φ bd) (v : String) (n : Term)
    (hg : Good V n) (hu : ∀ u ∈ Term.usesIn bs (.payload n v "") n, UseOk m F G fb gb φ bd u) :
    TagMeans (fr F fb) (fr G gb) n (tv m bd φ n) := by
  have nil_ : ∀ s ∈ ([] : ObservationPath), TermStep s = true := fun _ h => by simp at h
  have hA : Alike m (fr F fb) (fr G gb) [.payload v ""] n (tv m bd φ n) := by
    rcases (core hL hφ hB n hg).1 false (.payload n v "") [.payload v ""] hu rfl (steps_cons rfl nil_)
      (fun _ h => by cases h) (Or.inr rfl) with h | ⟨h, -⟩
    · exact h
    · cases h
  have hT := alike_tag hA.read
  have reads : ∀ hr : Stepped n, (n.definedIn σ.toRelSetting (fr F fb) =
      (tv m bd φ n).definedIn σ.toRelSetting (fr G gb)) →
      ((∀ r ∈ n.formedReads, r.definedIn σ.toRelSetting (fr F fb) = true) ↔
        ∀ r ∈ (tv m bd φ n).formedReads, r.definedIn σ.toRelSetting (fr G gb) = true) := by
    intro hr same
    rw [defined_read _ (good_normal n hg) hr, defined_read _ (tv_normal hφ n hg) (tv_stepped hφ n hg hr), same]
  have step : n.hasStep = true → n.endsInMeasure = false → (tv m bd φ n).hasStep = true →
      (tv m bd φ n).endsInMeasure = false → n.definedIn σ.toRelSetting (fr F fb) =
        (tv m bd φ n).definedIn σ.toRelSetting (fr G gb) := by
    intro h1 h2 h3 h4
    rw [definedIn_step _ _ h1 h2, definedIn_step _ _ h3 h4, hT.1]
  cases n with
  | lit | flt | row | add | sub | mul => exact ((core hL hφ hB _ hg).2 hu).tag
  | name x =>
    refine ⟨hA.type, hT.2, fun h => absurd h Bool.false_ne_true, reads (Or.inl rfl) ?_⟩
    obtain ⟨y, hy⟩ := tv_name (m := m) (bd := bd) hφ x
    rw [hy, definedIn_noStep _ _ rfl, definedIn_noStep _ _ rfl]
  | entry t =>
    obtain ⟨x, rfl⟩ := hg
    refine ⟨hA.type, hT.2, fun h => absurd h Bool.false_ne_true, reads (Or.inl rfl) ?_⟩
    obtain ⟨y, hy⟩ := tv_name (m := m) (bd := bd) hφ x
    rw [show tv m bd φ (.entry (.name x)) = .entry (tv m bd φ (.name x)) from rfl, hy,
      definedIn_noStep _ _ rfl, definedIn_noStep _ _ rfl]
  | field t f =>
    exact ⟨hA.type, hT.2, fun h => absurd h Bool.false_ne_true, reads (Or.inr rfl) (step rfl rfl rfl rfl)⟩
  | payload t u f =>
    exact ⟨hA.type, hT.2, fun h => absurd h Bool.false_ne_true, reads (Or.inr rfl) (step rfl rfl rfl rfl)⟩
  | index t i =>
    exact ⟨hA.type, hT.2, fun h => absurd h Bool.false_ne_true, reads (Or.inr rfl) (step rfl rfl rfl rfl)⟩
  | measure t k =>
    have ho : (Term.payload (.measure t k) v "").observation (posOf (fr F fb)) =
        t.observation (posOf (fr F fb)) ++ [.measure k, .payload v ""] := by
      simp only [Term.observation, List.append_assoc, List.singleton_append]
    rcases (core hL hφ hB t hg).1 false (.payload (.measure t k) v "") _ hu ho
      (steps_cons rfl (steps_cons rfl nil_)) (fun _ h => by cases h) (Or.inr rfl) with h | ⟨h, -⟩
    · have htv := tv_measure_plain (m := m) (bd := bd) (t := t) hφ hg h.len k
      have means : Means (fr F fb) (fr G gb) (.measure t k) (tv m bd φ (.measure t k)) := by
        refine means_measure (t := t) hφ hg ?_ ?_ (Or.inl htv)
        · rw [htv, rel_evalVal_measure, rel_evalVal_measure]
          exact alike_measure h.read
        · rw [htv, typeOf_measure, typeOf_measure, h.type]
      exact means.tag
    · cases h
  | deref t =>
    refine ⟨hA.type, hT.2, fun h => absurd h Bool.false_ne_true, reads (Or.inr rfl) ?_⟩
    clear reads step hT hA
    obtain ⟨x, a, hx, he⟩ := sel_cases hg
    rw [he] at hu ⊢
    have ho : (Term.payload (selTerm x a) v "").observation (posOf (fr F fb)) = [.payload v ""] := by
      show (selTerm x a).observation _ ++ [ObservationStep.payload v ""] = _
      rw [sel_obs]
      rfl
    have hbs : (Term.payload (selTerm x a) v "").belowSlot = false := by cases a <;> rfl
    have hdf : (selTerm x a).definedIn σ.toRelSetting (fr F fb) =
        (readAt σ.toRelSetting (fr F fb) false (selTerm x a)).isSome := by
      cases a <;> exact definedIn_step _ _ rfl rfl
    rcases sel_root hL (hu _ sel_uses) ho with
      ⟨y, ty, hlen, hsel, hrel, hsome, -⟩ | ⟨y, ty, hbelow, -⟩ | ⟨t, z, ty, s, b, es, ks, hw, -⟩
    · have hy : tv m bd φ (selTerm x a) = .name y := by
        rw [tv_sel (hφ.keep x hx), hsel]
        rfl
      rw [hy, hdf, hsome, definedIn_noStep _ _ rfl]
    · rw [hbelow] at hbs
      cases hbs
    · cases hw

end Core

end ReadMapProof
end Kernel
