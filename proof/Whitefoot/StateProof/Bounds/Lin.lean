import Whitefoot.StateProof.Basics

/-!
# Affine forms in a frame (piece 7 of part L8's proofs)

A form's value is its constant plus each atom's integer times its
coefficient. `Lin.plus` and `Lin.scale` add and scale values where the atoms
of a form are distinct, which they keep. A term that `Term.lin` writes as a
form has the form's value in every frame that reads the named consts as they
fold (`lin_sound`), so a comparison true there bounds each form
`Cmp.asBounds` writes it as by 0, unless it compares two values that are no
integers, whose atoms then are none either (`cmpBounds_sound`). A true
relation makes each comparison it states true, and a false one each it
denies, so the forms of a relation have the same bound (`asBounds_sound`).
`F <= c` is true exactly where every atom of `F` is an integer and its value is at most
`c` (`holds_le`).
-/

namespace Kernel
namespace StateProof
namespace Bounds

/-! ## Terms written identically are one -/

mutual
theorem term_beq_self : ∀ t : Term, Term.beq t t = true
  | .lit .. => by simp [Term.beq]
  | .name _ => by simp [Term.beq]
  | .entry t => by simp [Term.beq, term_beq_self t]
  | .field t _ => by simp [Term.beq, term_beq_self t]
  | .payload t _ _ => by simp [Term.beq, term_beq_self t]
  | .deref t => by simp [Term.beq, term_beq_self t]
  | .index t i => by simp [Term.beq, term_beq_self t, term_beq_self i]
  | .measure t _ => by simp [Term.beq, term_beq_self t]
  | .row _ _ args => by simp [Term.beq, terms_beq_self args]
  | .add a b => by simp [Term.beq, term_beq_self a, term_beq_self b]
  | .sub a b => by simp [Term.beq, term_beq_self a, term_beq_self b]
  | .mul a b => by simp [Term.beq, term_beq_self a, term_beq_self b]

theorem terms_beq_self : ∀ ts : Terms, Terms.beq ts ts = true
  | .nil => by simp [Terms.beq]
  | .cons t r => by simp [Terms.beq, term_beq_self t, terms_beq_self r]
end

theorem term_beq_iff {a b : Term} : a.beq b = true ↔ a = b :=
  ⟨rel_term_beq_eq a b, fun h => h ▸ term_beq_self a⟩

theorem term_beq_false {a b : Term} (h : a ≠ b) : a.beq b = false := by
  cases hb : a.beq b
  · rfl
  · exact absurd (term_beq_iff.1 hb) h

/-! ## The value of a list of atoms -/

/-- Each atom's integer times its coefficient, summed. -/
def sumL (r : Term → Int) : List (Term × Int) → Int
  | [] => 0
  | p :: l => p.2 * r p.1 + sumL r l

/-- A form's value, its atoms having the integers `r` gives. -/
def linVal (r : Term → Int) (l : Lin) : Int := l.k + sumL r l.terms

/-- No atom occurs twice. -/
def Distinct (l : List (Term × Int)) : Prop := (l.map (·.1)).Nodup

variable {r : Term → Int}

theorem sumL_append (a b : List (Term × Int)) : sumL r (a ++ b) = sumL r a + sumL r b := by
  induction a with
  | nil => simp [sumL]
  | cons p a ih =>
    simp only [List.cons_append, sumL, ih]
    omega

theorem sumL_filter (l : List (Term × Int)) : sumL r (l.filter (·.2 != 0)) = sumL r l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.2 = 0
    · have e : (p :: l).filter (·.2 != 0) = l.filter (·.2 != 0) := by simp [h]
      rw [e, ih]
      simp [sumL, h]
    · have e : (p :: l).filter (·.2 != 0) = p :: l.filter (·.2 != 0) := by simp [h]
      rw [e]
      simp only [sumL, ih]

theorem sumL_congr {r' : Term → Int} : ∀ (l : List (Term × Int)), (∀ p ∈ l, r p.1 = r' p.1) →
    sumL r l = sumL r' l
  | [], _ => rfl
  | p :: l, h => by
    simp only [sumL, h p List.mem_cons_self, sumL_congr l fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem distinct_filter {l : List (Term × Int)} (q : Term × Int → Bool) (h : Distinct l) :
    Distinct (l.filter q) :=
  List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) h

/-- What `Lin.addAtom` does to each atom of a form that has the atom. -/
def bump (t : Term) (c : Int) (p : Term × Int) : Term × Int :=
  if p.1.beq t then (p.1, p.2 + c) else (p.1, p.2)

theorem addAtom_eq (l : List (Term × Int)) (t : Term) (c : Int) :
    Lin.addAtom l t c = if l.any (·.1.beq t) then (l.map (bump t c)).filter (·.2 != 0)
      else if c == 0 then l else l ++ [(t, c)] := rfl

theorem bump_fst (t : Term) (c : Int) (p : Term × Int) : (bump t c p).1 = p.1 := by
  unfold bump
  split <;> rfl

theorem bump_ne {t : Term} {p : Term × Int} (c : Int) (h : p.1 ≠ t) : bump t c p = p := by
  unfold bump
  rw [term_beq_false h]
  rfl

theorem bump_self (c : Int) (p : Term × Int) : bump p.1 c p = (p.1, p.2 + c) := by
  unfold bump
  rw [term_beq_self]
  rfl

theorem sumL_bump_absent (t : Term) (c : Int) : ∀ (l : List (Term × Int)), t ∉ l.map (·.1) →
    sumL r (l.map (bump t c)) = sumL r l
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.map_cons, sumL, bump_ne c (fun e => h.1 e.symm), sumL_bump_absent t c l h.2]

theorem distinct_cons {p : Term × Int} {l : List (Term × Int)} (h : Distinct (p :: l)) :
    p.1 ∉ l.map (·.1) ∧ Distinct l := by
  unfold Distinct at h
  rw [List.map_cons] at h
  exact List.nodup_cons.1 h

theorem sumL_bump (t : Term) (c : Int) : ∀ (l : List (Term × Int)), Distinct l → t ∈ l.map (·.1) →
    sumL r (l.map (bump t c)) = sumL r l + c * r t
  | [], _, h => by simp at h
  | p :: l, hd, h => by
    obtain ⟨hp, hd'⟩ := distinct_cons hd
    by_cases e : p.1 = t
    · subst e
      simp only [List.map_cons, sumL, bump_self, sumL_bump_absent _ _ l hp, Int.add_mul]
      omega
    · have hm : t ∈ l.map (·.1) := by
        rw [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm e
        · exact h
      simp only [List.map_cons, sumL, bump_ne c e, sumL_bump t c l hd' hm]
      omega

theorem any_atom {l : List (Term × Int)} {t : Term} : l.any (·.1.beq t) = true ↔ t ∈ l.map (·.1) := by
  simp only [List.any_eq_true, List.mem_map, term_beq_iff]

theorem bump_keys (t : Term) (c : Int) (l : List (Term × Int)) :
    (l.map (bump t c)).map (·.1) = l.map (·.1) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  exact bump_fst t c p

theorem addAtom_sum {l : List (Term × Int)} (hd : Distinct l) (t : Term) (c : Int) :
    sumL r (Lin.addAtom l t c) = sumL r l + c * r t := by
  rw [addAtom_eq]
  split
  · rename_i h
    rw [sumL_filter, sumL_bump t c l hd (any_atom.1 h)]
  · split
    · rename_i h
      have hc : c = 0 := by simpa using h
      subst hc
      simp
    · rw [sumL_append]
      simp [sumL]

theorem addAtom_distinct {l : List (Term × Int)} (hd : Distinct l) (t : Term) (c : Int) :
    Distinct (Lin.addAtom l t c) := by
  rw [addAtom_eq]
  split
  · apply distinct_filter
    unfold Distinct
    rw [bump_keys]
    exact hd
  · rename_i h
    split
    · exact hd
    · unfold Distinct
      rw [List.map_append, List.nodup_append]
      refine ⟨hd, by simp, ?_⟩
      intro a ha b hb hab
      have hbt : b = t := by simpa using hb
      subst hbt
      subst hab
      exact h (any_atom.2 ha)

/-- Each atom of the result is one of the form's or the one added. -/
theorem addAtom_atoms {l : List (Term × Int)} {t : Term} {c : Int} {p : Term × Int}
    (h : p ∈ Lin.addAtom l t c) : p.1 = t ∨ p.1 ∈ l.map (·.1) := by
  rw [addAtom_eq] at h
  split at h
  · right
    obtain ⟨h1, _⟩ := List.mem_filter.1 h
    rw [← bump_keys t c l]
    exact List.mem_map.2 ⟨p, h1, rfl⟩
  · split at h
    · exact Or.inr (List.mem_map.2 ⟨p, h, rfl⟩)
    · rcases List.mem_append.1 h with h | h
      · exact Or.inr (List.mem_map.2 ⟨p, h, rfl⟩)
      · left
        have hp : p = (t, c) := by simpa using h
        rw [hp]

/-! ## Sums and multiples of forms -/

theorem plusL_spec : ∀ (b a : List (Term × Int)), Distinct a →
    Distinct (b.foldl (fun acc p => Lin.addAtom acc p.1 p.2) a) ∧
      sumL r (b.foldl (fun acc p => Lin.addAtom acc p.1 p.2) a) = sumL r a + sumL r b ∧
      ∀ p ∈ b.foldl (fun acc p => Lin.addAtom acc p.1 p.2) a, p.1 ∈ a.map (·.1) ∨ p.1 ∈ b.map (·.1)
  | [], a, h => ⟨h, by simp [sumL], fun p hp => Or.inl (List.mem_map.2 ⟨p, hp, rfl⟩)⟩
  | q :: b, a, h => by
    obtain ⟨h1, h2, h3⟩ := plusL_spec b (Lin.addAtom a q.1 q.2) (addAtom_distinct h q.1 q.2)
    rw [List.foldl_cons]
    refine ⟨h1, ?_, fun p hp => ?_⟩
    · rw [h2, addAtom_sum h]
      simp only [sumL]
      omega
    · rcases h3 p hp with h4 | h4
      · obtain ⟨w, hw, hwp⟩ := List.mem_map.1 h4
        rcases addAtom_atoms hw with h5 | h5
        · right
          rw [List.map_cons, List.mem_cons]
          exact Or.inl (hwp.symm.trans h5)
        · exact Or.inl (hwp ▸ h5)
      · right
        rw [List.map_cons, List.mem_cons]
        exact Or.inr h4

theorem plus_terms (a b : Lin) :
    (a.plus b).terms = b.terms.foldl (fun acc p => Lin.addAtom acc p.1 p.2) a.terms := rfl

theorem plus_distinct {a : Lin} (b : Lin) (h : Distinct a.terms) : Distinct (a.plus b).terms :=
  (plusL_spec (r := fun _ => 0) b.terms a.terms h).1

theorem plus_val {a : Lin} (b : Lin) (h : Distinct a.terms) :
    linVal r (a.plus b) = linVal r a + linVal r b := by
  have hs := (plusL_spec (r := r) b.terms a.terms h).2.1
  unfold linVal
  rw [plus_terms, hs]
  show a.k + b.k + _ = _
  omega

theorem plus_atoms {a b : Lin} (h : Distinct a.terms) {p : Term × Int} (hp : p ∈ (a.plus b).terms) :
    p.1 ∈ a.terms.map (·.1) ∨ p.1 ∈ b.terms.map (·.1) :=
  (plusL_spec (r := fun _ => 0) b.terms a.terms h).2.2 p hp

theorem scale_terms (c : Int) (a : Lin) :
    (Lin.scale c a).terms = (a.terms.map fun p => (p.1, c * p.2)).filter (·.2 != 0) := rfl

theorem sumL_scale (c : Int) : ∀ l : List (Term × Int),
    sumL r (l.map fun p => (p.1, c * p.2)) = c * sumL r l
  | [] => by simp [sumL]
  | p :: l => by simp only [List.map_cons, sumL, sumL_scale c l, Int.mul_add, Int.mul_assoc]

theorem scale_val (c : Int) (a : Lin) : linVal r (Lin.scale c a) = c * linVal r a := by
  unfold linVal
  rw [scale_terms, sumL_filter, sumL_scale, Int.mul_add]
  rfl

theorem scale_distinct (c : Int) {a : Lin} (h : Distinct a.terms) : Distinct (Lin.scale c a).terms := by
  rw [scale_terms]
  apply distinct_filter
  unfold Distinct
  rw [List.map_map]
  exact h

theorem scale_atoms {c : Int} {a : Lin} {p : Term × Int} (hp : p ∈ (Lin.scale c a).terms) :
    p.1 ∈ a.terms.map (·.1) := by
  rw [scale_terms] at hp
  obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (List.mem_filter.1 hp).1
  exact List.mem_map.2 ⟨q, hq, by rw [← hqp]⟩

/-! ## Forms with the same atoms -/

theorem sumL_of_sub : ∀ (a b : List (Term × Int)), a.Nodup → (∀ p ∈ a, p ∈ b) → a.length = b.length →
    sumL r a = sumL r b ∧ ∀ p ∈ b, p ∈ a
  | [], b, _, _, hl => by
    cases b with
    | nil => exact ⟨rfl, fun _ h => h⟩
    | cons _ _ => simp at hl
  | p :: a, b, hn, hs, hl => by
    obtain ⟨hp, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨b1, b2, hb⟩ := List.append_of_mem (hs p List.mem_cons_self)
    subst hb
    have hs' : ∀ q ∈ a, q ∈ b1 ++ b2 := by
      intro q hq
      have hm := hs q (List.mem_cons_of_mem _ hq)
      rw [List.mem_append, List.mem_cons] at hm
      rw [List.mem_append]
      rcases hm with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hq) hp
      · exact Or.inr h
    have hl' : a.length = (b1 ++ b2).length := by
      simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    obtain ⟨h1, h2⟩ := sumL_of_sub a (b1 ++ b2) hn' hs' hl'
    refine ⟨?_, fun q hq => ?_⟩
    · rw [sumL_append] at h1
      rw [sumL_append]
      simp only [sumL]
      omega
    · rw [List.mem_append, List.mem_cons] at hq
      rcases hq with h | h | h
      · exact List.mem_cons_of_mem _ (h2 q (List.mem_append.2 (Or.inl h)))
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons_of_mem _ (h2 q (List.mem_append.2 (Or.inr h)))

theorem nodup_of_distinct {l : List (Term × Int)} (h : Distinct l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    obtain ⟨hp, hd⟩ := distinct_cons h
    exact List.nodup_cons.2 ⟨fun hm => hp (List.mem_map.2 ⟨p, hm, rfl⟩), ih hd⟩

/-- Forms with the same atoms have the same terms and one value apart from
their constants, where the first's atoms are distinct. -/
theorem sameAtoms_spec {a b : Lin} (hd : Distinct a.terms) (h : a.sameAtoms b = true) :
    sumL r a.terms = sumL r b.terms ∧ (∀ p ∈ a.terms, p ∈ b.terms) ∧ ∀ p ∈ b.terms, p ∈ a.terms := by
  unfold Lin.sameAtoms at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hs : ∀ p ∈ a.terms, p ∈ b.terms := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := List.any_eq_true.1 (h.2 p hp)
    have hpq' : p.1.beq q.1 = true ∧ p.2 = q.2 := by simpa using hpq
    have e : p = q := Prod.ext (term_beq_iff.1 hpq'.1) hpq'.2
    rw [e]
    exact hq
  obtain ⟨h1, h2⟩ := sumL_of_sub (r := r) a.terms b.terms (nodup_of_distinct hd) hs (by simpa using h.1)
  exact ⟨h1, hs, h2⟩

/-! ## The coefficient of a value -/

theorem coeffOf_of_mem {l : Lin} (hd : Distinct l.terms) {x : String} {c : Int}
    (h : (Term.name x, c) ∈ l.terms) : l.coeffOf x = c := by
  unfold Lin.coeffOf
  have go : ∀ L : List (Term × Int), Distinct L → (Term.name x, c) ∈ L →
      ((L.find? fun (t, _) => t.beq (.name x)).map (·.2)).getD 0 = c := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons p L ih =>
      intro hd h
      obtain ⟨hp, hd'⟩ := distinct_cons hd
      obtain ⟨t, d⟩ := p
      rcases List.mem_cons.1 h with e | h'
      · cases e
        simp [term_beq_self]
      · have hne : t ≠ Term.name x := fun e => hp (List.mem_map.2 ⟨_, h', e.symm⟩)
        have hb : t.beq (Term.name x) = false := term_beq_false hne
        simp only [List.find?_cons, hb]
        exact ih hd' h'
  exact go l.terms hd h

theorem mem_of_coeffOf {l : Lin} {x : String} (h : l.coeffOf x ≠ 0) :
    (Term.name x, l.coeffOf x) ∈ l.terms := by
  unfold Lin.coeffOf at h ⊢
  cases hf : l.terms.find? fun (t, _) => t.beq (Term.name x) with
  | none => rw [hf] at h; simp at h
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have hb := List.find?_some hf
    obtain ⟨t, d⟩ := p
    have e : t = Term.name x := term_beq_iff.1 hb
    subst e
    exact hm

/-- Changing the integer of one value changes a form's value by its
coefficient times the difference. -/
theorem sumL_update {l : Lin} (hd : Distinct l.terms) (x : String) (r r' : Term → Int)
    (h : ∀ t, t ≠ Term.name x → r' t = r t) :
    sumL r' l.terms = sumL r l.terms + l.coeffOf x * (r' (.name x) - r (.name x)) := by
  have go : ∀ L : List (Term × Int), Distinct L →
      sumL r' L = sumL r L +
        ((L.find? fun (t, _) => t.beq (Term.name x)).map (·.2)).getD 0 * (r' (.name x) - r (.name x)) := by
    intro L
    induction L with
    | nil => intro _; simp [sumL]
    | cons p L ih =>
      intro hd
      obtain ⟨hp, hd'⟩ := distinct_cons hd
      obtain ⟨t, d⟩ := p
      by_cases e : t = Term.name x
      · subst e
        have hb : (Term.name x).beq (Term.name x) = true := term_beq_self _
        have ht : sumL r' L = sumL r L :=
          sumL_congr L fun q hq => h q.1 fun eq => hp (List.mem_map.2 ⟨q, hq, eq⟩)
        simp only [List.find?_cons, hb, sumL, ht, Option.map_some, Option.getD_some, Int.mul_sub]
        omega
      · have hb : t.beq (Term.name x) = false := term_beq_false e
        simp only [List.find?_cons, hb, sumL, h t e, ih hd']
        omega
  exact go l.terms hd

/-! ## The names of a form's atoms -/

theorem names_two {a b : Term} {y : String} :
    (y ∈ (Term.add a b).names ↔ y ∈ a.names ∨ y ∈ b.names) ∧
    (y ∈ (Term.sub a b).names ↔ y ∈ a.names ∨ y ∈ b.names) ∧
    (y ∈ (Term.mul a b).names ↔ y ∈ a.names ∨ y ∈ b.names) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Frames.mem_names_iff, Term.normAt, Term.formedReads, List.mem_append]
    constructor
    · rintro ⟨s, h | h, hs⟩
      · exact Or.inl ⟨s, h, hs⟩
      · exact Or.inr ⟨s, h, hs⟩
    · rintro (⟨s, h, hs⟩ | ⟨s, h, hs⟩)
      · exact ⟨s, Or.inl h, hs⟩
      · exact ⟨s, Or.inr h, hs⟩

theorem names_lit (b : Nat) (s : Bool) (z : Int) (y : String) : y ∉ (Term.lit b s z).names := by
  simp [Frames.mem_names_iff, Term.normAt, Term.formedReads]

theorem names_name {x y : String} : y ∈ (Term.name x).names ↔ y = x := by
  simp only [Frames.mem_names_iff, Term.normAt]
  constructor
  · rintro ⟨s, hs, hy⟩
    simp [Term.formedReads] at hs
    subst hs
    simpa [Term.root?, eq_comm] using hy
  · rintro rfl
    exact ⟨.name y, by simp [Term.formedReads], rfl⟩

theorem names_cmp {op : Cmp} {a b : Term} {y : String} :
    y ∈ (Rel.cmp op a b).names ↔ y ∈ a.names ∨ y ∈ b.names := by
  simp only [Rel.names, Term.names, Rel.reads, List.mem_eraseDups, List.filterMap_append, List.mem_append]

theorem names_truth1 {k : TruthRow} {a : Rel} {y : String} : y ∈ (Rel.truth1 k a).names ↔ y ∈ a.names := by
  simp only [Rel.names, Rel.reads]

theorem names_truth2 {k : TruthRow} {a b : Rel} {y : String} :
    y ∈ (Rel.truth2 k a b).names ↔ y ∈ a.names ∨ y ∈ b.names := by
  simp only [Rel.names, Rel.reads, List.mem_eraseDups, List.filterMap_append, List.mem_append]

theorem lin_two {σ : RelSetting} {a b : Term} {l : Lin} {g : Lin → Lin → Lin}
    (h : (match Term.lin σ a, Term.lin σ b with
      | some x, some y => some (g x y)
      | _, _ => none) = some l) :
    ∃ x y, Term.lin σ a = some x ∧ Term.lin σ b = some y ∧ l = g x y := by
  cases ha : Term.lin σ a with
  | none => rw [ha] at h; cases h
  | some x =>
    cases hb : Term.lin σ b with
    | none => rw [ha, hb] at h; cases h
    | some y =>
      rw [ha, hb] at h
      cases h
      exact ⟨x, y, rfl, rfl, rfl⟩

theorem lin_mul {σ : RelSetting} {a b : Term} {l : Lin} (h : Term.lin σ (.mul a b) = some l) :
    (∃ c x, a.foldConst σ = some c ∧ Term.lin σ b = some x ∧ l = Lin.scale c x) ∨
      ∃ c x, b.foldConst σ = some c ∧ Term.lin σ a = some x ∧ l = Lin.scale c x := by
  simp only [Term.lin] at h
  cases ha : a.foldConst σ with
  | some c =>
    rw [ha] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, hl⟩ := h
    exact Or.inl ⟨c, x, rfl, hx, hl.symm⟩
  | none =>
    cases hb : b.foldConst σ with
    | none => rw [ha, hb] at h; cases h
    | some c =>
      rw [ha, hb] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, hl⟩ := h
      exact Or.inr ⟨c, x, rfl, hx, hl.symm⟩

theorem atom_shape {t : Term} {l : Lin} (h : some ({ terms := [(t, 1)] } : Lin) = some l) :
    Distinct l.terms ∧ ∀ p ∈ l.terms, ∀ y ∈ p.1.names, y ∈ t.names := by
  cases h
  refine ⟨by simp [Distinct], fun p hp y hy => ?_⟩
  have e : p = (t, 1) := by simpa using hp
  rw [e] at hy
  exact hy

/-- The atoms of the form of a term are distinct, and each name one reads is
a name the term reads. -/
theorem lin_shape {σ : RelSetting} : ∀ (t : Term) (l : Lin), Term.lin σ t = some l →
    Distinct l.terms ∧ ∀ p ∈ l.terms, ∀ y ∈ p.1.names, y ∈ t.names
  | .lit .., l, h => by
    simp only [Term.lin] at h
    cases h
    exact ⟨List.nodup_nil, fun p hp => by cases hp⟩
  | .add a b, l, h => by
    simp only [Term.lin] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := lin_two (g := fun x y => x.plus y) h
    obtain ⟨dx, nx⟩ := lin_shape a x hx
    obtain ⟨dy, ny⟩ := lin_shape b y hy
    refine ⟨plus_distinct y dx, fun p hp z hz => names_two.1.2 ?_⟩
    rcases plus_atoms dx hp with hm | hm
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      exact Or.inl (nx q hq z (e ▸ hz))
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      exact Or.inr (ny q hq z (e ▸ hz))
  | .sub a b, l, h => by
    simp only [Term.lin] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := lin_two (g := fun x y => x.plus (Lin.scale (-1) y)) h
    obtain ⟨dx, nx⟩ := lin_shape a x hx
    obtain ⟨dy, ny⟩ := lin_shape b y hy
    refine ⟨plus_distinct _ dx, fun p hp z hz => names_two.2.1.2 ?_⟩
    rcases plus_atoms dx hp with hm | hm
    · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      exact Or.inl (nx q hq z (e ▸ hz))
    · obtain ⟨q', hq', e'⟩ := List.mem_map.1 hm
      obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hq')
      exact Or.inr (ny q hq z (by rw [e, e']; exact hz))
  | .mul a b, l, h => by
    rcases lin_mul h with ⟨c, x, _, hx, rfl⟩ | ⟨c, x, _, hx, rfl⟩
    · obtain ⟨dx, nx⟩ := lin_shape b x hx
      refine ⟨scale_distinct c dx, fun p hp z hz => names_two.2.2.2 (Or.inr ?_)⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hp)
      exact nx q hq z (e ▸ hz)
    · obtain ⟨dx, nx⟩ := lin_shape a x hx
      refine ⟨scale_distinct c dx, fun p hp z hz => names_two.2.2.2 (Or.inl ?_)⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hp)
      exact nx q hq z (e ▸ hz)
  | .name _, l, h => atom_shape (by simpa only [Term.lin] using h)
  | .entry _, l, h => atom_shape (by simpa only [Term.lin] using h)
  | .field .., l, h => atom_shape (by simpa only [Term.lin] using h)
  | .payload .., l, h => atom_shape (by simpa only [Term.lin] using h)
  | .deref _, l, h => atom_shape (by simpa only [Term.lin] using h)
  | .index .., l, h => atom_shape (by simpa only [Term.lin] using h)
  | .measure .., l, h => atom_shape (by simpa only [Term.lin] using h)
  | .row .., l, h => atom_shape (by simpa only [Term.lin] using h)

/-- How `Lin.toTerm` adds one atom. -/
def termStep (acc : Term) (p : Term × Int) : Term :=
  .add acc (if p.2 == 1 then p.1 else .mul (.lit 128 true p.2) p.1)

theorem toTerm_eq (l : Lin) : l.toTerm = l.terms.foldl termStep (.lit 128 true l.k) := rfl

/-- Each name a form's term reads is one an atom reads. -/
theorem toTerm_names {l : Lin} {y : String} (h : y ∈ l.toTerm.names) : ∃ p ∈ l.terms, y ∈ p.1.names := by
  have go : ∀ (L : List (Term × Int)) (acc : Term), y ∈ (L.foldl termStep acc).names →
      y ∈ acc.names ∨ ∃ p ∈ L, y ∈ p.1.names := by
    intro L
    induction L with
    | nil => intro acc h; exact Or.inl h
    | cons p L ih =>
      intro acc h
      rw [List.foldl_cons] at h
      rcases ih _ h with h | ⟨q, hq, hy⟩
      · rcases names_two.1.1 h with h | h
        · exact Or.inl h
        · right
          refine ⟨p, List.mem_cons_self, ?_⟩
          split at h
          · exact h
          · rcases names_two.2.2.1 h with h | h
            · exact absurd h (names_lit _ _ _ _)
            · exact h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hy⟩
  rcases go l.terms _ (toTerm_eq l ▸ h) with h | h
  · exact absurd h (names_lit _ _ _ _)
  · exact h

/-! ## The value of a form in a frame -/

section Frame

variable {σ : RelSetting}

/-- The integer a frame gives a term, 0 where it gives none. -/
def intOf (σ : RelSetting) (f : RelFrame σ) (t : Term) : Int := (evalInt σ f t).getD 0

/-- Every atom of a list is an integer in a frame. -/
def AllInt (σ : RelSetting) (f : RelFrame σ) (l : List (Term × Int)) : Prop :=
  ∀ p ∈ l, (evalInt σ f p.1).isSome = true

variable {f : RelFrame σ}

theorem intOf_eq {t : Term} {z : Int} (h : evalInt σ f t = some z) : intOf σ f t = z := by
  unfold intOf
  rw [h]
  rfl

theorem evalInt_add {a b : Term} {z : Int} :
    evalInt σ f (.add a b) = some z ↔ ∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ z = x + y := by
  simp only [evalInt, evalVal]
  cases (evalVal σ f a).bind Val.asInt <;> cases (evalVal σ f b).bind Val.asInt <;>
    simp [Val.asInt, eq_comm]

theorem evalInt_sub {a b : Term} {z : Int} :
    evalInt σ f (.sub a b) = some z ↔ ∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ z = x - y := by
  simp only [evalInt, evalVal]
  cases (evalVal σ f a).bind Val.asInt <;> cases (evalVal σ f b).bind Val.asInt <;>
    simp [Val.asInt, eq_comm]

theorem evalInt_mul {a b : Term} {z : Int} :
    evalInt σ f (.mul a b) = some z ↔ ∃ x y, evalInt σ f a = some x ∧ evalInt σ f b = some y ∧ z = x * y := by
  simp only [evalInt, evalVal]
  cases (evalVal σ f a).bind Val.asInt <;> cases (evalVal σ f b).bind Val.asInt <;>
    simp [Val.asInt, eq_comm]

theorem evalInt_lit (b : Nat) (s : Bool) (z : Int) : evalInt σ f (.lit b s z) = some z := rfl

theorem evalInt_scaled {t : Term} {c z : Int} :
    evalInt σ f (if c == 1 then t else .mul (.lit 128 true c) t) = some z ↔
      ∃ x, evalInt σ f t = some x ∧ z = c * x := by
  split
  · rename_i h
    have hc : c = 1 := by simpa using h
    subst hc
    simp [eq_comm]
  · rw [evalInt_mul]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      rw [evalInt_lit] at hx
      cases hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c, x, evalInt_lit _ _ _, hx, rfl⟩

theorem foldl_eval : ∀ (L : List (Term × Int)) (acc : Term) (w : Int),
    evalInt σ f (L.foldl termStep acc) = some w ↔
      ∃ z, evalInt σ f acc = some z ∧ AllInt σ f L ∧ w = z + sumL (intOf σ f) L
  | [], acc, w => by
    constructor
    · intro h
      exact ⟨w, h, fun _ hp => by (cases hp), by simp [sumL]⟩
    · rintro ⟨z, hz, _, hw⟩
      simp only [sumL, Int.add_zero] at hw
      rw [hw]
      exact hz
  | p :: L, acc, w => by
    rw [List.foldl_cons, foldl_eval L]
    constructor
    · rintro ⟨z, hz, hall, hw⟩
      obtain ⟨x, y, hx, hy, hxy⟩ := evalInt_add.1 hz
      obtain ⟨u, hu, hyu⟩ := evalInt_scaled.1 hy
      refine ⟨x, hx, fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.1 hq with e | hq
        · rw [e, hu]
          rfl
        · exact hall q hq
      · simp only [sumL, intOf_eq hu]
        omega
    · rintro ⟨z, hz, hall, hw⟩
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hall p List.mem_cons_self)
      refine ⟨z + p.2 * u, evalInt_add.2 ⟨z, p.2 * u, hz, evalInt_scaled.2 ⟨u, hu, rfl⟩, rfl⟩,
        fun q hq => hall q (List.mem_cons_of_mem _ hq), ?_⟩
      simp only [sumL, intOf_eq hu] at hw
      omega

/-- A form's term is an integer exactly where its atoms are, and is then the
form's value. -/
theorem toTerm_eval (l : Lin) (w : Int) :
    evalInt σ f l.toTerm = some w ↔ AllInt σ f l.terms ∧ w = linVal (intOf σ f) l := by
  rw [toTerm_eq, foldl_eval]
  constructor
  · rintro ⟨z, hz, h, hw⟩
    rw [evalInt_lit] at hz
    cases hz
    exact ⟨h, hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨l.k, evalInt_lit _ _ _, h, hw⟩

theorem evalRel_le {t : Term} {b : Nat} {s : Bool} {c : Int} :
    evalRel σ f (.cmp .le t (.lit b s c)) = some true ↔ ∃ z, evalInt σ f t = some z ∧ z ≤ c := by
  simp only [evalRel, evalVal, evalInt]
  cases evalVal σ f t with
  | none => simp
  | some v => cases v <;> simp [Cmp.eval, Val.asInt]

/-- `F <= c` holds exactly where each atom of `F` is an integer and its value
is at most `c`. -/
theorem holds_le {l : Lin} {b : Nat} {s : Bool} {c : Int} :
    evalRel σ f (.cmp .le l.toTerm (.lit b s c)) = some true ↔
      AllInt σ f l.terms ∧ linVal (intOf σ f) l ≤ c := by
  rw [evalRel_le]
  constructor
  · rintro ⟨z, hz, hc⟩
    obtain ⟨h, e⟩ := (toTerm_eval l z).1 hz
    exact ⟨h, e ▸ hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨_, (toTerm_eval l _).2 ⟨h, rfl⟩, hc⟩

theorem atom_sound {t : Term} {l : Lin} {z : Int} (h : some ({ terms := [(t, 1)] } : Lin) = some l)
    (hz : evalInt σ f t = some z) : AllInt σ f l.terms ∧ linVal (intOf σ f) l = z := by
  cases h
  refine ⟨fun p hp => ?_, by simp [linVal, sumL, intOf_eq hz]⟩
  have e : p = (t, 1) := by simpa using hp
  rw [e, hz]
  rfl

theorem allInt_plus {a b : Lin} (hd : Distinct a.terms) (ha : AllInt σ f a.terms) (hb : AllInt σ f b.terms) :
    AllInt σ f (a.plus b).terms := by
  intro p hp
  rcases plus_atoms hd hp with hm | hm
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ ha q hq
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ hb q hq

theorem allInt_scale {c : Int} {a : Lin} (ha : AllInt σ f a.terms) : AllInt σ f (Lin.scale c a).terms := by
  intro p hp
  obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hp)
  exact e ▸ ha q hq

/-- The form of a term has the term's value in a frame that reads the named
consts as they fold. -/
theorem lin_sound (hr : ConstantsRead σ f) : ∀ (t : Term) (l : Lin) (z : Int), Term.lin σ t = some l →
    evalInt σ f t = some z → AllInt σ f l.terms ∧ linVal (intOf σ f) l = z
  | .lit _ _ k, l, z, h, hz => by
    simp only [Term.lin] at h
    cases h
    rw [evalInt_lit] at hz
    cases hz
    exact ⟨fun p hp => by (cases hp), by simp [linVal, sumL]⟩
  | .add a b, l, z, h, hz => by
    simp only [Term.lin] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := lin_two (g := fun x y => x.plus y) h
    obtain ⟨u, w, hu, hw, rfl⟩ := evalInt_add.1 hz
    obtain ⟨a1, v1⟩ := lin_sound hr a x u hx hu
    obtain ⟨a2, v2⟩ := lin_sound hr b y w hy hw
    have dx := (lin_shape a x hx).1
    exact ⟨allInt_plus dx a1 a2, by rw [plus_val y dx, v1, v2]⟩
  | .sub a b, l, z, h, hz => by
    simp only [Term.lin] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := lin_two (g := fun x y => x.plus (Lin.scale (-1) y)) h
    obtain ⟨u, w, hu, hw, rfl⟩ := evalInt_sub.1 hz
    obtain ⟨a1, v1⟩ := lin_sound hr a x u hx hu
    obtain ⟨a2, v2⟩ := lin_sound hr b y w hy hw
    have dx := (lin_shape a x hx).1
    exact ⟨allInt_plus dx a1 (allInt_scale a2), by rw [plus_val _ dx, scale_val, v1, v2]; omega⟩
  | .mul a b, l, z, h, hz => by
    obtain ⟨u, w, hu, hw, rfl⟩ := evalInt_mul.1 hz
    rcases lin_mul h with ⟨c, x, hc, hx, rfl⟩ | ⟨c, x, hc, hx, rfl⟩
    · obtain ⟨a2, v2⟩ := lin_sound hr b x w hx hw
      have hcu : c = u := by
        have h1 := rel_foldConst_eval hr.2 hr.1 a c hc
        rw [hu] at h1
        cases h1
        rfl
      exact ⟨allInt_scale a2, by rw [scale_val, v2, hcu]⟩
    · obtain ⟨a1, v1⟩ := lin_sound hr a x u hx hu
      have hcw : c = w := by
        have h1 := rel_foldConst_eval hr.2 hr.1 b c hc
        rw [hw] at h1
        cases h1
        rfl
      exact ⟨allInt_scale a1, by rw [scale_val, v1, hcw, Int.mul_comm]⟩
  | .name _, l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .entry _, l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .field .., l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .payload .., l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .deref _, l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .index .., l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .measure .., l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz
  | .row .., l, z, h, hz => atom_sound (by simpa only [Term.lin] using h) hz

/-- No atom of a list is an integer in a frame. -/
def NoInt (σ : RelSetting) (f : RelFrame σ) (l : List (Term × Int)) : Prop :=
  ∀ p ∈ l, evalInt σ f p.1 = none

theorem atom_other {t : Term} {l : Lin} {w : Owned} (h : some ({ terms := [(t, 1)] } : Lin) = some l)
    (hw : evalVal σ f t = some (.other w)) : NoInt σ f l.terms := by
  cases h
  intro p hp
  have e : p = (t, 1) := by simpa using hp
  rw [e]
  show (evalVal σ f t).bind Val.asInt = none
  rw [hw]
  rfl

/-- A term whose value is no integer is an atom of its form. -/
theorem lin_other {t : Term} {l : Lin} {w : Owned} (h : Term.lin σ t = some l)
    (hw : evalVal σ f t = some (.other w)) : NoInt σ f l.terms := by
  cases t with
  | lit b s z => cases hw
  | add a b =>
    simp only [evalVal] at hw
    split at hw <;> cases hw
  | sub a b =>
    simp only [evalVal] at hw
    split at hw <;> cases hw
  | mul a b =>
    simp only [evalVal] at hw
    split at hw <;> cases hw
  | _ => exact atom_other (by simpa only [Term.lin] using h) hw

theorem noInt_plus {a b : Lin} (hd : Distinct a.terms) (ha : NoInt σ f a.terms) (hb : NoInt σ f b.terms) :
    NoInt σ f (a.plus b).terms := by
  intro p hp
  rcases plus_atoms hd hp with hm | hm
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ ha q hq
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact e ▸ hb q hq

theorem noInt_scale {c : Int} {a : Lin} (ha : NoInt σ f a.terms) : NoInt σ f (Lin.scale c a).terms := by
  intro p hp
  obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hp)
  exact e ▸ ha q hq

/-- Each form of a comparison has distinct atoms, which read only names the
comparison reads. -/
theorem cmpBounds_shape {op : Cmp} {a b : Term} {l : Lin} (h : l ∈ op.asBounds σ a b) :
    Distinct l.terms ∧ ∀ p ∈ l.terms, ∀ y ∈ p.1.names, y ∈ a.names ∨ y ∈ b.names := by
  simp only [Cmp.asBounds] at h
  cases ha : Term.lin σ a with
  | none => rw [ha] at h; cases h
  | some x =>
    cases hb : Term.lin σ b with
    | none => rw [ha, hb] at h; cases h
    | some y =>
      rw [ha, hb] at h
      obtain ⟨dx, nx⟩ := lin_shape a x ha
      obtain ⟨dy, ny⟩ := lin_shape b y hb
      have dd : Distinct (x.plus (Lin.scale (-1) y)).terms := plus_distinct _ dx
      have nd : ∀ p ∈ (x.plus (Lin.scale (-1) y)).terms, ∀ z ∈ p.1.names, z ∈ a.names ∨ z ∈ b.names := by
        intro p hp z hz
        rcases plus_atoms dx hp with hm | hm
        · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
          exact Or.inl (nx q hq z (e ▸ hz))
        · obtain ⟨q', hq', e'⟩ := List.mem_map.1 hm
          obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hq')
          exact Or.inr (ny q hq z (by rw [e, e']; exact hz))
      have ds := scale_distinct (-1) dd
      have ns : ∀ p ∈ (Lin.scale (-1) (x.plus (Lin.scale (-1) y))).terms, ∀ z ∈ p.1.names,
          z ∈ a.names ∨ z ∈ b.names := by
        intro p hp z hz
        obtain ⟨q, hq, e⟩ := List.mem_map.1 (scale_atoms hp)
        exact nd q hq z (e ▸ hz)
      cases op with
      | ne => cases h
      | eq =>
        rcases List.mem_cons.1 h with e | h
        · rw [e]; exact ⟨dd, nd⟩
        · rw [List.mem_singleton.1 h]; exact ⟨ds, ns⟩
      | lt => rw [List.mem_singleton.1 h]; exact ⟨dd, nd⟩
      | le => rw [List.mem_singleton.1 h]; exact ⟨dd, nd⟩
      | gt => rw [List.mem_singleton.1 h]; exact ⟨ds, ns⟩
      | ge => rw [List.mem_singleton.1 h]; exact ⟨ds, ns⟩

/-- The opposite of a false comparison is true. -/
theorem opposite_true {g : RelFrame σ} {op : Cmp} {a b : Term} (ht : evalRel σ g (.cmp op a b) = some false) :
    evalRel σ g (.cmp op.opposite a b) = some true := by
  simp only [evalRel] at ht ⊢
  cases ha : evalVal σ g a with
  | none => rw [ha] at ht; cases ht
  | some x =>
    cases hb : evalVal σ g b with
    | none =>
      rw [ha, hb] at ht
      cases x <;> cases ht
    | some y =>
      rw [ha, hb] at ht
      cases x with
      | int u =>
        cases y with
        | other w => cases ht
        | int w =>
          have h : op.eval u w = false := Option.some.inj ht
          show some (op.opposite.eval u w) = some true
          refine congrArg some ?_
          cases op <;> simp only [Cmp.eval, Cmp.opposite, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq,
            Decidable.not_not] at h ⊢ <;> omega
      | other u =>
        cases y with
        | int w => cases ht
        | other w =>
          cases op with
          | eq =>
            have h : u.valueEq w = false := Option.some.inj ht
            show some (!u.valueEq w) = some true
            rw [h]
            rfl
          | ne =>
            have h : (!u.valueEq w) = false := Option.some.inj ht
            show some (u.valueEq w) = some true
            cases hv : u.valueEq w with
            | true => rfl
            | false => rw [hv] at h; cases h
          | _ => cases ht

/-- Each form of what a relation states, or of what it denies, is a form of
a comparison over names the relation reads, which follows no reference where
the relation follows none and is true wherever the relation is true, or
false. -/
theorem boundsWhere_from : ∀ (r : Rel) (holds : Bool) (l : Lin), l ∈ r.boundsWhere σ holds →
    ∃ op a b, l ∈ Cmp.asBounds σ op a b ∧ (∀ y, y ∈ a.names ∨ y ∈ b.names → y ∈ r.names) ∧
      (r.stable = true → a.stable = true ∧ b.stable = true) ∧
      ∀ g : RelFrame σ, evalRel σ g r = some holds → evalRel σ g (.cmp op a b) = some true
  | .cmp op a b, true, l, h => ⟨op, a, b, h, fun _ hy => names_cmp.2 hy,
      fun hs => Bool.and_eq_true_iff.1 hs, fun _ ht => ht⟩
  | .cmp op a b, false, l, h => ⟨op.opposite, a, b, h, fun _ hy => names_cmp.2 hy,
      fun hs => Bool.and_eq_true_iff.1 hs, fun _ ht => opposite_true ht⟩
  | .truth1 .bnot a, holds, l, h => by
    obtain ⟨op, x, y, hl, hn, hs, ht⟩ := boundsWhere_from a (!holds) l (by cases holds <;> exact h)
    refine ⟨op, x, y, hl, fun z hz => names_truth1.2 (hn z hz), hs, fun g hr => ht g ?_⟩
    simp only [evalRel] at hr
    cases ha : evalRel σ g a with
    | none => rw [ha] at hr; cases hr
    | some u =>
      rw [ha] at hr
      have hu : (!u) = holds := Option.some.inj hr
      rw [← hu, Bool.not_not]
  | .truth2 .band a b, true, l, h => by
    have hab : ∀ g : RelFrame σ, evalRel σ g (.truth2 .band a b) = some true →
        evalRel σ g a = some true ∧ evalRel σ g b = some true := by
      intro g hr
      simp only [evalRel] at hr
      cases ha : evalRel σ g a with
      | none => rw [ha] at hr; cases hr
      | some u =>
        cases hb : evalRel σ g b with
        | none => rw [ha, hb] at hr; cases hr
        | some w =>
          rw [ha, hb] at hr
          have huw : (u && w) = true := Option.some.inj hr
          obtain ⟨hu, hw⟩ := Bool.and_eq_true_iff.1 huw
          exact ⟨by rw [hu], by rw [hw]⟩
    rcases List.mem_append.1 (show l ∈ a.boundsWhere σ true ++ b.boundsWhere σ true from h) with h | h
    · obtain ⟨op, x, y, hl, hn, hs, ht⟩ := boundsWhere_from a true l h
      exact ⟨op, x, y, hl, fun z hz => names_truth2.2 (Or.inl (hn z hz)),
        fun h2 => hs (Bool.and_eq_true_iff.1 h2).1, fun g hr => ht g (hab g hr).1⟩
    · obtain ⟨op, x, y, hl, hn, hs, ht⟩ := boundsWhere_from b true l h
      exact ⟨op, x, y, hl, fun z hz => names_truth2.2 (Or.inr (hn z hz)),
        fun h2 => hs (Bool.and_eq_true_iff.1 h2).2, fun g hr => ht g (hab g hr).2⟩
  | .truth2 .bor a b, false, l, h => by
    have hab : ∀ g : RelFrame σ, evalRel σ g (.truth2 .bor a b) = some false →
        evalRel σ g a = some false ∧ evalRel σ g b = some false := by
      intro g hr
      simp only [evalRel] at hr
      cases ha : evalRel σ g a with
      | none => rw [ha] at hr; cases hr
      | some u =>
        cases hb : evalRel σ g b with
        | none => rw [ha, hb] at hr; cases hr
        | some w =>
          rw [ha, hb] at hr
          have huw : (u || w) = false := Option.some.inj hr
          obtain ⟨hu, hw⟩ := Bool.or_eq_false_iff.1 huw
          exact ⟨by rw [hu], by rw [hw]⟩
    rcases List.mem_append.1 (show l ∈ a.boundsWhere σ false ++ b.boundsWhere σ false from h) with h | h
    · obtain ⟨op, x, y, hl, hn, hs, ht⟩ := boundsWhere_from a false l h
      exact ⟨op, x, y, hl, fun z hz => names_truth2.2 (Or.inl (hn z hz)),
        fun h2 => hs (Bool.and_eq_true_iff.1 h2).1, fun g hr => ht g (hab g hr).1⟩
    · obtain ⟨op, x, y, hl, hn, hs, ht⟩ := boundsWhere_from b false l h
      exact ⟨op, x, y, hl, fun z hz => names_truth2.2 (Or.inr (hn z hz)),
        fun h2 => hs (Bool.and_eq_true_iff.1 h2).2, fun g hr => ht g (hab g hr).2⟩
  | .truth2 .band _ _, false, l, h | .truth2 .bor _ _, true, l, h =>
    absurd (show l ∈ ([] : List Lin) from h) List.not_mem_nil
  | .truth2 .bxor _ _, holds, l, h | .truth2 .bnot _ _, holds, l, h | .truth1 .band _, holds, l, h
  | .truth1 .bor _, holds, l, h | .truth1 .bxor _, holds, l, h | .defined _ _ _, holds, l, h
  | .isV _ _ _, holds, l, h | .unchanged _, holds, l, h | .paired _ _, holds, l, h | .bare _, holds, l, h => by
    have h' : l ∈ ([] : List Lin) := by cases holds <;> exact h
    exact absurd h' List.not_mem_nil

/-- Each form of a relation has distinct atoms, which read only names the
relation reads. -/
theorem asBounds_shape {r : Rel} {l : Lin} (h : l ∈ r.asBounds σ) :
    Distinct l.terms ∧ ∀ p ∈ l.terms, ∀ y ∈ p.1.names, y ∈ r.names := by
  obtain ⟨op, a, b, hl, hn, _, _⟩ := boundsWhere_from r true l h
  obtain ⟨h1, h2⟩ := cmpBounds_shape hl
  exact ⟨h1, fun p hp y hy => hn y (h2 p hp y hy)⟩

/-- A comparison true in a frame that reads the named consts as they fold
bounds each of its forms by 0, or compares values that are no integers. -/
theorem cmpBounds_sound (hr : ConstantsRead σ f) {op : Cmp} {a b : Term} {l : Lin} (h : l ∈ op.asBounds σ a b)
    (ht : evalRel σ f (.cmp op a b) = some true) :
    (AllInt σ f l.terms ∧ linVal (intOf σ f) l ≤ 0) ∨ NoInt σ f l.terms := by
  simp only [Cmp.asBounds] at h
  cases ha : Term.lin σ a with
  | none => rw [ha] at h; cases h
  | some x =>
    cases hb : Term.lin σ b with
    | none => rw [ha, hb] at h; cases h
    | some y =>
      rw [ha, hb] at h
      have dx := (lin_shape a x ha).1
      simp only [evalRel] at ht
      cases hva : evalVal σ f a with
      | none => rw [hva] at ht; cases ht
      | some va =>
        cases hvb : evalVal σ f b with
        | none =>
          rw [hva, hvb] at ht
          cases va <;> cases ht
        | some vb =>
          rw [hva, hvb] at ht
          cases va with
          | int u =>
            cases vb with
            | other w => cases ht
            | int w =>
              have hu : evalInt σ f a = some u := by show (evalVal σ f a).bind _ = _; rw [hva]; rfl
              have hw : evalInt σ f b = some w := by show (evalVal σ f b).bind _ = _; rw [hvb]; rfl
              obtain ⟨a1, v1⟩ := lin_sound hr a x u ha hu
              obtain ⟨a2, v2⟩ := lin_sound hr b y w hb hw
              have ad := allInt_plus dx a1 (allInt_scale (c := -1) a2)
              have vd : linVal (intOf σ f) (x.plus (Lin.scale (-1) y)) = u + -1 * w := by
                rw [plus_val _ dx, scale_val, v1, v2]
              have as := allInt_scale (c := -1) ad
              have vs : linVal (intOf σ f) (Lin.scale (-1) (x.plus (Lin.scale (-1) y))) = -1 * (u + -1 * w) := by
                rw [scale_val, vd]
              have hop : op.eval u w = true := by simpa using ht
              left
              cases op with
              | ne => cases h
              | eq =>
                have e : u = w := by simpa [Cmp.eval] using hop
                rcases List.mem_cons.1 h with e' | h
                · rw [e']; exact ⟨ad, by rw [vd]; omega⟩
                · rw [List.mem_singleton.1 h]; exact ⟨as, by rw [vs]; omega⟩
              | le =>
                have e : u ≤ w := by simpa [Cmp.eval] using hop
                rw [List.mem_singleton.1 h]; exact ⟨ad, by rw [vd]; omega⟩
              | lt =>
                have e : u < w := by simpa [Cmp.eval] using hop
                rw [List.mem_singleton.1 h]
                refine ⟨ad, ?_⟩
                unfold linVal at vd ⊢
                dsimp only
                omega
              | ge =>
                have e : w ≤ u := by simpa [Cmp.eval] using hop
                rw [List.mem_singleton.1 h]; exact ⟨as, by rw [vs]; omega⟩
              | gt =>
                have e : w < u := by simpa [Cmp.eval] using hop
                rw [List.mem_singleton.1 h]
                refine ⟨as, ?_⟩
                unfold linVal at vs ⊢
                dsimp only
                omega
          | other u =>
            cases vb with
            | int w => cases ht
            | other w =>
              right
              have n1 := lin_other ha hva
              have n2 := lin_other hb hvb
              have nd := noInt_plus dx n1 (noInt_scale (c := -1) n2)
              have ns := noInt_scale (c := -1) nd
              cases op with
              | ne => cases h
              | eq =>
                rcases List.mem_cons.1 h with e | h
                · rw [e]; exact nd
                · rw [List.mem_singleton.1 h]; exact ns
              | lt => rw [List.mem_singleton.1 h]; exact nd
              | le => rw [List.mem_singleton.1 h]; exact nd
              | gt => rw [List.mem_singleton.1 h]; exact ns
              | ge => rw [List.mem_singleton.1 h]; exact ns

/-- A relation true in a frame that reads the named consts as they fold
bounds each of its forms by 0, or the comparison the form is of compares
values that are no integers. -/
theorem asBounds_sound (hr : ConstantsRead σ f) {r : Rel} {l : Lin} (h : l ∈ r.asBounds σ)
    (ht : evalRel σ f r = some true) :
    (AllInt σ f l.terms ∧ linVal (intOf σ f) l ≤ 0) ∨ NoInt σ f l.terms := by
  obtain ⟨op, a, b, hl, _, _, hc⟩ := boundsWhere_from r true l h
  exact cmpBounds_sound hr hl (hc f ht)

end Frame

end Bounds
end StateProof
end Kernel
