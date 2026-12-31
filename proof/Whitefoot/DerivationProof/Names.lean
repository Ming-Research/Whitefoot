module

public import Whitefoot.DerivationProof.Elaborate

/-!
# The naming of a problem's combinations loses no model

The second part of the proof of `DerElaborationSound`: a valuation that makes
the problem steps 1 and 2 completed true extends, on the truth values the
naming introduces, to one that makes the problem with its combinations named
true (`name_ext`). A named value takes 0 where its combination holds and 1
where it does not, and an exclusive or's parity value the half of what its
three truth values leave, so each keeps the invariant `OK`: every named
value says whether its combination holds, every definition has a case that
holds, and every parity holds.

The second half shows that every disjunction named stays opened by its
members (`AnyDef`), and that the last relation of a conjunction is named after
the others (`conj_snoc`), which the proof of `DerBasisWithinDerivation` reads.
-/

@[expose] public section


namespace Kernel.Der.NamesProof

open Elaborate

/-! ## Literals about truth values -/

/-- The value of a truth value: 0 for `True` or 1 for `False`. -/
abbrev TV (J : Interp) (a : Atom) : Prop := J.val a = 0 ∨ J.val a = 1

/-- Every atom of the literal is below `n`. -/
abbrev Low (n : Nat) (l : Lit) : Prop := ∀ a ∈ l.atoms, a < n

theorem Low.mono {n m : Nat} {l : Lit} (h : Low n l) (hm : n ≤ m) : Low m l :=
  fun a ha => Nat.lt_of_lt_of_le (h a ha) hm

theorem truthLit_true (J : Interp) (a : Atom) : (truthLit a true).holds J ↔ J.val a = 0 := by
  show (Affine.var a - Affine.ofConst 0).eval J.val = 0 ↔ _
  rw [eval_var_sub_const]
  omega

theorem truthLit_false (J : Interp) (a : Atom) : (truthLit a false).holds J ↔ J.val a = 1 := by
  show (Affine.var a - Affine.ofConst 1).eval J.val = 0 ↔ _
  rw [eval_var_sub_const]
  omega

theorem truthLit_holds (J : Interp) (a : Atom) (b : Bool) :
    (truthLit a b).holds J ↔ J.val a = (if b = true then 0 else 1) := by
  cases b
  · exact truthLit_false J a
  · exact truthLit_true J a

theorem truthLit_low {n : Nat} {a : Atom} (b : Bool) (h : a < n) : Low n (truthLit a b) :=
  ap_sub (P := (· < n)) (ap_var h) (ap_ofConst _)

theorem testedIn_shape {truth : Atom → Bool} {e : Affine} {a : Atom} {b : Bool}
    (h : testedIn truth e = some (a, b)) :
    truth a = true ∧ ∃ c : Int, (c = 1 ∨ c = -1) ∧ e = ⟨if b = true then 0 else -c, [(a, c)]⟩ := by
  obtain ⟨k, l⟩ := e
  rcases l with _ | ⟨⟨x, c⟩, _ | ⟨y, l⟩⟩
  · simp [testedIn] at h
  · simp only [testedIn] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
      have h3 : c = 1 ∨ c = -1 := by simpa using h2
      split at h
      · rename_i hk
        cases h
        have hk' : k = 0 := by simpa using hk
        exact ⟨h1, c, h3, by rw [hk']; rfl⟩
      · split at h
        · rename_i hk
          cases h
          have hk' : k = -c := by simpa using hk
          exact ⟨h1, c, h3, by rw [hk']; rfl⟩
        · cases h
    · cases h
  · simp [testedIn] at h

theorem testedIn_mem {truth : Atom → Bool} {e : Affine} {a : Atom} {b : Bool}
    (h : testedIn truth e = some (a, b)) : a ∈ e.atoms := by
  obtain ⟨_, c, _, rfl⟩ := testedIn_shape h
  exact List.mem_cons_self

theorem testedIn_eval {truth : Atom → Bool} {e : Affine} {a : Atom} {b : Bool}
    (h : testedIn truth e = some (a, b)) (J : Interp) :
    e.eval J.val = 0 ↔ J.val a = (if b = true then 0 else 1) := by
  obtain ⟨_, c, hc, rfl⟩ := testedIn_shape h
  show (if b = true then 0 else -c) + c * J.val a = 0 ↔ _
  rcases hc with rfl | rfl <;> cases b <;> simp <;> omega

theorem pairedIn_shape {truth : Atom → Bool} {e : Affine} {a b : Atom} {s : Bool}
    (h : pairedIn truth e = some (a, b, s)) :
    truth a = true ∧ truth b = true ∧ ∃ c : Int, (c = 1 ∨ c = -1) ∧
      e = ⟨if s = true then 0 else -c, [(a, c), (b, if s = true then -c else c)]⟩ := by
  obtain ⟨k, l⟩ := e
  rcases l with _ | ⟨⟨x, c⟩, _ | ⟨⟨y, d⟩, _ | ⟨z, l⟩⟩⟩
  · simp [pairedIn] at h
  · simp [pairedIn] at h
  · simp only [pairedIn] at h
    split at h
    · rename_i hc
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
      have h4 : c = 1 ∨ c = -1 := by simpa using h3
      split at h
      · rename_i hk
        cases h
        have hk' : k = 0 ∧ d = -c := by simpa using hk
        exact ⟨h1, h2, c, h4, by simp [hk'.1, hk'.2]⟩
      · split at h
        · rename_i hk
          cases h
          have hk' : k = -c ∧ d = c := by simpa using hk
          exact ⟨h1, h2, c, h4, by simp [hk'.1, hk'.2]⟩
        · cases h
    · cases h
  · simp [pairedIn] at h

theorem pairedIn_mem {truth : Atom → Bool} {e : Affine} {a b : Atom} {s : Bool}
    (h : pairedIn truth e = some (a, b, s)) : a ∈ e.atoms ∧ b ∈ e.atoms := by
  obtain ⟨_, _, c, _, rfl⟩ := pairedIn_shape h
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem alike_holds (J : Interp) (a b : Atom) (s : Bool) :
    (alike a b s).holds J ↔ (if s = true then J.val a = J.val b else J.val a + J.val b = 1) := by
  cases s
  · show (Affine.var a + Affine.var b - 1).eval J.val = 0 ↔ J.val a + J.val b = 1
    simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add, Affine.eval_sub,
      Affine.eval_var, Affine.eval_ofConst]
    omega
  · show (Affine.var a - Affine.var b).eval J.val = 0 ↔ J.val a = J.val b
    rw [eval_var_sub_var]
    omega

theorem alike_low {n : Nat} {a b : Atom} (s : Bool) (ha : a < n) (hb : b < n) : Low n (alike a b s) := by
  cases s
  · exact ap_sub (P := (· < n)) (ap_addA (ap_var ha) (ap_var hb)) ap_one
  · exact ap_sub (P := (· < n)) (ap_var ha) (ap_var hb)

theorem alike_not {J : Interp} {a b : Atom} (ha : TV J a) (hb : TV J b) (s : Bool) :
    (alike a b (!s)).holds J ↔ ¬ (alike a b s).holds J := by
  rw [alike_holds, alike_holds]
  have key : ∀ x y : Int, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) →
      ((if (!s) = true then x = y else x + y = 1) ↔ ¬ (if s = true then x = y else x + y = 1)) := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> cases s <;> first | decide | simp_all
  exact key _ _ ha hb

theorem pairedIn_eval {truth : Atom → Bool} {e : Affine} {a b : Atom} {s : Bool}
    (h : pairedIn truth e = some (a, b, s)) (J : Interp) :
    e.eval J.val = 0 ↔ (alike a b s).holds J := by
  rw [alike_holds]
  obtain ⟨_, _, c, hc, rfl⟩ := pairedIn_shape h
  cases s
  · show -c + c * J.val a + c * J.val b = 0 ↔ J.val a + J.val b = 1
    rcases hc with rfl | rfl <;> omega
  · show 0 + c * J.val a + -c * J.val b = 0 ↔ J.val a = J.val b
    rcases hc with rfl | rfl <;> omega

/-- Reading that a truth value is not one variant as that it is the other, and
that two are not alike as that they differ, keeps the literal's truth. -/
theorem asTruth_holds {truth : Atom → Bool} {J : Interp} (hT : ∀ a, truth a = true → TV J a) (l : Lit) :
    (asTruth truth l).holds J ↔ l.holds J := by
  cases l with
  | ne e =>
    show Lit.holds J (match testedIn truth e with
      | some (a, b) => truthLit a (!b)
      | none => match pairedIn truth e with
        | some (a, b, same) => alike a b (!same)
        | none => .ne e) ↔ ¬ e.eval J.val = 0
    cases h : testedIn truth e with
    | none =>
      cases h1 : pairedIn truth e with
      | none => exact Iff.rfl
      | some abs =>
        obtain ⟨a, b, s⟩ := abs
        obtain ⟨ha, hb, _⟩ := pairedIn_shape h1
        show (alike a b (!s)).holds J ↔ _
        exact (alike_not (hT a ha) (hT b hb) s).trans (not_congr (pairedIn_eval h1 J).symm)
    | some ab =>
      obtain ⟨a, b⟩ := ab
      show (truthLit a (!b)).holds J ↔ _
      rw [truthLit_holds, testedIn_eval h J]
      rcases hT a (testedIn_shape h).1 with h1 | h1 <;> rw [h1] <;> cases b <;> simp
  | _ => exact Iff.rfl

theorem asTruth_low {truth : Atom → Bool} {n : Nat} {l : Lit} (h : Low n l) :
    Low n (asTruth truth l) := by
  cases l with
  | ne e =>
    show Low n (match testedIn truth e with
      | some (a, b) => truthLit a (!b)
      | none => match pairedIn truth e with
        | some (a, b, same) => alike a b (!same)
        | none => .ne e)
    cases h1 : testedIn truth e with
    | none =>
      cases h2 : pairedIn truth e with
      | none => exact h
      | some abs =>
        obtain ⟨a, b, s⟩ := abs
        exact alike_low (!s) (h a (pairedIn_mem h2).1) (h b (pairedIn_mem h2).2)
    | some ab =>
      obtain ⟨a, b⟩ := ab
      exact truthLit_low (!b) (h a (testedIn_mem h1))
  | _ => exact h

theorem sides_cover {J : Interp} {l : Lit} (h : l.holds J) : ∃ w ∈ sides l, ∀ m ∈ w, m.holds J := by
  cases l with
  | ne e =>
    have hne : e.eval J.val ≠ 0 := h
    by_cases hneg : e.eval J.val < 0
    · refine ⟨[Lit.le (e + 1)], List.mem_cons_self, fun m hm => ?_⟩
      rw [List.mem_singleton] at hm
      subst hm
      show (e + 1).eval J.val ≤ 0
      simp only [Affine.add_def, Affine.one_def, Affine.eval_add, Affine.eval_ofConst]
      omega
    · refine ⟨[Lit.le (1 - e)], List.mem_cons_of_mem _ List.mem_cons_self, fun m hm => ?_⟩
      rw [List.mem_singleton] at hm
      subst hm
      show (1 - e).eval J.val ≤ 0
      simp only [Affine.sub_def, Affine.one_def, Affine.eval_sub, Affine.eval_ofConst]
      omega
  | _ =>
    refine ⟨_, List.mem_singleton.2 rfl, fun m hm => ?_⟩
    rw [List.mem_singleton] at hm
    subst hm
    exact h

theorem sides_low {n : Nat} {l : Lit} (h : Low n l) : ∀ w ∈ sides l, LB n w := by
  intro w hw m hm
  cases l with
  | ne e =>
    rcases List.mem_cons.1 hw with rfl | hw
    · rw [List.mem_singleton] at hm
      subst hm
      exact ap_addA (P := (· < n)) h ap_one
    · rw [List.mem_singleton] at hw
      subst hw
      rw [List.mem_singleton] at hm
      subst hm
      exact ap_sub (P := (· < n)) ap_one h
  | _ =>
    have h1 := List.mem_singleton.1 hw
    subst h1
    rw [List.mem_singleton] at hm
    subst hm
    exact h

/-! ## The invariant of the naming -/

/-- What a combination says of a valuation. -/
def combHolds (J : Interp) : Comb → Prop
  | .any ms => ∃ m ∈ ms, m.holds J
  | .odd a b => ¬ (J.val a = 0 ↔ J.val b = 0)
  | .alone l => l.holds J

def combLow (n : Nat) : Comb → Prop
  | .any ms => LB n ms
  | .odd a b => a < n ∧ b < n
  | .alone l => Low n l

/-- A named value is below `n`, as its combination's atoms are, and says
whether the combination holds. -/
abbrev KeyOK (n : Nat) (J : Interp) (k : Comb × Atom) : Prop :=
  k.2 < n ∧ combLow n k.1 ∧ ((J.val k.2 = 0 ∧ combHolds J k.1) ∨ (J.val k.2 = 1 ∧ ¬ combHolds J k.1))

/-- Some case of the list holds. -/
abbrev Has (J : Interp) (cs : List (List Lit)) : Prop := ∃ c ∈ cs, ∀ l ∈ c, l.holds J

/-- The naming so far, begun below `n0` at `I`, is true at `J`. -/
structure OK (I : Interp) (n0 : Nat) (n : Names) (J : Interp) : Prop where
  base : Agree n0 I J
  le : n0 ≤ n.next
  keys : ∀ k ∈ n.keys, KeyOK n.next J k
  defs : ∀ d ∈ n.defs, (∀ cs ∈ d.cases, LB n.next cs) ∧ Has J d.cases
  lits : ∀ l ∈ n.lits, Low n.next l ∧ l.holds J

theorem combHolds_agree {n : Nat} {J J' : Interp} (hA : Agree n J J') {k : Comb} (h : combLow n k) :
    combHolds J' k ↔ combHolds J k := by
  cases k with
  | any ms =>
    exact ⟨fun ⟨m, hm, hh⟩ => ⟨m, hm, (holds_agree hA (h m hm)).1 hh⟩,
      fun ⟨m, hm, hh⟩ => ⟨m, hm, (holds_agree hA (h m hm)).2 hh⟩⟩
  | odd a b =>
    show ¬ (J'.val a = 0 ↔ J'.val b = 0) ↔ ¬ (J.val a = 0 ↔ J.val b = 0)
    rw [hA.val a h.1, hA.val b h.2]
  | alone l => exact holds_agree hA h

theorem combLow.mono {n m : Nat} {k : Comb} (h : combLow n k) (hm : n ≤ m) : combLow m k := by
  cases k with
  | any ms => exact LB.mono h hm
  | odd a b => exact ⟨Nat.lt_of_lt_of_le h.1 hm, Nat.lt_of_lt_of_le h.2 hm⟩
  | alone l => exact Low.mono h hm

theorem has_agree {n : Nat} {J J' : Interp} (hA : Agree n J J') {cs : List (List Lit)}
    (hb : ∀ c ∈ cs, LB n c) (h : Has J cs) : Has J' cs := by
  obtain ⟨c, hc, hh⟩ := h
  exact ⟨c, hc, all_agree hA (hb c hc) hh⟩

/-- What is named already stays true as fresh values are added, so only what
is new is to be shown. -/
theorem OK.step {I : Interp} {n0 : Nat} {n n' : Names} {J J' : Interp} (h : OK I n0 n J)
    (hA : Agree n.next J J') (hN : n.next ≤ n'.next)
    (hk : ∀ k ∈ n'.keys, k ∈ n.keys ∨ KeyOK n'.next J' k)
    (hd : ∀ d ∈ n'.defs, d ∈ n.defs ∨ ((∀ cs ∈ d.cases, LB n'.next cs) ∧ Has J' d.cases))
    (hl : ∀ l ∈ n'.lits, l ∈ n.lits ∨ (Low n'.next l ∧ l.holds J')) : OK I n0 n' J' := by
  refine ⟨h.base.trans (hA.mono h.le), Nat.le_trans h.le hN, fun k hkm => ?_, fun d hdm => ?_,
    fun l hlm => ?_⟩
  · rcases hk k hkm with h1 | h1
    · obtain ⟨h2, h3, h4⟩ := h.keys k h1
      refine ⟨Nat.lt_of_lt_of_le h2 hN, h3.mono hN, ?_⟩
      rw [hA.val _ h2, combHolds_agree hA h3]
      exact h4
    · exact h1
  · rcases hd d hdm with h1 | h1
    · obtain ⟨h2, h3⟩ := h.defs d h1
      exact ⟨fun cs hcs => (h2 cs hcs).mono hN, has_agree hA h2 h3⟩
    · exact h1
  · rcases hl l hlm with h1 | h1
    · obtain ⟨h2, h3⟩ := h.lits l h1
      exact ⟨Low.mono h2 hN, (holds_agree hA h2).2 h3⟩
    · exact h1

/-- What a naming step gives: a valuation that agrees with the old below the
old next atom, at which the naming is true and the result `P`. -/
abbrev Out {α : Type} (I : Interp) (n0 : Nat) (n : Names) (J : Interp) (r : α × Names)
    (P : Interp → Nat → α → Prop) : Prop :=
  ∃ J', Agree n.next J J' ∧ n.next ≤ r.2.next ∧ OK I n0 r.2 J' ∧ P J' r.2.next r.1

theorem same_holds {J : Interp} : ∀ {k c : Comb}, k.same c = true → (combHolds J k ↔ combHolds J c)
  | .any ms, .any ns, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨fun ⟨m, hm, hh⟩ => ⟨m, List.contains_iff_mem.1 (List.all_eq_true.1 h1 m hm), hh⟩,
      fun ⟨m, hm, hh⟩ => ⟨m, List.contains_iff_mem.1 (List.all_eq_true.1 h2 m hm), hh⟩⟩
  | .odd a b, .odd c d, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rw [beq_iff_eq.1 h1, beq_iff_eq.1 h2]
  | .alone l, .alone m, h => by rw [beq_iff_eq.1 (show (l == m) = true from h)]
  | .any _, .odd _ _, h => absurd (show false = true from h) (by decide)
  | .any _, .alone _, h => absurd (show false = true from h) (by decide)
  | .odd _ _, .any _, h => absurd (show false = true from h) (by decide)
  | .odd _ _, .alone _, h => absurd (show false = true from h) (by decide)
  | .alone _, .any _, h => absurd (show false = true from h) (by decide)
  | .alone _, .odd _ _, h => absurd (show false = true from h) (by decide)

theorem known_some {n : Names} {c : Comb} {k : Comb × Atom} (h : n.known c = some k) :
    k ∈ n.keys ∧ k.1.same c = true := by
  have h' : n.keys.find? (fun q => q.1.same c) = some k := h
  have h2 := List.find?_some h'
  exact ⟨List.mem_of_find?_eq_some h', h2⟩

/-- A value that is 0 where `P` holds and 1 where it does not. -/
theorem says {x : Int} {P : Prop} (h : (x = 0 ∧ P) ∨ (x = 1 ∧ ¬ P)) :
    (x = 0 ∨ x = 1) ∧ (x = 0 ↔ P) ∧ (x = 1 ↔ ¬ P) := by
  rcases h with ⟨h, p⟩ | ⟨h, p⟩ <;> subst h <;> simp [p]

theorem says_exists (P : Prop) : ∃ x : Int, (x = 0 ∧ P) ∨ (x = 1 ∧ ¬ P) := by
  by_cases h : P
  · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, h⟩⟩

section

variable {T : List Atom} {I : Interp} {n0 : Nat}

theorem isTruth_tv (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J J' : Interp} (h : OK I n0 n J)
    (hA : Agree n.next J J') (a : Atom) (ha : n.isTruth T a = true) : TV J' a := by
  unfold Names.isTruth at ha
  rcases Bool.or_eq_true_iff.1 ha with h1 | h1
  · obtain ⟨h2, h3⟩ := hT a (List.contains_iff_mem.1 h1)
    show J'.val a = 0 ∨ J'.val a = 1
    rw [hA.val a (Nat.lt_of_lt_of_le h2 h.le), h.base.val a h2]
    exact h3
  · obtain ⟨k, hk, he⟩ := List.any_eq_true.1 h1
    rw [← beq_iff_eq.1 he]
    obtain ⟨h2, _, h3⟩ := h.keys k hk
    show J'.val k.2 = 0 ∨ J'.val k.2 = 1
    rw [hA.val _ h2]
    exact (says h3).1

theorem flip_holds (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J J' : Interp} (h : OK I n0 n J)
    (hA : Agree n.next J J') (l : Lit) : (n.flip T l).holds J' ↔ ¬ l.holds J' :=
  (asTruth_holds (isTruth_tv hT h hA) l.neg).trans (Lit.holds_neg J' l)

theorem flip_low {n : Names} {m : Nat} {l : Lit} (h : Low m l) : Low m (n.flip T l) :=
  asTruth_low (neg_atoms (P := (· < m)) l h)

/-! ## Naming one combination -/

theorem any_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J : Interp} (h : OK I n0 n J)
    {ms : List Lit} (hms : LB n.next ms) :
    Out I n0 n J (n.any T ms) (fun J' N t => t < N ∧ TV J' t ∧ (J'.val t = 0 ↔ ∃ m ∈ ms, m.holds J)) := by
  unfold Names.any
  cases hk : n.known (.any ms) with
  | some k =>
    obtain ⟨hmem, hs⟩ := known_some hk
    obtain ⟨h1, _, h3⟩ := h.keys k hmem
    obtain ⟨h4, h5, _⟩ := says h3
    exact ⟨J, Agree.refl _ _, Nat.le_refl _, h, h1, h4, h5.trans (same_holds hs)⟩
  | none =>
    obtain ⟨x, hx⟩ := says_exists (∃ m ∈ ms, m.holds J)
    have hA : Agree n.next J (upd J n.next x) := agree_upd J n.next x
    have hat : (upd J n.next x).val n.next = x := upd_at J n.next x
    have hh : ∀ m ∈ ms, (m.holds (upd J n.next x) ↔ m.holds J) := fun m hm => holds_agree hA (hms m hm)
    have hex : (∃ m ∈ ms, m.holds (upd J n.next x)) ↔ ∃ m ∈ ms, m.holds J :=
      ⟨fun ⟨m, hm, h1⟩ => ⟨m, hm, (hh m hm).1 h1⟩, fun ⟨m, hm, h1⟩ => ⟨m, hm, (hh m hm).2 h1⟩⟩
    obtain ⟨s1, s2, _⟩ := says hx
    have hN : n.next < n.next + 1 := Nat.lt_succ_self _
    have hle : n.next ≤ n.next + 1 := Nat.le_succ _
    refine ⟨upd J n.next x, hA, hle, h.step hA hle ?_ ?_ (fun l hl => Or.inl hl), hN, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.1 hk with h1 | h1
      · exact Or.inl h1
      · rw [List.mem_singleton] at h1
        subst h1
        refine Or.inr ⟨hN, hms.mono hle, ?_⟩
        show ((upd J n.next x).val n.next = 0 ∧ ∃ m ∈ ms, m.holds (upd J n.next x)) ∨
          ((upd J n.next x).val n.next = 1 ∧ ¬ ∃ m ∈ ms, m.holds (upd J n.next x))
        rw [hat, hex]
        exact hx
    · intro d hd
      rcases List.mem_append.1 hd with h1 | h1
      · exact Or.inl h1
      · refine Or.inr ?_
        rcases List.mem_cons.1 h1 with h1 | h1
        · subst h1
          constructor
          · intro cs hcs
            rcases List.mem_cons.1 hcs with rfl | hcs
            · intro l hl
              rw [List.mem_singleton] at hl
              subst hl
              exact truthLit_low true hN
            · rw [List.mem_singleton] at hcs
              subst hcs
              intro l hl
              rcases List.mem_cons.1 hl with rfl | hl
              · exact truthLit_low false hN
              · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
                exact flip_low (Low.mono (hms m hm) hle)
          · rcases hx with ⟨hx0, _⟩ | ⟨hx1, hno⟩
            · refine ⟨_, List.mem_cons_self, fun l hl => ?_⟩
              rw [List.mem_singleton] at hl
              subst hl
              exact (truthLit_true _ _).2 (hat.trans hx0)
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), fun l hl => ?_⟩
              rcases List.mem_cons.1 hl with rfl | hl
              · exact (truthLit_false _ _).2 (hat.trans hx1)
              · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
                exact (flip_holds hT h hA m).2 (fun h2 => hno ⟨m, hm, (hh m hm).1 h2⟩)
        · rw [List.mem_singleton] at h1
          subst h1
          constructor
          · intro cs hcs
            rcases List.mem_cons.1 hcs with rfl | hcs
            · intro l hl
              rw [List.mem_singleton] at hl
              subst hl
              exact truthLit_low false hN
            · obtain ⟨m, hm, hw⟩ := List.mem_flatMap.1 hcs
              exact sides_low (Low.mono (hms m hm) hle) cs hw
          · rcases hx with ⟨_, m, hm, hmh⟩ | ⟨hx1, _⟩
            · obtain ⟨w, hw, hwh⟩ := sides_cover ((hh m hm).2 hmh)
              exact ⟨w, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨m, hm, hw⟩), hwh⟩
            · refine ⟨_, List.mem_cons_self, fun l hl => ?_⟩
              rw [List.mem_singleton] at hl
              subst hl
              exact (truthLit_false _ _).2 (hat.trans hx1)
    · show (upd J n.next x).val n.next = 0 ∨ (upd J n.next x).val n.next = 1
      rw [hat]
      exact s1
    · show (upd J n.next x).val n.next = 0 ↔ _
      rw [hat]
      exact s2

/-- The values of an exclusive or of two truth values, of its parity and of
the case that holds. -/
theorem odd_values {x y : Int} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    ∃ t m : Int, ((t = 0 ∧ ¬ (x = 0 ↔ y = 0)) ∨ (t = 1 ∧ ¬ ¬ (x = 0 ↔ y = 0))) ∧
      t + x + y = 2 * m + 1 ∧
      ∃ q ∈ [(true, false), (false, true), (true, true), (false, false)],
        t = (if (q.1 != q.2) = true then 0 else 1) ∧ x = (if q.1 = true then 0 else 1) ∧
          y = (if q.2 = true then 0 else 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨1, 0, by decide, by decide, (true, true), by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 0, by decide, by decide, (true, false), by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 0, by decide, by decide, (false, true), by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 1, by decide, by decide, (false, false), by decide, by decide, by decide, by decide⟩

theorem odd_spec {n : Names} {J : Interp} (h : OK I n0 n J) {a b : Atom} (ha : a < n.next)
    (hb : b < n.next) (ta : TV J a) (tb : TV J b) :
    Out I n0 n J (n.odd a b)
      (fun J' N t => t < N ∧ TV J' t ∧ (J'.val t = 0 ↔ ¬ (J.val a = 0 ↔ J.val b = 0))) := by
  unfold Names.odd
  cases hk : n.known (.odd a b) with
  | some k =>
    obtain ⟨hmem, hs⟩ := known_some hk
    obtain ⟨h1, _, h3⟩ := h.keys k hmem
    obtain ⟨h4, h5, _⟩ := says h3
    exact ⟨J, Agree.refl _ _, Nat.le_refl _, h, h1, h4, h5.trans (same_holds hs)⟩
  | none =>
    obtain ⟨x, y, hx, hsum, q, hq, hqt, hqa, hqb⟩ := odd_values ta tb
    have hN : n.next < n.next + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
    have hN1 : n.next + 1 < n.next + 2 := Nat.lt_succ_self _
    have hle : n.next ≤ n.next + 2 := Nat.le_add_right _ _
    have hA2 := agree_upd (upd J n.next x) (n.next + 1) y
    have hA : Agree n.next J (upd (upd J n.next x) (n.next + 1) y) :=
      (agree_upd J n.next x).trans (hA2.mono (Nat.le_succ _))
    have hat : (upd (upd J n.next x) (n.next + 1) y).val n.next = x :=
      (hA2.val n.next (Nat.lt_succ_self _)).trans (upd_at J n.next x)
    have hat1 : (upd (upd J n.next x) (n.next + 1) y).val (n.next + 1) = y := upd_at _ _ _
    generalize upd (upd J n.next x) (n.next + 1) y = J' at hA hat hat1
    have hva : J'.val a = J.val a := hA.val a ha
    have hvb : J'.val b = J.val b := hA.val b hb
    obtain ⟨s1, s2, _⟩ := says hx
    have ha2 : a < n.next + 2 := Nat.lt_of_lt_of_le ha hle
    have hb2 : b < n.next + 2 := Nat.lt_of_lt_of_le hb hle
    refine ⟨J', hA, hle, h.step hA hle ?_ ?_ ?_, hN, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.1 hk with h1 | h1
      · exact Or.inl h1
      · rw [List.mem_singleton] at h1
        subst h1
        refine Or.inr ⟨hN, ⟨ha2, hb2⟩, ?_⟩
        show (J'.val n.next = 0 ∧ ¬ (J'.val a = 0 ↔ J'.val b = 0)) ∨
          (J'.val n.next = 1 ∧ ¬ ¬ (J'.val a = 0 ↔ J'.val b = 0))
        rw [hat, hva, hvb]
        exact hx
    · intro d hd
      rcases List.mem_append.1 hd with h1 | h1
      · exact Or.inl h1
      · rw [List.mem_singleton] at h1
        subst h1
        refine Or.inr ⟨?_, ?_⟩
        · intro cs hcs m hm
          obtain ⟨u, _, rfl⟩ := List.mem_map.1 hcs
          rcases List.mem_cons.1 hm with rfl | hm
          · exact truthLit_low _ hN
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact truthLit_low _ ha2
            · rw [List.mem_singleton] at hm
              subst hm
              exact truthLit_low _ hb2
        · refine ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, fun m hm => ?_⟩
          rcases List.mem_cons.1 hm with rfl | hm
          · exact (truthLit_holds _ _ _).2 (hat.trans hqt)
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact (truthLit_holds _ _ _).2 (hva.trans hqa)
            · rw [List.mem_singleton] at hm
              subst hm
              exact (truthLit_holds _ _ _).2 (hvb.trans hqb)
    · intro l hl
      rcases List.mem_append.1 hl with h1 | h1
      · exact Or.inl h1
      · rw [List.mem_singleton] at h1
        subst h1
        refine Or.inr ⟨?_, ?_⟩
        · exact ap_sub (P := (· < n.next + 2))
            (ap_sub (ap_addA (ap_addA (ap_var hN) (ap_var ha2)) (ap_var hb2)) (ap_term 2 hN1)) ap_one
        · show (Affine.var n.next + Affine.var a + Affine.var b - Affine.term (n.next + 1) 2 - 1).eval
            J'.val = 0
          simp only [Affine.add_def, Affine.sub_def, Affine.one_def, Affine.eval_add, Affine.eval_sub,
            Affine.eval_var, Affine.eval_term, Affine.eval_ofConst]
          rw [hat, hva, hvb, hat1]
          omega
    · show J'.val n.next = 0 ∨ J'.val n.next = 1
      rw [hat]
      exact s1
    · show J'.val n.next = 0 ↔ _
      rw [hat]
      exact s2

/-- What the side of an exclusive or says: its truth value holds the variant
named exactly where `X`. -/
abbrev Side (X : Prop) (J : Interp) (N : Nat) (ab : Atom × Bool) : Prop :=
  ab.1 < N ∧ TV J ab.1 ∧ (J.val ab.1 = (if ab.2 = true then 0 else 1) ↔ X)

/-- The exclusive or `t` of two truth values holds `False` where they are
alike and `True` where they are not. -/
theorem pair_iff {t x y : Int} (s : Bool) (ht : t = 0 ∨ t = 1) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : t = 0 ↔ ¬ (x = 0 ↔ y = 0)) :
    t = (if (!s) = true then 0 else 1) ↔ (if s = true then x = y else x + y = 1) := by
  rcases ht with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    revert h <;> cases s <;> first | decide | simp_all

theorem value_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J : Interp} (h : OK I n0 n J)
    {l : Lit} (hl : Low n.next l) {r : (Atom × Bool) × Names} (hr : n.value T l = some r) :
    Out I n0 n J r (Side (l.holds J)) := by
  cases l with
  | eq e =>
    cases h2 : testedIn (n.isTruth T) e with
    | some ab =>
      have h3 : some (ab, n) = some r := by
        rw [← hr]
        simp only [Names.value, h2]
      cases h3
      obtain ⟨a, b⟩ := ab
      exact ⟨J, Agree.refl _ _, Nat.le_refl _, h, hl a (testedIn_mem h2),
        isTruth_tv hT h (Agree.refl _ _) a (testedIn_shape h2).1, (testedIn_eval h2 J).symm⟩
    | none =>
      cases h4 : pairedIn (n.isTruth T) e with
      | none => simp [Names.value, h2, h4] at hr
      | some abs =>
        obtain ⟨a, b, s⟩ := abs
        have h3 : some (((n.odd a b).1, !s), (n.odd a b).2) = some r := by
          rw [← hr]
          simp only [Names.value, h2, h4]
        cases h3
        obtain ⟨ta, tb, _⟩ := pairedIn_shape h4
        have ha := isTruth_tv hT h (Agree.refl _ _) a ta
        have hb := isTruth_tv hT h (Agree.refl _ _) b tb
        obtain ⟨J', hA, hle, hO, ht, htv, hiff⟩ :=
          odd_spec h (hl a (pairedIn_mem h4).1) (hl b (pairedIn_mem h4).2) ha hb
        exact ⟨J', hA, hle, hO, ht, htv, (pair_iff s htv ha hb hiff).trans
          ((alike_holds J a b s).symm.trans (pairedIn_eval h4 J).symm)⟩
  | _ => simp [Names.value] at hr

theorem side_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J : Interp} (h : OK I n0 n J)
    {l : Lit} (hl : Low n.next l) : Out I n0 n J (n.side T l) (Side (l.holds J)) := by
  unfold Names.side
  cases h1 : n.value T l with
  | some r => exact value_spec hT h hl h1
  | none =>
    cases h2 : n.known (.alone l) with
    | some k =>
      obtain ⟨hmem, hs⟩ := known_some h2
      obtain ⟨k1, _, k3⟩ := h.keys k hmem
      obtain ⟨s1, s2, _⟩ := says k3
      exact ⟨J, Agree.refl _ _, Nat.le_refl _, h, k1, s1, s2.trans (same_holds hs)⟩
    | none =>
      cases h3 : n.known (.alone (n.flip T l)) with
      | some k =>
        obtain ⟨hmem, hs⟩ := known_some h3
        obtain ⟨k1, _, k3⟩ := h.keys k hmem
        obtain ⟨s1, _, s3⟩ := says k3
        refine ⟨J, Agree.refl _ _, Nat.le_refl _, h, k1, s1, s3.trans ?_⟩
        have h4 : combHolds J k.1 ↔ ¬ l.holds J :=
          (same_holds hs).trans (flip_holds hT h (Agree.refl _ _) l)
        rw [h4]
        exact Classical.not_not
      | none =>
        obtain ⟨x, hx⟩ := says_exists (l.holds J)
        have hA : Agree n.next J (upd J n.next x) := agree_upd J n.next x
        have hat : (upd J n.next x).val n.next = x := upd_at J n.next x
        have hh : l.holds (upd J n.next x) ↔ l.holds J := holds_agree hA hl
        obtain ⟨s1, s2, _⟩ := says hx
        have hN : n.next < n.next + 1 := Nat.lt_succ_self _
        have hle : n.next ≤ n.next + 1 := Nat.le_succ _
        refine ⟨upd J n.next x, hA, hle, h.step hA hle ?_ ?_ (fun l hl => Or.inl hl), hN, ?_, ?_⟩
        · intro k hk
          rcases List.mem_append.1 hk with k1 | k1
          · exact Or.inl k1
          · rw [List.mem_singleton] at k1
            subst k1
            refine Or.inr ⟨hN, Low.mono hl hle, ?_⟩
            show ((upd J n.next x).val n.next = 0 ∧ l.holds (upd J n.next x)) ∨
              ((upd J n.next x).val n.next = 1 ∧ ¬ l.holds (upd J n.next x))
            rw [hat, hh]
            exact hx
        · intro d hd
          rcases List.mem_append.1 hd with k1 | k1
          · exact Or.inl k1
          · rw [List.mem_singleton] at k1
            subst k1
            refine Or.inr ⟨?_, ?_⟩
            · intro cs hcs m hm
              rcases List.mem_cons.1 hcs with rfl | hcs
              · rcases List.mem_cons.1 hm with rfl | hm
                · exact truthLit_low true hN
                · rw [List.mem_singleton] at hm
                  subst hm
                  exact Low.mono hl hle
              · rw [List.mem_singleton] at hcs
                subst hcs
                rcases List.mem_cons.1 hm with rfl | hm
                · exact truthLit_low false hN
                · rw [List.mem_singleton] at hm
                  subst hm
                  exact flip_low (Low.mono hl hle)
            · rcases hx with ⟨hx0, hy⟩ | ⟨hx1, hy⟩
              · refine ⟨_, List.mem_cons_self, fun m hm => ?_⟩
                rcases List.mem_cons.1 hm with rfl | hm
                · exact (truthLit_true _ _).2 (hat.trans hx0)
                · rw [List.mem_singleton] at hm
                  subst hm
                  exact hh.2 hy
              · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), fun m hm => ?_⟩
                rcases List.mem_cons.1 hm with rfl | hm
                · exact (truthLit_false _ _).2 (hat.trans hx1)
                · rw [List.mem_singleton] at hm
                  subst hm
                  exact (flip_holds hT h hA l).2 (fun h5 => hy (hh.1 h5))
        · show (upd J n.next x).val n.next = 0 ∨ (upd J n.next x).val n.next = 1
          rw [hat]
          exact s1
        · show (upd J n.next x).val n.next = 0 ↔ _
          rw [hat]
          exact s2

/-! ## Naming a relation -/

/-- What a row says: its members, one of them or all, hold exactly where
`X`. -/
abbrev Row (X : Prop) (J : Interp) (N : Nat) (r : Bool × List Lit) : Prop :=
  LB N r.2 ∧ (r.1 = true → ((∃ m ∈ r.2, m.holds J) ↔ X)) ∧ (r.1 = false → ((∀ m ∈ r.2, m.holds J) ↔ X))

theorem Row.mono {X : Prop} {J J' : Interp} {N N' : Nat} {r : Bool × List Lit} (h : Row X J N r)
    (hA : Agree N J J') (hN : N ≤ N') : Row X J' N' r := by
  have hm : ∀ m ∈ r.2, (m.holds J' ↔ m.holds J) := fun m hm => holds_agree hA (h.1 m hm)
  refine ⟨h.1.mono hN, fun hk => Iff.trans ?_ (h.2.1 hk), fun hk => Iff.trans ?_ (h.2.2 hk)⟩
  · exact ⟨fun ⟨m, h1, h2⟩ => ⟨m, h1, (hm m h1).1 h2⟩, fun ⟨m, h1, h2⟩ => ⟨m, h1, (hm m h1).2 h2⟩⟩
  · exact ⟨fun h1 m h2 => (hm m h2).1 (h1 m h2), fun h1 m h2 => (hm m h2).2 (h1 m h2)⟩

theorem Row.one {X : Prop} {J : Interp} {N : Nat} {l : Lit} (dis : Bool) (hl : Low N l)
    (h : l.holds J ↔ X) : Row X J N (dis, [l]) := by
  refine ⟨fun m hm => ?_, fun _ => Iff.trans ?_ h, fun _ => Iff.trans ?_ h⟩
  · rw [List.mem_singleton.1 hm]
    exact hl
  · simp
  · simp

theorem oneOf_some {α : Type} [BEq α] [LawfulBEq α] {ms : List α} {l : α} (h : oneOf ms = some l) :
    l ∈ ms ∧ ∀ m ∈ ms, m = l := by
  cases ms with
  | nil => simp [oneOf] at h
  | cons x rest =>
    have h' : (if rest.all (· == x) = true then some x else none) = some l := h
    by_cases hr : rest.all (· == x) = true
    · rw [ite_eq_left hr] at h'
      have hx : x = l := Option.some.inj h'
      refine ⟨hx ▸ List.mem_cons_self, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with hm | hm
      · exact hm.trans hx
      · exact (beq_iff_eq.1 (List.all_eq_true.1 hr m hm)).trans hx
    · rw [ite_eq_right hr] at h'
      cases h'

theorem single_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J : Interp} (h : OK I n0 n J)
    {X : Prop} {dis : Bool} {ms : List Lit} (hr : Row X J n.next (dis, ms)) :
    Out I n0 n J (n.single T dis ms) (fun J' N l => Low N l ∧ (l.holds J' ↔ X)) := by
  unfold Names.single
  cases hone : oneOf ms with
  | some l =>
    obtain ⟨h1, h2⟩ := oneOf_some hone
    refine ⟨J, Agree.refl _ _, Nat.le_refl _, h, hr.1 l h1, ?_⟩
    cases dis with
    | true =>
      refine Iff.trans ⟨fun h3 => ⟨l, h1, h3⟩, fun ⟨m, h3, h4⟩ => ?_⟩ (hr.2.1 rfl)
      rw [h2 m h3] at h4
      exact h4
    | false =>
      refine Iff.trans ⟨fun h3 m h4 => ?_, fun h3 => h3 l h1⟩ (hr.2.2 rfl)
      rw [h2 m h4]
      exact h3
  | none =>
    cases dis with
    | true =>
      obtain ⟨J', hA, hle, hO, ht, _, hiff⟩ := any_spec hT h hr.1
      exact ⟨J', hA, hle, hO, truthLit_low true ht,
        (truthLit_true _ _).trans (hiff.trans (hr.2.1 rfl))⟩
    | false =>
      have hb : LB n.next (ms.map (n.flip T)) := by
        intro l hl
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
        exact flip_low (hr.1 m hm)
      obtain ⟨J', hA, hle, hO, ht, htv, hiff⟩ := any_spec hT h hb
      refine ⟨J', hA, hle, hO, truthLit_low false ht,
        (truthLit_false _ _).trans (Iff.trans ?_ (hr.2.2 rfl))⟩
      have hflip := fun m => flip_holds hT h (Agree.refl _ _) m
      constructor
      · intro h1 m hm
        refine Classical.byContradiction fun h2 => ?_
        have h3 := hiff.2 ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, (hflip m).2 h2⟩
        omega
      · intro h1
        rcases htv with h2 | h2
        · obtain ⟨l, hl, h3⟩ := hiff.1 h2
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
          exact absurd (h1 m hm) ((hflip m).1 h3)
        · exact h2

theorem absorb_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {r : (Bool × List Lit) × Names} {J : Interp}
    (h : OK I n0 r.2 J) {X : Prop} (hr : Row X J r.2.next r.1) (dis : Bool) :
    Out I n0 r.2 J (Names.absorb T dis r) (fun J' N ms => Row X J' N (dis, ms)) := by
  obtain ⟨⟨k, ms⟩, n⟩ := r
  unfold Names.absorb
  by_cases hd : k = dis
  · subst hd
    simp only [ite_true]
    exact ⟨J, Agree.refl _ _, Nat.le_refl _, h, hr⟩
  · simp only [hd, ite_false]
    obtain ⟨J', hA, hle, hO, hl, hiff⟩ := single_spec hT h hr
    exact ⟨J', hA, hle, hO, Row.one dis hl hiff⟩

/-- A step that names what makes `X` a row. -/
abbrev Gives (I : Interp) (n0 : Nat) (f : Names → (Bool × List Lit) × Names) (X : Prop) : Prop :=
  ∀ n J, OK I n0 n J → Out I n0 n J (f n) (fun J' N r => Row X J' N r)

theorem both_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {f g : Names → (Bool × List Lit) × Names}
    {A B C : Prop} (hf : Gives I n0 f A) (hg : Gives I n0 g B) (dis : Bool)
    (hd : dis = true → (C ↔ A ∨ B)) (hc : dis = false → (C ↔ A ∧ B)) :
    Gives I n0 (Names.both T dis f g) C := by
  intro n J h
  obtain ⟨J1, hA1, hle1, hO1, hr1⟩ := hf n J h
  obtain ⟨J2, hA2, hle2, hO2, hr2⟩ := absorb_spec hT hO1 hr1 dis
  obtain ⟨J3, hA3, hle3, hO3, hr3⟩ := hg _ J2 hO2
  obtain ⟨J4, hA4, hle4, hO4, hr4⟩ := absorb_spec hT hO3 hr3 dis
  have hr2' := hr2.mono (hA3.trans (hA4.mono hle3)) (Nat.le_trans hle3 hle4)
  refine ⟨J4, hA1.trans ((hA2.trans ((hA3.trans (hA4.mono hle3)).mono hle2)).mono hle1),
    Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hle3 hle4)), hO4,
    LB.append hr2'.1 hr4.1, fun hk => ?_, fun hk => ?_⟩
  · refine Iff.trans ?_ (hd hk).symm
    rw [← hr2'.2.1 hk, ← hr4.2.1 hk]
    constructor
    · rintro ⟨m, hm, h1⟩
      rcases List.mem_append.1 hm with h2 | h2
      · exact Or.inl ⟨m, h2, h1⟩
      · exact Or.inr ⟨m, h2, h1⟩
    · rintro (⟨m, h2, h1⟩ | ⟨m, h2, h1⟩)
      · exact ⟨m, List.mem_append.2 (Or.inl h2), h1⟩
      · exact ⟨m, List.mem_append.2 (Or.inr h2), h1⟩
  · refine Iff.trans ?_ (hc hk).symm
    rw [← hr2'.2.2 hk, ← hr4.2.2 hk]
    constructor
    · intro h1
      exact ⟨fun m hm => h1 m (List.mem_append.2 (Or.inl hm)),
        fun m hm => h1 m (List.mem_append.2 (Or.inr hm))⟩
    · rintro ⟨h1, h2⟩ m hm
      rcases List.mem_append.1 hm with h3 | h3
      · exact h1 m h3
      · exact h2 m h3

theorem sideOf_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {r : (Bool × List Lit) × Names} {J : Interp}
    (h : OK I n0 r.2 J) {X : Prop} (hr : Row X J r.2.next r.1) :
    Out I n0 r.2 J (Names.sideOf T r) (Side X) := by
  obtain ⟨J1, hA1, hle1, hO1, hl, hiff⟩ := single_spec hT h (dis := r.1.1) (ms := r.1.2) hr
  obtain ⟨J2, hA2, hle2, hO2, h1, h2, h3⟩ := side_spec hT hO1 hl
  exact ⟨J2, hA1.trans (hA2.mono hle1), Nat.le_trans hle1 hle2, hO2, h1, h2, h3.trans hiff⟩

/-- A relation at a polarity: itself, or its negation. -/
abbrev At (pol : Bool) (X : Prop) : Prop := if pol = true then X else ¬ X

theorem bxor_iff {t x y : Int} {A B : Prop} {pol sa sb : Bool} (ht : t = 0 ∨ t = 1)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (h : t = 0 ↔ ¬ (x = 0 ↔ y = 0))
    (ha : x = (if sa = true then 0 else 1) ↔ A) (hb : y = (if sb = true then 0 else 1) ↔ B) :
    t = (if (pol == (sa == sb)) = true then 0 else 1) ↔ At pol (A ↔ ¬ B) := by
  rw [← ha, ← hb]
  clear ha hb
  rcases ht with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases pol <;> cases sa <;> cases sb <;> simp_all [At]

theorem atom_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) (l : Lit) (pol : Bool) (hl : Low n0 l) :
    Gives I n0 (fun n => ((false, [asTruth (fun a => T.contains a) (if pol = true then l else l.neg)]), n))
      (At pol (l.holds I)) := by
  intro n J h
  have hl' : Low n0 (if pol = true then l else l.neg) := by
    cases pol
    · exact neg_atoms (P := (· < n0)) l hl
    · exact hl
  have hiff : Lit.holds J (if pol = true then l else l.neg) ↔ At pol (l.holds I) := by
    refine (holds_agree h.base hl').trans ?_
    cases pol
    · exact Lit.holds_neg I l
    · exact Iff.rfl
  refine ⟨J, Agree.refl _ _, Nat.le_refl _, h,
    Row.one false (asTruth_low (Low.mono hl' h.le)) (Iff.trans (asTruth_holds ?_ _) hiff)⟩
  intro a ha
  obtain ⟨h2, h3⟩ := hT a (List.contains_iff_mem.1 ha)
  show J.val a = 0 ∨ J.val a = 1
  rw [h.base.val a h2]
  exact h3

/-- Naming a relation, or its negation, gives a row that holds exactly where
it does. -/
theorem row_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) (l : Lit) :
    ∀ pol, Low n0 l → Gives I n0 (Names.row T l pol) (At pol (l.holds I)) := by
  induction l with
  | le e => exact fun pol hl => atom_spec hT _ pol hl
  | eq e => exact fun pol hl => atom_spec hT _ pol hl
  | ne e => exact fun pol hl => atom_spec hT _ pol hl
  | excl e s => exact fun pol hl => atom_spec hT _ pol hl
  | inSet e s => exact fun pol hl => atom_spec hT _ pol hl
  | dom p c b => exact fun pol hl => atom_spec hT _ pol hl
  | same v p v' p' b => exact fun pol hl => atom_spec hT _ pol hl
  | band a b iha ihb =>
    intro pol hl
    refine both_spec hT (iha pol (fun x hx => hl x (List.mem_append_left _ hx)))
      (ihb pol (fun x hx => hl x (List.mem_append_right _ hx))) (!pol) ?_ ?_
    · intro hp
      cases pol with
      | true => cases hp
      | false =>
        show ¬ (a.holds I ∧ b.holds I) ↔ ¬ a.holds I ∨ ¬ b.holds I
        exact Classical.not_and_iff_not_or_not
    · intro hp
      cases pol with
      | true => exact Iff.rfl
      | false => cases hp
  | bor a b iha ihb =>
    intro pol hl
    refine both_spec hT (iha pol (fun x hx => hl x (List.mem_append_left _ hx)))
      (ihb pol (fun x hx => hl x (List.mem_append_right _ hx))) pol ?_ ?_
    · intro hp
      subst hp
      exact Iff.rfl
    · intro hp
      subst hp
      show ¬ (a.holds I ∨ b.holds I) ↔ ¬ a.holds I ∧ ¬ b.holds I
      exact not_or
  | bnot a iha =>
    intro pol hl n J h
    have h1 := iha (!pol) hl n J h
    have he : At (!pol) (a.holds I) ↔ At pol ((Lit.bnot a).holds I) := by
      cases pol with
      | true => exact Iff.rfl
      | false =>
        show a.holds I ↔ ¬ ¬ a.holds I
        exact Classical.not_not.symm
    obtain ⟨J', hA, hle, hO, hb, hx, hy⟩ := h1
    exact ⟨J', hA, hle, hO, hb, fun hk => (hx hk).trans he, fun hk => (hy hk).trans he⟩
  | bxor a b iha ihb =>
    intro pol hl n J h
    obtain ⟨J1, hA1, hle1, hO1, hr1⟩ := iha true (fun x hx => hl x (List.mem_append_left _ hx)) n J h
    obtain ⟨J2, hA2, hle2, hO2, hs2⟩ := sideOf_spec hT hO1 hr1
    obtain ⟨J3, hA3, hle3, hO3, hr3⟩ :=
      ihb true (fun x hx => hl x (List.mem_append_right _ hx)) _ J2 hO2
    obtain ⟨J4, hA4, hle4, hO4, hs4⟩ := sideOf_spec hT hO3 hr3
    have hA24 := hA3.trans (hA4.mono hle3)
    have hle24 := Nat.le_trans hle3 hle4
    obtain ⟨ha1, ha2, ha3⟩ := hs2
    obtain ⟨hb1, hb2, hb3⟩ := hs4
    have hva := hA24.val _ ha1
    have ha2' : TV J4 (Names.sideOf T (Names.row T a true n)).1.1 := by
      show J4.val _ = 0 ∨ J4.val _ = 1
      rw [hva]
      exact ha2
    rw [← hva] at ha3
    obtain ⟨J5, hA5, hle5, hO5, ht1, ht2, ht3⟩ :=
      odd_spec hO4 (Nat.lt_of_lt_of_le ha1 hle24) hb1 ha2' hb2
    refine ⟨J5, hA1.trans ((hA2.trans ((hA24.trans (hA5.mono hle24)).mono hle2)).mono hle1),
      Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hle24 hle5)), hO5,
      Row.one false (truthLit_low _ ht1) ((truthLit_holds _ _ _).trans ?_)⟩
    exact bxor_iff ht2 ha2' hb2 ht3 ha3 hb3

/-! ## Naming a problem -/

theorem conj_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) : ∀ (ls : List Lit), LB n0 ls → ∀ n J, OK I n0 n J →
    Out I n0 n J (Names.conj T ls n)
      (fun J' N out => LB N out ∧ ((∀ m ∈ out, m.holds J') ↔ ∀ l ∈ ls, l.holds I))
  | [], _, n, J, h =>
    ⟨J, Agree.refl _ _, Nat.le_refl _, h, fun _ hl => absurd hl List.not_mem_nil,
      ⟨fun _ _ hl => absurd hl List.not_mem_nil, fun _ _ hl => absurd hl List.not_mem_nil⟩⟩
  | l :: ls, hb, n, J, h => by
    obtain ⟨J1, hA1, hle1, hO1, hr1⟩ := row_spec hT l true (hb l List.mem_cons_self) n J h
    obtain ⟨J2, hA2, hle2, hO2, hr2⟩ := absorb_spec hT hO1 hr1 false
    obtain ⟨J3, hA3, hle3, hO3, hb3, hi3⟩ :=
      conj_spec hT ls (fun m hm => hb m (List.mem_cons_of_mem _ hm)) _ J2 hO2
    have hr2' := hr2.mono hA3 hle3
    refine ⟨J3, hA1.trans ((hA2.trans (hA3.mono hle2)).mono hle1),
      Nat.le_trans hle1 (Nat.le_trans hle2 hle3), hO3, LB.append hr2'.1 hb3, ?_⟩
    have h2 : (∀ m ∈ (Names.absorb T false (Names.row T l true n)).1, m.holds J3) ↔ l.holds I :=
      hr2'.2.2 rfl
    constructor
    · intro h1 m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h2.1 (fun x hx => h1 x (List.mem_append.2 (Or.inl hx)))
      · exact hi3.1 (fun x hx => h1 x (List.mem_append.2 (Or.inr hx))) m hm
    · intro h1 m hm
      rcases List.mem_append.1 hm with h3 | h3
      · exact h2.2 (h1 l List.mem_cons_self) m h3
      · exact hi3.2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) m h3

theorem cases_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) : ∀ (cs : List (List Lit)), (∀ c ∈ cs, LB n0 c) →
    ∀ n J, OK I n0 n J → Out I n0 n J (Names.cases T cs n)
      (fun J' N out => (∀ c ∈ out, LB N c) ∧ (Has I cs → Has J' out))
  | [], _, n, J, h =>
    ⟨J, Agree.refl _ _, Nat.le_refl _, h, fun _ hl => absurd hl List.not_mem_nil,
      fun ⟨_, hc, _⟩ => absurd hc List.not_mem_nil⟩
  | c :: cs, hb, n, J, h => by
    obtain ⟨J1, hA1, hle1, hO1, hb1, hi1⟩ := conj_spec hT c (hb c List.mem_cons_self) n J h
    obtain ⟨J2, hA2, hle2, hO2, hb2, hi2⟩ :=
      cases_spec hT cs (fun m hm => hb m (List.mem_cons_of_mem _ hm)) _ J1 hO1
    refine ⟨J2, hA1.trans (hA2.mono hle1), Nat.le_trans hle1 hle2, hO2, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb1.mono hle2
      · exact hb2 x hx
    · rintro ⟨x, hx, hh⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, all_agree hA2 hb1 (hi1.2 hh)⟩
      · obtain ⟨y, hy, hyh⟩ := hi2 ⟨x, hx, hh⟩
        exact ⟨y, List.mem_cons_of_mem _ hy, hyh⟩

/-- An implication holds. -/
abbrev Imp (J : Interp) (i : Impl) : Prop := (∀ q ∈ i.cond ++ i.prem, q.holds J) → i.concl.holds J

abbrev ImpLow (N : Nat) (i : Impl) : Prop := LB N (i.cond ++ i.prem) ∧ Low N i.concl

theorem impls_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) : ∀ (is : List Impl), (∀ i ∈ is, ImpLow n0 i) →
    ∀ n J, OK I n0 n J → Out I n0 n J (Names.impls T is n)
      (fun J' N out => (∀ i ∈ out, ImpLow N i) ∧ ((∀ i ∈ is, Imp I i) → ∀ i ∈ out, Imp J' i))
  | [], _, n, J, h =>
    ⟨J, Agree.refl _ _, Nat.le_refl _, h, fun _ hl => absurd hl List.not_mem_nil,
      fun _ _ hl => absurd hl List.not_mem_nil⟩
  | i :: is, hb, n, J, h => by
    obtain ⟨hbp, hbc⟩ := hb i List.mem_cons_self
    have hbd : LB n0 i.cond := fun q hq => hbp q (List.mem_append_left _ hq)
    have hbr : LB n0 i.prem := fun q hq => hbp q (List.mem_append_right _ hq)
    obtain ⟨J1, hA1, hle1, hO1, hb1, hi1⟩ := conj_spec hT i.prem hbr n J h
    obtain ⟨J2, hA2, hle2, hO2, hb2, hi2⟩ := conj_spec hT [i.concl]
      (fun m hm => by rw [List.mem_singleton.1 hm]; exact hbc) _ J1 hO1
    obtain ⟨J3, hA3, hle3, hO3, hb3, hi3⟩ :=
      impls_spec hT is (fun m hm => hb m (List.mem_cons_of_mem _ hm)) _ J2 hO2
    have hA13 := hA2.trans (hA3.mono hle2)
    refine ⟨J3, hA1.trans (hA13.mono hle1), Nat.le_trans hle1 (Nat.le_trans hle2 hle3), hO3, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        exact ⟨LB.append (hbd.mono hO3.le) (hb1.mono (Nat.le_trans hle2 hle3)), Low.mono (hb2 m hm) hle3⟩
      · exact hb3 x hx
    · intro hall x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        intro hprem
        have h1 : ∀ q ∈ i.cond ++ i.prem, q.holds I := by
          intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact (holds_agree hO3.base (hbd q hq)).1 (hprem q (List.mem_append_left _ hq))
          · exact hi1.1 (fun q hq => (holds_agree hA13 (hb1 q hq)).1
              (hprem q (List.mem_append_right _ hq))) q hq
        have h2 : i.concl.holds I := hall i List.mem_cons_self h1
        exact (holds_agree hA3 (hb2 m hm)).2
          (hi2.2 (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2) m hm)
      · exact hi3 (fun j hj => hall j (List.mem_cons_of_mem _ hj)) x hx

/-- What a definition's link says: `t` and the truth value `u` are alike or
different, where `t` is `True` exactly where `u` holds the variant `v`. -/
theorem link_iff {t u : Int} {v : Bool} {X : Prop} (h : (t = 0 ∧ X) ∨ (t = 1 ∧ ¬ X)) (hu : u = 0 ∨ u = 1)
    (hi : u = (if v = true then 0 else 1) ↔ X) : if v = true then t = u else t + u = 1 := by
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rcases hu with rfl | rfl <;> cases v <;> simp_all

theorem truthLit_lt {n : Nat} {a : Atom} (h : Low n (truthLit a true)) : a < n := by
  have h1 : (Affine.var a - Affine.ofConst 0).atoms = [a] := rfl
  have h2 : a ∈ (Affine.var a - Affine.ofConst 0).atoms := by
    rw [h1]
    exact List.mem_singleton.2 rfl
  exact h a h2

theorem link_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) {n : Names} {J : Interp} (h : OK I n0 n J) (t : Atom)
    {cs : List (List Lit)} (hb : ∀ c ∈ cs, LB n.next c) (l m : Lit) :
    Out I n0 n J (Names.link T t cs n l m)
      (fun J' N out => (∀ c ∈ out, LB N c) ∧ (Has J cs → Has J' out)) := by
  have same : Out I n0 n J (cs, n)
      (fun J' N out => (∀ c ∈ out, LB N c) ∧ (Has J cs → Has J' out)) :=
    ⟨J, Agree.refl _ _, Nat.le_refl _, h, hb, fun x => x⟩
  unfold Names.link
  by_cases hc : cs = [[truthLit t true, l], [truthLit t false, m]] ∧ (m = n.flip T l ∨ l = n.flip T m)
  · rw [ite_eq_left hc]
    cases hv : n.value T l with
    | none => exact same
    | some r =>
      obtain ⟨hcs, hm⟩ := hc
      subst hcs
      have hb1 := hb _ List.mem_cons_self
      have ht : t < n.next := truthLit_lt (hb1 _ List.mem_cons_self)
      have hlm : m.holds J ↔ ¬ l.holds J := by
        rcases hm with hm | hm
        · rw [hm]
          exact flip_holds hT h (Agree.refl _ _) l
        · have h1 := flip_holds hT h (Agree.refl _ _) m
          rw [← hm] at h1
          exact ⟨fun x y => h1.1 y x, fun x => Classical.byContradiction fun y => x (h1.2 y)⟩
      obtain ⟨J', hA, hle, hO, hu, htv, hiff⟩ :=
        value_spec hT h (hb1 l (List.mem_cons_of_mem _ List.mem_cons_self)) hv
      refine ⟨J', hA, hle, hO, ?_, ?_⟩
      · intro c hc x hx
        rw [List.mem_singleton.1 hc] at hx
        rw [List.mem_singleton.1 hx]
        exact alike_low _ (Nat.lt_of_lt_of_le ht hle) hu
      · rintro ⟨c, hc, hh⟩
        refine ⟨_, List.mem_singleton.2 rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.1 hx, alike_holds, hA.val t ht]
        have h1 : (J.val t = 0 ∧ l.holds J) ∨ (J.val t = 1 ∧ ¬ l.holds J) := by
          rcases List.mem_cons.1 hc with rfl | hc
          · exact Or.inl ⟨(truthLit_true J t).1 (hh _ List.mem_cons_self),
              hh l (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          · rw [List.mem_singleton.1 hc] at hh
            exact Or.inr ⟨(truthLit_false J t).1 (hh _ List.mem_cons_self),
              hlm.1 (hh m (List.mem_cons_of_mem _ List.mem_cons_self))⟩
        exact link_iff h1 htv hiff
  · rw [ite_eq_right hc]
    exact same

theorem defns_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) : ∀ (ds : List Def),
    (∀ d ∈ ds, ∀ c ∈ d.cases, LB n0 c) → ∀ n J, OK I n0 n J → Out I n0 n J (Names.defns T ds n)
      (fun J' N out => (∀ d ∈ out, ∀ c ∈ d.cases, LB N c) ∧
        ((∀ d ∈ ds, Has I d.cases) → ∀ d ∈ out, Has J' d.cases))
  | [], _, n, J, h =>
    ⟨J, Agree.refl _ _, Nat.le_refl _, h, fun _ hl => absurd hl List.not_mem_nil,
      fun _ _ hl => absurd hl List.not_mem_nil⟩
  | d :: ds, hb, n, J, h => by
    obtain ⟨J1, hA1, hle1, hO1, hb1, hi1⟩ := cases_spec hT d.cases (hb d List.mem_cons_self) n J h
    obtain ⟨J3, hA3, hle3, hO3, hb3, hi3⟩ := link_spec hT hO1 d.atom hb1
      (secondOf (Names.cases T d.cases n).1 0) (secondOf (Names.cases T d.cases n).1 1)
    obtain ⟨J2, hA2, hle2, hO2, hb2, hi2⟩ :=
      defns_spec hT ds (fun m hm => hb m (List.mem_cons_of_mem _ hm)) _ J3 hO3
    refine ⟨J2, hA1.trans ((hA3.trans (hA2.mono hle3)).mono hle1),
      Nat.le_trans hle1 (Nat.le_trans hle3 hle2), hO2, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact fun c hc => (hb3 c hc).mono hle2
      · exact hb2 x hx
    · intro hall x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact has_agree hA2 hb3 (hi3 (hi1 (hall d List.mem_cons_self)))
      · exact hi2 (fun y hy => hall y (List.mem_cons_of_mem _ hy)) x hx

theorem choices_spec (hT : ∀ a ∈ T, a < n0 ∧ TV I a) : ∀ (ds : List Choice),
    (∀ d ∈ ds, ∀ c ∈ d.cases, LB n0 c) → ∀ n J, OK I n0 n J → Out I n0 n J (Names.choices T ds n)
      (fun J' N out => (∀ d ∈ out, ∀ c ∈ d.cases, LB N c) ∧
        ((∀ d ∈ ds, Has I d.cases) → ∀ d ∈ out, Has J' d.cases))
  | [], _, n, J, h =>
    ⟨J, Agree.refl _ _, Nat.le_refl _, h, fun _ hl => absurd hl List.not_mem_nil,
      fun _ _ hl => absurd hl List.not_mem_nil⟩
  | d :: ds, hb, n, J, h => by
    obtain ⟨J1, hA1, hle1, hO1, hb1, hi1⟩ := cases_spec hT d.cases (hb d List.mem_cons_self) n J h
    obtain ⟨J2, hA2, hle2, hO2, hb2, hi2⟩ :=
      choices_spec hT ds (fun m hm => hb m (List.mem_cons_of_mem _ hm)) _ J1 hO1
    refine ⟨J2, hA1.trans (hA2.mono hle1), Nat.le_trans hle1 hle2, hO2, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact fun c hc => (hb1 c hc).mono hle2
      · exact hb2 x hx
    · intro hall x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact has_agree hA2 hb1 (hi1 (hall d List.mem_cons_self))
      · exact hi2 (fun y hy => hall y (List.mem_cons_of_mem _ hy)) x hx

end

/-- Naming the combinations of a problem made true gives one made true at an
extended valuation. -/
theorem name_ext {st : St} {J : Interp} (hG : Good st J) {T : List Atom}
    (hT : ∀ a ∈ T, a < st.next ∧ TV J a) : ∃ J', Agree st.next J J' ∧ (st.name T).Holds J' := by
  obtain ⟨hB, hr, hl, hi, hd, hc⟩ := hG
  have h0 : OK J st.next ⟨st.next, [], [], []⟩ J :=
    ⟨Agree.refl _ _, Nat.le_refl _, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨J1, _, _, hO1, hb1, hi1⟩ :=
    conj_spec hT st.lits (fun l h => hB.lits l (List.mem_append_left _ h)) _ J h0
  obtain ⟨J2, hA2, hle2, hO2, hb2, hi2⟩ :=
    impls_spec hT st.facts (fun i h => hB.impls i (List.mem_append_left _ h)) _ J1 hO1
  obtain ⟨J3, hA3, hle3, hO3, hb3, hi3⟩ :=
    impls_spec hT st.insts (fun i h => hB.impls i (List.mem_append_right _ h)) _ J2 hO2
  obtain ⟨J4, hA4, hle4, hO4, hb4, hi4⟩ := defns_spec hT st.defs hB.defs _ J3 hO3
  obtain ⟨J5, hA5, _, hO5, _, hi5⟩ := choices_spec hT st.choices hB.choices _ J4 hO4
  have hA35 := hA4.trans (hA5.mono hle4)
  have hA25 := hA3.trans (hA35.mono hle3)
  have hA15 := hA2.trans (hA25.mono hle2)
  have himp : ∀ {N : Nat} {K : Interp}, Agree N K J5 → ∀ {is : List Impl}, (∀ i ∈ is, ImpLow N i) →
      (∀ i ∈ is, Imp K i) → ∀ i ∈ is, Imp J5 i := by
    intro N K hA is hb h i him hprem
    exact (holds_agree hA (hb i him).2).2
      (h i him (fun q hq => (holds_agree hA ((hb i him).1 q hq)).1 (hprem q hq)))
  refine ⟨J5, hO5.base, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrm
    obtain ⟨h1, h2⟩ := hB.reads r hrm
    have hp : r.path.map (Step.val J5.val) = r.path.map (Step.val J.val) :=
      path_congr (fun a ha => hO5.base.val a (h2 a ha))
    rw [hO5.base.val _ h1, hp, hO5.base.mem]
    exact hr r hrm
  · intro l hlm
    rcases List.mem_append.1 hlm with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact all_agree hA15 hb1 (hi1.2 (fun m hm => hl m (List.mem_append_left _ hm))) l h2
      · exact (hO5.lits l h2).2
    · exact (holds_agree hO5.base (hB.lits l (List.mem_append_right _ h1))).2
        (hl l (List.mem_append_right _ h1))
  · intro i him
    rcases List.mem_append.1 him with h1 | h1
    · exact himp hA25 hb2 (hi2 (fun j hj => hi j (List.mem_append_left _ hj))) i h1
    · exact himp hA35 hb3 (hi3 (fun j hj => hi j (List.mem_append_right _ hj))) i h1
  · intro d hdm
    rcases List.mem_append.1 hdm with h1 | h1
    · exact has_agree hA5 (hb4 d h1) (hi4 hd d h1)
    · exact (hO5.defs d h1).2
  · exact hi5 hc

theorem mem_truthTags {rs : List (Atom × Int × Int)} {a : Atom} (h : a ∈ truthTags rs) :
    (a, 0, 1) ∈ rs := by
  unfold truthTags at h
  obtain ⟨⟨b, lo, hi⟩, hr, hs⟩ := List.mem_filterMap.1 h
  dsimp only at hs
  split at hs
  · rename_i hc
    cases hs
    obtain ⟨rfl, rfl⟩ := hc
    exact hr
  · cases hs

/-- The tags whose type's range is 0 and 1 have one of the two in every model
of the problem. -/
theorem truthTags_tv {p : Problem} {I : Interp} (hM : Model p I) {a : Atom}
    (h : a ∈ truthTags p.ranges) : TV I a := by
  have h1 := hM.ranges _ (mem_truthTags h)
  have h2 : (0 : Int) ≤ I.val a := h1.1
  have h3 : I.val a ≤ 1 := h1.2
  show I.val a = 0 ∨ I.val a = 1
  omega

/-- Steps 1 and 2 complete a problem made true, its combinations named, into
one made true at an extended valuation. -/
theorem elaborate_ext {p : Problem} {u : Use} {I : Interp} (hW : p.WellFormed) (hM : Model p I)
    (hU : Use.Holds u p.goal I) : ∃ J, (elaborate p u).st.Holds J ∧ Agree p.next I J := by
  obtain ⟨J, hG, hle, hA⟩ := complete_ext hW hM hU
  obtain ⟨J', hA', hH⟩ := name_ext hG (T := truthTags p.ranges) (fun a ha => by
    have h1 : a < p.next := ranges_lt hW (mem_truthTags ha)
    refine ⟨Nat.lt_of_lt_of_le h1 hle, ?_⟩
    show J.val a = 0 ∨ J.val a = 1
    rw [hA.val a h1]
    exact truthTags_tv hM ha)
  exact ⟨J', hH, hA.trans (hA'.mono hle)⟩

/-! ## Every disjunction named stays opened by its members -/

/-- Every named disjunction has the definition that it holds `False` or one of
its members holds. -/
abbrev AnyDef (n : Names) : Prop :=
  ∀ ms a, (Comb.any ms, a) ∈ n.keys → (⟨a, [truthLit a false] :: ms.flatMap sides⟩ : Def) ∈ n.defs

/-- A naming step keeps every definition, and each named disjunction's among
them. -/
abbrev Keeps (n n' : Names) : Prop := (AnyDef n → AnyDef n') ∧ ∀ d ∈ n.defs, d ∈ n'.defs

theorem Keeps.refl (n : Names) : Keeps n n := ⟨fun h => h, fun _ h => h⟩

theorem Keeps.trans {n n' n'' : Names} (h : Keeps n n') (h' : Keeps n' n'') : Keeps n n'' :=
  ⟨fun x => h'.1 (h.1 x), fun d hd => h'.2 d (h.2 d hd)⟩

theorem any_keeps (T : List Atom) (n : Names) (ms : List Lit) : Keeps n (n.any T ms).2 := by
  unfold Names.any
  cases n.known (.any ms) with
  | some k => exact Keeps.refl n
  | none =>
    refine ⟨fun h ns a hk => ?_, fun d hd => List.mem_append_left _ hd⟩
    rcases List.mem_append.1 hk with h1 | h1
    · exact List.mem_append_left _ (h ns a h1)
    · rw [List.mem_singleton] at h1
      cases h1
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))

theorem odd_keeps (n : Names) (a b : Atom) : Keeps n (n.odd a b).2 := by
  unfold Names.odd
  cases n.known (.odd a b) with
  | some k => exact Keeps.refl n
  | none =>
    refine ⟨fun h ns x hk => ?_, fun d hd => List.mem_append_left _ hd⟩
    rcases List.mem_append.1 hk with h1 | h1
    · exact List.mem_append_left _ (h ns x h1)
    · rw [List.mem_singleton] at h1
      cases h1

theorem value_keeps {T : List Atom} {n : Names} {l : Lit} {r : (Atom × Bool) × Names}
    (hr : n.value T l = some r) : Keeps n r.2 := by
  cases l with
  | eq e =>
    cases h2 : testedIn (n.isTruth T) e with
    | some ab =>
      have h3 : some (ab, n) = some r := by
        rw [← hr]
        simp only [Names.value, h2]
      cases h3
      exact Keeps.refl n
    | none =>
      cases h4 : pairedIn (n.isTruth T) e with
      | none => simp [Names.value, h2, h4] at hr
      | some abs =>
        obtain ⟨a, b, s⟩ := abs
        have h3 : some (((n.odd a b).1, !s), (n.odd a b).2) = some r := by
          rw [← hr]
          simp only [Names.value, h2, h4]
        cases h3
        exact odd_keeps n a b
  | _ => simp [Names.value] at hr

theorem link_keeps (T : List Atom) (t : Atom) (cs : List (List Lit)) (n : Names) (l m : Lit) :
    Keeps n (Names.link T t cs n l m).2 := by
  unfold Names.link
  by_cases hc : cs = [[truthLit t true, l], [truthLit t false, m]] ∧ (m = n.flip T l ∨ l = n.flip T m)
  · rw [ite_eq_left hc]
    cases hv : n.value T l with
    | none => exact Keeps.refl n
    | some r => exact value_keeps hv
  · rw [ite_eq_right hc]
    exact Keeps.refl n

theorem side_keeps (T : List Atom) (n : Names) (l : Lit) : Keeps n (n.side T l).2 := by
  unfold Names.side
  cases h1 : n.value T l with
  | some r => exact value_keeps h1
  | none =>
    cases n.known (.alone l) with
    | some k => exact Keeps.refl n
    | none =>
      cases n.known (.alone (n.flip T l)) with
      | some k => exact Keeps.refl n
      | none =>
        refine ⟨fun h ns a hk => ?_, fun d hd => List.mem_append_left _ hd⟩
        rcases List.mem_append.1 hk with h1 | h1
        · exact List.mem_append_left _ (h ns a h1)
        · rw [List.mem_singleton] at h1
          cases h1

theorem single_keeps (T : List Atom) (n : Names) (dis : Bool) (ms : List Lit) :
    Keeps n (n.single T dis ms).2 := by
  unfold Names.single
  cases oneOf ms with
  | some l => exact Keeps.refl n
  | none =>
    cases dis with
    | true => exact any_keeps T n _
    | false => exact any_keeps T n _

theorem absorb_keeps (T : List Atom) (dis : Bool) (r : (Bool × List Lit) × Names) :
    Keeps r.2 (Names.absorb T dis r).2 := by
  unfold Names.absorb
  by_cases hd : r.1.1 = dis
  · simp only [hd, ite_true]
    exact Keeps.refl _
  · simp only [hd, ite_false]
    exact single_keeps T _ _ _

theorem both_keeps (T : List Atom) (dis : Bool) {f g : Names → (Bool × List Lit) × Names}
    (hf : ∀ n, Keeps n (f n).2) (hg : ∀ n, Keeps n (g n).2) (n : Names) :
    Keeps n (Names.both T dis f g n).2 :=
  ((hf n).trans (absorb_keeps T dis (f n))).trans
    ((hg _).trans (absorb_keeps T dis (g (Names.absorb T dis (f n)).2)))

theorem sideOf_keeps (T : List Atom) (r : (Bool × List Lit) × Names) :
    Keeps r.2 (Names.sideOf T r).2 :=
  (single_keeps T r.2 r.1.1 r.1.2).trans (side_keeps T _ _)

theorem row_keeps (T : List Atom) (l : Lit) : ∀ pol n, Keeps n (Names.row T l pol n).2 := by
  induction l with
  | band a b iha ihb => exact fun pol n => both_keeps T (!pol) (iha pol) (ihb pol) n
  | bor a b iha ihb => exact fun pol n => both_keeps T pol (iha pol) (ihb pol) n
  | bnot a iha => exact fun pol n => iha (!pol) n
  | bxor a b iha ihb =>
    exact fun pol n => (((iha true n).trans (sideOf_keeps T _)).trans
      ((ihb true _).trans (sideOf_keeps T _))).trans (odd_keeps _ _ _)
  | _ => exact fun pol n => Keeps.refl n

theorem conj_keeps (T : List Atom) : ∀ ls n, Keeps n (Names.conj T ls n).2
  | [], n => Keeps.refl n
  | l :: ls, n => ((row_keeps T l true n).trans (absorb_keeps T false _)).trans (conj_keeps T ls _)

theorem cases_keeps (T : List Atom) : ∀ cs n, Keeps n (Names.cases T cs n).2
  | [], n => Keeps.refl n
  | c :: cs, n => (conj_keeps T c n).trans (cases_keeps T cs _)

theorem impls_keeps (T : List Atom) : ∀ is n, Keeps n (Names.impls T is n).2
  | [], n => Keeps.refl n
  | i :: is, n => ((conj_keeps T i.prem n).trans (conj_keeps T [i.concl] _)).trans (impls_keeps T is _)

theorem defns_keeps (T : List Atom) : ∀ ds n, Keeps n (Names.defns T ds n).2
  | [], n => Keeps.refl n
  | d :: ds, n => ((cases_keeps T d.cases n).trans (link_keeps T d.atom _ _ _ _)).trans (defns_keeps T ds _)

theorem choices_keeps (T : List Atom) : ∀ ds n, Keeps n (Names.choices T ds n).2
  | [], n => Keeps.refl n
  | d :: ds, n => (cases_keeps T d.cases n).trans (choices_keeps T ds _)

/-- The value of a disjunction is opened by members of that disjunction. -/
theorem any_opened (T : List Atom) {n : Names} (h : AnyDef n) (ms : List Lit) :
    ∃ ns : List Lit, (∀ m ∈ ns, m ∈ ms) ∧
      (⟨(n.any T ms).1, [truthLit (n.any T ms).1 false] :: ns.flatMap sides⟩ : Def) ∈
        (n.any T ms).2.defs := by
  unfold Names.any
  cases hk : n.known (.any ms) with
  | some k =>
    obtain ⟨hmem, hs⟩ := known_some hk
    obtain ⟨c, a⟩ := k
    cases c with
    | any ns =>
      exact ⟨ns, fun m hm => List.contains_iff_mem.1
        (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hs).1 m hm), h ns a hmem⟩
    | odd _ _ => exact absurd (show false = true from hs) (by decide)
    | alone _ => exact absurd (show false = true from hs) (by decide)
  | none =>
    exact ⟨ms, fun _ hm => hm,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))⟩

/-- The last relation of a conjunction gives it its own row, named after the
others' rows. -/
theorem conj_snoc (T : List Atom) (l : Lit) : ∀ (ls : List Lit) (n : Names),
    Names.conj T (ls ++ [l]) n =
      ((Names.conj T ls n).1 ++
          (Names.absorb T false (Names.row T l true (Names.conj T ls n).2)).1,
        (Names.absorb T false (Names.row T l true (Names.conj T ls n).2)).2)
  | [], n => by simp [Names.conj]
  | x :: ls, n => by simp [Names.conj, conj_snoc T l ls]

end Kernel.Der.NamesProof

namespace Kernel

open Der

/-- DER-1 steps 1 and 2 lose no solution: a valuation that makes a
well-formed problem and its obligation's use true extends, on the atoms the
derivation introduces, to one that makes the completed problem true. -/
theorem derElaborationSound : DerElaborationSound := by
  intro p u I hW hM hU
  obtain ⟨J, hH, hA⟩ := Der.NamesProof.elaborate_ext hW hM hU
  exact ⟨J, hH, hA.val, hA.dom, hA.mem⟩

end Kernel
