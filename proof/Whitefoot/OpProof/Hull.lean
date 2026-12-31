module

public import Whitefoot.OpProof.Common

/-!
# The proofs of part L5: the corner hulls, OP-18's interval and two judgments

The proofs of `CornerHullExact`, `SingletonHullIsValue`, `IntervalSound`,
`GenericConversionJudgmentSound` and `DecidedTestRemovalKeepsFacts`, which take
no other statement as a premise
(`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs"). The lemmas they read lie in `Kernel.HullProof`.

- A corner hull is exact: from operand values drawn from the parts, moving one
  operand at a time to the end of its part on the side its direction selects
  stays in the parts and does not raise the expression, and ends at a corner;
  so the least corner value bounds the expression from below, and, applied to
  its negation, the greatest from above. Each corner is drawn from the parts,
  each part being nonempty.
- `searchMax` keeps p holding at its lower end and failing just above its upper
  end, and K + 2 halvings cover a range of 2^K values, so it gives the greatest
  place p holds; monotonicity makes p fail at every greater place. The upper
  end of OP-18's interval is that search over the negated coordinate.
- The two judgments are read off their definitions.
-/

@[expose] public section


namespace Kernel

namespace HullProof

/-! ## Operand values drawn from parts -/

theorem inParts_nil {xs : List Int} (h : InParts [] xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact absurd h.1 (by simp only [List.length_cons, List.length_nil]; omega)

theorem inParts_nil_nil : InParts [] [] := ⟨rfl, fun p hp => by simp at hp⟩

/-- Operand values drawn from parts, one operand at a time. -/
theorem inParts_cons {p : List Itv} {ps : List (List Itv)} {x : Int} {xs : List Int} :
    InParts (p :: ps) (x :: xs) ↔ (∃ i ∈ p, i.mem x = true) ∧ InParts ps xs := by
  constructor
  · rintro ⟨hl, hm⟩
    refine ⟨hm (x, p) (by simp), ?_, fun q hq => hm q (by simp [hq])⟩
    simp only [List.length_cons] at hl
    omega
  · rintro ⟨h0, hl, hm⟩
    refine ⟨by simp only [List.length_cons]; omega, fun q hq => ?_⟩
    rw [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h0
    · exact hm q hq

/-! ## Endpoints and corners -/

theorem mem_endpoints {p : List Itv} {e : Int} (h : e ∈ endpoints p) :
    ∃ i ∈ p, e = i.lo ∨ e = i.hi := by
  unfold endpoints at h
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp h
  refine ⟨i, hi, ?_⟩
  simpa using he

theorem lo_mem_endpoints {p : List Itv} {i : Itv} (h : i ∈ p) : i.lo ∈ endpoints p := by
  unfold endpoints
  exact List.mem_flatMap.mpr ⟨i, h, by simp⟩

theorem hi_mem_endpoints {p : List Itv} {i : Itv} (h : i ∈ p) : i.hi ∈ endpoints p := by
  unfold endpoints
  exact List.mem_flatMap.mpr ⟨i, h, by simp⟩

theorem cons_mem_corners {xs : List Int} {rest : List (List Int)} {x : Int} {c : List Int}
    (hx : x ∈ xs) (hc : c ∈ corners rest) : x :: c ∈ corners (xs :: rest) := by
  simp only [corners]
  exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

theorem mem_corners_cons {xs : List Int} {rest : List (List Int)} {c : List Int}
    (h : c ∈ corners (xs :: rest)) : ∃ x ∈ xs, ∃ c' ∈ corners rest, c = x :: c' := by
  simp only [corners] at h
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp h
  obtain ⟨c', hc', e⟩ := List.mem_map.mp hc
  exact ⟨x, hx, c', hc', e.symm⟩

/-- A corner of nonempty parts is drawn from the parts. -/
theorem corner_inParts : ∀ (parts : List (List Itv)) (c : List Int),
    (∀ p ∈ parts, ∀ i ∈ p, i.lo ≤ i.hi) → c ∈ corners (parts.map endpoints) → InParts parts c
  | [], c, _, hc => by
    have e : c = [] := by simpa [corners] using hc
    subst e
    exact inParts_nil_nil
  | p :: ps, c, hne, hc => by
    rw [List.map_cons] at hc
    obtain ⟨x, hx, c', hc', rfl⟩ := mem_corners_cons hc
    refine inParts_cons.mpr ⟨?_, corner_inParts ps c' (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hc'⟩
    obtain ⟨i, hi, he⟩ := mem_endpoints hx
    have hle := hne p List.mem_cons_self i hi
    refine ⟨i, hi, Itv.mem_iff.mpr ?_⟩
    rcases he with e | e <;> rw [e] <;> constructor <;> omega

/-! ## Monotone expressions -/

/-- An expression monotone on parts, its first operand fixed at a value drawn
from its parts, is monotone on the other operands' parts. -/
theorem monotone_tail {g : List Int → Int} {p : List Itv} {ps : List (List Itv)} {x0 : Int}
    (hm : MonotoneOnParts g (p :: ps)) (hx0 : ∃ i ∈ p, i.mem x0 = true) :
    MonotoneOnParts (fun ys => g (x0 :: ys)) ps := by
  intro k q P base hq hP hb
  have hq' : (p :: ps)[k + 1]? = some q := by first | exact hq | simpa using hq
  rcases hm (k + 1) q P (x0 :: base) hq' hP (inParts_cons.mpr ⟨hx0, hb⟩) with h | h
  · refine Or.inl fun x y hx hy hxy => ?_
    have e : ∀ z, (x0 :: base).set (k + 1) z = x0 :: base.set k z := fun _ => by
      first | rfl | simp
    have h' := h x y hx hy hxy
    rw [e, e] at h'
    exact h'
  · refine Or.inr fun x y hx hy hxy => ?_
    have e : ∀ z, (x0 :: base).set (k + 1) z = x0 :: base.set k z := fun _ => by
      first | rfl | simp
    have h' := h x y hx hy hxy
    rw [e, e] at h'
    exact h'

/-- The negation of an expression monotone on parts is monotone on them. -/
theorem monotone_neg {g : List Int → Int} {parts : List (List Itv)} (hm : MonotoneOnParts g parts) :
    MonotoneOnParts (fun xs => -g xs) parts := by
  intro k p P base hp hP hb
  rcases hm k p P base hp hP hb with h | h
  · exact Or.inr fun x y hx hy hxy => Int.neg_le_neg (h x y hx hy hxy)
  · exact Or.inl fun x y hx hy hxy => Int.neg_le_neg (h x y hx hy hxy)

/-- At operand values drawn from nonempty parts, an expression monotone on
them is at least its value at some corner: each operand in turn, the later
ones already at corners, moves to the end of its part that does not raise the
expression. -/
theorem descent : ∀ (parts : List (List Itv)) (g : List Int → Int) (xs : List Int),
    MonotoneOnParts g parts → (∀ p ∈ parts, ∀ i ∈ p, i.lo ≤ i.hi) → InParts parts xs →
      ∃ c ∈ corners (parts.map endpoints), g c ≤ g xs
  | [], g, xs, _, _, hx => by
    have e := inParts_nil hx
    subst e
    exact ⟨[], by simp [corners], Int.le_refl _⟩
  | p :: ps, g, xs, hm, hne, hx => by
    cases xs with
    | nil => exact absurd hx.1 (by simp only [List.length_cons, List.length_nil]; omega)
    | cons x0 xs' =>
      obtain ⟨⟨P, hP, hPx⟩, hx'⟩ := inParts_cons.mp hx
      have hne' : ∀ q ∈ ps, ∀ i ∈ q, i.lo ≤ i.hi := fun q hq => hne q (List.mem_cons_of_mem _ hq)
      obtain ⟨c', hc', hle'⟩ :=
        descent ps (fun ys => g (x0 :: ys)) xs' (monotone_tail hm ⟨P, hP, hPx⟩) hne' hx'
      have h2 : g (x0 :: c') ≤ g (x0 :: xs') := hle'
      have hb : InParts (p :: ps) (x0 :: c') :=
        inParts_cons.mpr ⟨⟨P, hP, hPx⟩, corner_inParts ps c' hne' hc'⟩
      have hPne : P.lo ≤ P.hi := hne p List.mem_cons_self P hP
      have hlo : P.mem P.lo = true := Itv.mem_iff.mpr ⟨Int.le_refl _, hPne⟩
      have hhi : P.mem P.hi = true := Itv.mem_iff.mpr ⟨hPne, Int.le_refl _⟩
      obtain ⟨hPx1, hPx2⟩ := Itv.mem_iff.mp hPx
      have h0 : (p :: ps)[0]? = some p := by first | rfl | simp
      rw [List.map_cons]
      rcases hm 0 p P (x0 :: c') h0 hP hb with h | h
      · have h1 : g (P.lo :: c') ≤ g (x0 :: c') := h P.lo x0 hlo hPx hPx1
        exact ⟨P.lo :: c', cons_mem_corners (lo_mem_endpoints hP) hc', Int.le_trans h1 h2⟩
      · have h1 : g (P.hi :: c') ≤ g (x0 :: c') := h x0 P.hi hPx hhi hPx2
        exact ⟨P.hi :: c', cons_mem_corners (hi_mem_endpoints hP) hc', Int.le_trans h1 h2⟩

/-! ## The least and the greatest of a list -/

theorem min_or (a b : Int) : min a b = a ∨ min a b = b := by
  by_cases h : a ≤ b
  · left
    first | exact Int.min_eq_left h | omega
  · right
    first | exact Int.min_eq_right (by omega) | omega

theorem max_or (a b : Int) : max a b = a ∨ max a b = b := by
  by_cases h : b ≤ a
  · left
    first | exact Int.max_eq_left h | omega
  · right
    first | exact Int.max_eq_right (by omega) | omega

/-- A fold by an operation that keeps one of its arguments gives a value of
the list. -/
theorem foldl_mem {f : Int → Int → Int} (hf : ∀ a b, f a b = a ∨ f a b = b) :
    ∀ (xs : List Int) (x : Int), xs.foldl f x ∈ x :: xs
  | [], x => by simp
  | z :: zs, x => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (foldl_mem hf zs (f x z)) with h | h
    · rw [h]
      rcases hf x z with e | e
      · rw [e]
        exact List.mem_cons_self
      · rw [e]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- A fold by an operation at most each argument is at most each value of the
list. -/
theorem foldl_le {f : Int → Int → Int} (hf : ∀ a b, f a b ≤ a ∧ f a b ≤ b) :
    ∀ (xs : List Int) (x y : Int), y ∈ x :: xs → xs.foldl f x ≤ y
  | [], x, y, hy => by
    have e : y = x := List.mem_singleton.mp hy
    rw [e]
    exact Int.le_refl x
  | z :: zs, x, y, hy => by
    rw [List.foldl_cons]
    have ih := foldl_le hf zs (f x z) (f x z) List.mem_cons_self
    have h1 := hf x z
    rcases List.mem_cons.mp hy with h | h
    · rw [h]
      exact Int.le_trans ih h1.1
    · rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact Int.le_trans ih h1.2
      · exact foldl_le hf zs (f x z) y (List.mem_cons_of_mem _ h)

/-- A fold by an operation at least each argument is at least each value of the
list. -/
theorem le_foldl {f : Int → Int → Int} (hf : ∀ a b, a ≤ f a b ∧ b ≤ f a b) :
    ∀ (xs : List Int) (x y : Int), y ∈ x :: xs → y ≤ xs.foldl f x
  | [], x, y, hy => by
    have e : y = x := List.mem_singleton.mp hy
    rw [e]
    exact Int.le_refl x
  | z :: zs, x, y, hy => by
    rw [List.foldl_cons]
    have ih := le_foldl hf zs (f x z) (f x z) List.mem_cons_self
    have h1 := hf x z
    rcases List.mem_cons.mp hy with h | h
    · rw [h]
      exact Int.le_trans h1.1 ih
    · rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact Int.le_trans h1.2 ih
      · exact le_foldl hf zs (f x z) y (List.mem_cons_of_mem _ h)

/-! ## The corner hull's values -/

/-- A corner hull is the least and the greatest of the expression's values at
the corners, of which there is one at least. -/
theorem cornerHull_some {g : List Int → Int} {parts : List (List Itv)} {h : Itv}
    (hh : cornerHull g parts = some h) :
    ∃ x xs, (corners (parts.map endpoints)).map g = x :: xs ∧
      h = ⟨xs.foldl min x, xs.foldl max x⟩ := by
  cases hv : (corners (parts.map endpoints)).map g with
  | nil =>
    simp [cornerHull, hv] at hh
  | cons x xs =>
    refine ⟨x, xs, by first | rfl | exact hv, ?_⟩
    simp only [cornerHull, hv] at hh
    split at hh
    · exact (Option.some.inj hh).symm
    · cases hh

/-- At operands each of one value, every corner is those values. -/
theorem mem_corners_single :
    ∀ zs : List Int, zs ∈ corners ((zs.map fun z => [Itv.single z]).map endpoints)
  | [] => by simp [corners]
  | z :: zs => by
    simp only [List.map_cons]
    exact cons_mem_corners (lo_mem_endpoints (i := Itv.single z) (List.mem_singleton_self _))
      (mem_corners_single zs)

theorem eq_of_mem_corners_single : ∀ (zs c : List Int),
    c ∈ corners ((zs.map fun z => [Itv.single z]).map endpoints) → c = zs
  | [], c, hc => by simpa [corners] using hc
  | z :: zs, c, hc => by
    simp only [List.map_cons] at hc
    obtain ⟨x, hx, c', hc', rfl⟩ := mem_corners_cons hc
    obtain ⟨i, hi, he⟩ := mem_endpoints hx
    rw [List.mem_singleton] at hi
    subst hi
    have hxz : x = z := by rcases he with h | h <;> exact h
    rw [hxz, eq_of_mem_corners_single zs c' hc']

/-! ## Binary search -/

theorem searchMax_zero (p : Int → Bool) (lo hi : Int) : searchMax p 0 lo hi = lo := rfl

theorem searchMax_succ (p : Int → Bool) (fuel : Nat) (lo hi : Int) :
    searchMax p (fuel + 1) lo hi =
      if hi ≤ lo then lo
      else if p (lo + ((hi - lo + 1).toNat / 2 : Nat)) then
        searchMax p fuel (lo + ((hi - lo + 1).toNat / 2 : Nat)) hi
      else searchMax p fuel lo (lo + ((hi - lo + 1).toNat / 2 : Nat) - 1) := by
  first | rfl | simp only [searchMax]

/-- On [lo, hi], p holding at lo and failing at hi + 1, with at most 2^fuel
places, `searchMax` gives a place in [lo, hi] where p holds and fails at the
next. -/
theorem searchMax_spec (p : Int → Bool) : ∀ (fuel : Nat) (lo hi : Int),
    lo ≤ hi → hi - lo + 1 ≤ ((2 ^ fuel : Nat) : Int) → p lo = true → p (hi + 1) = false →
      lo ≤ searchMax p fuel lo hi ∧ searchMax p fuel lo hi ≤ hi ∧
        p (searchMax p fuel lo hi) = true ∧ p (searchMax p fuel lo hi + 1) = false
  | 0, lo, hi, hle, hsize, hlo, hhi => by
    rw [searchMax_zero]
    have h1 : ((2 ^ 0 : Nat) : Int) = 1 := by first | rfl | decide | simp
    have e : hi + 1 = lo + 1 := by omega
    rw [e] at hhi
    exact ⟨Int.le_refl lo, hle, hlo, hhi⟩
  | fuel + 1, lo, hi, hle, hsize, hlo, hhi => by
    rw [searchMax_succ]
    by_cases hlh : hi ≤ lo
    · rw [ite_eq_left hlh]
      have e : hi + 1 = lo + 1 := by omega
      rw [e] at hhi
      exact ⟨Int.le_refl lo, hle, hlo, hhi⟩
    · rw [ite_eq_right hlh]
      have hpow : ((2 ^ (fuel + 1) : Nat) : Int) = 2 * ((2 ^ fuel : Nat) : Int) := by
        first
          | (rw [Nat.pow_succ]; omega)
          | (simp only [Nat.pow_succ, Int.natCast_mul]; omega)
          | (simp [Nat.pow_succ]; omega)
      have hn : (((hi - lo + 1).toNat : Nat) : Int) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
      have hk1 : 2 * (((hi - lo + 1).toNat / 2 : Nat) : Int) ≤ hi - lo + 1 := by omega
      have hk2 : hi - lo + 1 ≤ 2 * (((hi - lo + 1).toNat / 2 : Nat) : Int) + 1 := by omega
      revert hk1 hk2
      generalize (hi - lo + 1).toNat / 2 = k
      intro hk1 hk2
      by_cases hp : p (lo + (k : Int)) = true
      · rw [ite_eq_left hp]
        obtain ⟨h1, h2, h3, h4⟩ :=
          searchMax_spec p fuel (lo + (k : Int)) hi (by omega) (by omega) hp hhi
        exact ⟨by omega, h2, h3, h4⟩
      · rw [ite_eq_right hp]
        have e : lo + (k : Int) - 1 + 1 = lo + (k : Int) := by omega
        have hp' : p (lo + (k : Int) - 1 + 1) = false := by
          rw [e]
          simpa using hp
        obtain ⟨h1, h2, h3, h4⟩ :=
          searchMax_spec p fuel lo (lo + (k : Int) - 1) (by omega) (by omega) hlo hp'
        exact ⟨h1, by omega, h3, h4⟩

/-- An integer type's range is nonempty and has at most 2^(K + 2) values. -/
theorem intTy_range (t : IntTy) :
    t.lo ≤ t.hi ∧ t.hi - t.lo + 1 ≤ ((2 ^ (t.bits + 2) : Nat) : Int) := by
  cases t <;> first
    | decide +kernel
    | decide
    | (simp [IntTy.lo, IntTy.hi, IntTy.bits, IntTy.signed] <;> omega)

/-! ## OP-18's interval -/

theorem isIntervalLo_of {refutes : List Rel → Bool} {facts : List Rel} {v : Term} {r : Int}
    (hm : ∀ c c', c ≤ c' → refutes (facts ++ [rLe v (tK (c' - 1))]) = true →
      refutes (facts ++ [rLe v (tK (c - 1))]) = true)
    (hr : refutes (facts ++ [rLe v (tK (r - 1))]) = true)
    (hr1 : refutes (facts ++ [rLe v (tK (r + 1 - 1))]) = false) :
    IsIntervalLo refutes facts v r := by
  unfold IsIntervalLo
  refine ⟨hr, fun c hc => ?_⟩
  cases hcv : refutes (facts ++ [rLe v (tK (c - 1))])
  · rfl
  · have h := hm (r + 1) c (by omega) hcv
    rw [h] at hr1
    cases hr1

theorem isIntervalHi_of {refutes : List Rel → Bool} {facts : List Rel} {v : Term} {s : Int}
    (hm : ∀ c c', c ≤ c' → refutes (facts ++ [rLe (tK (c + 1)) v]) = true →
      refutes (facts ++ [rLe (tK (c' + 1)) v]) = true)
    (hs : refutes (facts ++ [rLe (tK (-s + 1)) v]) = true)
    (hs1 : refutes (facts ++ [rLe (tK (-(s + 1) + 1)) v]) = false) :
    IsIntervalHi refutes facts v (-s) := by
  unfold IsIntervalHi
  refine ⟨hs, fun c hc => ?_⟩
  cases hcv : refutes (facts ++ [rLe (tK (c + 1)) v])
  · rfl
  · have h := hm c (-(s + 1)) (by omega) hcv
    rw [h] at hs1
    cases hs1

/-- The lower end `intervalOf` searches for is OP-18's lo. -/
theorem intervalLo_spec (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (t : IntTy)
    (hm : ∀ c c', c ≤ c' → refutes (facts ++ [rLe v (tK (c' - 1))]) = true →
      refutes (facts ++ [rLe v (tK (c - 1))]) = true)
    (hout : refutes (facts ++ [rLe v (tK (t.lo - 1))]) = true)
    (hin : refutes (facts ++ [rLe v (tK t.hi)]) = false) :
    IsIntervalLo refutes facts v
      (searchMax (fun c => refutes (facts ++ [rLe v (tK (c - 1))])) (t.bits + 2) t.lo t.hi) := by
  have e : t.hi + 1 - 1 = t.hi := by omega
  have hin' : refutes (facts ++ [rLe v (tK (t.hi + 1 - 1))]) = false := by
    rw [e]
    exact hin
  have hr := intTy_range t
  obtain ⟨-, -, h3, h4⟩ := searchMax_spec (fun c => refutes (facts ++ [rLe v (tK (c - 1))]))
    (t.bits + 2) t.lo t.hi hr.1 hr.2 hout hin'
  exact isIntervalLo_of hm h3 h4

/-- The upper end `intervalOf` searches for is OP-18's hi. -/
theorem intervalHi_spec (refutes : List Rel → Bool) (facts : List Rel) (v : Term) (t : IntTy)
    (hm : ∀ c c', c ≤ c' → refutes (facts ++ [rLe (tK (c + 1)) v]) = true →
      refutes (facts ++ [rLe (tK (c' + 1)) v]) = true)
    (hout : refutes (facts ++ [rLe (tK (t.hi + 1)) v]) = true)
    (hin : refutes (facts ++ [rLe (tK t.lo) v]) = false) :
    IsIntervalHi refutes facts v
      (-searchMax (fun c => refutes (facts ++ [rLe (tK (-c + 1)) v])) (t.bits + 2) (-t.hi) (-t.lo)) := by
  have e1 : -(-t.hi) + 1 = t.hi + 1 := by omega
  have e2 : -(-t.lo + 1) + 1 = t.lo := by omega
  have hout' : refutes (facts ++ [rLe (tK (-(-t.hi) + 1)) v]) = true := by
    rw [e1]
    exact hout
  have hin' : refutes (facts ++ [rLe (tK (-(-t.lo + 1) + 1)) v]) = false := by
    rw [e2]
    exact hin
  have hr := intTy_range t
  obtain ⟨-, -, h3, h4⟩ := searchMax_spec (fun c => refutes (facts ++ [rLe (tK (-c + 1)) v]))
    (t.bits + 2) (-t.hi) (-t.lo) (by omega) (by omega) hout' hin'
  exact isIntervalHi_of hm h3 h4

end HullProof

/-! ## The statements -/

theorem cornerHullExact : CornerHullExact := by
  intro g parts h hm hne hh
  obtain ⟨x, xs, hv, rfl⟩ := HullProof.cornerHull_some hh
  have hin : ∀ c ∈ corners (parts.map endpoints), g c ∈ x :: xs := fun c hc => by
    rw [← hv]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hval : ∀ z ∈ x :: xs, ∃ ys, InParts parts ys ∧ g ys = z := fun z hz => by
    rw [← hv] at hz
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hz
    exact ⟨c, HullProof.corner_inParts parts c hne hc, e⟩
  have hmin : ∀ y ∈ x :: xs, xs.foldl min x ≤ y :=
    HullProof.foldl_le (f := min) (fun a b => ⟨Int.min_le_left a b, Int.min_le_right a b⟩) xs x
  have hmax : ∀ y ∈ x :: xs, y ≤ xs.foldl max x :=
    HullProof.le_foldl (f := max) (fun a b => ⟨Int.le_max_left a b, Int.le_max_right a b⟩) xs x
  refine ⟨fun ys hys => ?_, ?_, ?_⟩
  · obtain ⟨c, hc, hle⟩ := HullProof.descent parts g ys hm hne hys
    obtain ⟨c', hc', hle'⟩ :=
      HullProof.descent parts (fun zs => -g zs) ys (HullProof.monotone_neg hm) hne hys
    have h1 := hmin (g c) (hin c hc)
    have h2 := hmax (g c') (hin c' hc')
    have h3 : -g c' ≤ -g ys := hle'
    apply Itv.mem_iff.mpr
    show xs.foldl min x ≤ g ys ∧ g ys ≤ xs.foldl max x
    constructor <;> omega
  · exact hval _ (HullProof.foldl_mem (f := min) HullProof.min_or xs x)
  · exact hval _ (HullProof.foldl_mem (f := max) HullProof.max_or xs x)

theorem singletonHullIsValue : SingletonHullIsValue := by
  intro g zs hfit
  have hall : ∀ y ∈ (corners ((zs.map fun z => [Itv.single z]).map endpoints)).map g, y = g zs := by
    intro y hy
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hy
    rw [← e, HullProof.eq_of_mem_corners_single zs c hc]
  cases hv : (corners ((zs.map fun z => [Itv.single z]).map endpoints)).map g with
  | nil =>
    have hm : g zs ∈ (corners ((zs.map fun z => [Itv.single z]).map endpoints)).map g :=
      List.mem_map.mpr ⟨zs, HullProof.mem_corners_single zs, rfl⟩
    rw [hv] at hm
    cases hm
  | cons x xs =>
    have hall' : ∀ y ∈ x :: xs, y = g zs := fun y hy => by
      first | exact hall y (hv ▸ hy) | exact hall y hy
    have hmin : xs.foldl min x = g zs := hall' _ (HullProof.foldl_mem (f := min) HullProof.min_or xs x)
    have hmax : xs.foldl max x = g zs := hall' _ (HullProof.foldl_mem (f := max) HullProof.max_or xs x)
    have hallfit : (x :: xs).all fitsI128 = true := by
      rw [List.all_eq_true]
      intro y hy
      rw [hall' y hy]
      exact hfit
    have hc : cornerHull g (zs.map fun z => [Itv.single z]) =
        if (x :: xs).all fitsI128 then some ⟨xs.foldl min x, xs.foldl max x⟩ else none := by
      simp only [cornerHull, hv]
    rw [hc, ite_eq_left hallfit, hmin, hmax]
    first | rfl | done

theorem intervalSound : IntervalSound := by
  intro refutes facts v t i hm1 hm2 hloOut hhiOut hhiIn hloIn hiv
  have hr : refutes facts = false := by
    cases h : refutes facts
    · rfl
    · simp [intervalOf, h] at hiv
  have hnr : ¬(refutes facts = true) := by simp [hr]
  unfold intervalOf at hiv
  rw [ite_eq_right hnr] at hiv
  have e := Option.some.inj hiv
  subst e
  exact ⟨HullProof.intervalLo_spec refutes facts v t hm1 hloOut hhiIn,
    HullProof.intervalHi_spec refutes facts v t hm2 hhiOut hloIn⟩

theorem genericConversionJudgmentSound : GenericConversionJudgmentSound := by
  refine ⟨?_, ?_⟩
  · intro bounds ts td constAt h p hp
    dsimp only [genericConv] at h
    split at h
    · rename_i h1
      have h2 := List.all_eq_true.mp h1 p hp
      obtain ⟨s, d⟩ := p
      exact Or.inl h2
    · split at h
      · rename_i h1
        have h2 := List.all_eq_true.mp h1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        obtain ⟨s, d⟩ := p
        exact Or.inr (by simpa using h2)
      · split at h <;> cases h
  · intro bounds ts td hasFact atPair h
    dsimp only [genericConvOpen] at h
    split at h
    · rename_i h1
      exact Or.inl h1
    · refine Or.inr fun p hp => ?_
      split at h
      · rename_i h1
        have h2 := List.all_eq_true.mp h1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        obtain ⟨s, d⟩ := p
        by_cases hc : cvtAlways s d = true
        · exact Or.inl hc
        · refine Or.inr ?_
          simpa [hc] using h2
      · split at h <;> cases h

theorem decidedTestRemovalKeepsFacts : DecidedTestRemovalKeepsFacts := by
  intro c st site p keeps h
  unfold judgeOp5 at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hd
    cases h
    simpa using hd
  split at h
  · rename_i hd
    cases h
    simpa using hd
  · cases h

end Kernel
