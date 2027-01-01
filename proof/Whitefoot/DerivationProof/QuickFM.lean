module

public import Std.Data.HashMap
public import Whitefoot.DerivationProof.FM

/-!
# Fourier-Motzkin elimination for compiled code

`fm` eliminates the atoms in the order a `TheoryChoice` gives and keeps every
row it derives, so the rows of a large set grow past use. `fmQuick` eliminates
the atom that leaves the fewest rows, and of the rows that are one row up to a
positive factor and their constants it keeps the one with the greatest
constant, which implies the others. Both find normal rows contradictory
exactly when they have no rational point, so they are equal
(`fmQuick_eq`), and compiled code that asks `theoryCanon` runs
`theoryCanonQuick` (`theoryCanon_eq_quick`).

The search may stop without an answer, where its step count runs out or no
atom is left to choose; `fm` then answers. So nothing has to be shown of the
order it takes.
-/

@[expose] public section


namespace Kernel.Der.FM

/-! ## Rows that are parallel -/

/-- What a row's coefficients are divided by: their greatest common divisor,
one for a constant row. -/
def weight (r : Affine) : Int := if r.coeffs.isEmpty then 1 else (r.gcdCoeffs : Int)

/-- A row's coefficients over their greatest common divisor, one list for all
parallel rows. -/
def direction (r : Affine) : List (Atom × Int) := r.coeffs.map fun t => (t.1, t.2 / weight r)

/-- Whether `q` is at least as strong as the parallel row `r`. -/
def covers (q r : Affine) : Bool := decide (r.const * weight q ≤ q.const * weight r)

/-- The strongest row met of each direction. -/
abbrev Strongest := Std.HashMap (List (Atom × Int)) Affine

def keepStrongest (m : Strongest) (r : Affine) : Strongest :=
  match m[direction r]? with
  | some q => if covers q r then m else m.insert (direction r) r
  | none => m.insert (direction r) r

/-- The rows with only the strongest of each set of parallel ones. -/
def prune (rows : List Affine) : List Affine :=
  ((rows.foldl keepStrongest ∅).toList).map (·.2)

theorem weight_pos {r : Affine} (hr : r.Normal) : 0 < weight r := by
  unfold weight
  cases hc : r.coeffs with
  | nil => simp
  | cons t rest =>
    have ht : t ∈ r.coeffs := by rw [hc]; exact List.mem_cons_self
    have hd := Affine.gcdCoeffs_dvd ht
    have hz := hr.2 t ht
    have hne : (r.gcdCoeffs : Int) ≠ 0 := fun h => hz (by rw [h] at hd; exact Int.zero_dvd.mp hd)
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    omega

theorem terms_direction (y : Atom → Int) (r : Affine) :
    weight r * Affine.terms y (direction r) = Affine.terms y r.coeffs := by
  have hd : ∀ t ∈ r.coeffs, weight r ∣ t.2 := by
    intro t ht
    unfold weight
    cases hc : r.coeffs with
    | nil => rw [hc] at ht; simp at ht
    | cons u rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      exact Affine.gcdCoeffs_dvd ht
  unfold direction
  generalize weight r = g at hd
  generalize r.coeffs = l at hd
  induction l with
  | nil => simp
  | cons t rest ih =>
    rw [List.map_cons, Affine.terms_cons, Affine.terms_cons, Int.mul_add,
      ih fun u hu => hd u (List.mem_cons_of_mem _ hu), ← Int.mul_assoc,
      Int.mul_ediv_cancel' (hd t List.mem_cons_self)]

/-- A point of a row is a point of each row it covers. -/
theorem covers_point {q r : Affine} (hq : q.Normal) (hr : r.Normal) (hd : direction q = direction r)
    (hc : covers q r = true) {y : Atom → Int} {d : Int} (h0 : 0 < d) (h : q.evalScaled y d ≤ 0) :
    r.evalScaled y d ≤ 0 := by
  have hwq := weight_pos hq
  have hwr := weight_pos hr
  have hle : r.const * weight q ≤ q.const * weight r := by simpa [covers] using hc
  rw [Affine.evalScaled_eq, ← terms_direction y q, hd] at h
  rw [Affine.evalScaled_eq, ← terms_direction y r]
  generalize Affine.terms y (direction r) = T at h ⊢
  have h1 := mul_mono (Int.le_of_lt hwr) h
  have h2 := mul_mono (Int.le_of_lt h0) hle
  refine le_of_mul_le hwq ?_
  rw [Int.add_mul] at h1 ⊢
  have q1 : r.const * d * weight q = r.const * weight q * d := Int.mul_right_comm _ _ _
  have q2 : q.const * d * weight r = q.const * weight r * d := Int.mul_right_comm _ _ _
  have q3 : weight r * T * weight q = weight q * T * weight r := by
    rw [Int.mul_right_comm (weight r), Int.mul_comm (weight r) (weight q), Int.mul_right_comm (weight q)]
  omega

/-- What `keepStrongest` keeps of the rows `seen`: rows of `seen` only, each
under its direction, and for each row seen one that covers it. -/
structure KeptOf (m : Strongest) (seen : List Affine) : Prop where
  row : ∀ k q, m[k]? = some q → q ∈ seen ∧ direction q = k
  cover : ∀ r ∈ seen, ∃ q, m[direction r]? = some q ∧ covers q r = true

theorem covers_self (r : Affine) : covers r r = true := by simp [covers]

/-- The cover of `r` by `q` and of `s` by `r` give the cover of `s` by `q`. -/
theorem covers_trans {q r s : Affine} (hq : 0 < weight q) (hr : 0 < weight r) (hs : 0 < weight s)
    (h1 : covers q r = true) (h2 : covers r s = true) : covers q s = true := by
  have e1 : r.const * weight q ≤ q.const * weight r := by simpa [covers] using h1
  have e2 : s.const * weight r ≤ r.const * weight s := by simpa [covers] using h2
  have m1 := mul_mono (Int.le_of_lt hs) e1
  have m2 := mul_mono (Int.le_of_lt hq) e2
  have q1 : s.const * weight r * weight q = s.const * weight q * weight r := Int.mul_right_comm _ _ _
  have q2 : r.const * weight s * weight q = r.const * weight q * weight s := Int.mul_right_comm _ _ _
  have q3 : q.const * weight r * weight s = q.const * weight s * weight r := Int.mul_right_comm _ _ _
  have : s.const * weight q ≤ q.const * weight s := le_of_mul_le hr (by omega)
  simpa [covers] using this

theorem keepStrongest_insert {m : Strongest} {seen : List Affine} (r : Affine)
    (hn : ∀ s ∈ seen ++ [r], s.Normal) (h : KeptOf m seen)
    (hold : ∀ q, m[direction r]? = some q → covers q r = false) :
    KeptOf (m.insert (direction r) r) (seen ++ [r]) := by
  refine ⟨fun k q hk => ?_, fun s hs => ?_⟩
  · rw [Std.HashMap.getElem?_insert] at hk
    by_cases he : direction r = k
    · simp only [he, beq_self_eq_true, ite_true, Option.some.injEq] at hk
      subst hk
      exact ⟨by simp, he⟩
    · simp only [beq_iff_eq, he, ite_false] at hk
      exact ⟨List.mem_append_left _ (h.row k q hk).1, (h.row k q hk).2⟩
  · rw [Std.HashMap.getElem?_insert]
    by_cases he : direction r = direction s
    · refine ⟨r, by simp [he], ?_⟩
      rcases List.mem_append.mp hs with hs' | hs'
      · obtain ⟨q, hq, hqs⟩ := h.cover s hs'
        have hqr := hold q (by rw [he]; exact hq)
        have hqn := hn q (List.mem_append_left _ (h.row _ q hq).1)
        have hrq : covers r q = true := by
          have : ¬ r.const * weight q ≤ q.const * weight r := by simpa [covers] using hqr
          simp only [covers, decide_eq_true_eq]
          omega
        exact covers_trans (weight_pos (hn r (by simp))) (weight_pos hqn) (weight_pos (hn s hs)) hrq hqs
      · rw [List.mem_singleton.mp hs']
        exact covers_self r
    · simp only [beq_iff_eq, he, ite_false]
      rcases List.mem_append.mp hs with hs' | hs'
      · exact h.cover s hs'
      · exact absurd (by rw [List.mem_singleton.mp hs']) he

theorem keepStrongest_kept {m : Strongest} {seen : List Affine} (r : Affine)
    (hn : ∀ s ∈ seen ++ [r], s.Normal) (h : KeptOf m seen) : KeptOf (keepStrongest m r) (seen ++ [r]) := by
  unfold keepStrongest
  split
  · rename_i q hq
    split
    · rename_i hc
      refine ⟨fun k p hk => ⟨List.mem_append_left _ (h.row k p hk).1, (h.row k p hk).2⟩, fun s hs => ?_⟩
      rcases List.mem_append.mp hs with hs' | hs'
      · exact h.cover s hs'
      · rw [List.mem_singleton.mp hs']
        exact ⟨q, hq, hc⟩
    · rename_i hc
      refine keepStrongest_insert r hn h fun p hp => ?_
      rw [hq] at hp
      cases hp
      simpa using hc
  · rename_i hq
    exact keepStrongest_insert r hn h fun p hp => by rw [hq] at hp; cases hp

theorem foldl_kept (rows : List Affine) : ∀ (m : Strongest) (seen : List Affine),
    (∀ s ∈ seen ++ rows, s.Normal) → KeptOf m seen → KeptOf (rows.foldl keepStrongest m) (seen ++ rows) := by
  induction rows with
  | nil => intro m seen _ h; simpa using h
  | cons r rest ih =>
    intro m seen hn h
    have e : seen ++ r :: rest = (seen ++ [r]) ++ rest := by simp
    rw [e] at hn ⊢
    exact ih _ _ hn (keepStrongest_kept r (fun s hs => hn s (List.mem_append_left _ hs)) h)

theorem prune_kept {rows : List Affine} (hn : ∀ r ∈ rows, r.Normal) :
    KeptOf (rows.foldl keepStrongest ∅) rows := by
  have h := foldl_kept rows ∅ [] (by simpa using hn) ⟨fun k q h => by simp at h, fun r h => by simp at h⟩
  simpa using h

theorem mem_prune {rows : List Affine} (q : Affine) :
    q ∈ prune rows ↔ ∃ k : List (Atom × Int), (rows.foldl keepStrongest (∅ : Strongest))[k]? = some q := by
  unfold prune
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, h, rfl⟩
    exact ⟨k, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h⟩
  · rintro ⟨k, h⟩
    exact ⟨(k, q), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩

/-- A row that is kept is one of the rows. -/
theorem prune_subset {rows : List Affine} (hn : ∀ r ∈ rows, r.Normal) : ∀ q ∈ prune rows, q ∈ rows := by
  intro q hq
  obtain ⟨k, hk⟩ := (mem_prune q).mp hq
  exact ((prune_kept hn).row k q hk).1

/-- Leaving out the rows that a parallel one implies keeps whether the rows
have a rational point. -/
theorem prune_exact {rows : List Affine} (hn : ∀ r ∈ rows, r.Normal) :
    Feasible (prune rows) ↔ Feasible rows := by
  have hk := prune_kept hn
  constructor
  · rintro ⟨y, d, hd, hall⟩
    refine ⟨y, d, hd, fun r hr => ?_⟩
    obtain ⟨q, hq, hc⟩ := hk.cover r hr
    obtain ⟨hqr, hdir⟩ := hk.row _ q hq
    exact covers_point (hn q hqr) (hn r hr) hdir hc hd (hall q ((mem_prune q).mpr ⟨_, hq⟩))
  · rintro ⟨y, d, hd, hall⟩
    exact ⟨y, d, hd, fun q hq => hall q (prune_subset hn q hq)⟩

/-! ## The elimination -/

/-- The atom whose elimination leaves the fewest rows: with `p` rows that
bound it from above and `n` from below, `p * n` come and `p + n` go. -/
def cheapest (rows : List Affine) : Option Atom :=
  let counts : Std.HashMap Atom (Int × Int) := rows.foldl (fun m r => r.coeffs.foldl (fun m t =>
    let c := m.getD t.1 (0, 0)
    m.insert t.1 (if 0 < t.2 then (c.1 + 1, c.2) else (c.1, c.2 + 1))) m) ∅
  (counts.fold (fun best a c =>
    let cost := c.1 * c.2 - c.1 - c.2
    match best with
    | some (_, least) => if cost < least then some (a, cost) else best
    | none => some (a, cost)) none).map (·.1)

/-- Whether the rows have no rational point, where at most `n` eliminations
tell it. -/
def quickElim : Nat → List Affine → Option Bool
  | n, rows =>
    if rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) then some true
    else if rows.all (·.coeffs.isEmpty) then some false
    else
      match n, cheapest rows with
      | n + 1, some x => quickElim n (prune (elimRows x rows))
      | _, _ => none

theorem quickElim_iff (n : Nat) : ∀ (rows : List Affine) (b : Bool), (∀ r ∈ rows, r.Normal) →
    quickElim n rows = some b → (b = true ↔ ¬ Feasible rows) := by
  induction n with
  | zero =>
    intro rows b hn h
    unfold quickElim at h
    split at h
    · rename_i hb
      cases h
      exact ⟨fun _ => bad_infeasible hb, fun _ => rfl⟩
    · rename_i hb
      split at h
      · rename_i he
        cases h
        refine ⟨fun h => (by cases h), fun h => absurd (good_feasible hb fun r hr t ht => ?_) h⟩
        have := List.all_eq_true.mp he r hr
        rw [List.isEmpty_iff.mp this] at ht
        simp at ht
      · simp at h
  | succ n ih =>
    intro rows b hn h
    unfold quickElim at h
    split at h
    · rename_i hb
      cases h
      exact ⟨fun _ => bad_infeasible hb, fun _ => rfl⟩
    · rename_i hb
      split at h
      · rename_i he
        cases h
        refine ⟨fun h => (by cases h), fun h => absurd (good_feasible hb fun r hr t ht => ?_) h⟩
        have := List.all_eq_true.mp he r hr
        rw [List.isEmpty_iff.mp this] at ht
        simp at ht
      · cases hx : cheapest rows with
        | none => simp [hx] at h
        | some x =>
          simp only [hx] at h
          have hn' : ∀ c ∈ elimRows x rows, c.Normal := fun c hc =>
            (elimRows_inv x rows (fun _ => True) hn (fun _ _ _ _ => trivial) c hc).1
          rw [ih _ b (fun r hr => hn' r (prune_subset hn' r hr)) h, prune_exact hn', elimRows_exact x hn]

/-- `fm` for compiled code. Each elimination removes an atom of the rows and
adds none, so as many as the rows have terms suffice. -/
def fmQuick (ch : TheoryChoice) (rows : List Affine) : Bool :=
  if rows.all fun r => decide r.Normal then
    match quickElim (rows.foldl (fun n r => n + r.coeffs.length) 0) rows with
    | some b => b
    | none => fm ch rows
  else fm ch rows

theorem fmQuick_eq (ch : TheoryChoice) (rows : List Affine) : fmQuick ch rows = fm ch rows := by
  unfold fmQuick
  split
  · rename_i hall
    have hn : ∀ r ∈ rows, r.Normal := fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)
    split
    · rename_i b hb
      exact Bool.eq_iff_iff.mpr ((quickElim_iff _ rows b hn hb).trans (derFMDecidesRational ch rows hn).symm)
    · rfl
  · rfl

end Kernel.Der.FM

namespace Kernel.Der

/-- `theoryCanon` for compiled code: the theory step with `fmQuick` for its
elimination. -/
def theoryCanonQuick (reads : List Read) (ls : List Lit) : Bool :=
  let ch := TheoryChoice.first
  match solve ch reads ls with
  | none => true
  | some sol =>
    exclClash sol ls || domClash sol ls || sameClash sol ls ||
    ls.any (fun l => match l with
      | .ne e => sol.apply e == 0
      | .excl e s => (sol.apply e).isConst && s.contains (sol.apply e).const
      | .inSet e s => (sol.apply e).isConst && !s.contains (sol.apply e).const
      | _ => false) ||
    FM.fmQuick ch (ls.filterMap (fun l => match l with
      | .le e => some (strictRow sol ls e)
      | _ => none))

@[csimp] theorem theoryCanon_eq_quick : @theoryCanon = @theoryCanonQuick := by
  funext reads ls
  simp only [theoryCanon, theoryCanonQuick, FM.fmQuick_eq]
  rfl

end Kernel.Der
