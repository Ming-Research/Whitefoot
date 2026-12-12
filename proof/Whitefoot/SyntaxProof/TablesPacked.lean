import Whitefoot.SyntaxProof.TablesCert
import Whitefoot.SyntaxProof.TablesBits

/-!
# What the kernel's check of the grammar's tables says

Each part of the check of `TablesCert.lean` written with continuations equals
a plain form, and the plain forms read as sets of strings: the two helper
numbers of a set are what they stand for, a concatenation holds the strings
it should, a subset test holds of the strings, and a widened row holds every
pair of symbols one pair of tokens can match with a pair of the row. Nothing
here reads the model's tables.
-/

namespace Kernel.TablesProof

/-! ## Continuations -/

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

theorem forceBool_eq {α : Type} (b : Bool) (k : Bool → α) : forceBool b k = k b := by
  cases b <;> rfl

theorem forceP_eq {α : Type} (p : PSet) (k : PSet → α) : forceP p k = k p := by
  cases p
  simp only [forceP, forceBool_eq, forceNat_eq]

theorem getK_eq {α : Type} : ∀ (l : List PSet) (i : Nat) (k : PSet → α), getK l i k = k (l.getD i PSet.none)
  | [], _, _ => by simp [getK]
  | _ :: _, 0, _ => by simp [getK]
  | _ :: ps, i + 1, k => by rw [getK, getK_eq ps i k, List.getD_cons_succ]

theorem symK_eq {α : Type} (w : Nat) (tbl : List PSet) (s : Nat) (k : PSet → α) :
    symK w tbl s k = k (symP w tbl s) := by
  by_cases h : (s % 2 == 0) = true
  · simp only [symK, symP, h, if_true, forceP_eq]
  · simp only [symK, symP, h, if_false, getK_eq]

theorem seqK_eq {α : Type} (w : Nat) (tbl : List PSet) :
    ∀ (l : List Nat) (k : PSet → α), seqK w tbl l k = k (seqP w tbl l)
  | [], _ => rfl
  | s :: rest, k => by simp only [seqK, seqP, seqK_eq w tbl rest, symK_eq, forceP_eq]

theorem takeK_eq {α : Type} :
    ∀ (n : Nat) (xs : List Nat) (k : List Nat → List Nat → α), takeK n xs k = k (xs.take n) (xs.drop n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, x :: xs, k => by simp only [takeK, takeK_eq n xs, List.take_succ_cons, List.drop_succ_cons]

theorem rulesK_eq {α : Type} :
    ∀ (fuel : Nat) (l : List Nat) (k : List (Nat × List Nat) → α), rulesK fuel l k = k (rawRules fuel l)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, [_], _ => rfl
  | fuel + 1, a :: len :: rest, k => by
    simp only [rulesK, rawRules, takeK_eq, rulesK_eq fuel]

theorem unpackK_eq {α : Type} :
    ∀ (l aux : List Nat) (k : List PSet → α), unpackK l aux k = k (cachedL l aux)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | _ :: _ :: _ :: _, [], _ => rfl
  | _ :: _ :: _ :: _, [_], _ => rfl
  | _ :: _ :: _ :: rest, _ :: _ :: aux, k => by
    simp only [unpackK, cachedL, unpackK_eq rest aux, forceBool_eq]

/-- The rules the literal holds, as the model's `decodeRules` reads them. -/
theorem decodeRules_eq : ∀ (fuel : Nat) (l : List Nat),
    decodeRules fuel l = (rawRules fuel l).map fun r => (r.1, r.2.map decodeSym)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | fuel + 1, a :: len :: rest => by
    simp only [decodeRules, rawRules, List.map_cons, decodeRules_eq fuel]

/-! ## The plain forms of the checks -/

/-- The plain form of `firstRulesK`. -/
theorem firstRulesK_eq (w : Nat) (first : List PSet) :
    ∀ rules : List (Nat × List Nat), firstRulesK w first rules = true ↔
      ∀ r ∈ rules, subP (seqP w first r.2) (first.getD r.1 PSet.none) = true
  | [] => by simp [firstRulesK]
  | r :: rs => by
    rw [firstRulesK, Bool.and_eq_true, seqK_eq, getK_eq, firstRulesK_eq w first rs]
    simp

/-- The checks of `checkFirst`. -/
theorem checkFirst_sound {w nNt : Nat} {rulesL firstL fa : List Nat}
    (h : checkFirst w nNt rulesL firstL fa = true) (hf : cachedL firstL fa = unpackL w firstL) :
    rulesRanged w nNt (rawRules rulesL.length rulesL) = true ∧
      (unpackL w firstL).all (ranged w) = true ∧
      ∀ r ∈ rawRules rulesL.length rulesL,
        subP (seqP w (unpackL w firstL) r.2) ((unpackL w firstL).getD r.1 PSet.none) = true := by
  simp only [checkFirst, forceNat_eq, rulesK_eq, unpackK_eq, hf, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, (firstRulesK_eq w _ _).1 h.2⟩

/-- The plain form of the checks of one right side. -/
def followRuleOK (w : Nat) (first follow : List PSet) (fa : PSet) : List Nat → Bool
  | [] => true
  | s :: rest =>
    (s % 2 == 0 || subP ((seqP w first rest).cat fa) (follow.getD (s / 2) PSet.none)) &&
      followRuleOK w first follow fa rest

theorem followRuleK_eq (w : Nat) (first follow : List PSet) (fa : PSet) :
    ∀ (l : List Nat) (k : PSet → Bool),
      followRuleK w first follow fa l k = (followRuleOK w first follow fa l && k (seqP w first l))
  | [], _ => by simp [followRuleK, followRuleOK, seqP]
  | s :: rest, k => by
    simp only [followRuleK, followRuleOK, seqP, followRuleK_eq w first follow fa rest, getK_eq, forceP_eq,
      symK_eq]
    cases followRuleOK w first follow fa rest <;> simp

theorem followRulesK_eq (w : Nat) (first follow : List PSet) :
    ∀ rules : List (Nat × List Nat), followRulesK w first follow rules = true ↔
      ∀ r ∈ rules, followRuleOK w first follow (follow.getD r.1 PSet.none) r.2 = true
  | [] => by simp [followRulesK]
  | r :: rs => by
    rw [followRulesK, Bool.and_eq_true, getK_eq, followRuleK_eq, followRulesK_eq w first follow rs]
    simp

theorem startsK_eq (w : Nat) (follow : List PSet) :
    ∀ starts : List Nat, startsK w follow starts = true ↔
      ∀ s ∈ starts, (follow.getD s PSet.none).two.testBit (w * (w - 1) + (w - 1)) = true
  | [] => by simp [startsK]
  | s :: rest => by
    rw [startsK, Bool.and_eq_true, getK_eq, startsK_eq w follow rest]
    simp

/-- The checks of `checkFollow`. -/
theorem checkFollow_sound {w nNt : Nat} {rulesL firstL followL starts fa la : List Nat}
    (h : checkFollow w nNt rulesL firstL followL starts fa la = true)
    (hf : cachedL firstL fa = unpackL w firstL) (hl : cachedL followL la = unpackL w followL) :
    (unpackL w followL).all (ranged w) = true ∧
      (∀ s ∈ starts, ((unpackL w followL).getD s PSet.none).two.testBit (w * (w - 1) + (w - 1)) = true) ∧
      ∀ r ∈ rawRules rulesL.length rulesL,
        followRuleOK w (unpackL w firstL) (unpackL w followL) ((unpackL w followL).getD r.1 PSet.none) r.2 =
          true := by
  simp only [checkFollow, forceNat_eq, rulesK_eq, unpackK_eq, hf, hl, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, (startsK_eq w _ _).1 h.1.2, (followRulesK_eq w _ _ _).1 h.2⟩

/-- What `followRuleOK` checks of each nonterminal of a right side. -/
theorem followRuleOK_sound {w : Nat} {first follow : List PSet} {fa : PSet} :
    ∀ {l : List Nat}, followRuleOK w first follow fa l = true →
      ∀ sr ∈ splits l, sr.1 % 2 = 1 →
        subP ((seqP w first sr.2).cat fa) (follow.getD (sr.1 / 2) PSet.none) = true
  | [], _, sr, hsr, _ => by simp [splits] at hsr
  | s :: rest, h, sr, hsr, hodd => by
    rw [followRuleOK, Bool.and_eq_true] at h
    unfold splits at hsr
    rcases List.mem_cons.1 hsr with he | hsr
    · subst he
      have h1 := h.1
      have hne : (s % 2 == 0) = false := by simp at hodd ⊢; omega
      rw [hne, Bool.false_or] at h1
      exact h1
    · exact followRuleOK_sound h.2 sr hsr hodd

/-- The checks of `checkArms`. -/
theorem checkArms_sound {w : Nat} {rulesL firstL followL ov extraL fa la : List Nat}
    (h : checkArms w rulesL firstL followL ov extraL fa la = true)
    (hf : cachedL firstL fa = unpackL w firstL) (hl : cachedL followL la = unpackL w followL) :
    ovK (flatPairs extraL) 0 ov = true ∧
      armsK w (colMaskGo w w 0) (flatPairs extraL) (unpackL w firstL) (unpackL w followL)
        (rawRules rulesL.length rulesL) 0 [] = true := by
  simp only [checkArms, forceNat_eq, rulesK_eq, unpackK_eq, hf, hl, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- The row of a rule the arms check computes: `FIRST_2` of its right side,
then its left side's `FOLLOW_2`. -/
def rowP (w : Nat) (first follow : List PSet) (r : Nat × List Nat) : Nat :=
  ((seqP w first r.2).cat (follow.getD r.1 PSet.none)).two

/-- What `armsK` checks: each rule's row against the widened row of every
later rule of the same left side. -/
theorem armsK_sound {w cm : Nat} {extra : List (Nat × Nat)} {first follow : List PSet} :
    ∀ {rules : List (Nat × List Nat)} {cur : Nat} {prev : List Nat},
      armsK w cm extra first follow rules cur prev = true →
        (∀ r ∈ rules, cur ≤ r.1) ∧
        (∀ p ∈ prev, ∀ r ∈ rules, cur = r.1 → p &&& widenP w cm extra (rowP w first follow r) = 0) ∧
        ∀ r1 r2, (r1, r2) ∈ pairsOf rules → r1.1 = r2.1 →
          rowP w first follow r1 &&& widenP w cm extra (rowP w first follow r2) = 0
  | [], _, _, _ => by simp [pairsOf]
  | r :: rs, cur, prev, h => by
    simp only [armsK, seqK_eq, getK_eq, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hle, hp⟩, hrs⟩ := h
    obtain ⟨hmin, ih1, ih2⟩ := armsK_sound hrs
    refine ⟨fun t ht => ?_, fun p hprev t ht he => ?_, fun r1 r2 h12 he => ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact hle
      · exact Nat.le_trans hle (hmin t ht)
    · have hrt : r.1 ≤ t.1 := by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_refl _
        · exact hmin t ht
      have eq := Nat.le_antisymm hle (by rw [he]; exact hrt)
      have hold : p ∈ (if cur == r.1 then prev else []) := by
        rw [ite_eq_left (beq_iff_eq.mpr eq)]
        exact hprev
      rcases List.mem_cons.mp ht with ht | ht
      · subst t
        exact beq_iff_eq.mp (List.all_eq_true.mp hp p hold)
      · exact ih1 p (List.mem_cons.mpr (.inr hold)) t ht (eq.symm.trans he)
    · rw [pairsOf, List.mem_append, List.mem_map] at h12
      rcases h12 with ⟨t, ht, he'⟩ | h12
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        exact ih1 _ (List.mem_cons.mpr (.inl rfl)) _ ht he
      · exact ih2 r1 r2 h12 he

/-! ## The overlap pairs -/

theorem extraMask_sound {extra : List (Nat × Nat)} {a b : Nat} (h : (extraMask extra a).testBit b = true) :
    b = a ∨ (a, b) ∈ extra := by
  unfold extraMask at h
  rw [testBit_foldl_or] at h
  rcases h with h | ⟨p, hp, hb⟩
  · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact Or.inl h.symm
  · rw [testBit_ite_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.testBit_two_pow,
      decide_eq_true_eq] at hb
    obtain ⟨h1, h2⟩ := hb
    obtain ⟨p1, p2⟩ := p
    simp only at h1 h2
    subst h1
    subst h2
    exact Or.inr hp

/-- `ovK` holds when each mask relates its symbol only to itself and to the
symbols `extra` pairs with it. -/
theorem ovK_sound {extra : List (Nat × Nat)} :
    ∀ {a : Nat} {ov : List Nat}, ovK extra a ov = true →
      ∀ i b, (ov.getD i 0).testBit b = true → b = a + i ∨ (a + i, b) ∈ extra
  | _, [], _, i, b, hb => by simp at hb
  | a, m :: ms, h, i, b, hb => by
    rw [ovK, Bool.and_eq_true, forceNat_eq, beq_iff_eq] at h
    cases i with
    | zero =>
      rw [List.getD_cons_zero] at hb
      have hm : (extraMask extra a).testBit b = true := by
        rw [← h.1, Nat.testBit_or, hb, Bool.true_or]
      simpa using extraMask_sound hm
    | succ i =>
      rw [List.getD_cons_succ] at hb
      have := ovK_sound h.2 i b hb
      rw [show a + 1 + i = a + (i + 1) by omega] at this
      exact this

/-! ## Rows widened by the overlap pairs -/

theorem colMaskGo_mono (w : Nat) : ∀ n acc k : Nat, acc.testBit k = true → (colMaskGo w n acc).testBit k = true
  | 0, _, _, h => h
  | n + 1, acc, k, h => by
    rw [colMaskGo, forceNat_eq]
    exact colMaskGo_mono w n _ k (by rw [Nat.testBit_or, h, Bool.true_or])

theorem colMaskGo_bit (w : Nat) : ∀ n acc i, i < n → (colMaskGo w n acc).testBit (w * i) = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, acc, i, h => by
    rw [colMaskGo, forceNat_eq]
    by_cases hi : i < n
    · exact colMaskGo_bit w n _ i hi
    · have hin : i = n := by omega
      subst hin
      exact colMaskGo_mono w i _ _ (by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true])

/-- The widened row holds `(a, c)` where the row holds `(b, d)`, `a` is `b` or
paired with it and `c` is `d` or paired with it. -/
theorem widenP_bit {w : Nat} {extra : List (Nat × Nat)} {y a b c d : Nat} (hb : b < w) (hc : c < w)
    (hy : y.testBit (w * b + d) = true) (hab : a = b ∨ (a, b) ∈ extra) (hcd : c = d ∨ (c, d) ∈ extra) :
    (widenP w (colMaskGo w w 0) extra y).testBit (w * a + c) = true := by
  unfold widenP
  rw [forceNat_eq, testBit_foldl_or]
  have hz : (extra.foldl (fun acc cd => acc ||| (((y >>> cd.2) &&& colMaskGo w w 0) <<< cd.1)) y).testBit
      (w * b + c) = true := by
    rw [testBit_foldl_or]
    rcases hcd with rfl | hcd
    · exact Or.inl hy
    · refine Or.inr ⟨(c, d), hcd, ?_⟩
      simp only
      rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
        show w * b + c - c = w * b by omega, show d + w * b = w * b + d by omega, hy,
        colMaskGo_bit w w 0 b hb]
      simp
  rcases hab with rfl | hab
  · exact Or.inl hz
  · refine Or.inr ⟨(a, b), hab, ?_⟩
    simp only
    rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      show w * a + c - w * a = c by omega, hz]
    simp [hc]

/-! ## The helper numbers of a set -/

theorem rowAt_testBit (w t i j : Nat) :
    (rowAt w t i).testBit j = (decide (j < w) && t.testBit (w * i + j)) := by
  rw [rowAt, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem headsGo_testBit (w t : Nat) :
    ∀ n acc i, (headsGo w t n acc).testBit i = (acc.testBit i || (decide (i < n) && rowAt w t i != 0))
  | 0, acc, i => by simp [headsGo]
  | n + 1, acc, i => by
    rw [headsGo, forceNat_eq, headsGo_testBit w t n]
    by_cases hin : i = n
    · subst hin
      by_cases hr : rowAt w t i = 0
      · simp [hr]
      · simp [hr, Nat.testBit_or, Nat.testBit_two_pow]
    · have h1 : (if (rowAt w t n == 0) = true then acc else acc ||| 2 ^ n).testBit i = acc.testBit i := by
        split
        · rfl
        · rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (Ne.symm hin), Bool.or_false]
      have h2 : decide (i < n + 1) = decide (i < n) := by
        by_cases h : i < n
        · rw [decide_eq_true h, decide_eq_true (by omega)]
        · rw [decide_eq_false h, decide_eq_false (by omega)]
      rw [h1, h2]

/-- A row is nonzero exactly when it holds a symbol below `w`. -/
theorem rowAt_ne_zero (w t i : Nat) : rowAt w t i ≠ 0 ↔ ∃ j, j < w ∧ t.testBit (w * i + j) = true := by
  rw [ne_zero_iff_testBit]
  constructor
  · rintro ⟨j, hj⟩
    rw [rowAt_testBit, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨j, hj⟩
  · rintro ⟨j, hj, ht⟩
    exact ⟨j, by rw [rowAt_testBit, decide_eq_true hj, ht]; rfl⟩

theorem spread_mul {w : Nat} (o : Nat) {M : Nat} (hM : M < 2 ^ w) : ∀ n,
    spreadUpTo w o n * M < 2 ^ (w * n) ∧
      ∀ i j, j < w → (spreadUpTo w o n * M).testBit (w * i + j) = (decide (i < n) && o.testBit i && M.testBit j)
  | 0 => ⟨by simp [spreadUpTo], fun i j _ => by simp [spreadUpTo]⟩
  | n + 1 => by
    obtain ⟨hlt, hbits⟩ := spread_mul o hM n
    obtain ⟨a, ha_def⟩ : ∃ a, a = (if o.testBit n = true then M else 0) := ⟨_, rfl⟩
    have ha : a < 2 ^ w := by
      rw [ha_def]
      split
      · exact hM
      · exact Nat.two_pow_pos w
    have hab : ∀ j, a.testBit j = (o.testBit n && M.testBit j) := by
      intro j
      rw [ha_def, testBit_ite_zero, Bool.decide_eq_true]
    have heq : spreadUpTo w o (n + 1) * M = 2 ^ (w * n) * a + spreadUpTo w o n * M := by
      rw [spreadUpTo, ha_def]
      by_cases hb : o.testBit n = true
      · rw [ite_eq_left hb, ite_eq_left hb, Nat.add_mul, Nat.add_comm]
      · rw [ite_eq_right hb, ite_eq_right hb, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    refine ⟨?_, fun i j hj => ?_⟩
    · rw [heq]
      have h1 : 2 ^ (w * n) * a + 2 ^ (w * n) ≤ 2 ^ (w * n) * 2 ^ w := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ ha
      have h2 : 2 ^ (w * (n + 1)) = 2 ^ (w * n) * 2 ^ w := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [h2]
      omega
    · rw [heq, Nat.testBit_two_pow_mul_add a hlt]
      by_cases hi : i < n
      · have hlt' : w * i + j < w * n := by
          have := Nat.mul_le_mul_left w (show i + 1 ≤ n by omega)
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        rw [ite_eq_left hlt', hbits i j hj, decide_eq_true hi, decide_eq_true (show i < n + 1 by omega)]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
        have hge : ¬ (w * (n + k) + j < w * n) := by rw [Nat.mul_add]; omega
        rw [ite_eq_right hge, show w * (n + k) + j - w * n = w * k + j by rw [Nat.mul_add]; omega]
        cases k with
        | zero =>
          rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero, hab, decide_eq_true (show n < n + 1 by omega),
            Bool.true_and]
        | succ k =>
          have hk : w ≤ w * (k + 1) + j := by
            have := Nat.mul_le_mul_left w (show 1 ≤ k + 1 by omega)
            rw [Nat.mul_one] at this
            omega
          rw [testBit_eq_false_of_lt ha hk, decide_eq_false (show ¬ n + (k + 1) < n + 1 by omega),
            Bool.false_and, Bool.false_and]

theorem one_lt_two_pow {w : Nat} (hw : 0 < w) : 1 < 2 ^ w :=
  Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)

theorem spread_testBit {w : Nat} (hw : 0 < w) (o n k : Nat) :
    (spreadUpTo w o n).testBit k = (decide (k / w < n) && o.testBit (k / w) && decide (k % w = 0)) := by
  have := (spread_mul o (one_lt_two_pow hw) n).2 (k / w) (k % w) (Nat.mod_lt k hw)
  rw [Nat.mul_one, Nat.div_add_mod, testBit_one'] at this
  exact this

theorem spread_or {w : Nat} (hw : 0 < w) (a b n : Nat) :
    spreadUpTo w (a ||| b) n = spreadUpTo w a n ||| spreadUpTo w b n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, spread_testBit hw, spread_testBit hw, spread_testBit hw, Nat.testBit_or]
  cases decide (k / w < n) <;> cases decide (k % w = 0) <;> simp

theorem spread_zero (w : Nat) : ∀ n, spreadUpTo w 0 n = 0
  | 0 => rfl
  | n + 1 => by rw [spreadUpTo, spread_zero w n, Nat.zero_testBit]; rfl

theorem spread_ite (w n : Nat) (c : Prop) [Decidable c] (o : Nat) :
    (if c then spreadUpTo w o n else 0) = spreadUpTo w (if c then o else 0) n := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, spread_zero]

theorem spread_single {w i : Nat} (hw : 0 < w) (hi : i < w) : spreadUpTo w (2 ^ i) w = 2 ^ (w * i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [spread_testBit hw, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hk : w * i = k
  · subst hk
    rw [Nat.mul_div_cancel_left i hw, Nat.mul_mod_right]
    simp [hi]
  · have hno : ¬ (i = k / w ∧ k % w = 0) := by
      rintro ⟨h1, h2⟩
      apply hk
      have := Nat.div_add_mod k w
      rw [h2, Nat.add_zero, ← h1] at this
      exact this
    rw [decide_eq_false hk]
    by_cases h1 : i = k / w
    · have h2 : ¬ k % w = 0 := fun h2 => hno ⟨h1, h2⟩
      rw [decide_eq_false h2, Bool.and_false]
    · rw [decide_eq_false h1, Bool.and_false, Bool.false_and]

/-! ## Sets of symbols below `w` -/

/-- A set's strings are of symbols below `w` and its helper numbers are what
they stand for. -/
structure PWF (w : Nat) (p : PSet) : Prop where
  one : p.one < 2 ^ w
  two : p.two < 2 ^ (w * w)
  spread : p.spread = spreadUpTo w p.one w
  heads : ∀ i, p.heads.testBit i = true ↔ ∃ j, j < w ∧ p.two.testBit (w * i + j) = true

theorem PWF.row_lt {w : Nat} {p : PSet} (hp : PWF w p) {i j : Nat} (hj : j < w)
    (h : p.two.testBit (w * i + j) = true) : i < w := by
  have h1 := lt_of_testBit_of_lt hp.two h
  apply Nat.lt_of_not_le
  intro hi
  have := Nat.mul_le_mul_left w hi
  omega

theorem PWF.heads_lt {w : Nat} {p : PSet} (hp : PWF w p) : p.heads < 2 ^ w := by
  apply lt_of_bits
  intro i hi
  obtain ⟨j, hj, h⟩ := (hp.heads i).1 hi
  exact hp.row_lt hj h

theorem none_pwf (w : Nat) : PWF w PSet.none :=
  ⟨Nat.two_pow_pos w, Nat.two_pow_pos _, (spread_zero w w).symm,
    fun i => by simp [PSet.none]⟩

theorem epsilon_pwf (w : Nat) : PWF w PSet.epsilon :=
  ⟨Nat.two_pow_pos w, Nat.two_pow_pos _, (spread_zero w w).symm,
    fun i => by simp [PSet.epsilon]⟩

theorem single_pwf {w i : Nat} (hw : 0 < w) (hi : i < w) : PWF w (PSet.single w i) := by
  refine ⟨?_, Nat.two_pow_pos _, (spread_single hw hi).symm, fun k => by simp [PSet.single]⟩
  apply lt_of_bits
  intro k hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  exact hk ▸ hi

theorem mkPSet_pwf {w e o t : Nat} (ho : o < 2 ^ w) (ht : t < 2 ^ (w * w)) : PWF w (mkPSet w e o t) := by
  refine ⟨ho, ht, rfl, fun i => ?_⟩
  show (headsGo w t w 0).testBit i = true ↔ _
  rw [headsGo_testBit, Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    rowAt_ne_zero]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨j, hj, h⟩
    refine ⟨?_, j, hj, h⟩
    apply Nat.lt_of_not_le
    intro hi
    have h1 := lt_of_testBit_of_lt ht h
    have := Nat.mul_le_mul_left w hi
    omega

theorem cat_one_bit (f g : PSet) (i : Nat) :
    (f.cat g).one.testBit i = ((f.eps && g.one.testBit i) || (g.eps && f.one.testBit i)) := by
  simp only [PSet.cat, Nat.testBit_or, testBit_ite_zero, Bool.decide_eq_true]

theorem cat_two_bit {w : Nat} {f g : PSet} (hf : PWF w f) (hg : PWF w g) {i j : Nat} (hj : j < w) :
    (f.cat g).two.testBit (w * i + j) = (f.two.testBit (w * i + j) || (f.eps && g.two.testBit (w * i + j)) ||
      (f.one.testBit i && (g.one.testBit j || g.heads.testBit j))) := by
  have hM : g.one ||| g.heads < 2 ^ w := Nat.or_lt_two_pow hg.one hg.heads_lt
  have hs := (spread_mul f.one hM w).2 i j hj
  simp only [PSet.cat, Nat.testBit_or, testBit_ite_zero, Bool.decide_eq_true]
  rw [hf.spread, hs, Nat.testBit_or]
  cases h : f.one.testBit i
  · simp
  · rw [decide_eq_true (lt_of_testBit_of_lt hf.one h)]
    simp

theorem cat_pwf {w : Nat} {f g : PSet} (hw : 0 < w) (hf : PWF w f) (hg : PWF w g) : PWF w (f.cat g) := by
  have hM : g.one ||| g.heads < 2 ^ w := Nat.or_lt_two_pow hg.one hg.heads_lt
  have hone : (f.cat g).one < 2 ^ w := by
    apply lt_of_bits
    intro k hk
    rw [cat_one_bit, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hk
    rcases hk with ⟨_, h⟩ | ⟨_, h⟩
    · exact lt_of_testBit_of_lt hg.one h
    · exact lt_of_testBit_of_lt hf.one h
  refine ⟨hone, ?_, ?_, fun i => ?_⟩
  · show f.two ||| (if f.eps = true then g.two else 0) ||| f.spread * (g.one ||| g.heads) < 2 ^ (w * w)
    rw [hf.spread]
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow hf.two ?_) (spread_mul f.one hM w).1
    split
    · exact hg.two
    · exact Nat.two_pow_pos _
  · show (if f.eps = true then g.spread else 0) ||| (if g.eps = true then f.spread else 0) =
      spreadUpTo w ((if f.eps = true then g.one else 0) ||| (if g.eps = true then f.one else 0)) w
    rw [hf.spread, hg.spread, spread_ite, spread_ite, spread_or hw]
  · show (f.heads ||| (if f.eps = true then g.heads else 0) |||
        (if (g.one ||| g.heads) == 0 then 0 else f.one)).testBit i = true ↔ _
    have hflip : (if (g.one ||| g.heads) == 0 then 0 else f.one) =
        (if ¬ ((g.one ||| g.heads) == 0) = true then f.one else 0) := by
      by_cases h : ((g.one ||| g.heads) == 0) = true <;> simp only [h] <;> simp
    rw [hflip, Nat.testBit_or, Nat.testBit_or, testBit_ite_zero, testBit_ite_zero, Bool.decide_eq_true,
      Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, hf.heads i, hg.heads i]
    have hMne : ¬ ((g.one ||| g.heads) == 0) = true ↔ ∃ j, j < w ∧ (g.one ||| g.heads).testBit j = true := by
      rw [beq_iff_eq, ← ne_eq, ne_zero_iff_testBit]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, lt_of_testBit_of_lt hM hj, hj⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨j, hj⟩
    rw [decide_eq_true_eq, hMne]
    constructor
    · rintro ((⟨j, hj, h⟩ | ⟨he, j, hj, h⟩) | ⟨⟨j, hj, hm⟩, ho⟩)
      · exact ⟨j, hj, by rw [cat_two_bit hf hg hj, h]; rfl⟩
      · exact ⟨j, hj, by rw [cat_two_bit hf hg hj, he, h]; simp⟩
      · refine ⟨j, hj, ?_⟩
        rw [cat_two_bit hf hg hj, ho, ← Nat.testBit_or, hm]
        simp
    · rintro ⟨j, hj, h⟩
      rw [cat_two_bit hf hg hj, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      rcases h with (h | ⟨he, h⟩) | ⟨ho, hm⟩
      · exact Or.inl (Or.inl ⟨j, hj, h⟩)
      · exact Or.inl (Or.inr ⟨he, j, hj, h⟩)
      · exact Or.inr ⟨⟨j, hj, by rw [Nat.testBit_or]; exact hm⟩, ho⟩

theorem symP_pwf {w : Nat} (hw : 0 < w) {tbl : List PSet} (htbl : ∀ a, PWF w (tbl.getD a PSet.none)) (s : Nat)
    (hs : s % 2 = 0 → s / 2 < w) : PWF w (symP w tbl s) := by
  unfold symP
  split
  · rename_i h
    exact single_pwf hw (hs (by simpa using h))
  · exact htbl _

theorem seqP_pwf {w : Nat} (hw : 0 < w) {tbl : List PSet} (htbl : ∀ a, PWF w (tbl.getD a PSet.none)) :
    ∀ l : List Nat, (∀ s ∈ l, s % 2 = 0 → s / 2 < w) → PWF w (seqP w tbl l)
  | [], _ => epsilon_pwf w
  | s :: rest, h =>
    cat_pwf hw (symP_pwf hw htbl s (h s (List.mem_cons.2 (Or.inl rfl))))
      (seqP_pwf hw htbl rest fun s' hs' => h s' (List.mem_cons.2 (Or.inr hs')))

theorem unpackL_pwf (w : Nat) : ∀ l : List Nat, (unpackL w l).all (ranged w) = true →
    ∀ a, PWF w ((unpackL w l).getD a PSet.none)
  | [], _, a => by simp [unpackL]; exact none_pwf w
  | [_], _, a => by simp [unpackL]; exact none_pwf w
  | [_, _], _, a => by simp [unpackL]; exact none_pwf w
  | e :: o :: t :: rest, h, a => by
    rw [unpackL, List.all_cons, Bool.and_eq_true] at h
    cases a with
    | zero =>
      rw [unpackL, List.getD_cons_zero]
      have hr := h.1
      simp only [ranged, mkPSet, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact mkPSet_pwf hr.1 hr.2
    | succ a =>
      rw [unpackL, List.getD_cons_succ]
      exact unpackL_pwf w rest h.2 a

/-! ## Subsets -/

theorem subP_sound {x y : PSet} (h : subP x y = true) :
    (x.eps = true → y.eps = true) ∧ (∀ i, x.one.testBit i = true → y.one.testBit i = true) ∧
      (∀ k, x.two.testBit k = true → y.two.testBit k = true) := by
  unfold subP at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨he, ho⟩, ht⟩ := h
  have ho' : x.one ||| y.one = y.one := by simpa using ho
  have ht' : x.two ||| y.two = y.two := by simpa using ht
  refine ⟨fun hx => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · rw [hx] at he
    simpa using he
  · rw [← ho', Nat.testBit_or, hi, Bool.true_or]
  · rw [← ht', Nat.testBit_or, hk, Bool.true_or]

end Kernel.TablesProof
