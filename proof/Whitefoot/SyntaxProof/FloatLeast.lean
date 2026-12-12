import Whitefoot.SyntaxProof.Shared

/-!
# The least spelling of a nonzero finite float

The search compares the least coefficient at each layout. Within a layout
the order of coefficients is the byte order. The exact decimal expansion
gives a bound on the first length with a result. Every other candidate is
covered at its length or earlier, including the exponent `-0`.
-/

namespace Kernel
namespace FloatLeast

/-! ## Fixed-width decimal strings -/

theorem ten_pos (k : Nat) : 0 < pow10 k := Nat.pow_pos (by decide)

theorem ten_step (k : Nat) : pow10 (k + 1) = 10 * pow10 k := by
  simp only [pow10, Nat.pow_succ, Nat.mul_comm]

theorem width (n : Nat) :
    0 < ndigits n ∧ n < pow10 (ndigits n) ∧ (n ≠ 0 → pow10 (ndigits n - 1) ≤ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ndigits]
    split
    · change 0 < 1 ∧ n < 10 ∧ (n ≠ 0 → 1 ≤ n)
      omega
    · obtain ⟨h, hu, hl⟩ := ih (n / 10) (by omega)
      rw [ten_step, Nat.add_sub_cancel]
      have step : pow10 (ndigits (n / 10)) = 10 * pow10 (ndigits (n / 10) - 1) := by
        exact (congrArg pow10 (show ndigits (n / 10) = ndigits (n / 10) - 1 + 1 by omega)).trans
          (ten_step _)
      specialize hl (by omega)
      omega

def value (cs : List Char) : Nat :=
  cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

theorem value_cons (c : Char) (cs : List Char) :
    value (c :: cs) = (c.toNat - 48) * pow10 cs.length + value cs := by
  let step := fun (n : Nat) (c : Char) => n * 10 + (c.toNat - '0'.toNat)
  have add (xs : List Char) (a b : Nat) :
      xs.foldl step (a + b) = a * pow10 xs.length + xs.foldl step b := by
    induction xs generalizing a b with
    | nil => simp [pow10]
    | cons d ds ih =>
      rw [List.foldl_cons, List.foldl_cons, show step (a + b) d = a * 10 + step b d by
        simp [step, Nat.add_mul, Nat.add_assoc], ih, List.length_cons, ten_step, Nat.mul_assoc]
  change cs.foldl step (0 * 10 + (c.toNat - 48)) = (c.toNat - 48) * pow10 cs.length + cs.foldl step 0
  simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] using add cs (c.toNat - 48) 0

abbrev Digits (ds : List Char) := ds.all Char.isDigit = true

theorem digit_bounds {c : Char} (hc : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
  Char.isDigit_iff_toNat.mp hc

theorem digit_info {d : Nat} (h : d < 10) :
    (digitChar d).isDigit = true ∧ (digitChar d).toNat = 48 + d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide

theorem digits_cons {c : Char} {ds : List Char} :
    Digits (c :: ds) ↔ c.isDigit = true ∧ Digits ds := by simp [Digits]

theorem value_lt {ds : List Char} (hd : Digits ds) : value ds < pow10 ds.length := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := digits_cons.mp hd
    have h := Nat.mul_le_mul_right (pow10 cs.length) (show c.toNat - 48 ≤ 9 by
      have := digit_bounds hc
      omega)
    rw [value_cons, List.length_cons, ten_step]
    specialize ih ht
    omega

theorem read_write {w n : Nat} (h : n < pow10 w) :
    (digitsW w n).length = w ∧ Digits (digitsW w n) ∧ value (digitsW w n) = n := by
  induction w generalizing n with
  | zero =>
    change n < 1 at h
    have : n = 0 := by omega
    subst n
    exact ⟨rfl, rfl, rfl⟩
  | succ w ih =>
    rw [ten_step] at h
    have lt := (Nat.div_lt_iff_lt_mul (ten_pos w)).mpr h
    obtain ⟨hlen, hd, hv⟩ := ih (Nat.mod_lt n (ten_pos w))
    obtain ⟨hc, he⟩ := digit_info lt
    rw [digitsW, Nat.mod_eq_of_lt lt, List.length_cons, hlen, digits_cons, value_cons, hlen, he,
      Nat.add_sub_cancel_left, hv]
    exact ⟨rfl, ⟨hc, hd⟩, Nat.div_add_mod' n _⟩

theorem write_read {ds : List Char} (hd : Digits ds) : digitsW ds.length (value ds) = ds := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := digits_cons.mp hd
    have b := digit_bounds hc
    have d : c.toNat - 48 < 10 := by omega
    have q : value (c :: cs) / pow10 cs.length = c.toNat - 48 := by
      apply Nat.div_eq_of_lt_le
      · rw [value_cons]; omega
      · rw [value_cons, Nat.add_mul, Nat.one_mul]
        have := value_lt ht
        omega
    have r := Nat.div_add_mod' (value (c :: cs)) (pow10 cs.length)
    rw [q] at r
    have eq : value (c :: cs) % pow10 cs.length = value cs := by
      have := value_cons c cs
      omega
    rw [List.length_cons, digitsW, q, Nat.mod_eq_of_lt d, eq, ih ht, digitChar,
      show 48 + (c.toNat - 48) = c.toNat by omega, Char.ofNat_toNat]

theorem whole_spec {cs : List Char} :
    noLeadingZero cs = true ↔ Digits cs ∧ 0 < cs.length ∧
      (cs.length ≠ 1 → pow10 (cs.length - 1) ≤ value cs) := by
  cases cs with
  | nil => simp [noLeadingZero]
  | cons c cs =>
    rw [digits_cons, List.length_cons, Nat.add_sub_cancel, value_cons]
    by_cases hc : c = '0'
    · subst c
      cases cs with
      | nil => decide
      | cons a as =>
        have less : Digits (a :: as) → value (a :: as) < pow10 (a :: as).length := value_lt
        rw [show '0'.toNat = 48 from rfl, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
        constructor
        · simp [noLeadingZero]
        · intro h
          exact False.elim ((Nat.not_le_of_gt (less h.1.2)) (h.2.2 (by simp)))
    · have test : noLeadingZero (c :: cs) = (c.isDigit && cs.all Char.isDigit) := by
        have nz : (c != '0') = true := bne_iff_ne.mpr hc
        cases cs <;> simp [noLeadingZero, hc, nz]
      rw [test, Bool.and_eq_true]
      refine ⟨fun h => ⟨h, Nat.succ_pos _, fun _ => ?_⟩, fun h => h.1⟩
      have a := digit_bounds h.1
      have ne : c.toNat ≠ 48 := fun e => hc (Char.toNat_inj.mp e)
      have := Nat.mul_le_mul_right (pow10 cs.length) (show 1 ≤ c.toNat - 48 by omega)
      rw [Nat.one_mul] at this
      omega

theorem whole_head {c : Char} {cs : List Char} (h : noLeadingZero (c :: cs) = true)
    (hne : c :: cs ≠ ['0']) : pow10 cs.length ≤ value (c :: cs) := by
  have t := whole_spec.mp h
  by_cases hl : (c :: cs).length = 1
  · have e : cs = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hl)
    subst cs
    have a := digit_bounds (digits_cons.mp t.1).1
    have ne : c.toNat ≠ 48 := fun he => hne (by rw [show c = '0' from Char.toNat_inj.mp he])
    rw [value_cons]
    change 1 ≤ (c.toNat - 48) * 1 + 0
    omega
  · exact t.2.2 hl

theorem whole_print (n : Nat) : noLeadingZero (digitsW (ndigits n) n) = true := by
  obtain ⟨hp, hu, hl⟩ := width n
  obtain ⟨len, ds, eq⟩ := read_write hu
  rw [whole_spec, len, eq]
  refine ⟨ds, hp, fun hn => hl ?_⟩
  intro e
  subst n
  exact hn (by rw [ndigits]; decide)

theorem whole_length {ds : List Char} (h : noLeadingZero ds = true) :
    ndigits (value ds) = ds.length := by
  obtain ⟨hd, hp, hl⟩ := whole_spec.mp h
  obtain ⟨p, u, l⟩ := width (value ds)
  have hu := value_lt hd
  have mono {a b : Nat} (e : a ≤ b) : pow10 a ≤ pow10 b :=
    Nat.pow_le_pow_of_le (by decide) e
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro hx
    have hn : value ds ≠ 0 := by
      intro hz
      rw [hz, show ndigits 0 = 1 by rw [ndigits]; decide] at hx
      exact hx hp
    exact (Nat.not_le_of_gt hu) (Nat.le_trans (mono (by omega)) (l hn))
  · apply Classical.byContradiction
    intro hx
    exact (Nat.not_le_of_gt u) (Nat.le_trans (mono (by omega)) (hl (by omega)))


/-! ## Comparing spellings -/

def Earlier (a b : List Char) : Prop := a = b ∨ spellingBefore a b = true

theorem before {a b : List Char} :
    spellingBefore a b = true ↔ a.length < b.length ∨
      a.length = b.length ∧ a.map Char.toNat < b.map Char.toNat := by
  simp [spellingBefore]

theorem Earlier.len {a b : List Char} (h : Earlier a b) : a.length ≤ b.length := by
  rcases h with rfl|h
  · exact Nat.le_refl _
  · rw [before] at h
    omega

theorem Earlier.trans {a b c : List Char} (hab : Earlier a b) (hbc : Earlier b c) : Earlier a c := by
  rcases hab with rfl|h
  · exact hbc
  rcases hbc with rfl|k
  · exact Or.inr h
  right
  rw [before] at h k ⊢
  rcases h with h|⟨h, l⟩ <;> rcases k with k|⟨k, r⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨h.trans k, List.lt_trans l r⟩

theorem earlier_of_not {a b : List Char} (h : ¬spellingBefore b a = true) : Earlier a b := by
  rw [before] at h
  by_cases hl : a.length = b.length
  · have hn : ¬b.map Char.toNat < a.map Char.toNat := fun e => h (.inr ⟨hl.symm, e⟩)
    rcases List.le_iff_lt_or_eq.mp (List.not_lt.mp hn) with lt|eq
    · exact .inr (before.mpr (.inr ⟨hl, lt⟩))
    · exact .inl ((List.map_inj_right (f := Char.toNat) (fun _ _ => Char.toNat_inj.mp)).mp eq)
  · exact .inr (before.mpr (.inl (by omega)))

theorem Earlier.prepend {a b : List Char} (h : Earlier a b) (p : List Char) :
    Earlier (p ++ a) (p ++ b) := by
  rcases h with rfl|h
  · exact .inl rfl
  rw [before] at h
  right
  rw [before, List.length_append, List.length_append, List.map_append, List.map_append]
  rcases h with h|⟨h, e⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, List.append_left_lt e⟩

theorem lex_digits {a b : List Char} (ha : Digits a) (hb : Digits b)
    (hl : a.length = b.length) (hv : value a < value b) (tail : List Char) :
    (a ++ tail).map Char.toNat < (b ++ tail).map Char.toNat := by
  induction a generalizing b with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp hl.symm
    subst b
    exact False.elim (Nat.lt_irrefl _ hv)
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := digits_cons.mp ha
      obtain ⟨hy, hys⟩ := digits_cons.mp hb
      have eq := Nat.succ.inj hl
      rw [value_cons, value_cons, eq] at hv
      simp only [List.cons_append, List.map_cons, List.cons_lt_cons_iff]
      by_cases e : x.toNat = y.toNat
      · rw [e] at hv
        exact .inr ⟨e, ih hxs hys eq (by omega)⟩
      left
      apply Classical.byContradiction
      intro hn
      have a := digit_bounds hx
      have b := digit_bounds hy
      have m := Nat.mul_le_mul_right (pow10 ys.length) (show y.toNat - 48 + 1 ≤ x.toNat - 48 by omega)
      rw [Nat.add_mul, Nat.one_mul] at m
      have := value_lt hys
      omega

def dotted (l : Nat) (ds tail : List Char) : List Char :=
  ds.take l ++ '.' :: (ds.drop l ++ tail)

theorem dotted_len (l : Nat) (ds tail : List Char) :
    (dotted l ds tail).length = ds.length + 1 + tail.length := by
  simp only [dotted, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

theorem lex_dot {a b : List Char} (hl : a.length = b.length) (tail : List Char)
    (hx : (a ++ tail).map Char.toNat < (b ++ tail).map Char.toNat) (l : Nat) :
    (dotted l a tail).map Char.toNat < (dotted l b tail).map Char.toNat := by
  induction l generalizing a b with
  | zero => simpa [dotted] using hx
  | succ l ih =>
    cases a with
    | nil =>
      have : b = [] := List.length_eq_zero_iff.mp hl.symm
      subst b
      exact False.elim (List.lt_irrefl _ hx)
    | cons x xs =>
      cases b with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.cons_append, List.map_cons, List.cons_lt_cons_iff] at hx
        change (x.toNat :: (dotted l xs tail).map Char.toNat) <
          (y.toNat :: (dotted l ys tail).map Char.toNat)
        rw [List.cons_lt_cons_iff]
        exact hx.imp_right fun h => ⟨h.1, ih (Nat.succ.inj hl) h.2⟩

theorem dotted_order {n m w : Nat} (hm : m < pow10 w) (hn : n ≤ m) (l : Nat) (tail : List Char) :
    Earlier (dotted l (digitsW w n) tail) (dotted l (digitsW w m) tail) := by
  rcases Nat.eq_or_lt_of_le hn with rfl|lt
  · exact .inl rfl
  obtain ⟨ln, dn, vn⟩ := read_write (Nat.lt_trans lt hm)
  obtain ⟨lm, dm, vm⟩ := read_write hm
  have hl := ln.trans lm.symm
  exact .inr (before.mpr (.inr ⟨by rw [dotted_len, dotted_len, hl],
    lex_dot hl tail (lex_digits dn dm hl (by rwa [vn, vm]) tail) l⟩))

/-! ## Reading and writing the literal shape -/

abbrev Exponent := Option (Bool × List Char)

def sign (neg : Bool) : List Char := if neg then ['-'] else []

def tailText : Exponent → List Char
  | none => []
  | some (neg, ds) => 'e' :: (sign neg ++ ds)

def exponent : Exponent → Int
  | none => 0
  | some (neg, ds) => if neg then -(value ds : Int) else (value ds : Int)

def expOK : Exponent → Prop
  | none => True
  | some (_, ds) => noLeadingZero ds = true

def printed (x : Int) : Exponent :=
  if x < 0 then some (true, digitsW (ndigits (-x).toNat) (-x).toNat)
  else some (false, digitsW (ndigits x.toNat) x.toNat)

theorem printed_ok (x : Int) :
    expOK (printed x) ∧ exponent (printed x) = x ∧ tailText (printed x) = 'e' :: expText x := by
  unfold printed expText
  split
  · refine ⟨whole_print _, ?_, rfl⟩
    simp only [exponent, ↓reduceIte, (read_write (width (-x).toNat).2.1).2.2]
    omega
  · refine ⟨whole_print _, ?_, rfl⟩
    simp only [exponent, Bool.false_eq_true, ↓reduceIte, (read_write (width x.toNat).2.1).2.2]
    omega

theorem exp_normal {neg : Bool} {ds : List Char} (h : noLeadingZero ds = true) :
    let t := tailText (some (neg, ds))
    let u := 'e' :: expText (exponent (some (neg, ds)))
    t = u ∨ u.length < t.length := by
  have e : digitsW (ndigits (value ds)) (value ds) = ds := by
    rw [whole_length h, write_read (whole_spec.mp h).1]
  cases neg
  · left
    change 'e' :: ds = 'e' :: expText (value ds : Int)
    unfold expText
    rw [ite_eq_right (show ¬(value ds : Int) < 0 by omega), Int.toNat_natCast, e]
  · by_cases hz : value ds = 0
    · right
      have := (whole_spec.mp h).2.1
      have he : expText 0 = ['0'] := by
        change digitsW (ndigits 0) 0 = ['0']
        rw [show ndigits 0 = 1 by rw [ndigits]; decide] <;> rfl
      change ('e' :: expText (-(value ds : Int))).length < ('e' :: '-' :: ds).length
      rw [hz, show -((0 : Nat) : Int) = 0 from rfl, he]
      simp only [List.length_cons, List.length_nil]
      omega
    · left
      have hn : -(value ds : Int) < 0 := by omega
      change 'e' :: '-' :: ds = 'e' :: expText (-(value ds : Int))
      unfold expText
      rw [ite_eq_left hn, Int.neg_neg, Int.toNat_natCast, e]

def parseExp : List Char → Option Exponent
  | [] => some none
  | 'e' :: '-' :: ds => if noLeadingZero ds then some (some (true, ds)) else none
  | 'e' :: ds => if noLeadingZero ds then some (some (false, ds)) else none
  | _ => none

theorem not_dash {c : Char} (h : c.isDigit = true) : c ≠ '-' := by
  intro e
  subst c
  exact absurd h (by decide)

theorem parse_exp {cs : List Char} {e : Exponent} (h : parseExp cs = some e) :
    expOK e ∧ cs = tailText e := by
  unfold parseExp at h
  split at h
  · cases h; exact ⟨trivial, rfl⟩
  · split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · contradiction
  · split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · contradiction
  · contradiction

theorem parse_tail {e : Exponent} (h : expOK e) : parseExp (tailText e) = some e := by
  rcases e with _|⟨neg, ds⟩
  · rfl
  change noLeadingZero ds = true at h
  cases neg with
  | true => simp [tailText, sign, parseExp, h]
  | false =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have hn := not_dash (digits_cons.mp (whole_spec.mp h).1).1
      simp [tailText, sign, parseExp, hn, h]

theorem text_chars (cs : List Char) : (charsText cs).toList = cs := by
  suffices h : ∀ acc : String, (cs.foldl String.push acc).toList = acc.toList ++ cs by
    simpa [charsText] using h ""
  induction cs with
  | nil => intro acc; simp
  | cons c cs ih => intro acc; simp [List.foldl_cons, ih, String.toList_push]

theorem suffix_facts {s : String} {f : FloatFmt} (h : floatFormat? s = some f) (a : List Char) :
    splitSuffix (a ++ '_' :: s.toList) = some (a, s) ∧ intSuffixes.find? (·.1 == s) = none := by
  have hs : s = "f32" ∨ s = "f64" := by
    unfold floatFormat? at h
    split at h <;> simp_all
  have both (x y : Char) (hx : (x != '_') = true) (hy : (y != '_') = true) :
      splitSuffix (a ++ ['_', 'f', x, y]) =
      some (a, charsText ['f', x, y]) := by
    have hlen : (3 == a.length + 4) = false := by simp
    simp [splitSuffix, List.reverse_append, List.takeWhile_cons, hx, hy, hlen]
  rcases hs with rfl|rfl
  · exact ⟨both '3' '2' rfl rfl, by decide +kernel⟩
  · exact ⟨both '6' '4' rfl rfl, by decide +kernel⟩


def body (s : String) (neg : Bool) (ds : List Char) : Option LiteralShape :=
  let w := ds.takeWhile (· != '.')
  match ds.drop w.length with
  | '.' :: after =>
    let r := after.takeWhile Char.isDigit
    match parseExp (after.drop r.length) with
    | some e => if noLeadingZero w && !r.isEmpty then some (.float neg w r e s) else none
    | none => none
  | _ => none

def signedBody (s : String) (a : List Char) : Option LiteralShape :=
  match a with
  | '-' :: ds => body s true ds
  | _ => body s false a

theorem shape_body {s : String} {f : FloatFmt} (h : floatFormat? s = some f) (a : List Char) :
    numericShape (charsText (a ++ '_' :: s.toList)) = signedBody s a := by
  obtain ⟨hs, hi⟩ := suffix_facts h a
  unfold numericShape
  rw [text_chars, hs]
  cases a with
  | nil => simp only [hi, h] <;> rfl
  | cons c cs =>
    by_cases hc : c = '-'
    · subst c; simp only [hi, h] <;> rfl
    · have sig : (match c :: cs with
          | '-' :: rest => (true, rest)
          | _ => (false, c :: cs)) = (false, c :: cs) := by
        split <;> simp_all
      have hsigned : signedBody s (c :: cs) = body s false (c :: cs) := by
        simp [signedBody, hc]
      simp only [hi, h, hsigned]
      exact congrArg (fun p : Bool × List Char => body s p.1 p.2) sig

theorem take_drop (p : Char → Bool) (ds : List Char) :
    ds.takeWhile p ++ ds.drop (ds.takeWhile p).length = ds := by
  have hd := List.takeWhile_append_dropWhile (p := p) (l := ds)
  have h := congrArg (List.drop (ds.takeWhile p).length) hd
  rw [List.drop_append_length] at h
  rw [← h, hd]

theorem read_body {s : String} {ds w r : List Char} {neg n : Bool} {e : Exponent}
    (h : body s n ds = some (.float neg w r e s)) :
    n = neg ∧ noLeadingZero w = true ∧ Digits r ∧ 0 < r.length ∧ expOK e ∧
    ds = w ++ '.' :: (r ++ tailText e) := by
  unfold body at h
  dsimp only at h
  split at h
  next after hw =>
    split at h
    next ex he =>
      split at h
      next ok =>
        cases h
        obtain ⟨hwhole, hn⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨hgood, htail⟩ := parse_exp he
        refine ⟨rfl, hwhole, List.all_takeWhile, ?_, hgood, ?_⟩
        · apply Nat.pos_of_ne_zero
          intro hz
          rw [List.length_eq_zero_iff.mp hz] at hn
          contradiction
        · have a := take_drop (· != '.') ds
          have b := take_drop Char.isDigit after
          rw [hw] at a
          rw [htail] at b
          rw [b]
          exact a.symm
      · contradiction
    · contradiction
  · contradiction

theorem read_shape {s : String} {f : FloatFmt} (hf : floatFormat? s = some f)
    {a w r : List Char} {neg : Bool} {e : Exponent}
    (h : numericShape (charsText (a ++ '_' :: s.toList)) = some (.float neg w r e s)) :
    noLeadingZero w = true ∧ Digits r ∧ 0 < r.length ∧ expOK e ∧
      a = sign neg ++ (w ++ '.' :: (r ++ tailText e)) := by
  rw [shape_body hf] at h
  unfold signedBody at h
  split at h
  · obtain ⟨hn, hw, hr, hp, he, hd⟩ := read_body h
    subst neg
    exact ⟨hw, hr, hp, he, by rw [hd] <;> rfl⟩
  · obtain ⟨hn, hw, hr, hp, he, hd⟩ := read_body h
    subst neg
    exact ⟨hw, hr, hp, he, hd⟩

theorem write_shape {s : String} {f : FloatFmt} (hf : floatFormat? s = some f)
    {w r : List Char} {e : Exponent} (hw : noLeadingZero w = true)
    (hr : Digits r) (hp : 0 < r.length) (he : expOK e) (neg : Bool) :
    numericShape (charsText ((sign neg ++ (w ++ '.' :: (r ++ tailText e))) ++ '_' :: s.toList)) =
      some (.float neg w r e s) := by
  rw [shape_body hf]
  have hd := (whole_spec.mp hw).1
  have hs : signedBody s (sign neg ++ (w ++ '.' :: (r ++ tailText e))) =
      body s neg (w ++ '.' :: (r ++ tailText e)) := by
    cases neg
    · cases w with
      | nil => contradiction
      | cons c cs =>
        have hn := not_dash (digits_cons.mp hd).1
        simp [sign, signedBody, hn]
    · rfl
  have nw : ∀ c ∈ w, (c != '.') = true := by
    intro c hc
    have := List.all_eq_true.mp hd c hc
    apply bne_iff_ne.mpr
    intro eq
    subst c
    contradiction
  have stop : (tailText e).takeWhile Char.isDigit = [] := by
    rcases e with _|⟨n, ds⟩ <;> rfl
  have dot : ('.' :: (r ++ tailText e)).takeWhile (· != '.') = [] := rfl
  have ne : r.isEmpty = false := by cases r <;> simp_all
  rw [hs]
  unfold body
  simp only [List.takeWhile_append_of_pos nw, dot, List.append_nil, List.drop_append_length,
    List.takeWhile_append_of_pos (List.all_eq_true.mp hr), stop, parse_tail he, hw, ne]
  rfl

/-! ## Exact ratios and the bounds of the exponent search -/

def LEq (a b : Ratio) : Prop := a.num * b.den ≤ b.num * a.den
def LTq (a b : Ratio) : Prop := a.num * b.den < b.num * a.den

theorem LEq.trans {a b c : Ratio} (h : LEq a b) (k : LEq b c) (p : 0 < b.den) : LEq a c := by
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = a.num * b.den * c.den := by ac_rfl
    _ ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ h
    _ = b.num * c.den * a.den := by ac_rfl
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ k
    _ = _ := by ac_rfl

theorem LTq.le {a b : Ratio} (h : LTq a b) : LEq a b := Nat.le_of_lt h

theorem LTq.not_ge {a b : Ratio} (h : LTq a b) : ¬LEq b a := Nat.not_le_of_gt h

abbrev D := Ratio.ofDecimal
abbrev B := Ratio.ofBinary

theorem d_pos {n : Nat} (hn : 0 < n) (t : Int) : 0 < (D n t).num ∧ 0 < (D n t).den := by
  unfold D Ratio.ofDecimal
  split
  · exact ⟨Nat.mul_pos hn (ten_pos _), Nat.zero_lt_one⟩
  · exact ⟨hn, ten_pos _⟩

theorem b_pos {n : Nat} (hn : 0 < n) (t : Int) : 0 < (B n t).num ∧ 0 < (B n t).den := by
  unfold B Ratio.ofBinary
  split
  · exact ⟨Nat.mul_pos hn (Nat.two_pow_pos _), Nat.zero_lt_one⟩
  · exact ⟨hn, Nat.two_pow_pos _⟩

theorem ends_pos {b : FloatBits} (hm : b.m ≠ 0) (f : FloatFmt) :
    (0 < (b.lower f).num ∧ 0 < (b.lower f).den) ∧ 0 < b.upper.num ∧ 0 < b.upper.den := by
  unfold FloatBits.lower FloatBits.upper
  split <;> exact ⟨b_pos (by omega) _, b_pos (by omega) _⟩

theorem interval {b : FloatBits} {f : FloatFmt} {x : Ratio} (h : b.holds f x = true) :
    LEq (b.lower f) x ∧ LEq x b.upper := by
  unfold FloatBits.holds at h
  split at h
  · simpa [LEq, Ratio.le] using h
  · simp only [Ratio.lt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Nat.le_of_lt h.1, Nat.le_of_lt h.2⟩

theorem d_form (n : Nat) (t : Int) :
    D n t = ⟨n * pow10 t.toNat, pow10 (-t).toNat⟩ := by
  unfold D Ratio.ofDecimal
  split
  · rw [show (-t).toNat = 0 by omega] <;> rfl
  · rw [show t.toNat = 0 by omega, show pow10 0 = 1 from rfl, Nat.mul_one]

theorem b_form (n : Nat) (t : Int) :
    B n t = ⟨n * pow2 t.toNat, pow2 (-t).toNat⟩ := by
  unfold B Ratio.ofBinary
  split
  · rw [show (-t).toNat = 0 by omega] <;> rfl
  · rw [show t.toNat = 0 by omega, show pow2 0 = 1 from rfl, Nat.mul_one]

theorem scale (n k : Nat) (t x : Int) (h : x = t + k) :
    (D 1 x).num * (D n t).den = pow10 k * (pow10 t.toNat * pow10 (-x).toNat) ∧
    (D n t).num * (D 1 x).den = n * (pow10 t.toNat * pow10 (-x).toNat) := by
  rw [d_form, d_form]
  constructor
  · simp only [Nat.one_mul, pow10, ← Nat.pow_add]
    rw [show x.toNat + (-t).toNat = k + (t.toNat + (-x).toNat) by omega]
  · exact Nat.mul_assoc _ _ _

theorem power_mono {x y : Int} (h : x ≤ y) : LEq (D 1 x) (D 1 y) := by
  have a := scale 1 (y - x).toNat x y (by omega)
  unfold LEq
  rw [a.1, a.2]
  exact Nat.mul_le_mul_right _ (ten_pos _)

theorem scientific_bounds {n k : Nat} {x : Int} (hk : 2 ≤ k)
    (hl : pow10 (k - 1) ≤ n) (hu : n < pow10 k) :
    LEq (D 1 x) (D n (x + 1 - k)) ∧ LTq (D n (x + 1 - k)) (D 1 (x + 1)) := by
  have a := scale n (k - 1) (x + 1 - k) x (by omega)
  have b := scale n k (x + 1 - k) (x + 1) (by omega)
  unfold LEq LTq
  rw [a.1, a.2, b.1, b.2]
  exact ⟨Nat.mul_le_mul_right _ hl, Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos (ten_pos _) (ten_pos _))⟩

theorem down_bounds (r : Ratio) (fuel : Nat) (e : Int)
    (lo : LEq (D 1 (e - fuel)) r) (hi : LTq r (D 1 (e + 1))) :
    LEq (D 1 (decExpFrom r fuel e)) r ∧ LTq r (D 1 (decExpFrom r fuel e + 1)) := by
  induction fuel generalizing e with
  | zero => simpa [decExpFrom] using And.intro lo hi
  | succ fuel ih =>
    rw [decExpFrom]
    split
    next h => exact ⟨by simpa [Ratio.le, LEq, D] using h, hi⟩
    next h =>
      apply ih
      · rwa [show e - 1 - fuel = e - (fuel.succ : Int) by omega]
      · rw [show e - 1 + 1 = e by omega]
        simp only [Ratio.le, decide_eq_true_eq] at h
        exact Nat.lt_of_not_ge h

theorem magnitude {r : Ratio} (hn : 0 < r.num) (hd : 0 < r.den) :
    LEq (D 1 (decExp r)) r ∧ LTq r (D 1 (decExp r + 1)) := by
  unfold decExp
  apply down_bounds
  · let e : Int := (ndigits r.num : Int) - ((ndigits r.num + ndigits r.den + 1 : Nat) : Int)
    change LEq (D 1 e) r
    unfold LEq
    rw [d_form, show e.toNat = 0 by dsimp [e]; omega]
    change 1 * r.den ≤ r.num * pow10 (-e).toNat
    have ha : pow10 (ndigits r.den) ≤ pow10 (-e).toNat :=
      Nat.pow_le_pow_of_le (by decide) (by dsimp [e]; omega)
    exact Nat.mul_le_mul hn (Nat.le_trans (Nat.le_of_lt (width r.den).2.1) ha)
  · let e : Int := (ndigits r.num : Int) + 1
    change LTq r (D 1 e)
    unfold LTq
    rw [d_form, show (-e).toNat = 0 by dsimp [e]; omega]
    change r.num * 1 < 1 * pow10 e.toNat * r.den
    rw [Nat.mul_one, Nat.one_mul]
    have ha : pow10 (ndigits r.num) ≤ pow10 e.toNat :=
      Nat.pow_le_pow_of_le (by decide) (by dsimp [e]; omega)
    exact Nat.lt_of_lt_of_le (width r.num).2.1 (Nat.le_trans ha (Nat.le_mul_of_pos_right _ hd))

def exps (f : FloatFmt) (b : FloatBits) : List Int :=
  let e := decExp (b.lower f)
  (List.range ((decExp b.upper - e).toNat + 1)).map fun (i : Nat) => e + (i : Int)

theorem found_exp {f : FloatFmt} {b : FloatBits} {n k : Nat} {x : Int} (hm : b.m ≠ 0)
    (hk : 2 ≤ k) (hl : pow10 (k - 1) ≤ n) (hu : n < pow10 k)
    (hin : b.holds f (D n (x + 1 - k)) = true) : x ∈ exps f b := by
  obtain ⟨al, au⟩ := ends_pos hm f
  obtain ⟨low, high⟩ := scientific_bounds (x := x) hk hl hu
  obtain ⟨lo, hi⟩ := interval hin
  have dp (z : Int) := (d_pos Nat.zero_lt_one z).2
  have px := (d_pos (Nat.lt_of_lt_of_le (ten_pos _) hl) (x + 1 - k)).2
  have l : decExp (b.lower f) ≤ x := by
    apply Int.le_of_not_gt
    intro lt
    exact high.not_ge (((power_mono (show x + 1 ≤ decExp (b.lower f) by omega)).trans
      (magnitude al.1 al.2).1 (dp _)).trans lo al.2)
  have u : x ≤ decExp b.upper := by
    apply Int.le_of_not_gt
    intro lt
    exact (magnitude au.1 au.2).2.not_ge (((power_mono (show decExp b.upper + 1 ≤ x by omega)).trans
      low (dp _)).trans hi px)
  exact List.mem_map.mpr ⟨(x - decExp (b.lower f)).toNat, List.mem_range.mpr (by omega), by omega⟩


/-! ## Least coefficient of a fixed layout -/

def ceilingAt (lo : Ratio) (closed : Bool) (t : Int) : Nat :=
  let u := if 0 ≤ t then lo.num else lo.num * pow10 (-t).toNat
  let w := if 0 ≤ t then pow10 t.toNat * lo.den else lo.den
  if closed then (u + w - 1) / w else u / w + 1

theorem ceil_le {w : Nat} (hw : 0 < w) (u n : Nat) :
    (u + w - 1) / w ≤ n ↔ u ≤ n * w := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw, Nat.succ_mul]
  omega

theorem ceiling_spec {lo : Ratio} (hd : 0 < lo.den) (c : Bool) (t : Int) (n : Nat) :
    ceilingAt lo c t ≤ n ↔ (if c then LEq lo (D n t) else LTq lo (D n t)) := by
  unfold ceilingAt LEq LTq D Ratio.ofDecimal
  by_cases ht : 0 ≤ t
  · have p := Nat.mul_pos (ten_pos t.toNat) hd
    cases c <;> simp only [ht, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, Nat.mul_assoc,
      ceil_le p, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul p]
  · cases c <;> simp only [ht, ↓reduceIte, Bool.false_eq_true,
      ceil_le hd, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hd]

theorem holds_iff {f : FloatFmt} {b : FloatBits} (hm : b.m ≠ 0) (n : Nat) (t : Int) :
    b.holds f (D n t) = true ↔ ceilingAt (b.lower f) b.closed t ≤ n ∧
      (if b.closed then LEq (D n t) b.upper else LTq (D n t) b.upper) := by
  rw [ceiling_spec (ends_pos hm f).1.2]
  unfold FloatBits.holds
  split <;> simp [Ratio.le, Ratio.lt, LEq, LTq]

theorem least_sound {f : FloatFmt} {b : FloatBits} {a c n : Nat} {t : Int}
    (h : leastIn f b t a c = some n) : a ≤ n ∧ n < c ∧ b.holds f (D n t) = true := by
  change (if max a (ceilingAt (b.lower f) b.closed t) < c &&
      b.holds f (D (max a (ceilingAt (b.lower f) b.closed t)) t) then
      some (max a (ceilingAt (b.lower f) b.closed t)) else none) = some n at h
  split at h
  next ok =>
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨Nat.le_max_left _ _, ok⟩
  · contradiction

theorem least_covers {f : FloatFmt} {b : FloatBits} {a c m : Nat} {t : Int}
    (hm : b.m ≠ 0) (hl : a ≤ m) (hu : m < c) (hin : b.holds f (D m t) = true) :
    ∃ n, leastIn f b t a c = some n ∧ n ≤ m := by
  let n := max a (ceilingAt (b.lower f) b.closed t)
  obtain ⟨lower, upper⟩ := (holds_iff hm m t).mp hin
  have le : n ≤ m := Nat.max_le.mpr ⟨hl, lower⟩
  have ok : b.holds f (D n t) = true := by
    rw [holds_iff hm]
    refine ⟨Nat.le_max_right _ _, ?_⟩
    rw [d_form] at upper ⊢
    have mon := Nat.mul_le_mul_right b.upper.den (Nat.mul_le_mul_right (pow10 t.toNat) le)
    split at upper <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;>
      first | exact Nat.le_trans mon upper | exact Nat.lt_of_le_of_lt mon upper
  refine ⟨n, ?_, le⟩
  change (if n < c && b.holds f (D n t) then some n else none) = some n
  simp [ok, Nat.lt_of_le_of_lt le hu]

theorem coeff_pos {f : FloatFmt} {b : FloatBits} {n : Nat} {t : Int} (hm : b.m ≠ 0)
    (hin : b.holds f (D n t) = true) : 0 < n := by
  have hl := (interval hin).1
  unfold LEq at hl
  rw [d_form] at hl
  have p := Nat.mul_pos (ends_pos hm f).1.1 (ten_pos (-t).toNat)
  cases n with
  | zero =>
    simp only [Nat.zero_mul] at hl
    exact False.elim (Nat.not_le_of_gt p hl)
  | succ => exact Nat.succ_pos _

/-! ## An exact decimal strictly between both midpoints -/

def exactPair (b : FloatBits) : Nat × Nat :=
  if 0 ≤ b.q then (b.m * pow2 b.q.toNat * 10, 1) else (b.m * 5 ^ (-b.q).toNat, (-b.q).toNat)

def bound (b : FloatBits) : Nat := ndigits (exactPair b).1 + (exactPair b).2 + 2

theorem pair_eq (b : FloatBits) :
    0 < (exactPair b).2 ∧ ∃ z : Nat, 0 < z ∧
    D (exactPair b).1 (-((exactPair b).2 : Int)) =
      ⟨(B b.m b.q).num * z, (B b.m b.q).den * z⟩ := by
  unfold exactPair
  split
  next h =>
    refine ⟨Nat.zero_lt_one, 10, by decide, ?_⟩
    simp [D, Ratio.ofDecimal, B, Ratio.ofBinary, h, pow10]
  next h =>
    let k := (-b.q).toNat
    have p : 0 < k := by dsimp [k]; omega
    refine ⟨p, 5 ^ k, Nat.pow_pos (by decide), ?_⟩
    change D (b.m * 5 ^ k) (-(k : Int)) = _
    have neg : ¬0 ≤ -(k : Int) := by omega
    simp only [D, Ratio.ofDecimal, B, Ratio.ofBinary, neg, h, ↓reduceIte, Int.neg_neg,
      Int.toNat_natCast]
    show (Ratio.mk _ (pow10 k)) = Ratio.mk _ (pow2 k * 5 ^ k)
    rw [show pow10 k = pow2 k * 5 ^ k from Nat.mul_pow 2 5 k]

theorem binary_cross (m n k : Nat) (q : Int) :
    (B n (q - k)).num * (B m q).den =
      n * (pow2 (q - k).toNat * pow2 (-q).toNat) ∧
    (B m q).num * (B n (q - k)).den =
      (pow2 k * m) * (pow2 (q - k).toNat * pow2 (-q).toNat) := by
  rw [b_form, b_form]
  constructor
  · exact Nat.mul_assoc _ _ _
  · change m * pow2 q.toNat * pow2 (-(q - k)).toNat = _
    rw [Nat.mul_comm (pow2 k) m]
    simp only [pow2, Nat.mul_assoc, ← Nat.pow_add]
    rw [show q.toNat + (-(q - k)).toNat = k + ((q - k).toNat + (-q).toNat) by omega]

theorem between {b : FloatBits} (hm : b.m ≠ 0) (f : FloatFmt) :
    LTq (b.lower f) (B b.m b.q) ∧ LTq (B b.m b.q) b.upper := by
  have low (k : Nat) (h : 0 < pow2 k * b.m) :
      LTq (B (pow2 k * b.m - 1) (b.q - k)) (B b.m b.q) := by
    obtain ⟨a, c⟩ := binary_cross b.m (pow2 k * b.m - 1) k b.q
    unfold LTq
    rw [a, c]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  constructor
  · unfold FloatBits.lower
    split
    · exact low 2 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero hm))
    · exact low 1 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero hm))
  · obtain ⟨a, c⟩ := binary_cross b.m (2 * b.m + 1) 1 b.q
    unfold LTq FloatBits.upper
    change (B b.m b.q).num * (B (2 * b.m + 1) (b.q - (1 : Nat))).den <
      (B (2 * b.m + 1) (b.q - (1 : Nat))).num * (B b.m b.q).den
    rw [a, c]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))

theorem pair_holds {b : FloatBits} (hm : b.m ≠ 0) (f : FloatFmt) :
    b.holds f (D (exactPair b).1 (-((exactPair b).2 : Int))) = true := by
  obtain ⟨_, z, hz, eq⟩ := pair_eq b
  obtain ⟨lo, hi⟩ := between hm f
  have a := Nat.mul_lt_mul_of_pos_right lo hz
  have c := Nat.mul_lt_mul_of_pos_right hi hz
  rw [eq]
  have lower : LTq (b.lower f) ⟨(B b.m b.q).num * z, (B b.m b.q).den * z⟩ := by
    unfold LTq
    dsimp only
    rw [← Nat.mul_assoc, Nat.mul_right_comm _ z]
    exact a
  have upper : LTq ⟨(B b.m b.q).num * z, (B b.m b.q).den * z⟩ b.upper := by
    unfold LTq
    dsimp only
    rw [Nat.mul_right_comm _ z, ← Nat.mul_assoc b.upper.num]
    exact c
  unfold FloatBits.holds
  split
  · simp only [Ratio.le, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lower.le, upper.le⟩
  · simp only [Ratio.lt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lower, upper⟩


/-! ## From a minimum to a candidate -/

/-- The exponent fold in `floatDenotes` subtracts character codes in
`Int`. On digits the subtractions in `value` never truncate. -/
theorem exponent_digits {ds : List Char} (hd : Digits ds) (k : Nat) :
    ds.foldl (fun (n : Int) c => n * 10 + ((c.toNat : Int) - ('0'.toNat : Int))) (k : Int) =
      (ds.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) k : Nat) := by
  induction ds generalizing k with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := digits_cons.mp hd
    have h : '0'.toNat ≤ c.toNat := (digit_bounds hc).1
    rw [List.foldl_cons, List.foldl_cons, ← Int.ofNat_sub h]
    exact ih ht (k * 10 + (c.toNat - '0'.toNat))

def readExponent : Exponent → Int
  | none => 0
  | some (neg, ds) =>
    let n := ds.foldl (fun (n : Int) c => n * 10 + ((c.toNat : Int) - ('0'.toNat : Int))) 0
    if neg then -n else n

theorem read_exponent {e : Exponent} (he : expOK e) : readExponent e = exponent e := by
  rcases e with _|⟨neg, ds⟩
  · rfl
  have eq := exponent_digits (whole_spec.mp (show noLeadingZero ds = true from he)).1 0
  change ds.foldl (fun (n : Int) c => n * 10 + ((c.toNat : Int) - ('0'.toNat : Int))) 0 =
    (value ds : Int) at eq
  simp only [readExponent, exponent, eq]

theorem denotes_iff (rounds : RoundBinaryExact) {s : String} {f : FloatFmt}
    (hf : floatFormat? s = some f) {b : FloatBits} (hm : b.m ≠ 0)
    (neg : Bool) (w r : List Char) (e : Exponent) (he : expOK e) :
    floatDenotes (.float neg w r e s) = some (s, neg, some b) ↔
      0 < value (w ++ r) ∧ b.valid f = true ∧ b.neg = neg ∧
        b.holds f (D (value (w ++ r)) (exponent e - r.length)) = true := by
  simp only [floatDenotes, hf]
  change (if value (w ++ r) == 0 then some (s, neg, none) else
    (roundBinary f neg (D (value (w ++ r)) (readExponent e - r.length))).map
      (fun a => (s, neg, some a))) = some (s, neg, some b) ↔ _
  rw [read_exponent he]
  by_cases h : value (w ++ r) = 0
  · simp [h]
  have hp := Nat.pos_of_ne_zero h
  obtain ⟨hn, hd⟩ := d_pos hp (exponent e - r.length)
  rw [← rounds f neg _ b hn hd hm]
  simp [h, hp, Option.map_eq_some_iff]

theorem leading {c : Char} {cs : List Char} (hd : Digits (c :: cs)) :
    c ≠ '0' ↔ pow10 cs.length ≤ value (c :: cs) := by
  obtain ⟨hc, ht⟩ := digits_cons.mp hd
  rw [value_cons]
  constructor
  · intro hn
    have he : c.toNat ≠ 48 := fun h => hn (Char.toNat_inj.mp h)
    have := digit_bounds hc
    have m := Nat.mul_le_mul_right (pow10 cs.length) (show 1 ≤ c.toNat - 48 by omega)
    rw [Nat.one_mul] at m
    omega
  · intro h he
    subst c
    rw [show '0'.toNat = 48 from rfl, Nat.sub_self, Nat.zero_mul, Nat.zero_add] at h
    exact Nat.not_le_of_gt (value_lt ht) h

theorem make_candidate (rounds : RoundBinaryExact) {s : String} {f : FloatFmt}
    (hf : floatFormat? s = some f) {b : FloatBits} (hm : b.m ≠ 0) (hv : b.valid f = true)
    {l k n : Nat} {e : Exponent} (hl : 1 ≤ l) (hk : l < k)
    (he : expOK e) (hs : e.isSome = true → l = 1)
    (low : l ≠ 1 ∨ e.isSome = true → pow10 (k - 1) ≤ n)
    (hu : n < pow10 k)
    (hin : b.holds f (D n (exponent e - ((k - l : Nat) : Int))) = true) :
    FloatCandidate s b (sign b.neg ++ dotted l (digitsW k n) (tailText e)) := by
  let w := (digitsW k n).take l
  let r := (digitsW k n).drop l
  obtain ⟨len, ds, eq⟩ := read_write hu
  have ew : w.length = l := by simp [w, len, Nat.min_eq_left (Nat.le_of_lt hk)]
  have er : r.length = k - l := by simp [r, len]
  have cat : w ++ r = digitsW k n := List.take_append_drop _ _
  have both : Digits w ∧ Digits r := by
    have t : Digits (w ++ r) := cat.symm ▸ ds
    simpa [Digits] using t
  have head : l ≠ 1 ∨ e.isSome = true → ∃ c cs, w = c :: cs ∧ c ≠ '0' := by
    intro h
    have p := low h
    have all : Digits (w ++ r) := by rw [cat]; exact ds
    have val : value (w ++ r) = n := by rw [cat, eq]
    generalize w = a at ew all val ⊢
    cases a with
    | nil => simp at ew; omega
    | cons c cs =>
      refine ⟨c, cs, rfl, (leading (cs := cs ++ r) all).mpr ?_⟩
      rw [List.length_append, show cs.length + r.length = k - 1 by
        rw [List.length_cons] at ew; omega]
      exact val.symm ▸ p
  have whole : noLeadingZero w = true := by
    rw [whole_spec]
    refine ⟨both.1, by omega, fun h => ?_⟩
    obtain ⟨c, cs, a, nz⟩ := head (.inl (by omega))
    have d := both.1
    rw [a] at d ⊢
    exact (leading d).mp nz
  refine ⟨b.neg, w, r, e, write_shape hf whole both.2 (by omega) he _, ?_, ?_⟩
  · intro h
    obtain ⟨c, cs, a, nz⟩ := head (.inr h)
    refine ⟨ew.trans (hs h), ?_⟩
    rw [a]
    simp [nz]
  · rw [denotes_iff rounds hf hm _ _ _ _ he, cat, eq, er]
    exact ⟨coeff_pos hm hin, hv, rfl, hin⟩

theorem plain_eq (l r n : Nat) : plainLaid l r n = dotted l (digitsW (l + r) n) [] := by
  simp [plainLaid, dotted]

theorem sci_eq (k : Nat) (x : Int) (n : Nat) :
    sciLaid k x n = dotted 1 (digitsW k n) ('e' :: expText x) := by
  simp [sciLaid, dotted, List.append_assoc]

theorem sci_scale (x : Int) {k : Nat} (h : 2 ≤ k) :
    exponent (printed x) - ((k - 1 : Nat) : Int) = x + 1 - k := by
  rw [(printed_ok x).2.1]
  omega

theorem layout_sound (rounds : RoundBinaryExact) {s : String} {f : FloatFmt}
    (hf : floatFormat? s = some f) {b : FloatBits} (hm : b.m ≠ 0) (hv : b.valid f = true)
    {xs : List Int} {i : Nat} {a : List Char} (ha : a ∈ layoutLeasts f b xs i) :
    a.length = i ∧ FloatCandidate s b (sign b.neg ++ a) := by
  unfold layoutLeasts at ha
  rcases List.mem_append.mp ha with hp|hs
  · obtain ⟨l, _, h⟩ := List.mem_filterMap.mp hp
    split at h
    next ok =>
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨low, hu, hin⟩ := least_sound hn
      have e : l + (i - 1 - l) = i - 1 := by omega
      rw [plain_eq, e]
      constructor
      · rw [dotted_len, (read_write hu).1, List.length_nil]; omega
      · refine make_candidate rounds hf hm hv (e := none) ok.1 (by omega) trivial
          (by simp) ?_ hu ?_
        · intro need
          have ne : l ≠ 1 := by simpa using need
          rw [ite_eq_right ne] at low
          exact low
        · simpa [exponent] using hin
    · contradiction
  · obtain ⟨x, _, h⟩ := List.mem_filterMap.mp hs
    split at h
    next ok =>
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨low, hu, hin⟩ := least_sound hn
      have hk : 2 ≤ i - 2 - (expText x).length := by omega
      rw [sci_eq]
      constructor
      · rw [dotted_len, (read_write hu).1, List.length_cons]; omega
      · rw [← (printed_ok x).2.2]
        refine make_candidate rounds hf hm hv (by decide) hk (printed_ok x).1
          (fun _ => rfl) (fun _ => ?_) hu ?_
        · rw [show i - 2 - (expText x).length - 1 = i - 3 - (expText x).length by omega]
          exact low
        · rwa [sci_scale x hk]
    · contradiction

/-! ## Every candidate has a layout at its length or earlier -/

def Covered (f : FloatFmt) (b : FloatBits) (a : List Char) : Prop :=
  ∃ i t, t ∈ layoutLeasts f b (exps f b) i ∧ Earlier t a

theorem plain_cover {f : FloatFmt} {b : FloatBits} (hm : b.m ≠ 0) {l r m : Nat}
    (hl : 1 ≤ l) (hr : 1 ≤ r) (low : l ≠ 1 → pow10 (l + r - 1) ≤ m)
    (hu : m < pow10 (l + r)) (hin : b.holds f (D m (-(r : Int))) = true) :
    ∃ a, a ∈ layoutLeasts f b (exps f b) (l + r + 1) ∧ Earlier a (plainLaid l r m) := by
  have lo : (if l = 1 then 0 else pow10 (l + r - 1)) ≤ m := by
    split
    · omega
    · exact low (by assumption)
  obtain ⟨n, hn, le⟩ := least_covers hm lo hu hin
  refine ⟨plainLaid l r n, List.mem_append.mpr (.inl (List.mem_filterMap.mpr
    ⟨l, List.mem_range.mpr (by omega), ?_⟩)), ?_⟩
  · rw [ite_eq_left (show 1 ≤ l ∧ l + 2 ≤ l + r + 1 by omega),
      show l + r + 1 - 1 - l = r by omega, show l + r + 1 - 2 = l + r - 1 by omega,
      Nat.add_sub_cancel, hn]
    rfl
  · rw [plain_eq, plain_eq]; exact dotted_order hu le l []

theorem sci_cover {f : FloatFmt} {b : FloatBits} (hm : b.m ≠ 0) {k m : Nat} {x : Int}
    (hk : 2 ≤ k) (low : pow10 (k - 1) ≤ m) (hu : m < pow10 k)
    (hin : b.holds f (D m (x + 1 - k)) = true) : Covered f b (sciLaid k x m) := by
  have hx := found_exp hm hk low hu hin
  obtain ⟨n, hn, le⟩ := least_covers hm low hu hin
  let i := k + 2 + (expText x).length
  refine ⟨i, sciLaid k x n, List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨x, hx, ?_⟩)), ?_⟩
  · rw [ite_eq_left (show (expText x).length + 4 ≤ i by dsimp [i]; omega),
      show i - 2 - (expText x).length = k by dsimp [i]; omega,
      show i - 3 - (expText x).length = k - 1 by dsimp [i]; omega, hn]
    rfl
  · rw [sci_eq, sci_eq]; exact dotted_order hu le 1 _

theorem full_low {w r : List Char} (hw : noLeadingZero w = true) (hr : Digits r)
    (hn : w ≠ ['0']) : pow10 ((w ++ r).length - 1) ≤ value (w ++ r) := by
  have h := (whole_spec.mp hw).1
  have all : Digits (w ++ r) := by simp [Digits] at h hr ⊢; exact ⟨h, hr⟩
  cases w with
  | nil => contradiction
  | cons c cs =>
    have ne := (leading h).mpr (whole_head hw hn)
    exact (leading (cs := cs ++ r) all).mp ne

theorem cover_digits {f : FloatFmt} {b : FloatBits} (hm : b.m ≠ 0)
    {w r : List Char} {e : Exponent} (hw : noLeadingZero w = true)
    (hr : Digits r) (hp : 0 < r.length) (he : expOK e)
    (hs : e.isSome = true → w.length = 1 ∧ w ≠ ['0'])
    (hin : b.holds f (D (value (w ++ r)) (exponent e - r.length)) = true) :
    Covered f b (w ++ '.' :: (r ++ tailText e)) := by
  obtain ⟨hd, hl, _⟩ := whole_spec.mp hw
  have all : Digits (w ++ r) := by simpa [Digits] using And.intro hd hr
  have upper := value_lt all
  have eq := write_read all
  cases e with
  | none =>
    rw [List.length_append] at upper eq
    have low (hn : w.length ≠ 1) : pow10 (w.length + r.length - 1) ≤ value (w ++ r) := by
      rw [← List.length_append]
      exact full_low hw hr (fun h => hn (by simp [h]))
    simp only [exponent, Int.zero_sub] at hin
    obtain ⟨a, ha, le⟩ := plain_cover hm hl hp low upper hin
    rw [plain_eq, eq] at le
    refine ⟨_, a, ha, ?_⟩
    simpa [dotted, tailText] using le
  | some p =>
    obtain ⟨neg, ds⟩ := p
    obtain ⟨one, nz⟩ := hs rfl
    have hk : 2 ≤ (w ++ r).length := by rw [List.length_append, one]; omega
    let x := exponent (some (neg, ds))
    rw [show exponent (some (neg, ds)) - r.length = x + 1 - (w ++ r).length by
      dsimp [x]; rw [List.length_append, one]; omega] at hin
    obtain ⟨i, a, ha, le⟩ := sci_cover hm hk (full_low hw hr nz) upper hin
    rw [sci_eq, eq, ← one, dotted, List.take_append_length, List.drop_append_length] at le
    refine ⟨i, a, ha, le.trans ?_⟩
    rcases exp_normal (neg := neg) (ds := ds) he with e|lt
    · left; rw [e]
    · right
      rw [before]
      left
      simp only [x, List.length_append, List.length_cons] at lt ⊢
      omega

theorem cover_candidate (rounds : RoundBinaryExact) {s : String} {f : FloatFmt}
    (hf : floatFormat? s = some f) {b : FloatBits} (hm : b.m ≠ 0)
    {a : List Char} (h : FloatCandidate s b a) :
    b.valid f = true ∧ ∃ t, a = sign b.neg ++ t ∧ Covered f b t := by
  obtain ⟨neg, w, r, e, shape, sci, val⟩ := h
  obtain ⟨hw, hr, hp, he, ha⟩ := read_shape hf shape
  obtain ⟨_, hv, hn, hin⟩ := (denotes_iff rounds hf hm neg w r e he).mp val
  rw [← hn] at ha
  exact ⟨hv, _, ha, cover_digits hm hw hr hp he sci hin⟩

theorem exact_layout {b : FloatBits} (hm : b.m ≠ 0) (f : FloatFmt) :
    ∃ i, i < bound b ∧ ∃ a, a ∈ layoutLeasts f b (exps f b) i := by
  let m := (exactPair b).1
  let r := (exactPair b).2
  let l := max 1 (ndigits m - r)
  have hr : 1 ≤ r := (pair_eq b).1
  have hl : 1 ≤ l := Nat.le_max_left _ _
  have hin : b.holds f (D m (-(r : Int))) = true := pair_holds hm f
  obtain ⟨hp, hu, low⟩ := width m
  have high : m < pow10 (l + r) :=
    Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_of_le (by decide) (by dsimp [l]; omega))
  have lower (hne : l ≠ 1) : pow10 (l + r - 1) ≤ m := by
    rw [show l + r = ndigits m by dsimp [l] at *; omega]
    exact low (Nat.ne_of_gt (coeff_pos hm hin))
  obtain ⟨a, ha, _⟩ := plain_cover hm hl hr lower high hin
  refine ⟨l + r + 1, ?_, a, ha⟩
  change l + r + 1 < ndigits m + r + 2
  dsimp [l]
  omega


/-! ## The first nonempty length and its least spelling -/

def Best (ss : List (List Char)) (a : List Char) : Prop :=
  a ∈ ss ∧ ∀ t ∈ ss, Earlier a t

theorem best (ss : List (List Char)) :
    firstSpelling ss = none ∧ ss = [] ∨ ∃ a, firstSpelling ss = some a ∧ Best ss a := by
  suffices all : ∀ xs : List (List Char), firstSpelling xs.reverse = none ∧ xs.reverse = [] ∨
      ∃ a, firstSpelling xs.reverse = some a ∧ Best xs.reverse a by
    simpa only [List.reverse_reverse] using all ss.reverse
  intro xs
  induction xs with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.reverse_cons]
    have step : firstSpelling (xs.reverse ++ [x]) =
        match firstSpelling xs.reverse with
        | none => some x
        | some a => if spellingBefore x a then some x else some a := by
      simp only [firstSpelling, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    right
    rcases ih with ⟨_, empty⟩|⟨a, ha, mem, earlier⟩
    · rw [empty]
      exact ⟨x, rfl, by simp, fun t h => Or.inl (by simpa using (List.mem_singleton.mp h).symm)⟩
    rw [step, ha]
    by_cases h : spellingBefore x a = true
    · refine ⟨x, by simp [h], by simp, fun t ht => ?_⟩
      rcases List.mem_append.mp ht with ht|ht
      · exact Earlier.trans (.inr h) (earlier t ht)
      · exact .inl (List.mem_singleton.mp ht).symm
    · refine ⟨a, by simp [h], List.mem_append.mpr (.inl mem), fun t ht => ?_⟩
      rcases List.mem_append.mp ht with ht|ht
      · exact earlier t ht
      · rw [List.mem_singleton.mp ht]
        exact earlier_of_not h

theorem first_none {ss : List (List Char)} (h : firstSpelling ss = none) : ss = [] := by
  rcases best ss with ⟨_, e⟩|⟨_, e, _⟩
  · exact e
  · rw [h] at e; contradiction

theorem first_best {ss : List (List Char)} {a : List Char} (h : firstSpelling ss = some a) :
    Best ss a := by
  rcases best ss with ⟨e, _⟩|⟨t, e, ht⟩
  · rw [h] at e; contradiction
  · rw [h] at e
    cases e
    exact ht

theorem first_index {g : Nat → Option (List Char)} {a : List Char} {n : Nat}
    (h : (List.range n).findSome? g = some a) :
    ∃ i, g i = some a ∧ ∀ j, j < i → g j = none := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append, List.findSome?_singleton] at h
    cases old : (List.range n).findSome? g with
    | none =>
      rw [old] at h
      exact ⟨n, h, fun j hj => List.findSome?_eq_none_iff.mp old j (List.mem_range.mpr hj)⟩
    | some t =>
      rw [old] at h
      change some t = some a at h
      cases h
      exact ih old

def search (f : FloatFmt) (b : FloatBits) : Option (List Char) :=
  (List.range (bound b)).findSome? fun i => firstSpelling (layoutLeasts f b (exps f b) i)

theorem found {b : FloatBits} (hm : b.m ≠ 0) (f : FloatFmt) : ∃ a, search f b = some a := by
  cases eq : search f b with
  | some a => exact ⟨a, rfl⟩
  | none =>
    obtain ⟨i, hi, a, mem⟩ := exact_layout hm f
    unfold search at eq
    have empty := first_none (List.findSome?_eq_none_iff.mp eq i (List.mem_range.mpr hi))
    rw [empty] at mem
    contradiction

theorem canonical_eq {b : FloatBits} (hm : b.m ≠ 0) (f : FloatFmt) :
    canonicalFloat f b = sign b.neg ++ (search f b).getD [] := by
  unfold canonicalFloat
  rw [ite_eq_right (show ¬(b.m == 0) = true by simpa using hm)]
  rfl

end FloatLeast

open FloatLeast in
theorem floatCanonicalIsLeast_of_roundBinaryExact : RoundBinaryExact → FloatCanonicalIsLeast := by
  intro rounds s f b a hf hm ha
  obtain ⟨hv, t, ht, j, u, hu, le⟩ := cover_candidate rounds hf hm ha
  obtain ⟨w, hw⟩ := found hm f
  rw [canonical_eq hm, hw, ht]
  change FloatCandidate s b (sign b.neg ++ w) ∧
    (sign b.neg ++ t = sign b.neg ++ w ∨ spellingBefore (sign b.neg ++ w) (sign b.neg ++ t) = true)
  unfold search at hw
  obtain ⟨i, hi, earlier⟩ := first_index hw
  obtain ⟨mem, winner⟩ := first_best hi
  obtain ⟨len, candidate⟩ := layout_sound rounds hf hm hv mem
  have hle : i ≤ j := by
    apply Nat.le_of_not_gt
    intro h
    have empty := first_none (earlier j h)
    rw [empty] at hu
    contradiction
  have ordered : Earlier w u := by
    rcases Nat.eq_or_lt_of_le hle with e|lt
    · subst j; exact winner u hu
    · have lu := (layout_sound rounds hf hm hv hu).1
      exact .inr (before.mpr (.inl (by omega)))
  exact ⟨candidate, Or.imp_left Eq.symm ((ordered.trans le).prepend (sign b.neg))⟩

end Kernel
