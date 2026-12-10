import Whitefoot.SyntaxProof.Shared

/-!
# Raw formation reads no byte past an LF

The lexer lemmas of `RenderInverse.lean` [FORM-3]: a form at a cursor reads
no byte past the next LF and ends before it, so the formation of bytes that
end in an LF, followed by more bytes, is the formation of the first part and
then that of the rest; and no formed token's text holds an LF, so neither
does the text of a token that `Tok.shaped` admits.
-/

namespace Kernel

namespace RenderInv

/-! ## The byte classes at an LF -/

theorem isLowerCont_ten : isLowerCont 10 = false := by decide
theorem isUpperCont_ten : isUpperCont 10 = false := by decide
theorem isLowerByte_ten : isLowerByte 10 = false := by decide
theorem isDigitByte_ten : isDigitByte 10 = false := by decide
theorem isWordByte_ten : isWordByte 10 = false := by decide

/-! ## Scans that stop at an LF -/

theorem spanWhile_lf {p : Nat → Bool} (hp : p 10 = false) :
    ∀ (w v : Bytes), spanWhile p (w ++ 10 :: v) = spanWhile p (w ++ [10])
  | [], v => by simp [spanWhile, hp]
  | c :: w, v => by simp only [List.cons_append, spanWhile, spanWhile_lf hp w v]

theorem spanWhile_le (p : Nat → Bool) : ∀ l : Bytes, spanWhile p l ≤ l.length
  | [] => by simp [spanWhile]
  | c :: l => by
    have := spanWhile_le p l
    simp only [spanWhile, List.length_cons]
    split <;> omega

theorem spanWhile_le_lf {p : Nat → Bool} (hp : p 10 = false) :
    ∀ w : Bytes, spanWhile p (w ++ [10]) ≤ w.length
  | [] => by simp [spanWhile, hp]
  | c :: w => by
    have := spanWhile_le_lf hp w
    simp only [List.cons_append, spanWhile, List.length_cons]
    split <;> omega

theorem utf8Length_ascii {b : Nat} (hb : b < 0x80) (rest : Bytes) : utf8Length (b :: rest) = some 1 := by
  simp [utf8Length, hb]

theorem utf8Length_lf (b : Nat) : ∀ (w v : Bytes),
    utf8Length (b :: (w ++ 10 :: v)) = utf8Length (b :: (w ++ [10]))
  | [], [] => rfl
  | [], [d] => by
    by_cases hE : b = 0xE0 <;> simp [utf8Length, hE]
  | [], d :: e :: v => by
    by_cases hE : b = 0xE0 <;> by_cases hF : b = 0xF0 <;> simp [utf8Length, hE, hF]
  | [c1], [] => rfl
  | [c1], d :: v => by simp [utf8Length]
  | [c1, c2], v => by first | rfl | simp [utf8Length]
  | c1 :: c2 :: c3 :: w, v => by first | rfl | simp [utf8Length]

/-! ## The numeric run -/

theorem numericRun_cons (prev b : Nat) (rest : Bytes) (h : ¬ (b = 0x2E ∧ rest.head? = some 0x2E)) :
    numericRun prev (b :: rest) =
      if isWordByte b || b == 0x2E || ((b == 0x2B || b == 0x2D) && (prev == 0x65 || prev == 0x45)) then
        numericRun b rest + 1
      else 0 := by
  rcases rest with _ | ⟨c, rest⟩
  · simp [numericRun]
  · by_cases hb : b = 0x2E
    · subst hb
      have hc : c ≠ 0x2E := fun hc => h ⟨rfl, by simp [hc]⟩
      simp [numericRun, hc]
    · simp [numericRun, hb]

theorem numericRun_dots (prev : Nat) (x : Bytes) : numericRun prev (0x2E :: 0x2E :: x) = 0 := by
  first | rfl | simp [numericRun]

theorem numericRun_ten (prev : Nat) (v : Bytes) : numericRun prev (10 :: v) = 0 := by
  rw [numericRun_cons prev 10 v (fun h => absurd h.1 (by decide))]
  simp [isWordByte_ten]

theorem numericRun_lf : ∀ (w v : Bytes) (prev : Nat),
    numericRun prev (w ++ 10 :: v) = numericRun prev (w ++ [10])
  | [], v, prev => by simp only [List.nil_append, numericRun_ten]
  | c :: w, v, prev => by
    simp only [List.cons_append]
    by_cases h : c = 0x2E ∧ (w ++ [10]).head? = some 0x2E
    · obtain ⟨rfl, hh⟩ := h
      rcases w with _ | ⟨d, w⟩
      · simp at hh
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp only [List.cons_append, numericRun_dots]
    · have h' : ¬ (c = 0x2E ∧ (w ++ 10 :: v).head? = some 0x2E) := by
        rcases w with _ | ⟨d, w⟩ <;> simpa using h
      rw [numericRun_cons prev c _ h', numericRun_cons prev c _ h, numericRun_lf w v c]

theorem numericRun_le_lf : ∀ (w : Bytes) (prev : Nat), numericRun prev (w ++ [10]) ≤ w.length
  | [], prev => by simp [numericRun_ten]
  | c :: w, prev => by
    simp only [List.cons_append, List.length_cons]
    by_cases h : c = 0x2E ∧ (w ++ [10]).head? = some 0x2E
    · obtain ⟨rfl, hh⟩ := h
      rcases w with _ | ⟨d, w⟩
      · simp at hh
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp only [List.cons_append]
        rw [numericRun_dots]
        omega
    · rw [numericRun_cons prev c _ h]
      have := numericRun_le_lf w c
      split <;> omega

/-! ## The mode suffix -/

theorem findSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x (by simp)
    have hl : l.findSome? f = l.findSome? g := findSome?_congr (fun y hy => h y (by simp [hy]))
    simp only [List.findSome?_cons, hx, hl]

theorem take_append_lf (y v : Bytes) : ∀ (L : Nat), y.length < L → 10 ∈ (y ++ 10 :: v).take L := by
  induction y with
  | nil =>
    intro L hL
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by simp at hL; omega⟩
    simp
  | cons c y ih =>
    intro L hL
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by simp at hL; omega⟩
    simp only [List.cons_append, List.take_succ_cons, List.mem_cons]
    exact .inr (ih k (by simp at hL; omega))

theorem modeCond_lf (ws y v : Bytes) (h : 10 ∉ ws) :
    ((y ++ 10 :: v).take ws.length == ws &&
        !(((y ++ 10 :: v).drop ws.length).head?.map isWordByte |>.getD false)) =
      ((y ++ [10]).take ws.length == ws &&
        !(((y ++ [10]).drop ws.length).head?.map isWordByte |>.getD false)) := by
  by_cases hl : ws.length ≤ y.length
  · rw [List.take_append_of_le_length hl, List.take_append_of_le_length hl,
      List.drop_append_of_le_length hl, List.drop_append_of_le_length hl]
    rcases y.drop ws.length with _ | ⟨d, z⟩ <;> rfl
  · have hlt : y.length < ws.length := by omega
    have e1 : ((y ++ 10 :: v).take ws.length == ws) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      exact h (he ▸ take_append_lf y v _ hlt)
    have e2 : ((y ++ [10]).take ws.length == ws) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      exact h (he ▸ take_append_lf y [] _ hlt)
    rw [e1, e2]
    rfl

theorem modeWords_noLF : ∀ w ∈ modeWords, 10 ∉ bytesOf w := by
  first | decide +kernel | decide | simp [modeWords, bytesOf]

theorem modeSuffix_lf (y v : Bytes) : modeSuffix (y ++ 10 :: v) = modeSuffix (y ++ [10]) := by
  rcases y with _ | ⟨c, y⟩
  · simp [modeSuffix]
  · by_cases hc : c = 0x2E
    · subst hc
      simp only [List.cons_append, modeSuffix]
      apply findSome?_congr
      intro w hw
      simp only [modeCond_lf (bytesOf w) y v (modeWords_noLF w hw)]
    · simp [modeSuffix, hc]

theorem modeSuffix_le (after : Bytes) (k : Nat) (h : modeSuffix after = some k) : k ≤ after.length := by
  rcases after with _ | ⟨c, tail⟩
  · simp [modeSuffix] at h
  · by_cases hc : c = 0x2E
    · subst hc
      simp only [modeSuffix] at h
      obtain ⟨w, _, hw⟩ := List.exists_of_findSome?_eq_some h
      split at hw
      · rename_i hcond
        simp only [Option.some.injEq] at hw
        subst hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have := congrArg List.length hcond.1
        simp only [List.length_take] at this
        simp only [List.length_cons]
        omega
      · cases hw
    · simp [modeSuffix, hc] at h

/-- The mode suffix after bytes that end in an LF ends before it. -/
theorem modeSuffix_le_lf (y : Bytes) (k : Nat) (h : modeSuffix (y ++ [10]) = some k) : k ≤ y.length := by
  rcases y with _ | ⟨c, tail⟩
  · simp [modeSuffix] at h
  · by_cases hc : c = 0x2E
    · subst hc
      simp only [List.cons_append, modeSuffix] at h
      obtain ⟨w, hw0, hw⟩ := List.exists_of_findSome?_eq_some h
      split at hw
      · rename_i hcond
        simp only [Option.some.injEq] at hw
        subst hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        by_cases hl : (bytesOf w).length ≤ tail.length
        · simp only [List.length_cons]
          omega
        · exfalso
          exact modeWords_noLF w hw0 (hcond.1 ▸ take_append_lf tail [] _ (by omega))
      · cases hw
    · simp [modeSuffix, hc] at h

/-! ## The quoted interior -/

theorem scanQuoted_ten (q op : Nat) (hq : q ≠ 10) (f p : Nat) (v : Bytes) :
    scanQuoted q op (f + 1) p (10 :: v) = scanQuoted q op 1 p [10] := by
  simp [scanQuoted, utf8Length, Ne.symm hq]

theorem scanQuoted_nil_ne (q op f p m : Nat) : scanQuoted q op f p [] ≠ .closed m := by
  rcases f with _ | f <;> simp [scanQuoted]

/-- One step of the quoted scan reads the bytes after its cursor only through
their encoding lengths, their first byte, and the two scans it continues
with. -/
theorem scanQuoted_step_congr (q op k1 k2 p c : Nat) (X Y : Bytes)
    (hu : utf8Length (c :: X) = utf8Length (c :: Y))
    (hhd : X.head? = Y.head?)
    (hu2 : X ≠ [] → utf8Length X = utf8Length Y)
    (hesc : ∀ f, X.head? = some f →
      (f == 0x5C || f == 0x6E || f == 0x74 || f == 0x72 || f == 0x75 || f == q) = true →
      scanQuoted q op k1 (p + 2) X.tail = scanQuoted q op k2 (p + 2) Y.tail)
    (hraw : scanQuoted q op k1 (p + 1) X = scanQuoted q op k2 (p + 1) Y) :
    scanQuoted q op (k1 + 1) p (c :: X) = scanQuoted q op (k2 + 1) p (c :: Y) := by
  rcases X with _ | ⟨f, X⟩ <;> rcases Y with _ | ⟨g, Y⟩
  · simp only [scanQuoted, hraw]
  · simp at hhd
  · simp at hhd
  · simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp only [List.tail_cons] at hesc
    have hu2' := hu2 (List.cons_ne_nil _ _)
    cases he : (f == 0x5C || f == 0x6E || f == 0x74 || f == 0x72 || f == 0x75 || f == q)
    · simp only [scanQuoted, hu, hu2', hraw, he, Bool.false_eq_true, ↓reduceIte]
    · simp only [scanQuoted, hu, hu2', hraw, he, hesc f rfl he, ↓reduceIte]

theorem esc_ten (q : Nat) (hq : q ≠ 10) :
    ¬ ((10 == 0x5C || 10 == 0x6E || 10 == 0x74 || 10 == 0x72 || 10 == 0x75 || 10 == q) = true) := by
  simp [Ne.symm hq]

theorem scanQuoted_lf (q op : Nat) (hq : q ≠ 10) :
    ∀ (n : Nat) (w v : Bytes) (f1 f2 p : Nat), w.length ≤ n → w.length < f1 → w.length < f2 →
      scanQuoted q op f1 p (w ++ 10 :: v) = scanQuoted q op f2 p (w ++ [10]) := by
  have base : ∀ (v : Bytes) (f1 f2 p : Nat), 0 < f1 → 0 < f2 →
      scanQuoted q op f1 p (10 :: v) = scanQuoted q op f2 p [10] := by
    intro v f1 f2 p h1 h2
    obtain ⟨k1, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨k2, rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    rw [scanQuoted_ten q op hq k1 p v, scanQuoted_ten q op hq k2 p []]
  intro n
  induction n with
  | zero =>
    intro w v f1 f2 p hn h1 h2
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw
    exact base v f1 f2 p (by simp at h1; omega) (by simp at h2; omega)
  | succ n ih =>
    intro w v f1 f2 p hn h1 h2
    rcases w with _ | ⟨c, w⟩
    · exact base v f1 f2 p (by simp at h1; omega) (by simp at h2; omega)
    · simp only [List.length_cons] at hn h1 h2
      obtain ⟨k1, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨k2, rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
      show scanQuoted q op (k1 + 1) p (c :: (w ++ 10 :: v)) = scanQuoted q op (k2 + 1) p (c :: (w ++ [10]))
      apply scanQuoted_step_congr
      · exact utf8Length_lf c w v
      · rcases w with _ | ⟨d, w⟩ <;> rfl
      · intro _
        rcases w with _ | ⟨d, w⟩
        · rw [List.nil_append, List.nil_append, utf8Length_ascii (by decide), utf8Length_ascii (by decide)]
        · exact utf8Length_lf d w v
      · intro f hf he
        rcases w with _ | ⟨d, w⟩
        · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hf
          subst hf
          exact absurd he (esc_ten q hq)
        · simp only [List.length_cons] at hn h1 h2
          exact ih w v k1 k2 (p + 2) (by omega) (by omega) (by omega)
      · exact ih w v k1 k2 (p + 1) (by omega) (by omega) (by omega)

/-- One step of the quoted scan that closes: at its own byte, after an
escape, or after a raw byte. -/
theorem scanQuoted_closed_step (q op k p c m : Nat) (X : Bytes)
    (h : scanQuoted q op (k + 1) p (c :: X) = .closed m) :
    (c = q ∧ m = p - op - 1) ∨ (∃ f X', X = f :: X' ∧ scanQuoted q op k (p + 2) X' = .closed m) ∨
      scanQuoted q op k (p + 1) X = .closed m := by
  simp only [scanQuoted] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl ⟨by simp_all, rfl⟩)
    | exact .inr (.inl ⟨_, _, rfl, h⟩)
    | exact .inr (.inr h)

/-- A quoted scan over bytes that end in an LF closes before the LF. -/
theorem scanQuoted_closed_lf (q op : Nat) (hq : q ≠ 10) :
    ∀ (n : Nat) (w : Bytes) (f p m : Nat), w.length ≤ n → op + 1 ≤ p →
      scanQuoted q op f p (w ++ [10]) = .closed m → m + op + 2 ≤ p + w.length := by
  have base : ∀ (f p m : Nat), scanQuoted q op f p [10] ≠ .closed m := by
    intro f p m h
    rcases f with _ | f
    · simp [scanQuoted] at h
    · rcases scanQuoted_closed_step q op f p 10 m [] h with ⟨h1, _⟩ | ⟨_, _, h2, _⟩ | h3
      · exact hq h1.symm
      · cases h2
      · exact scanQuoted_nil_ne q op f (p + 1) m h3
  intro n
  induction n with
  | zero =>
    intro w f p m hn _ h
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hw
    exact absurd h (base f p m)
  | succ n ih =>
    intro w f p m hn hp h
    rcases w with _ | ⟨c, w⟩
    · exact absurd h (base f p m)
    · rcases f with _ | f
      · simp [scanQuoted] at h
      · simp only [List.cons_append, List.length_cons] at h hn ⊢
        rcases scanQuoted_closed_step q op f p c m (w ++ [10]) h with ⟨_, hm⟩ | ⟨g, X', hX, h2⟩ | h3
        · omega
        · rcases w with _ | ⟨d, w⟩
          · simp only [List.nil_append, List.cons.injEq] at hX
            obtain ⟨_, rfl⟩ := hX
            exact absurd h2 (scanQuoted_nil_ne q op f (p + 2) m)
          · simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨_, rfl⟩ := hX
            have := ih w f (p + 2) m (by simp at hn; omega) (by omega) h2
            simp only [List.length_cons]
            omega
        · have := ih w f (p + 1) m (by omega) (by omega) h3
          omega

/-! ## A form reads no byte past an LF -/

theorem formAt_ten (pos : Nat) (rest : Bytes) : formAt pos (10 :: rest) = .trivia 1 := by
  simp [formAt, utf8Length, isControl]

/-- A form at a cursor reads the bytes after the cursor's byte only through
these results. -/
theorem formAt_congr (pos b : Nat) (X Y : Bytes)
    (hh : X.head? = Y.head?)
    (hu : utf8Length (b :: X) = utf8Length (b :: Y))
    (hsp : spanWhile (· == 0x20) (b :: X) = spanWhile (· == 0x20) (b :: Y))
    (hlc : spanWhile isLowerCont X = spanWhile isLowerCont Y)
    (hmode : modeSuffix ((b :: X).drop (spanWhile isLowerCont Y + 1)) =
      modeSuffix ((b :: Y).drop (spanWhile isLowerCont Y + 1)))
    (huc : spanWhile isUpperCont X = spanWhile isUpperCont Y)
    (hlab : ∀ c, X.head? = some c → isLowerByte c = true →
      spanWhile isLowerCont X.tail = spanWhile isLowerCont Y.tail)
    (hnum : numericRun b X = numericRun b Y)
    (hneg : ∀ d, X.head? = some d → isDigitByte d = true → numericRun d X.tail = numericRun d Y.tail)
    (hop : spanWhile isLowerByte X = spanWhile isLowerByte Y)
    (hq : scanQuoted b pos (X.length + 1) (pos + 1) X = scanQuoted b pos (Y.length + 1) (pos + 1) Y)
    (hchr : ∀ m, scanQuoted b pos (Y.length + 1) (pos + 1) Y = .closed m →
      spanWhile isWordByte (X.drop (m + 1)) = spanWhile isWordByte (Y.drop (m + 1)))
    (h2 : (b :: X).take 2 = (b :: Y).take 2) :
    formAt pos (b :: X) = formAt pos (b :: Y) := by
  rcases X with _ | ⟨c, X⟩ <;> rcases Y with _ | ⟨d, Y⟩
  · rfl
  · simp at hh
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.tail_cons] at hlab hneg
    cases hl : isLowerByte c <;> cases hd : isDigitByte c <;>
      rcases hs : scanQuoted b pos ((c :: Y).length + 1) (pos + 1) (c :: Y) with m | ⟨r, s, e, wh⟩ <;>
      first
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hlab c rfl hl, hneg c rfl hd, hchr _ hs, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hlab c rfl hl, hneg c rfl hd, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hlab c rfl hl, hchr _ hs, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hlab c rfl hl, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hneg c rfl hd, hchr _ hs, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hneg c rfl hd, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            hchr _ hs, List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)
        | (simp only [formAt, hu, hsp, hlc, hmode, huc, hnum, hop, hq, hs, h2, hl, hd,
            List.head?_cons, Option.map_some, Option.getD_some, Bool.false_eq_true, Bool.and_false,
            Bool.false_and, ↓reduceIte]; done)

/-- The form at a cursor whose bytes reach an LF is the form at the same
cursor of the bytes up to that LF. -/
theorem formAt_lf (pos b : Nat) (hb : b ≠ 10) (w v : Bytes) :
    formAt pos (b :: (w ++ 10 :: v)) = formAt pos (b :: (w ++ [10])) := by
  apply formAt_congr
  · rcases w with _ | ⟨d, w⟩ <;> rfl
  · exact utf8Length_lf b w v
  · exact spanWhile_lf (p := (· == 0x20)) (by decide) (b :: w) v
  · exact spanWhile_lf isLowerCont_ten w v
  · have hk := spanWhile_le_lf isLowerCont_ten w
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_append_of_le_length hk,
      List.drop_append_of_le_length hk]
    exact modeSuffix_lf _ _
  · exact spanWhile_lf isUpperCont_ten w v
  · intro c hc hl
    rcases w with _ | ⟨d, w⟩
    · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      exact absurd hl (by simp [isLowerByte_ten])
    · exact spanWhile_lf isLowerCont_ten w v
  · exact numericRun_lf w v b
  · intro d hd hdig
    rcases w with _ | ⟨e, w⟩
    · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hd
      subst hd
      exact absurd hdig (by simp [isDigitByte_ten])
    · exact numericRun_lf w v d
  · exact spanWhile_lf isLowerByte_ten w v
  · exact scanQuoted_lf b pos hb w.length w v _ _ (pos + 1) (Nat.le_refl _) (by simp; omega)
      (by simp; omega)
  · intro m hm
    have hb' := scanQuoted_closed_lf b pos hb w.length w _ (pos + 1) m (Nat.le_refl _) (Nat.le_refl _) hm
    have hle : m + 1 ≤ w.length := by omega
    rw [List.drop_append_of_le_length hle, List.drop_append_of_le_length hle]
    exact spanWhile_lf isWordByte_ten _ v
  · rcases w with _ | ⟨d, w⟩ <;> rfl

/-! ## The length of a form -/

/-- What the form at a cursor whose byte is `b`, followed by `rest`, can be:
each branch of `formAt` with what it reads. -/
inductive FormView (pos b : Nat) (rest : Bytes) : Formed → Prop
  | space : b = 0x20 → FormView pos b rest (.trivia (spanWhile (· == 0x20) (b :: rest)))
  | lf : b = 10 → FormView pos b rest (.trivia 1)
  | opname {k : Nat} : modeSuffix ((b :: rest).drop (spanWhile isLowerCont rest + 1)) = some k →
      FormView pos b rest (.token .opname (spanWhile isLowerCont rest + 1 + k))
  | lower : FormView pos b rest (.token .lower (spanWhile isLowerCont rest + 1))
  | upper : FormView pos b rest (.token .upper (spanWhile isUpperCont rest + 1))
  | label {c : Nat} {more : Bytes} : rest = c :: more → isLowerByte c = true →
      FormView pos b rest (.token .label (spanWhile isLowerCont more + 2))
  | num : FormView pos b rest (.token .num (numericRun b rest + 1))
  | neg {d : Nat} {more : Bytes} : rest = d :: more → isDigitByte d = true →
      FormView pos b rest (.token .num (numericRun d more + 2))
  | negEnd : rest = [] → FormView pos b rest (.token .num 1)
  | oper : FormView pos b rest (.token .oper (spanWhile isLowerByte rest + 1))
  | chr {m : Nat} : scanQuoted b pos (rest.length + 1) (pos + 1) rest = .closed m →
      FormView pos b rest (.token .chr (m + 2 + spanWhile isWordByte (rest.drop (m + 1))))
  | str {m : Nat} : scanQuoted b pos (rest.length + 1) (pos + 1) rest = .closed m →
      FormView pos b rest (.token .str (m + 2))
  | punct2 : compoundPunct.contains (asciiText ((b :: rest).take 2)) = true →
      FormView pos b rest (.token .punct 2)
  | punct1 : FormView pos b rest (.token .punct 1)
  | defect {r : String} {s e : Nat} {w : String} : FormView pos b rest (.defect r s e w)

theorem formAt_view (pos b : Nat) (rest : Bytes) : FormView pos b rest (formAt pos (b :: rest)) := by
  unfold formAt
  dsimp only
  cases hu : utf8Length (b :: rest) with
  | none => exact .defect
  | some len =>
    dsimp only
    by_cases h1 : len > 1
    · rw [ite_eq_left h1]; exact .defect
    rw [ite_eq_right h1]
    by_cases h2 : isControl b = true
    · rw [ite_eq_left h2]; exact .defect
    rw [ite_eq_right h2]
    by_cases h3 : (b == 0x2F && (rest.head? == some 0x2F || rest.head? == some 0x2A)) = true
    · rw [ite_eq_left h3]; exact .defect
    rw [ite_eq_right h3]
    by_cases h4 : (b == 0x20) = true
    · rw [ite_eq_left h4]; exact .space (beq_iff_eq.mp h4)
    rw [ite_eq_right h4]
    by_cases h5 : (b == 0x0A) = true
    · rw [ite_eq_left h5]; exact .lf (beq_iff_eq.mp h5)
    rw [ite_eq_right h5]
    by_cases h6 : isLowerByte b = true
    · rw [ite_eq_left h6]
      cases hm : modeSuffix ((b :: rest).drop (spanWhile isLowerCont rest + 1)) with
      | none => exact .lower
      | some k => exact .opname hm
    rw [ite_eq_right h6]
    by_cases h7 : isUpperByte b = true
    · rw [ite_eq_left h7]; exact .upper
    rw [ite_eq_right h7]
    by_cases h8 : (b == 0x40) = true
    · rw [ite_eq_left h8]
      rcases rest with _ | ⟨c, more⟩
      · exact .defect
      · dsimp only
        by_cases hc : isLowerByte c = true
        · rw [ite_eq_left hc]; exact .label rfl hc
        · rw [ite_eq_right hc]; exact .defect
    rw [ite_eq_right h8]
    by_cases h9 : isDigitByte b = true
    · rw [ite_eq_left h9]; exact .num
    rw [ite_eq_right h9]
    by_cases h10 : (b == 0x2D && (rest.head?.map isDigitByte |>.getD false)) = true
    · rw [ite_eq_left h10]
      rcases rest with _ | ⟨d, more⟩
      · exact .negEnd rfl
      · refine .neg rfl ?_
        simp only [List.head?_cons, Option.map_some, Option.getD_some, Bool.and_eq_true] at h10
        exact h10.2
    rw [ite_eq_right h10]
    by_cases h11 : (b == 0x2B || b == 0x2A || b == 0x2F || b == 0x25 ||
        (b == 0x2D && rest.head? != some 0x3E)) = true
    · rw [ite_eq_left h11]; exact .oper
    rw [ite_eq_right h11]
    by_cases h12 : (b == 0x27 || b == 0x22) = true
    · rw [ite_eq_left h12]
      cases hq : scanQuoted b pos (rest.length + 1) (pos + 1) rest with
      | defect r s e w => exact .defect
      | closed m =>
        dsimp only
        by_cases hb : (b == 0x27) = true
        · rw [ite_eq_left hb]; exact .chr hq
        · rw [ite_eq_right hb]; exact .str hq
    rw [ite_eq_right h12]
    by_cases h13 : compoundPunct.contains (asciiText ((b :: rest).take 2)) = true
    · rw [ite_eq_left h13]; exact .punct2 h13
    rw [ite_eq_right h13]
    by_cases h14 : (b == 0x21) = true
    · rw [ite_eq_left h14]; exact .defect
    rw [ite_eq_right h14]
    by_cases h15 : singlePunct.contains (asciiText [b]) = true
    · rw [ite_eq_left h15]; exact .punct1
    · rw [ite_eq_right h15]; exact .defect

theorem formAt_token_pos {pos : Nat} {bs : Bytes} {s : Shape} {n : Nat}
    (h : formAt pos bs = .token s n) : 1 ≤ n := by
  rcases bs with _ | ⟨b, rest⟩
  · cases h
  · have v := formAt_view pos b rest
    rw [h] at v
    cases v <;> omega

/-! ## The text of a formed token -/

theorem asciiText_toList (l : Bytes) : (asciiText l).toList = l.map Char.ofNat := by
  suffices h : ∀ acc : String,
      (l.foldl (fun s b => s.push (Char.ofNat b)) acc).toList = acc.toList ++ l.map Char.ofNat by
    simpa [asciiText] using h ""
  induction l with
  | nil => intro acc; simp
  | cons b l ih => intro acc; simp [List.foldl_cons, ih, String.toList_push]

theorem asciiText_length (l : Bytes) : (asciiText l).length = l.length := by
  rw [← String.length_toList, asciiText_toList, List.length_map]

theorem bytesOf_length (s : String) : (bytesOf s).length = s.length := by
  simp [bytesOf, String.length_toList]

theorem compound_ten (b : Nat) : compoundPunct.contains (asciiText [b, 10]) = false := by
  have hl : (asciiText [b, 10]).toList = [Char.ofNat b, Char.ofNat 10] := by simp [asciiText_toList]
  have h10 : Char.ofNat 10 = '\n' := by first | rfl | decide | simp
  cases hc : compoundPunct.contains (asciiText [b, 10]) with
  | false => rfl
  | true =>
    exfalso
    simp [compoundPunct] at hc
    rcases hc with h | h | h | h | h | h | h | h <;>
      · have := congrArg String.toList h
        rw [hl, h10] at this
        simp at this

/-- A form at a cursor whose bytes end in an LF, other than at the LF itself,
takes at least one byte and ends before the LF. -/
theorem formAt_bound (pos b : Nat) (hb : b ≠ 10) (w : Bytes) :
    (∀ s n, formAt pos (b :: (w ++ [10])) = .token s n → 1 ≤ n ∧ n ≤ w.length + 1) ∧
    (∀ n, formAt pos (b :: (w ++ [10])) = .trivia n → 1 ≤ n ∧ n ≤ w.length + 1) := by
  have b1 := spanWhile_le_lf isLowerCont_ten w
  have b2 := spanWhile_le_lf isUpperCont_ten w
  have b3 := numericRun_le_lf w b
  have b4 := spanWhile_le_lf isLowerByte_ten w
  constructor
  · intro s n h
    have v := formAt_view pos b (w ++ [10])
    rw [h] at v
    cases v with
    | @opname k hk =>
      rw [List.drop_succ_cons, List.drop_append_of_le_length b1] at hk
      have := modeSuffix_le_lf _ k hk
      simp only [List.length_drop] at this
      omega
    | lower => omega
    | upper => omega
    | @label c more he hl =>
      rcases w with _ | ⟨c', w'⟩
      · simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        rw [isLowerByte_ten] at hl
        cases hl
      · simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have := spanWhile_le_lf isLowerCont_ten w'
        simp only [List.length_cons]
        omega
    | num => omega
    | @neg d more he hd =>
      rcases w with _ | ⟨c', w'⟩
      · simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        rw [isDigitByte_ten] at hd
        cases hd
      · simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have := numericRun_le_lf w' c'
        simp only [List.length_cons]
        omega
    | negEnd he => simp at he
    | oper => omega
    | @chr m hm =>
      have hb' := scanQuoted_closed_lf b pos hb w.length w _ (pos + 1) m (Nat.le_refl _) (Nat.le_refl _) hm
      have hle : m + 1 ≤ w.length := by omega
      rw [List.drop_append_of_le_length hle]
      have := spanWhile_le_lf isWordByte_ten (w.drop (m + 1))
      simp only [List.length_drop] at this
      omega
    | @str m hm =>
      have hb' := scanQuoted_closed_lf b pos hb w.length w _ (pos + 1) m (Nat.le_refl _) (Nat.le_refl _) hm
      omega
    | punct2 hc =>
      rcases w with _ | ⟨c', w'⟩
      · have ht : (b :: ([] ++ [10])).take 2 = [b, 10] := rfl
        rw [ht, compound_ten] at hc
        cases hc
      · simp only [List.length_cons]
        omega
    | punct1 => omega
  · intro n h
    have v := formAt_view pos b (w ++ [10])
    rw [h] at v
    cases v with
    | space hb20 =>
      subst hb20
      have bsp := spanWhile_le_lf (p := (· == 0x20)) (by decide) (0x20 :: w)
      simp only [List.cons_append, List.length_cons] at bsp
      have bsp1 : 1 ≤ spanWhile (· == 0x20) (0x20 :: (w ++ [10])) := by
        simp [spanWhile]
      omega
    | lf hb10 => exact absurd hb10 hb

/-! ## Formation over its fuel -/

theorem formTokens_cons (F pos b : Nat) (rest : Bytes) : formTokens (F + 1) pos (b :: rest) =
    match formAt pos (b :: rest) with
    | .defect rule s e what => .error { cls := .raw, rule, start := s, stop := e, what }
    | .trivia n => if n == 0 then .ok [] else formTokens F (pos + n) ((b :: rest).drop n)
    | .token shape n =>
      match formTokens F (pos + n) ((b :: rest).drop n) with
      | .ok ts => .ok ({ shape, text := asciiText ((b :: rest).take n), start := pos, stop := pos + n } :: ts)
      | .error e => .error e := rfl

theorem formTokens_fuel : ∀ (F1 F2 pos : Nat) (bs : Bytes), bs.length < F1 → bs.length < F2 →
    formTokens F1 pos bs = formTokens F2 pos bs := by
  intro F1
  induction F1 with
  | zero => intro F2 pos bs h1; omega
  | succ k1 ih =>
    intro F2 pos bs h1 h2
    obtain ⟨k2, rfl⟩ : ∃ k, F2 = k + 1 := ⟨F2 - 1, by omega⟩
    rcases bs with _ | ⟨b, rest⟩
    · rfl
    · rw [formTokens_cons, formTokens_cons]
      simp only [List.length_cons] at h1 h2
      cases hf : formAt pos (b :: rest) with
      | token sh n =>
        have hn := formAt_token_pos hf
        dsimp only
        rw [ih k2 (pos + n) ((b :: rest).drop n) (by simp; omega) (by simp; omega)]
      | trivia n =>
        dsimp only
        by_cases hn : n = 0
        · subst hn; rfl
        · rw [ite_eq_right (by simpa using hn), ite_eq_right (by simpa using hn),
            ih k2 (pos + n) ((b :: rest).drop n) (by simp; omega) (by simp; omega)]
      | defect r s e wh => rfl

theorem formSegment_eq (pos : Nat) (bs : Bytes) : formSegment pos bs = formTokens (bs.length + 1) pos bs := rfl

theorem formSegment_nil (pos : Nat) : formSegment pos [] = .ok [] := rfl

/-- An LF at a cursor is trivia of one byte. -/
theorem formSegment_ten_cons (pos : Nat) (v : Bytes) : formSegment pos (10 :: v) = formSegment (pos + 1) v := by
  rw [formSegment_eq, formSegment_eq, show (10 :: v).length + 1 = (v.length + 1) + 1 from rfl,
    formTokens_cons, formAt_ten]
  rfl

theorem formSegment_ten (pos : Nat) : formSegment pos [10] = .ok [] := by
  rw [formSegment_ten_cons]
  rfl

/-- Bytes that are empty or end in an LF. -/
def EndsLF (u : Bytes) : Prop := u = [] ∨ ∃ w, u = w ++ [10]

theorem endsLF_append_ten (w : Bytes) : EndsLF (w ++ [10]) := .inr ⟨w, rfl⟩

/-- The formation of bytes that end in an LF, followed by more bytes: the
formation of the first part, then that of the rest from where it ends. -/
theorem formSegment_append : ∀ (n : Nat) (u v : Bytes) (pos : Nat), u.length ≤ n → EndsLF u →
    formSegment pos (u ++ v) =
      match formSegment pos u with
      | .ok a => (formSegment (pos + u.length) v).map (a ++ ·)
      | .error e => .error e := by
  have hnil : ∀ (v : Bytes) (pos : Nat), formSegment pos ([] ++ v) =
      match formSegment pos [] with
      | .ok a => (formSegment (pos + ([] : Bytes).length) v).map (a ++ ·)
      | .error e => .error e := by
    intro v pos
    rw [List.nil_append, formSegment_nil]
    show formSegment pos v = (formSegment (pos + 0) v).map ([] ++ ·)
    rw [Nat.add_zero]
    cases formSegment pos v <;> rfl
  intro n
  induction n with
  | zero =>
    intro u v pos hn _
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst hu
    exact hnil v pos
  | succ n ih =>
    intro u v pos hn hend
    rcases hend with rfl | ⟨w0, rfl⟩
    · exact hnil v pos
    · rcases w0 with _ | ⟨b, w⟩
      · -- the LF alone
        simp only [List.nil_append, List.singleton_append]
        rw [formSegment_ten_cons, formSegment_ten]
        cases formSegment (pos + 1) v <;> rfl
      · have hn' : w.length + 1 ≤ n := by simp at hn; omega
        have e1 : (b :: w) ++ [10] ++ v = b :: (w ++ [10] ++ v) := rfl
        have e2 : (b :: w) ++ [10] = b :: (w ++ [10]) := rfl
        rw [e1, e2]
        have hlen : (b :: (w ++ [10])).length = w.length + 1 + 1 := by simp
        rw [hlen]
        -- after a form of `k` bytes, both sides form the rest of the bytes
        have hL : ∀ k, 1 ≤ k → k ≤ w.length + 1 →
            formTokens ((w ++ [10] ++ v).length + 1) (pos + k) ((b :: (w ++ [10] ++ v)).drop k) =
              formSegment (pos + k) ((b :: w).drop k ++ [10] ++ v) := by
          intro k hk1 hk2
          have hd : (b :: (w ++ [10] ++ v)).drop k = (b :: w).drop k ++ [10] ++ v := by
            rw [show b :: (w ++ [10] ++ v) = (b :: w) ++ ([10] ++ v) by simp,
              List.drop_append_of_le_length (by simp; omega), List.append_assoc]
          rw [hd, formSegment_eq]
          exact formTokens_fuel _ _ _ _ (by simp; omega) (by omega)
        have hR : ∀ k, 1 ≤ k → k ≤ w.length + 1 →
            formTokens ((w ++ [10]).length + 1) (pos + k) ((b :: (w ++ [10])).drop k) =
              formSegment (pos + k) ((b :: w).drop k ++ [10]) := by
          intro k hk1 hk2
          have hd : (b :: (w ++ [10])).drop k = (b :: w).drop k ++ [10] := by
            rw [show b :: (w ++ [10]) = (b :: w) ++ [10] from rfl,
              List.drop_append_of_le_length (by simp; omega)]
          rw [hd, formSegment_eq]
          exact formTokens_fuel _ _ _ _ (by simp; omega) (by omega)
        have hI : ∀ k, 1 ≤ k → k ≤ w.length + 1 →
            formSegment (pos + k) ((b :: w).drop k ++ [10] ++ v) =
              match formSegment (pos + k) ((b :: w).drop k ++ [10]) with
              | .ok a => (formSegment (pos + (w.length + 1 + 1)) v).map (a ++ ·)
              | .error e => .error e := by
          intro k hk1 hk2
          rw [ih ((b :: w).drop k ++ [10]) v (pos + k) (by simp; omega) (endsLF_append_ten _)]
          have hp : pos + k + ((b :: w).drop k ++ [10]).length = pos + (w.length + 1 + 1) := by
            simp; omega
          rw [hp]
        have htake : ∀ k, k ≤ w.length + 1 →
            (b :: (w ++ [10] ++ v)).take k = (b :: (w ++ [10])).take k := by
          intro k hk
          rw [show b :: (w ++ [10] ++ v) = (b :: w) ++ ([10] ++ v) by simp,
            show b :: (w ++ [10]) = (b :: w) ++ [10] from rfl,
            List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
        have hlf : formAt pos (b :: (w ++ [10] ++ v)) = formAt pos (b :: (w ++ [10])) := by
          by_cases hb : b = 10
          · subst hb
            rw [formAt_ten, formAt_ten]
          · rw [List.append_assoc, List.singleton_append]
            exact formAt_lf pos b hb w v
        have hbd : ∀ s k, formAt pos (b :: (w ++ [10])) = .token s k → 1 ≤ k ∧ k ≤ w.length + 1 := by
          intro s k h
          by_cases hb : b = 10
          · subst hb
            rw [formAt_ten] at h
            cases h
          · exact (formAt_bound pos b hb w).1 s k h
        have hbt : ∀ k, formAt pos (b :: (w ++ [10])) = .trivia k → 1 ≤ k ∧ k ≤ w.length + 1 := by
          intro k h
          by_cases hb : b = 10
          · subst hb
            rw [formAt_ten] at h
            cases h
            omega
          · exact (formAt_bound pos b hb w).2 k h
        rw [formSegment_eq pos (b :: (w ++ [10] ++ v)), formSegment_eq pos (b :: (w ++ [10])),
          show (b :: (w ++ [10] ++ v)).length + 1 = ((w ++ [10] ++ v).length + 1) + 1 from rfl,
          show (b :: (w ++ [10])).length + 1 = ((w ++ [10]).length + 1) + 1 from rfl,
          formTokens_cons, formTokens_cons, hlf]
        cases hf : formAt pos (b :: (w ++ [10])) with
        | token sh k =>
          obtain ⟨hk1, hk2⟩ := hbd sh k hf
          dsimp only
          rw [htake k hk2, hL k hk1 hk2, hR k hk1 hk2, hI k hk1 hk2]
          cases formSegment (pos + k) ((b :: w).drop k ++ [10]) with
          | error e => rfl
          | ok a => cases formSegment (pos + (w.length + 1 + 1)) v <;> rfl
        | trivia k =>
          obtain ⟨hk1, hk2⟩ := hbt k hf
          dsimp only
          have h0 : ¬ ((k == 0) = true) := by simp; omega
          rw [ite_eq_right h0, ite_eq_right h0, hL k hk1 hk2, hR k hk1 hk2, hI k hk1 hk2]
        | defect r s e wh => rfl

/-- The formations of two parts, the first ending in an LF, give the
formation of both. -/
theorem formSegment_join {u v : Bytes} {pos : Nat} {a b : List Tok} (hu : EndsLF u)
    (ha : formSegment pos u = .ok a) (hb : formSegment (pos + u.length) v = .ok b) :
    formSegment pos (u ++ v) = .ok (a ++ b) := by
  rw [formSegment_append u.length u v pos (Nat.le_refl _) hu, ha]
  dsimp only
  rw [hb]
  rfl

/-- The formation of bytes whose first part ends in an LF gives the
formation of each part. -/
theorem formSegment_split {u v : Bytes} {pos : Nat} {T : List Tok} (hu : EndsLF u)
    (h : formSegment pos (u ++ v) = .ok T) :
    ∃ a b, formSegment pos u = .ok a ∧ formSegment (pos + u.length) v = .ok b ∧ T = a ++ b := by
  rw [formSegment_append u.length u v pos (Nat.le_refl _) hu] at h
  cases ha : formSegment pos u with
  | error e =>
    rw [ha] at h
    cases h
  | ok a =>
    rw [ha] at h
    dsimp only at h
    cases hb : formSegment (pos + u.length) v with
    | error e =>
      rw [hb] at h
      cases h
    | ok b =>
      rw [hb] at h
      cases h
      exact ⟨a, b, rfl, rfl, rfl⟩

/-- An LF after bytes that end in an LF forms no token. -/
theorem formSegment_lf_tail {u : Bytes} {pos : Nat} {a : List Tok} (hu : EndsLF u)
    (ha : formSegment pos u = .ok a) : formSegment pos (u ++ [10]) = .ok a := by
  have := formSegment_join hu ha (formSegment_ten (pos + u.length))
  rwa [List.append_nil] at this

/-! ## No formed token holds an LF -/

theorem formTokens_text_le : ∀ (F pos : Nat) (bs : Bytes) (toks : List Tok),
    formTokens F pos bs = .ok toks → ∀ t ∈ toks, t.text.length ≤ bs.length := by
  intro F
  induction F with
  | zero =>
    intro pos bs toks h t ht
    rcases bs with _ | ⟨b, rest⟩
    · cases h
      cases ht
    · cases h
  | succ k ih =>
    intro pos bs toks h t ht
    rcases bs with _ | ⟨b, rest⟩
    · cases h
      cases ht
    · rw [formTokens_cons] at h
      cases hf : formAt pos (b :: rest) with
      | token sh n =>
        rw [hf] at h
        dsimp only at h
        cases hr : formTokens k (pos + n) ((b :: rest).drop n) with
        | error e =>
          rw [hr] at h
          cases h
        | ok ts =>
          rw [hr] at h
          cases h
          rcases List.mem_cons.mp ht with rfl | ht'
          · simp only [asciiText_length, List.length_take]
            omega
          · have := ih _ _ ts hr t ht'
            simp only [List.length_drop] at this
            omega
      | trivia n =>
        rw [hf] at h
        dsimp only at h
        by_cases hn : n = 0
        · subst hn
          cases h
          cases ht
        · rw [ite_eq_right (by simpa using hn)] at h
          have := ih _ _ toks h t ht
          simp only [List.length_drop] at this
          omega
      | defect r s e wh =>
        rw [hf] at h
        cases h

/-- A token formed from bytes that end in an LF ends before the last LF. -/
theorem formTokens_text_lt : ∀ (F pos : Nat) (w : Bytes) (toks : List Tok),
    formTokens F pos (w ++ [10]) = .ok toks → ∀ t ∈ toks, t.text.length ≤ w.length := by
  intro F
  induction F with
  | zero =>
    intro pos w toks h
    rcases w with _ | ⟨b, w⟩ <;> cases h
  | succ k ih =>
    intro pos w toks h t ht
    rcases w with _ | ⟨b, w⟩
    · rw [List.nil_append, show ([10] : Bytes) = 10 :: [] from rfl, formTokens_cons, formAt_ten] at h
      dsimp only at h
      rw [ite_eq_right (by decide)] at h
      rcases k with _ | k <;> (cases h; cases ht)
    · rw [List.cons_append, formTokens_cons] at h
      have hdrop : ∀ n, n ≤ w.length + 1 → (b :: (w ++ [10])).drop n = (b :: w).drop n ++ [10] := by
        intro n hn
        rw [show b :: (w ++ [10]) = (b :: w) ++ [10] from rfl,
          List.drop_append_of_le_length (by simp; omega)]
      by_cases hb : b = 10
      · subst hb
        rw [formAt_ten] at h
        dsimp only at h
        rw [ite_eq_right (by decide)] at h
        have := ih _ w toks h t ht
        simp only [List.length_cons]
        omega
      · obtain ⟨hbd, hbt⟩ := formAt_bound pos b hb w
        cases hf : formAt pos (b :: (w ++ [10])) with
        | token sh n =>
          obtain ⟨hn1, hn2⟩ := hbd sh n hf
          rw [hf] at h
          dsimp only at h
          rw [hdrop n hn2] at h
          cases hr : formTokens k (pos + n) ((b :: w).drop n ++ [10]) with
          | error e =>
            rw [hr] at h
            cases h
          | ok ts =>
            rw [hr] at h
            cases h
            rcases List.mem_cons.mp ht with rfl | ht'
            · simp only [asciiText_length, List.length_take, List.length_cons]
              omega
            · have := ih _ _ ts hr t ht'
              simp only [List.length_drop, List.length_cons] at this ⊢
              omega
        | trivia n =>
          obtain ⟨hn1, hn2⟩ := hbt n hf
          rw [hf] at h
          dsimp only at h
          rw [ite_eq_right (by simp; omega), hdrop n hn2] at h
          have := ih _ _ toks h t ht
          simp only [List.length_drop, List.length_cons] at this ⊢
          omega
        | defect r s e wh =>
          rw [hf] at h
          cases h

/-- A token that `Tok.shaped` admits is the one token its own bytes form. -/
theorem shaped_text {t : Tok} (h : t.shaped = true) :
    ∃ u, formSegment 0 (bytesOf t.text) = .ok [u] ∧ u.text = t.text := by
  unfold Tok.shaped at h
  split at h
  · rename_i u hu
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨u, hu, h.2⟩
  · cases h

/-- The text of a shaped token holds no LF. -/
theorem shaped_noLF {t : Tok} (h : t.shaped = true) : 10 ∉ bytesOf t.text := by
  obtain ⟨u, hu, ht⟩ := shaped_text h
  intro hmem
  obtain ⟨s, z, hx⟩ := List.append_of_mem hmem
  have hlen : u.text.length = s.length + 1 + z.length := by
    rw [ht, ← bytesOf_length, hx]
    simp
    omega
  rw [hx, show s ++ 10 :: z = (s ++ [10]) ++ z by simp] at hu
  obtain ⟨a, b, ha, hb, hab⟩ := formSegment_split (endsLF_append_ten s) hu
  have hmem' : u ∈ a ++ b := by
    rw [← hab]
    simp
  rcases List.mem_append.mp hmem' with hua | hub
  · have := formTokens_text_lt _ _ s a ha u hua
    omega
  · have := formTokens_text_le _ _ z b hb u hub
    omega

/-- The text of a shaped token is not empty. -/
theorem shaped_ne_nil {t : Tok} (h : t.shaped = true) : bytesOf t.text ≠ [] := by
  obtain ⟨u, hu, _⟩ := shaped_text h
  intro he
  rw [he, formSegment_nil] at hu
  cases hu

end RenderInv

end Kernel
