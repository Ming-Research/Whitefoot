import Whitefoot.SyntaxProof.Shared

/-!
# The proofs of raw formation and segments

Proves `LexLossless`, `LexDeterministic`, `LexShaped`, `SegmentsPartition` and
`SegmentLocal`: raw formation loses no byte, does not depend on a segment's
offset and gives only shaped tokens, and a record's segments partition it and
are judged each on its own bytes. It takes no other statement as a premise.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

namespace Kernel

namespace RawFormation

/-! ## Prefixes consumed at a cursor -/

private def Ascii (bs : Bytes) : Prop := ∀ b ∈ bs, b < 128

private theorem asciiCons {b : Nat} {bs : Bytes} (hb : b < 128) (h : Ascii bs) :
    Ascii (b :: bs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb
  · exact h x hx

private theorem textChars (bs : Bytes) : (asciiText bs).toList = bs.map Char.ofNat := by
  suffices h : ∀ s : String,
      (bs.foldl (fun a b => a.push (Char.ofNat b)) s).toList = s.toList ++ bs.map Char.ofNat by
    simpa [asciiText] using h ""
  induction bs with
  | nil => simp
  | cons b bs ih => intro s; simp [List.foldl_cons, ih, String.toList_push]

private theorem textBytes {bs : Bytes} (h : Ascii bs) : bytesOf (asciiText bs) = bs := by
  rw [bytesOf, textChars, List.map_map]
  suffices h' : (bs.map (Char.toNat ∘ Char.ofNat)) = bs.map id by simpa using h'
  apply List.map_congr_left
  intro b hb
  have hv : b.isValidChar := Or.inl (Nat.lt_trans (h b hb) (by decide))
  change (Char.ofNat b).toNat = b
  rw [Char.ofNat, dite_eq_left hv]
  rfl

private structure Run (bs : Bytes) (n : Nat) : Prop where
  bound : n ≤ bs.length
  ascii : Ascii (bs.take n)

private theorem Run.zero (bs : Bytes) : Run bs 0 :=
  ⟨Nat.zero_le _, by simp [Ascii]⟩

private theorem Run.cons {b n : Nat} {bs : Bytes} (h : Run bs n) (hb : b < 128) :
    Run (b :: bs) (n + 1) :=
  ⟨Nat.succ_le_succ h.bound, by rw [List.take_succ_cons]; exact asciiCons hb h.ascii⟩

private theorem Run.append {bs : Bytes} {m n : Nat} (a : Run bs m) (b : Run (bs.drop m) n) :
    Run bs (m + n) := by
  have hm := a.bound
  have hn := b.bound
  rw [List.length_drop] at hn
  refine ⟨by omega, ?_⟩
  intro x hx
  rw [List.take_add] at hx
  exact (List.mem_append.mp hx).elim (a.ascii x) (b.ascii x)

private theorem lowerAscii {b : Nat} (h : isLowerByte b = true) : b < 128 := by
  simp [isLowerByte] at h
  omega

private theorem digitAscii {b : Nat} (h : isDigitByte b = true) : b < 128 := by
  simp [isDigitByte] at h
  omega

private theorem wordAscii {b : Nat} (h : isWordByte b = true) : b < 128 := by
  simp [isWordByte, isLetterByte, isLowerByte, isUpperByte, isDigitByte] at h
  omega

private theorem lowerContAscii {b : Nat} (h : isLowerCont b = true) : b < 128 := by
  simp [isLowerCont, isLowerByte, isDigitByte] at h
  omega

private theorem upperContAscii {b : Nat} (h : isUpperCont b = true) : b < 128 := by
  simp [isUpperCont, isLetterByte, isLowerByte, isUpperByte, isDigitByte] at h
  omega

private theorem spanSpec (p : Nat → Bool) (bs : Bytes) :
    spanWhile p bs ≤ bs.length ∧ (∀ b ∈ bs.take (spanWhile p bs), p b = true) ∧
    ∀ k, spanWhile p (bs.take (spanWhile p bs + k)) = spanWhile p bs := by
  induction bs with
  | nil => simp [spanWhile]
  | cons b bs ih =>
    by_cases hb : p b = true
    · rw [spanWhile, ite_eq_left hb]
      refine ⟨Nat.succ_le_succ ih.1, ?_, ?_⟩
      · rw [List.take_succ_cons]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact ih.2.1 x hx
      · intro k
        rw [Nat.add_right_comm, List.take_succ_cons, spanWhile, ite_eq_left hb, ih.2.2]
    · rw [spanWhile, ite_eq_right hb]
      refine ⟨Nat.zero_le _, by simp, ?_⟩
      intro k
      cases k <;> simp [spanWhile, hb]

private theorem spanRun {p : Nat → Bool} (hp : ∀ {b}, p b = true → b < 128) (bs : Bytes) :
    Run bs (spanWhile p bs) :=
  ⟨(spanSpec p bs).1, fun b hb => hp ((spanSpec p bs).2.1 b hb)⟩

private theorem spanTake (p : Nat → Bool) (bs : Bytes) :
    spanWhile p (bs.take (spanWhile p bs)) = spanWhile p bs :=
  (spanSpec p bs).2.2 0

/-- Outside the two-dot stop, a numeric run takes its next byte by a
single test. Cutting a suffix cannot introduce a second dot. -/
private theorem numericCons (prev b : Nat) (bs : Bytes)
    (h : ¬ (b = 46 ∧ bs.head? = some 46)) :
    numericRun prev (b :: bs) =
      if isWordByte b || b == 46 || ((b == 43 || b == 45) && (prev == 101 || prev == 69)) then
        numericRun b bs + 1 else 0 := by
  cases bs with
  | nil => simp [numericRun]
  | cons c cs =>
    by_cases hb : b = 46
    · have hc : c ≠ 46 := fun hc => h ⟨hb, by simp [hc]⟩
      simp [numericRun, hb, hc]
    · simp [numericRun, hb]

private theorem numericSpec (prev : Nat) (bs : Bytes) :
    Run bs (numericRun prev bs) ∧
    numericRun prev (bs.take (numericRun prev bs)) = numericRun prev bs := by
  induction bs generalizing prev with
  | nil => exact ⟨Run.zero _, rfl⟩
  | cons b bs ih =>
    by_cases hd : b = 46 ∧ bs.head? = some 46
    · obtain ⟨rfl, h⟩ := hd
      cases bs with
      | nil => contradiction
      | cons c cs =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst c
        exact ⟨Run.zero _, rfl⟩
    rw [numericCons prev b bs hd]
    split
    · rename_i h
      have hb : b < 128 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (hw | rfl) | ⟨rfl | rfl, _⟩
        · exact wordAscii hw
        all_goals decide
      have ht : ¬ (b = 46 ∧ (bs.take (numericRun b bs)).head? = some 46) := by
        generalize numericRun b bs = k
        cases k <;> cases bs <;> simp_all only [List.take_zero, List.take_nil,
          List.take_succ_cons, List.head?_nil, List.head?_cons, reduceCtorEq, and_false, not_false_eq_true]
      refine ⟨(ih b).1.cons hb, ?_⟩
      rw [List.take_succ_cons, numericCons _ _ _ ht, ite_eq_left h, (ih b).2]
    · exact ⟨Run.zero _, rfl⟩

/-- Every successful mode word still matches, with the same length, at
end of input. This finite check also accounts for the order of the search. -/
private theorem modeWord (w : String) (hw : w ∈ modeWords) :
    Ascii (bytesOf w) ∧ modeSuffix (46 :: bytesOf w) = some ((bytesOf w).length + 1) := by
  have table : modeWords.all (fun s =>
      (bytesOf s).all (· < 128) && modeSuffix (46 :: bytesOf s) == some ((bytesOf s).length + 1)) = true := by
    decide
  have h := List.all_eq_true.mp table w hw
  simpa [Ascii, List.all_eq_true] using h

private theorem modeSpec {bs : Bytes} {n : Nat} (h : modeSuffix bs = some n) :
    Run bs n ∧ modeSuffix (bs.take n) = some n := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    by_cases hb : b = 46
    · subst b
      simp only [modeSuffix] at h
      obtain ⟨w, hw, e⟩ := List.exists_of_findSome?_eq_some h
      split at e
      · rename_i hc
        simp only [Option.some.injEq] at e
        subst n
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hl := congrArg List.length hc.1
        rw [List.length_take] at hl
        obtain ⟨ha, hm⟩ := modeWord w hw
        have hr : Run bs (bytesOf w).length := ⟨by omega, hc.1.symm ▸ ha⟩
        refine ⟨hr.cons (by decide), ?_⟩
        rw [List.take_succ_cons, hc.1, hm]
      · contradiction
    · simp [modeSuffix, hb] at h

/-- A compound is looked up through `asciiText`, even at a cursor with
only one byte left. Its spelling has two nonzero ASCII characters. -/
private theorem compoundSpec {bs : Bytes} (h : compoundPunct.contains (asciiText bs) = true) :
    bs.length = 2 ∧ Ascii bs := by
  have table : compoundPunct.all (fun s =>
      s.length == 2 && (bytesOf s).all (fun n => n != 0 && n < 128)) = true := by decide
  have ht := List.all_eq_true.mp table _ (List.contains_iff_mem.mp h)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
  constructor
  · simpa only [← String.length_toList, textChars, List.length_map] using ht.1
  intro b hb
  have hm : (Char.ofNat b).toNat ∈ bytesOf (asciiText bs) := by
    rw [bytesOf, textChars]
    exact List.mem_map_of_mem (List.mem_map_of_mem hb)
  have hc := ht.2 _ hm
  rw [Char.ofNat] at hc
  split at hc
  · exact hc.2
  · exact False.elim (hc.1 rfl)

/-! ## Quoted forms -/

private theorem utfAscii {b : Nat} (hb : b < 128) (bs : Bytes) : utf8Length (b :: bs) = some 1 := by
  simp only [utf8Length, ite_eq_left hb]

private theorem asciiOfUtf {b len : Nat} {bs : Bytes}
    (h : utf8Length (b :: bs) = some len) (hl : ¬ len > 1) : b < 128 := by
  apply Classical.byContradiction
  intro hb
  simp only [utf8Length, ite_eq_right hb] at h
  repeat' split at h
  all_goals cases h <;> omega

/-- At a successful scan, `k` bytes of interior remain from this cursor.
Keeping those and the closing quote suffices, even with a shorter fuel
supply and with only part of the following suffix. -/
private theorem scanSpec {q o : Nat} (hq : q < 128) (fuel pos : Nat) (bs : Bytes)
    (hp : o < pos) {n : Nat} (h : scanQuoted q o fuel pos bs = .closed n) :
    ∃ k, n = pos - o - 1 + k ∧ Run bs (k + 1) ∧
      ∀ extra f, k < f → scanQuoted q o f pos (bs.take (k + 1 + extra)) = .closed n := by
  induction fuel generalizing pos bs with
  | zero => cases h
  | succ fuel ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [scanQuoted] at h
      split at h
      · contradiction
      next len hu =>
        split at h
        next he =>
          cases h
          have hb : b < 128 := (beq_iff_eq.mp he).symm ▸ hq
          refine ⟨0, rfl, (Run.zero _).cons hb, ?_⟩
          intro extra f hf
          cases f with
          | zero => omega
          | succ f =>
            rw [Nat.add_comm 1 extra, List.take_succ_cons]
            simp only [scanQuoted, utfAscii hb, he, ↓reduceIte]
        next hn =>
          split at h
          next he =>
            have hb : b < 128 := by have := beq_iff_eq.mp he; omega
            cases bs with
            | nil => contradiction
            | cons c cs =>
              dsimp only at h
              split at h
              · contradiction
              next flen hu' =>
                split at h
                · contradiction
                next hl =>
                  have hc := asciiOfUtf hu' hl
                  split at h
                  next ok =>
                    obtain ⟨k, hk, hr, replay⟩ := ih (pos + 2) cs (by omega) h
                    refine ⟨k + 2, by omega, (hr.cons hc).cons hb, ?_⟩
                    intro extra f hf
                    cases f with
                    | zero => omega
                    | succ f =>
                      rw [show k + 2 + 1 + extra = k + 1 + extra + 2 by omega,
                        List.take_succ_cons, List.take_succ_cons]
                      simp only [scanQuoted, utfAscii hb, utfAscii hc, ite_eq_right hn, he, ok,
                        show ¬ (1 : Nat) > 1 by decide, ↓reduceIte]
                      exact replay extra f (by omega)
                  · contradiction
          next he =>
            split at h
            · contradiction
            next hl =>
              have hb := asciiOfUtf hu hl
              split at h
              next ok =>
                obtain ⟨k, hk, hr, replay⟩ := ih (pos + 1) bs (by omega) h
                refine ⟨k + 1, by omega, hr.cons hb, ?_⟩
                intro extra f hf
                cases f with
                | zero => omega
                | succ f =>
                  rw [Nat.add_right_comm (k + 1) 1 extra, List.take_succ_cons]
                  simp only [scanQuoted, utfAscii hb, ite_eq_right hn, ite_eq_right he, ok,
                    show ¬ (1 : Nat) > 1 by decide, ↓reduceIte]
                  exact replay extra f (by omega)
              · contradiction

private theorem quotedRun {q pos n : Nat} {bs : Bytes} (hq : q < 128)
    (h : scanQuoted q pos (bs.length + 1) (pos + 1) bs = .closed n) :
    Run bs (n + 1) ∧ ∀ extra,
      let ys := bs.take (n + 1 + extra)
      scanQuoted q pos (ys.length + 1) (pos + 1) ys = .closed n := by
  obtain ⟨k, hk, hr, replay⟩ := scanSpec hq _ _ _ (by omega) h
  have e : n = k := by omega
  subst k
  refine ⟨hr, fun extra => replay extra _ ?_⟩
  have := hr.bound
  rw [List.length_take]
  omega

/-! ## Moving the cursor -/

private def moveQuote (d : Nat) : Quoted → Quoted
  | .closed n => .closed n
  | .defect r s e w => .defect r (s + d) (e + d) w

private theorem scanMove (q o d fuel pos : Nat) (bs : Bytes) :
    scanQuoted q (o + d) fuel (pos + d) bs = moveQuote d (scanQuoted q o fuel pos bs) := by
  induction fuel generalizing pos bs with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [scanQuoted]
      have sub : pos + d - (o + d) - 1 = pos - o - 1 := by omega
      have add (k : Nat) : pos + d + k = pos + k + d := by omega
      split
      · simp only [moveQuote, add 1]
      next len _ =>
        split
        · rw [sub]; rfl
        split
        · cases bs with
          | nil => simp only [moveQuote, add 1]
          | cons c cs =>
            dsimp only
            split
            · simp only [moveQuote, add 1, add 2]
            next flen _ =>
              split
              · simp only [moveQuote, add 1,
                  Nat.add_right_comm (pos + 1) d flen]
              split
              · rw [add 2, ih]
              · simp only [moveQuote, add 2]
        · split
          · simp only [moveQuote, add len]
          split
          · rw [add 1, ih]
          · simp only [moveQuote, add 1]

private def moveForm (d : Nat) : Formed → Formed
  | .trivia n => .trivia n
  | .token sh n => .token sh n
  | .defect r s e w => .defect r (s + d) (e + d) w

set_option maxHeartbeats 800000 in
private theorem formMove (pos d b : Nat) (bs : Bytes) :
    formAt (pos + d) (b :: bs) = moveForm d (formAt pos (b :: bs)) := by
  simp only [formAt, Nat.add_right_comm pos d 1, scanMove]
  cases hu : utf8Length (b :: bs) with
  | none => rfl
  | some len =>
    dsimp only
    by_cases h0 : len > 1
    · simp only [ite_eq_left h0]
      rw [Nat.add_right_comm pos d len]; rfl
    simp only [ite_eq_right h0]
    by_cases h1 : isControl b = true
    · simp only [ite_eq_left h1]
      rfl
    simp only [ite_eq_right h1]
    by_cases h2 : (b == 47 && (bs.head? == some 47 || bs.head? == some 42)) = true
    · simp only [ite_eq_left h2]
      rw [Nat.add_right_comm pos d 2]; rfl
    simp only [ite_eq_right h2]
    by_cases h3 : (b == 32) = true
    · simp only [ite_eq_left h3]
      rfl
    simp only [ite_eq_right h3]
    by_cases h4 : (b == 10) = true
    · simp only [ite_eq_left h4]
      rfl
    simp only [ite_eq_right h4]
    by_cases h5 : isLowerByte b = true
    · simp only [ite_eq_left h5]
      cases modeSuffix ((b :: bs).drop (spanWhile isLowerCont bs + 1)) <;> rfl
    simp only [ite_eq_right h5]
    by_cases h6 : isUpperByte b = true
    · simp only [ite_eq_left h6]
      rfl
    simp only [ite_eq_right h6]
    by_cases h7 : (b == 64) = true
    · simp only [ite_eq_left h7]
      cases bs with
      | nil => rfl
      | cons c cs => dsimp only; split <;> rfl
    simp only [ite_eq_right h7]
    by_cases h8 : isDigitByte b = true
    · simp only [ite_eq_left h8]
      rfl
    simp only [ite_eq_right h8]
    by_cases h9 : (b == 45 && (bs.head?.map isDigitByte |>.getD false)) = true
    · simp only [ite_eq_left h9]
      cases bs <;> rfl
    simp only [ite_eq_right h9]
    by_cases h10 : (b == 43 || b == 42 || b == 47 || b == 37 ||
        (b == 45 && bs.head? != some 62)) = true
    · simp only [ite_eq_left h10]
      rfl
    simp only [ite_eq_right h10]
    by_cases h11 : (b == 39 || b == 34) = true
    · simp only [ite_eq_left h11]
      cases scanQuoted b pos (bs.length + 1) (pos + 1) bs with
      | defect => rfl
      | closed => simp only [moveQuote]; split <;> rfl
    simp only [ite_eq_right h11]
    by_cases h12 : compoundPunct.contains (asciiText ((b :: bs).take 2)) = true
    · simp only [ite_eq_left h12]
      rfl
    simp only [ite_eq_right h12]
    by_cases h13 : (b == 33) = true
    · simp only [ite_eq_left h13]
      rfl
    simp only [ite_eq_right h13]
    by_cases h14 : singlePunct.contains (asciiText [b]) = true
    · simp only [ite_eq_left h14]
      rfl
    simp only [ite_eq_right h14]; rfl

private theorem tokensCons (f pos b : Nat) (bs : Bytes) :
    formTokens (f + 1) pos (b :: bs) =
      match formAt pos (b :: bs) with
      | .defect rule s e what => .error { cls := .raw, rule, start := s, stop := e, what }
      | .trivia n => if n == 0 then .ok [] else formTokens f (pos + n) ((b :: bs).drop n)
      | .token sh n =>
        match formTokens f (pos + n) ((b :: bs).drop n) with
        | .ok ts => .ok (Tok.mk sh (asciiText ((b :: bs).take n)) pos (pos + n) :: ts)
        | .error e => .error e := rfl

private def moveResult (d : Nat) : Except SyntaxFailure (List Tok) → Except SyntaxFailure (List Tok)
  | .ok ts => .ok (ts.map (shiftTok d))
  | .error e => .error { e with start := e.start + d, stop := e.stop + d }

private theorem tokensMove (d f pos : Nat) (bs : Bytes) :
    formTokens f (pos + d) bs = moveResult d (formTokens f pos bs) := by
  induction f generalizing pos bs with
  | zero => cases bs <;> rfl
  | succ f ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [tokensCons, tokensCons, formMove]
      cases formAt pos (b :: bs) with
      | defect => rfl
      | trivia n =>
        simp only [moveForm, Nat.add_right_comm pos d n, ih]
        split <;> rfl
      | token sh n =>
        simp only [moveForm, Nat.add_right_comm pos d n, ih]
        cases formTokens f (pos + n) ((b :: bs).drop n) <;> rfl

private theorem segmentMove (d : Nat) (bs : Bytes) :
    formSegment d bs = moveResult d (formSegment 0 bs) := by
  simpa only [formSegment, Nat.zero_add] using tokensMove d (bs.length + 1) 0 bs

end RawFormation

open RawFormation

theorem lexDeterministic : LexDeterministic := by
  intro pos bs
  rw [segmentMove]
  cases formSegment 0 bs <;> exact ⟨rfl, rfl⟩

namespace RawFormation

/-! ## A single form and its spelling -/

private def Step (pos : Nat) (bs : Bytes) : Formed → Prop
  | .defect .. => True
  | .trivia n => 0 < n ∧ n ≤ bs.length ∧ ∀ b ∈ bs.take n, b = 32 ∨ b = 10
  | .token sh n => 0 < n ∧ Run bs n ∧ formAt pos (bs.take n) = .token sh n

private theorem tokenStep {pos b n : Nat} {bs : Bytes} {sh : Shape} (hr : Run (b :: bs) (n + 1))
    (he : formAt pos (b :: bs.take n) = .token sh (n + 1)) :
    Step pos (b :: bs) (.token sh (n + 1)) :=
  ⟨Nat.succ_pos _, hr, by rw [List.take_succ_cons]; exact he⟩

private theorem dropCut (xs : Bytes) (n k : Nat) :
    (xs.take (n + k)).drop n = (xs.drop n).take k := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs => rw [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons, ih]

/-- A test on the first byte after the cursor sees the original byte
or end of input. -/
private theorem headCut (xs : Bytes) (n : Nat) :
    (xs.take n).head? = xs.head? ∨ (xs.take n).head? = none := by
  cases n <;> cases xs <;> simp

private theorem noCompound (b : Nat) : ¬ compoundPunct.contains (asciiText [b]) = true := by
  intro h
  have := (compoundSpec h).1
  simp at this

set_option maxHeartbeats 2400000 in
private theorem step (pos b : Nat) (bs : Bytes) : Step pos (b :: bs) (formAt pos (b :: bs)) := by
  simp only [formAt]
  cases hu : utf8Length (b :: bs) with
  | none => exact True.intro
  | some len =>
    dsimp only
    by_cases hl : len > 1
    · rw [ite_eq_left hl]; exact True.intro
    rw [ite_eq_right hl]
    have hb := asciiOfUtf hu hl
    have h1 : ¬ (1 : Nat) > 1 := by decide
    by_cases control : isControl b = true
    · rw [ite_eq_left control]; exact True.intro
    rw [ite_eq_right control]
    by_cases comment : (b == 47 && (bs.head? == some 47 || bs.head? == some 42)) = true
    · rw [ite_eq_left comment]; exact True.intro
    rw [ite_eq_right comment]
    have noComment (k : Nat) :
        ¬ (b == 47 && ((bs.take k).head? == some 47 || (bs.take k).head? == some 42)) = true := by
      rcases headCut bs k with h | h
      · rw [h]; exact comment
      · simp [h]
    by_cases nonspace : (b == 32) = true
    · have space := nonspace
      rw [ite_eq_left space]
      have hs := spanSpec (· == 32) (b :: bs)
      refine ⟨?_, hs.1, fun x hx => .inl (beq_iff_eq.mp (hs.2.1 x hx))⟩
      rw [spanWhile, ite_eq_left space]
      exact Nat.succ_pos _
    rw [ite_eq_right nonspace]
    by_cases nonlf : (b == 10) = true
    · have lf := nonlf
      rw [ite_eq_left lf]
      refine ⟨by decide, Nat.succ_pos _, ?_⟩
      simp [beq_iff_eq.mp lf]
    rw [ite_eq_right nonlf]
    by_cases notLower : isLowerByte b = true
    · have lower := notLower
      rw [ite_eq_left lower]
      let m := spanWhile isLowerCont bs
      have hr : Run bs m := spanRun lowerContAscii bs
      cases hm : modeSuffix ((b :: bs).drop (m + 1)) with
      | none =>
        apply tokenStep (hr.cons hb)
        have span : spanWhile isLowerCont (bs.take m) = m := spanTake _ _
        have hd : (bs.take m).drop m = [] := by simp
        simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf, lower,
          Bool.false_eq_true, ↓reduceIte, span, List.drop_succ_cons, hd, modeSuffix]
      | some k =>
        rw [List.drop_succ_cons] at hm
        obtain ⟨hs, he⟩ := modeSpec hm
        change Step pos (b :: bs) (.token .opname (m + 1 + k))
        rw [Nat.add_right_comm m 1 k]
        apply tokenStep ((hr.append hs).cons hb)
        have span : spanWhile isLowerCont (bs.take (m + k)) = m := (spanSpec _ bs).2.2 k
        simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf, lower,
          Bool.false_eq_true, ↓reduceIte, span, List.drop_succ_cons, dropCut, he, Nat.add_right_comm m 1 k]
    rw [ite_eq_right notLower]
    by_cases notUpper : isUpperByte b = true
    · have upper := notUpper
      rw [ite_eq_left upper]
      apply tokenStep ((spanRun (p := isUpperCont) upperContAscii bs).cons hb)
      simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf,
        notLower, upper, Bool.false_eq_true, ↓reduceIte, spanTake]
    rw [ite_eq_right notUpper]
    by_cases notLabel : (b == 64) = true
    · have label := notLabel
      rw [ite_eq_left label]
      cases bs with
      | nil => exact True.intro
      | cons c cs =>
        dsimp only
        split
        next hc =>
          apply tokenStep (((spanRun (p := isLowerCont) lowerContAscii cs).cons (lowerAscii hc)).cons hb)
          rw [List.take_succ_cons]
          have nc := noComment (spanWhile isLowerCont cs + 1)
          rw [List.take_succ_cons] at nc
          simp only [formAt, utfAscii hb, h1, control, nc, nonspace, nonlf,
            notLower, notUpper, label, hc, Bool.false_eq_true, ↓reduceIte, spanTake] <;> rfl
        · exact True.intro
    rw [ite_eq_right notLabel]
    by_cases notDigit : isDigitByte b = true
    · have digit := notDigit
      rw [ite_eq_left digit]
      apply tokenStep ((numericSpec b bs).1.cons hb)
      simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf,
        notLower, notUpper, notLabel, digit, Bool.false_eq_true, ↓reduceIte, (numericSpec b bs).2]
    rw [ite_eq_right notDigit]
    by_cases notNeg : (b == 45 && (bs.head?.map isDigitByte |>.getD false)) = true
    · have neg := notNeg
      rw [ite_eq_left neg]
      cases bs with
      | nil => simp at neg
      | cons c cs =>
        have hc : isDigitByte c = true := by
          have h := neg
          simp only [List.head?_cons, Option.map_some, Option.getD_some, Bool.and_eq_true] at h
          exact h.2
        apply tokenStep (((numericSpec c cs).1.cons (digitAscii hc)).cons hb)
        rw [List.take_succ_cons]
        simp only [List.head?_cons] at neg comment
        simp only [formAt, utfAscii hb, h1, control, List.head?_cons, comment,
          nonspace, nonlf, notLower, notUpper, notLabel, notDigit, neg,
          Bool.false_eq_true, ↓reduceIte, (numericSpec c cs).2] <;> rfl
    rw [ite_eq_right notNeg]
    have noNeg (k : Nat) :
        ¬ (b == 45 && ((bs.take k).head?.map isDigitByte |>.getD false)) = true := by
      rcases headCut bs k with h | h
      · rw [h]; exact notNeg
      · simp [h]
    by_cases notOper : (b == 43 || b == 42 || b == 47 || b == 37 ||
        (b == 45 && bs.head? != some 62)) = true
    · have oper := notOper
      rw [ite_eq_left oper]
      let k := spanWhile isLowerByte bs
      have op : (b == 43 || b == 42 || b == 47 || b == 37 ||
          (b == 45 && (bs.take k).head? != some 62)) = true := by
        rcases headCut bs k with h | h
        · rw [h]; exact oper
        · simp only [h, Bool.or_eq_true, Bool.and_eq_true] at oper ⊢
          rcases oper with h | ⟨h, _⟩
          · exact .inl h
          · exact .inr ⟨h, by decide⟩
      have hr : Run bs k := spanRun lowerAscii bs
      have span : spanWhile isLowerByte (bs.take k) = k := spanTake _ _
      apply tokenStep (hr.cons hb)
      simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf,
        notLower, notUpper, notLabel, notDigit, noNeg, op, Bool.false_eq_true, ↓reduceIte, span]
    rw [ite_eq_right notOper]
    have noOp (k : Nat) (hk : b ≠ 45 ∨ 0 < k) :
        ¬ (b == 43 || b == 42 || b == 47 || b == 37 ||
          (b == 45 && (bs.take k).head? != some 62)) = true := by
      rcases hk with hk | hk
      · simpa only [show (b == 45) = false by simp [hk], Bool.false_and] using notOper
      · cases k with
        | zero => omega
        | succ k => cases bs <;> exact notOper
    by_cases notQuote : (b == 39 || b == 34) = true
    · have quote := notQuote
      rw [ite_eq_left quote]
      cases hq : scanQuoted b pos (bs.length + 1) (pos + 1) bs with
      | defect => exact True.intro
      | closed n =>
        obtain ⟨hr, replay⟩ := quotedRun hb hq
        dsimp only
        split
        next chr =>
          let k := spanWhile isWordByte (bs.drop (n + 1))
          have hs : Run (bs.drop (n + 1)) k := spanRun wordAscii _
          have width : n + 2 + k = n + 1 + k + 1 := by omega
          rw [width]
          apply tokenStep ((hr.append hs).cons hb)
          have no := noOp (n + 1 + k) (.inr (by omega))
          have eq := replay k
          have span : spanWhile isWordByte ((bs.drop (n + 1)).take k) = k := spanTake _ _
          simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf,
            notLower, notUpper, notLabel, notDigit, noNeg, no, quote, eq,
            Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left chr, dropCut, span, width]
        next str =>
          apply tokenStep (hr.cons hb)
          have no := noOp (n + 1) (.inr (by omega))
          have eq := replay 0
          simp only [Nat.add_zero] at eq
          simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf,
            notLower, notUpper, notLabel, notDigit, noNeg, no, quote, eq, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right str] <;> rfl
    rw [ite_eq_right notQuote]
    by_cases notCompound : compoundPunct.contains (asciiText ((b :: bs).take 2)) = true
    · have compound := notCompound
      rw [ite_eq_left compound]
      obtain ⟨hlen, ha⟩ := compoundSpec compound
      rw [List.length_take] at hlen
      have hr : Run (b :: bs) 2 := ⟨by omega, ha⟩
      apply tokenStep hr
      have no := noOp 1 (.inr (by decide))
      have he : (b :: bs.take 1).take 2 = (b :: bs).take 2 := by
        cases bs <;> rfl
      simp only [formAt, utfAscii hb, h1, control, noComment, nonspace, nonlf,
        notLower, notUpper, notLabel, notDigit, noNeg, no, notQuote,
        he, compound, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · rw [ite_eq_right notCompound]
      split
      · exact True.intro
      rename_i notBang
      split
      next single =>
        have ne : b ≠ 45 := by
          intro e
          subst b
          exact absurd single (by decide)
        apply tokenStep ((Run.zero bs).cons hb)
        have no := noOp 0 (.inl ne)
        have nc := noComment 0
        have nn := noNeg 0
        have he : (b :: bs.take 0).take 2 = [b] := rfl
        simp only [formAt, utfAscii hb, h1, control, nc, nonspace, nonlf,
          notLower, notUpper, notLabel, notDigit, nn, no, notQuote, he,
          noCompound, notBang, single, Bool.false_eq_true, ↓reduceIte] <;> rfl
      · exact True.intro

/-! ## From one step to a segment -/

private theorem isolated {pos n : Nat} {bs : Bytes} {sh : Shape}
    (hn : 0 < n) (hr : Run bs n) (he : formAt pos (bs.take n) = .token sh n) :
    (Tok.mk sh (asciiText (bs.take n)) pos (pos + n)).shaped = true := by
  have hl : (bs.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left hr.bound]
  have one : formSegment pos (bs.take n) =
      .ok [Tok.mk sh (asciiText (bs.take n)) pos (pos + n)] := by
    generalize bs.take n = xs at he hl ⊢
    cases xs with
    | nil => simp at hl; omega
    | cons b xs =>
      have ht : (b :: xs).take n = b :: xs := List.take_of_length_le (by omega)
      have hd : (b :: xs).drop n = [] := by
        have := List.take_append_drop n (b :: xs)
        rw [ht] at this
        simpa using this
      rw [formSegment, tokensCons, he]
      simp only [ht, hd, formTokens]
  rw [segmentMove] at one
  simp only [Tok.shaped, textBytes hr.ascii]
  cases h : formSegment 0 (bs.take n) with
  | error e => rw [h] at one; contradiction
  | ok ts =>
    rw [h] at one
    cases ts with
    | nil => simp [moveResult] at one
    | cons t ts =>
      cases ts with
      | cons => simp [moveResult] at one
      | nil =>
        simp only [moveResult, List.map_cons, List.map_nil, Except.ok.injEq, List.cons.injEq,
          shiftTok, Tok.mk.injEq] at one
        simp [one.1.1, one.1.2.1]

private def Placed (pos : Nat) (bs : Bytes) (t : Tok) : Prop :=
  pos ≤ t.start ∧ t.start < t.stop ∧ t.stop ≤ pos + bs.length ∧
    bytesOf t.text = (bs.drop (t.start - pos)).take (t.stop - t.start)

private def White (bs : Bytes) (i : Nat) : Prop := bs[i]? = some 32 ∨ bs[i]? = some 10

private structure Covered (pos : Nat) (bs : Bytes) (ts : List Tok) : Prop where
  placed : ∀ t ∈ ts, Placed pos bs t
  ordered : ts.Pairwise (fun a b => a.stop ≤ b.start)
  gaps : ∀ i, i < bs.length → (∀ t ∈ ts, ¬ (t.start ≤ pos + i ∧ pos + i < t.stop)) → White bs i
  shaped : ∀ t ∈ ts, t.shaped = true

private theorem placedEarlier {pos n : Nat} {bs : Bytes} {t : Tok} (hn : n ≤ bs.length)
    (h : Placed (pos + n) (bs.drop n) t) : Placed pos bs t := by
  obtain ⟨ha, hb, hc, he⟩ := h
  rw [List.length_drop] at hc
  refine ⟨by omega, hb, by omega, ?_⟩
  rw [he, List.drop_drop, show n + (t.start - (pos + n)) = t.start - pos by omega]

private theorem laterGap {pos n i : Nat} {bs : Bytes} {ts : List Tok}
    (tail : Covered (pos + n) (bs.drop n) ts) (hi : i < bs.length) (hn : n ≤ i)
    (hg : ∀ t ∈ ts, ¬ (t.start ≤ pos + i ∧ pos + i < t.stop)) : White bs i := by
  have g := tail.gaps (i - n) (by rw [List.length_drop]; omega)
  rw [show pos + n + (i - n) = pos + i by omega] at g
  have hw := g hg
  simpa only [White, List.getElem?_drop, show n + (i - n) = i by omega] using hw

private theorem triviaCovered {pos n : Nat} {bs : Bytes} {ts : List Tok}
    (hn : n ≤ bs.length) (hw : ∀ b ∈ bs.take n, b = 32 ∨ b = 10)
    (tail : Covered (pos + n) (bs.drop n) ts) : Covered pos bs ts := by
  refine ⟨fun t ht => placedEarlier hn (tail.placed t ht), tail.ordered, ?_, tail.shaped⟩
  intro i hi hg
  by_cases h : n ≤ i
  · exact laterGap tail hi h hg
  have hi' : i < (bs.take n).length := by rw [List.length_take]; omega
  have w := hw _ (List.getElem_mem hi')
  rw [List.getElem_take] at w
  simpa only [White, List.getElem?_eq_getElem hi, Option.some.injEq] using w

private theorem tokenCovered {pos n : Nat} {bs : Bytes} {sh : Shape} {ts : List Tok}
    (hn : 0 < n) (hr : Run bs n) (he : formAt pos (bs.take n) = .token sh n)
    (tail : Covered (pos + n) (bs.drop n) ts) :
    Covered pos bs (Tok.mk sh (asciiText (bs.take n)) pos (pos + n) :: ts) := by
  have hl := hr.bound
  constructor
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨Nat.le_refl _, show pos < pos + n by omega, show pos + n ≤ pos + bs.length by omega, ?_⟩
      simpa using textBytes hr.ascii
    · exact placedEarlier hl (tail.placed t ht)
  · exact List.pairwise_cons.mpr ⟨fun t ht => (tail.placed t ht).1, tail.ordered⟩
  · intro i hi hg
    have h : ¬ (pos ≤ pos + i ∧ pos + i < pos + n) := hg _ (List.Mem.head _)
    exact laterGap tail hi (by omega) (fun t ht => hg t (List.mem_cons_of_mem _ ht))
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isolated hn hr he
    · exact tail.shaped t ht

private theorem covers (fuel pos : Nat) (bs : Bytes) (ts : List Tok)
    (h : formTokens fuel pos bs = .ok ts) : Covered pos bs ts := by
  induction fuel generalizing pos bs ts with
  | zero =>
    cases bs with
    | nil => cases h; constructor <;> simp
    | cons => cases h
  | succ f ih =>
    cases bs with
    | nil => cases h; constructor <;> simp
    | cons b bs =>
      have hstep := step pos b bs
      rw [tokensCons] at h
      generalize formAt pos (b :: bs) = current at hstep h
      cases current with
      | defect => contradiction
      | trivia n =>
        obtain ⟨hn, hl, hw⟩ := hstep
        simp only [show (n == 0) = false by simp [Nat.ne_of_gt hn], Bool.false_eq_true, ↓reduceIte] at h
        exact triviaCovered hl hw (ih _ _ _ h)
      | token sh n =>
        obtain ⟨hn, hr, he⟩ := hstep
        cases ht : formTokens f (pos + n) ((b :: bs).drop n) with
        | error e => simp [ht] at h
        | ok rest =>
          simp only [ht, Except.ok.injEq] at h
          subst ts
          exact tokenCovered hn hr he (ih _ _ _ ht)

end RawFormation

theorem lexLossless : LexLossless := by
  intro pos bs ts h
  have c := covers (bs.length + 1) pos bs ts h
  exact ⟨c.placed, c.ordered, c.gaps⟩

theorem lexShaped : LexShaped := by
  intro pos bs ts h
  exact (covers (bs.length + 1) pos bs ts h).shaped

namespace RawFormation

/-! ## Boundaries of the diagnostic segments -/

/-- The accumulator holds earlier starts in reverse order. Appending the
record end gives a strictly increasing list, including when no line starts
a declaration. -/
private theorem increasing (kind : RecordKind) (bs : Bytes) (acc : List Nat) (pos : Nat)
    (line : Bool) (sorted : acc.reverse.Pairwise (· < ·)) (past : ∀ x ∈ acc, x < pos) :
    (startsFrom kind acc pos line bs ++ [pos + bs.length]).Pairwise (· < ·) := by
  induction bs generalizing pos acc line with
  | nil =>
    rw [startsFrom, List.length_nil, Nat.add_zero, List.pairwise_append]
    refine ⟨sorted, by simp, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact past x (List.mem_reverse.mp hx)
  | cons b bs ih =>
    rw [startsFrom, List.length_cons, show pos + (bs.length + 1) = pos + 1 + bs.length by omega]
    split
    · apply ih
      · rw [List.reverse_cons, List.pairwise_append]
        refine ⟨sorted, by simp, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton] at hy
        subst y
        exact past x (List.mem_reverse.mp hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact Nat.lt_succ_of_lt (past x hx)
    · exact ih _ _ _ sorted (fun x hx => Nat.lt_succ_of_lt (past x hx))

private theorem eraseSorted {xs : List Nat} (h : xs.Pairwise (· < ·)) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    have keep : (xs.filter fun y => !(y == x)) = xs := by
      apply List.filter_eq_self.mpr
      intro y hy
      simp [Nat.ne_of_gt (h.1 y hy)]
    rw [List.eraseDups_cons, keep, ih h.2]

/-- Only the initial zero can be repeated, when the first line itself
starts a segment. -/
private theorem boundaries (xs : List Nat) (last : Nat) (hl : 0 < last)
    (hs : (xs ++ [last]).Pairwise (· < ·)) :
    ∃ ys, (0 :: xs ++ [last]).eraseDups = 0 :: (ys ++ [last]) ∧
      (0 :: (ys ++ [last])).Pairwise (· < ·) := by
  cases xs with
  | nil =>
    have h : [0, last].Pairwise (· < ·) := by simp [hl]
    exact ⟨[], eraseSorted h, h⟩
  | cons x xs =>
    rw [List.cons_append] at hs
    by_cases hx : x = 0
    · subst x
      refine ⟨xs, ?_, hs⟩
      change (0 :: 0 :: (xs ++ [last])).eraseDups = 0 :: (xs ++ [last])
      refine Eq.trans ?_ (eraseSorted hs)
      simp only [List.eraseDups_cons, List.filter_cons, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    · have h : (0 :: x :: (xs ++ [last])).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨?_, hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := (List.pairwise_cons.mp hs).1 y hy
          omega
      exact ⟨x :: xs, eraseSorted h, h⟩

private def Partition (first last : Nat) (ss : List (Nat × Nat)) : Prop :=
  ss ≠ [] ∧ ss.head?.map (·.1) = some first ∧ ss.getLast?.map (·.2) = some last ∧
    (∀ i, i + 1 < ss.length → (ss.getD i (0, 0)).2 = (ss.getD (i + 1) (0, 0)).1) ∧
    ∀ s ∈ ss, s.1 < s.2

private theorem links (a z : Nat) (xs : List Nat) (hs : (a :: (xs ++ [z])).Pairwise (· < ·)) :
    Partition a z (adjacent (a :: (xs ++ [z]))) := by
  induction xs generalizing a with
  | nil =>
    have haz := (List.pairwise_cons.mp hs).1 z (by simp)
    change Partition a z [(a, z)]
    simp [Partition, haz]
  | cons b xs ih =>
    rw [List.cons_append] at hs ⊢
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp hs
    obtain ⟨hne, head, last, chain, proper⟩ := ih b hb
    rw [adjacent]
    generalize adjacent (b :: (xs ++ [z])) = rest at hne head last chain proper ⊢
    cases rest with
    | nil => contradiction
    | cons t ts =>
      refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · simpa using last
      · intro i hi
        cases i with
        | zero =>
          have ht : t.1 = b := by simpa using head
          simpa only [List.getD_cons_zero, List.getD_cons_succ] using ht.symm
        | succ i =>
          simp only [List.getD_cons_succ]
          exact chain i (by simp only [List.length_cons] at hi ⊢; omega)
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ha b (by simp)
        · exact proper s hs

end RawFormation

theorem segmentsPartition : SegmentsPartition := by
  intro kind bs
  by_cases he : bs = []
  · subst bs
    simp [segments]
  have hl : 0 < bs.length := by cases bs <;> simp_all
  have hs := increasing kind bs [] 0 true (by simp) (by simp)
  rw [Nat.zero_add] at hs
  obtain ⟨ys, eq, sorted⟩ := boundaries _ _ hl hs
  have hp := links _ _ _ sorted
  have e : segments kind bs = adjacent (0 :: (ys ++ [bs.length])) := by
    simp only [segments, show bs.isEmpty = false by simp [he], Bool.false_eq_true, ↓reduceIte, eq]
  dsimp only
  rw [e]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun _ => hp.2.2.2.2⟩

namespace RawFormation

/-! ## What the segment judgment observes -/

/-- The recognizer reads a stack symbol and, on closing a production,
restores the saved children. Only the number of children affects success. -/
private inductive SameWork : List Work → List Work → Prop
  | nil : SameWork [] []
  | sym {s : ISym} {u v : List Work} : SameWork u v → SameWork (.sym s :: u) (.sym s :: v)
  | close {name : String} {xs ys : List Tree} {u v : List Work} :
      xs.length = ys.length → SameWork u v →
      SameWork (.close name xs :: u) (.close name ys :: v)

private theorem pushSame (rhs : List ISym) {u v : List Work} (h : SameWork u v) :
    SameWork (rhs.map Work.sym ++ u) (rhs.map Work.sym ++ v) := by
  induction rhs with
  | nil => exact h
  | cons s rhs ih => exact .sym ih

private def accepted (size : Nat) : Except SyntaxFailure (List Tree × Nat) → Bool
  | .error _ => false
  | .ok (ts, p) => ts.length == 1 && p == size

/- Keep the choice of an arm opaque while comparing two runs. Otherwise
reducing the nonterminal step can evaluate the grammar tables. The loop
with this parameter is definitionally the model's loop at `chooseArm`. -/
private def recognizeBy (choose : Array (List Nat) → Nat → Nat → Option (List ISym))
    (toks : Array Tok) (sats : Array (List Nat)) :
    Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat)
  | 0, _, p, _ => .error (deriveFailure toks p "recognition did not end")
  | _, [], p, kids => .ok (kids.reverse, p)
  | fuel + 1, w :: st, p, kids =>
    match w with
    | .sym (.t i) =>
      if (laAt sats p).contains i then
        recognizeBy choose toks sats fuel st (p + 1) (.leaf (toks.getD p default) :: kids)
      else
        .error (deriveFailure toks p s!"expected {repr (termsArray.getD i default)}")
    | .sym (.n a) =>
      match choose sats a p with
      | none => .error (deriveFailure toks p s!"no row of {ntArray.getD a ""}")
      | some rhs =>
        if ntIsProduction.getD a false then
          recognizeBy choose toks sats fuel (rhs.map Work.sym ++ Work.close (ntArray.getD a "") kids :: st) p []
        else
          recognizeBy choose toks sats fuel (rhs.map Work.sym ++ st) p kids
    | .close name saved =>
      recognizeBy choose toks sats fuel st p (.node name kids.reverse :: saved)

section
attribute [local irreducible] chooseArm

set_option smartUnfolding false in
private theorem recognizeBy_eq (a : Array Tok) (sats : Array (List Nat)) (fuel : Nat)
    (st : List Work) (p : Nat) (xs : List Tree) :
    recognize a sats fuel st p xs = recognizeBy chooseArm a sats fuel st p xs := rfl

end

private theorem recognizeSame (choose : Array (List Nat) → Nat → Nat → Option (List ISym))
    (a b : Array Tok) (sats : Array (List Nat)) (size fuel p : Nat)
    {u v : List Work} {xs ys : List Tree} (hw : SameWork u v) (hk : xs.length = ys.length) :
    accepted size (recognizeBy choose a sats fuel u p xs) =
    accepted size (recognizeBy choose b sats fuel v p ys) := by
  induction fuel generalizing p u v xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases hw with
    | nil => simp only [recognizeBy, accepted, List.length_reverse, hk]
    | @sym s u v st =>
      cases s with
      | t i =>
        simp only [recognizeBy]
        split
        · exact ih _ st (by simp only [List.length_cons, hk])
        · rfl
      | n i =>
        simp only [recognizeBy]
        cases choose sats i p with
        | none => rfl
        | some rhs =>
          dsimp only
          split
          · exact ih _ (pushSame rhs (.close hk st)) rfl
          · exact ih _ (pushSame rhs st) hk
    | close saved st =>
      simp only [recognizeBy]
      exact ih _ st (by simp only [List.length_cons, saved])

private abbrev Loop :=
  Array Tok → Array (List Nat) → Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat)

/- Abstract the loop in the stored definition, retaining its exact matcher.
Only the loop's result matters to the test for a complete parse. -/
open Lean Meta Elab Tactic in
private noncomputable def deriveUsing : Loop → String → List Tok → Except SyntaxFailure Tree := by
  run_tac
    let some body := (← getConstInfo ``derive).value? | throwError "derive has no body"
    withLocalDeclD `loop (← getConstInfo ``recognize).type fun loop => do
      let value ← mkLambdaFVars #[loop] (body.replace fun e =>
        if e.isConstOf ``recognize then some loop else none)
      (← getMainGoal).assign value
      replaceMainGoal []

section
attribute [local irreducible] recognize

private theorem deriveUsing_eq : derive = deriveUsing recognize := rfl

end

private theorem deriveResult (run : Loop) (start : String) (ts : List Tok) :
    (deriveUsing run start ts).toBool =
      accepted ts.length (run ts.toArray (ts.map tokSats).toArray ((ts.length + 1) * 4096)
        [.sym (.n (ntIndex start))] 0 []) := by
  simp only [deriveUsing, List.map_toArray, List.size_toArray]
  cases run ts.toArray (ts.map tokSats).toArray ((ts.length + 1) * 4096)
      [.sym (.n (ntIndex start))] 0 [] with
  | error => rfl
  | ok pair =>
    rcases pair with ⟨_ | ⟨x, _ | ⟨y, rest⟩⟩, p⟩
    · rfl
    · cases h : p == ts.length <;> simp only [h, accepted, List.length_cons, List.length_nil,
        beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · rfl

private theorem satsShift (d : Nat) (t : Tok) : tokSats (shiftTok d t) = tokSats t := by
  unfold tokSats
  simp only [satisfies_of_shape_text (t := shiftTok d t) (u := t) rfl rfl]
  rfl

private theorem deriveShift (start : String) (d : Nat) (ts : List Tok) :
    (derive start (ts.map (shiftTok d))).toBool = (derive start ts).toBool := by
  rw [deriveUsing_eq, deriveResult, deriveResult, List.length_map, List.map_map]
  have e : tokSats ∘ shiftTok d = tokSats := funext (satsShift d)
  rw [e, recognizeBy_eq, recognizeBy_eq]
  exact recognizeSame _ _ _ _ _ _ _ (.sym .nil) rfl

private theorem noFault (test : Tok → Bool) (failure : Tok → SyntaxFailure) (ts : List Tok) :
    (ts.filterMap fun t => if test t then some (failure t) else none).isEmpty =
      ts.all (fun t => !test t) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : test t <;> simp [h, ih]

private theorem noFailures (mem val : List SyntaxFailure) :
    (mem ++ val).isEmpty = (mem.isEmpty && val.isEmpty) := by
  cases mem <;> cases val <;> rfl

private def passes (kind : RecordKind) (ts : List Tok) : Bool :=
  ts.all (fun t => !(tokSats t).isEmpty) &&
    ts.all (fun t => !(!(tokSats t).isEmpty && !valueLegal t)) &&
    (derive kind.segmentStart ts).toBool

private theorem passesOf (kind : RecordKind) {pos : Nat} {bs : Bytes} {ts : List Tok}
    (h : formSegment pos bs = .ok ts) : (judgeSegment kind pos bs).1.isEmpty = passes kind ts := by
  unfold judgeSegment
  rw [h]
  dsimp only
  simp only [noFault, passes]
  split
  next bad =>
    have neg (a : Bool) : (!a) = true → a = false := by cases a <;> simp
    simp only [noFailures, noFault, neg _ bad, Bool.false_and]
  next good =>
    have pos (a : Bool) : ¬ (!a) = true → a = true := by cases a <;> simp
    rw [pos _ good, Bool.true_and]
    cases derive kind.segmentStart ts <;> rfl

private theorem passesShift (kind : RecordKind) (d : Nat) (ts : List Tok) :
    passes kind (ts.map (shiftTok d)) = passes kind ts := by
  have legal (t : Tok) : valueLegal (shiftTok d t) = valueLegal t := rfl
  simp only [passes, List.all_map, Function.comp_def, satsShift, legal, deriveShift]

end RawFormation

theorem segmentLocal : SegmentLocal := by
  intro kind pos bs
  have hm := segmentMove pos bs
  cases h : formSegment 0 bs with
  | error e =>
    rw [h] at hm
    simp only [judgeSegment, hm, moveResult, h]
    rfl
  | ok ts =>
    rw [h] at hm
    change formSegment pos bs = .ok (ts.map (shiftTok pos)) at hm
    rw [passesOf kind hm, passesOf kind h, passesShift]

end Kernel
