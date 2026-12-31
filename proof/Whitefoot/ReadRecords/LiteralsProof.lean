module

import all Init.Data.Int.Repr
import all Init.Data.Repr
public import Whitefoot.ReadRecords.TypesProof
public import Whitefoot.ReadRecords.Values
public import Whitefoot.ReadRecords.Exprs

/-!
# Literals and const values meet the source format

A literal's spelling is its text, `_` and its suffix, so the parts a reader
gives spell the literal again, and a number written from its value has the
shape of its literal's kind [FORM-5].
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView Site WTok TyW CVTok)
open L3.SourceRecord (token covered roleCovered tokensCovered typePath items)

/-! ## A literal's text and its suffix -/

theorem take_word : ∀ {s : List Char} (tail : List Char), '_' ∉ s → (s ++ '_' :: tail).takeWhile (· != '_') = s
  | [], _, _ => by simp
  | c :: cs, tail, h => by
    have hc : (c != '_') = true := by
      rw [bne_iff_ne]
      intro e
      exact h (by simp [e])
    rw [List.cons_append, List.takeWhile_cons, hc]
    simp only [↓reduceIte]
    rw [take_word tail fun m => h (List.mem_cons_of_mem _ m)]

theorem drop_word (x : Char) : ∀ s tail : List Char, (s ++ x :: tail).drop (s.length + 1) = tail
  | [], _ => rfl
  | _ :: cs, tail => by
    show ((cs ++ x :: tail).drop (cs.length + 1)) = tail
    exact drop_word x cs tail

theorem split_join (b : List Char) {s : String} (h : '_' ∉ s.toList) :
    splitSuffix (b ++ '_' :: s.toList) = some (b, s) := by
  have rev : (b ++ '_' :: s.toList).reverse = s.toList.reverse ++ '_' :: b.reverse := by simp
  have tk : (s.toList.reverse ++ '_' :: b.reverse).takeWhile (· != '_') = s.toList.reverse :=
    take_word _ (by simpa using h)
  have len : (s.toList.reverse.length == (b ++ '_' :: s.toList).length) = false := by
    rw [beq_eq_false_iff_ne]
    simp only [List.length_reverse, List.length_append, List.length_cons]
    omega
  have back : charsText s.toList = s := String.toList_inj.mp (charsText_chars _)
  unfold splitSuffix
  rw [rev]
  dsimp only
  rw [tk, len, drop_word]
  simp [back]

theorem last_word : ∀ rev : List Char, (rev.takeWhile (· != '_')).length ≠ rev.length →
    rev = rev.takeWhile (· != '_') ++ '_' :: rev.drop ((rev.takeWhile (· != '_')).length + 1)
  | [], h => absurd rfl h
  | c :: cs, h => by
    by_cases hc : c = '_'
    · subst hc
      simp
    · have hc' : (c != '_') = true := by simpa using hc
      simp only [List.takeWhile_cons, hc', ↓reduceIte, List.length_cons, ne_eq, Nat.add_right_cancel_iff] at h
      have ih := last_word cs h
      simp only [List.takeWhile_cons, hc', ↓reduceIte, List.length_cons, List.cons_append, List.drop_succ_cons]
      exact congrArg (List.cons c) ih

theorem split_parts {cs b : List Char} {s : String} (h : splitSuffix cs = some (b, s)) :
    cs = b ++ '_' :: s.toList ∧ '_' ∉ s.toList := by
  unfold splitSuffix at h
  dsimp only at h
  split at h
  · cases h
  · rename_i len
    have rev := last_word cs.reverse (by simpa using len)
    cases h
    rw [charsText_chars]
    constructor
    · have back := congrArg List.reverse rev
      rw [List.reverse_reverse] at back
      refine back.trans ?_
      simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · intro m
      have m := List.mem_reverse.mp m
      have := List.all_eq_true.mp (List.all_takeWhile (p := (· != '_')) (l := cs.reverse)) _ m
      simp at this

theorem joined (a b : String) : (s!"{a}_{b}").toList = a.toList ++ '_' :: b.toList := by
  simp [toString]

theorem joined_int (i : Int) (b : String) : (s!"{i}_{b}").toList = (toString i).toList ++ '_' :: b.toList := by
  simp [toString]

/-- A literal's body and suffix spell it. -/
theorem spelled_back {text s : String} {b : List Char} (h : splitSuffix text.toList = some (b, s)) :
    s!"{charsText b}_{s}" = text := by
  apply String.toList_inj.mp
  rw [joined, charsText_chars]
  exact (split_parts h).1.symm

/-! ## The suffix of each kind -/

theorem int_suffix {s : String} (h : (intSuffixes.find? (·.1 == s)).isSome = true) :
    '_' ∉ s.toList ∧ (primTy s).any (fun t => t.isInteger || t.isFloat) = true := by
  have all : intSuffixes.all (fun x => !x.1.toList.contains '_' &&
      (primTy x.1).any (fun t => t.isInteger || t.isFloat)) = true := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have e : x.1 = s := by simpa using List.find?_some hx
  have := List.all_eq_true.mp all x (List.mem_of_find?_eq_some hx)
  rw [e] at this
  simpa using this

theorem float_suffix {s : String} (h : (floatFormat? s).isSome = true) :
    (primTy s).any (fun t => t.isInteger || t.isFloat) = true := by
  have hs : s = "f32" ∨ s = "f64" := by
    unfold floatFormat? at h
    split at h
    · exact .inl rfl
    · exact .inr rfl
    · cases h
  rcases hs with rfl | rfl <;> decide +kernel

theorem upper_suffix {s : String} {c : Char} {cs : List Char} (e : s.toList = c :: cs) (up : c.isUpper = true) :
    primTy s = none := by
  have all : primitiveTable.all (fun x => !(x.1.toList.head?.any Char.isUpper)) = true := by decide +kernel
  unfold primTy
  cases hf : primitiveTable.find? (·.1 == s) with
  | none => rfl
  | some x =>
    have ex : x.1 = s := by simpa using List.find?_some hf
    have := List.all_eq_true.mp all x (List.mem_of_find?_eq_some hf)
    rw [ex, e] at this
    simp [up] at this

/-- A number's sign and what follows it. -/
def signed (b : List Char) : Bool × List Char :=
  match b with
  | '-' :: rest => (true, rest)
  | _ => (false, b)

theorem signed_back (b : List Char) : b = (if (signed b).1 then '-' :: (signed b).2 else (signed b).2) := by
  unfold signed
  split <;> rfl

theorem signed_digit {c : Char} {cs : List Char} (h : c ≠ '-') : signed (c :: cs) = (false, c :: cs) := by
  unfold signed
  split
  · rename_i e
    exact absurd (List.cons.inj e).1 h
  · rfl

/-- `numericShape` after its text is split. -/
def shapeOf (b : List Char) (s : String) (neg : Bool) (ds : List Char) : Option LiteralShape :=
  match intSuffixes.find? (·.1 == s) with
  | some _ => if !ds.isEmpty && ds.all Char.isDigit then some (.int neg ds s) else none
  | none =>
    if (floatFormat? s).isSome then
      let whole := ds.takeWhile (· != '.')
      match ds.drop whole.length with
      | '.' :: afterDot =>
        let frac := afterDot.takeWhile Char.isDigit
        let rest := afterDot.drop frac.length
        let exp : Option (Option (Bool × List Char)) := match rest with
          | [] => some none
          | 'e' :: '-' :: ds => if noLeadingZero ds then some (some (true, ds)) else none
          | 'e' :: ds => if noLeadingZero ds then some (some (false, ds)) else none
          | _ => none
        match exp with
        | some e => if noLeadingZero whole && !frac.isEmpty then some (.float neg whole frac e s) else none
        | none => none
      | _ => none
    else
      match b, s.toList with
      | ['0'], c :: cs => if c.isUpper && cs.all (fun x => x.isAlpha || x.isDigit) then some (.generic false s) else none
      | ['1'], c :: cs => if c.isUpper && cs.all (fun x => x.isAlpha || x.isDigit) then some (.generic true s) else none
      | _, _ => none

theorem numeric_split {text : String} {b : List Char} {s : String} (h : splitSuffix text.toList = some (b, s)) :
    numericShape text = shapeOf b s (signed b).1 (signed b).2 := by
  unfold numericShape
  rw [h]
  rfl

/-- The kinds of a numeric shape, each with what its text says. -/
inductive Numeral (text : String) (b : List Char) (s : String) : LiteralShape → Prop where
  | int {neg : Bool} {ds : List Char} : (intSuffixes.find? (·.1 == s)).isSome = true → ds ≠ [] →
      ds.all Char.isDigit = true → b = (if neg then '-' :: ds else ds) → Numeral text b s (.int neg ds s)
  | float {neg : Bool} {w r : List Char} {e : Option (Bool × List Char)} : (floatFormat? s).isSome = true →
      '.' ∈ b → Numeral text b s (.float neg w r e s)
  | generic {one : Bool} {c : Char} {cs : List Char} : s.toList = c :: cs → c.isUpper = true →
      b = (if one then ['1'] else ['0']) → Numeral text b s (.generic one s)

theorem numeral_of {text : String} {shape : LiteralShape} (h : numericShape text = some shape) :
    ∃ b s, splitSuffix text.toList = some (b, s) ∧ Numeral text b s shape := by
  cases hs : splitSuffix text.toList with
  | none =>
    unfold numericShape at h
    rw [hs] at h
    cases h
  | some p =>
    obtain ⟨b, s⟩ := p
    rw [numeric_split hs] at h
    refine ⟨b, s, rfl, ?_⟩
    have hb := signed_back b
    generalize (signed b).1 = neg at h hb
    generalize (signed b).2 = ds at h hb
    unfold shapeOf at h
    split at h
    · rename_i x hf
      split at h
      · rename_i ok
        cases h
        obtain ⟨a, d⟩ := Bool.and_eq_true_iff.mp ok
        exact .int (by rw [hf]; rfl) (by simpa using a) d hb
      · cases h
    · split at h
      · rename_i fl
        dsimp only at h
        split at h
        · rename_i after hd
          have dot : '.' ∈ ds := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self)
          have dotb : '.' ∈ b := by rw [hb]; split <;> simp [dot]
          split at h
          · split at h
            · cases h
              exact .float fl dotb
            · cases h
          · cases h
        · cases h
      · split at h
        · rename_i c cs e
          split at h
          · rename_i ok
            cases h
            exact .generic (one := false) e (Bool.and_eq_true_iff.mp ok).1 rfl
          · cases h
        · rename_i c cs e
          split at h
          · rename_i ok
            cases h
            exact .generic (one := true) e (Bool.and_eq_true_iff.mp ok).1 rfl
          · cases h
        · cases h

theorem char_parts {text : String} {shape : LiteralShape} (h : charShape text = some shape) :
    ∃ b s item, splitSuffix text.toList = some (b, s) ∧ shape = .char item s ∧ (s = "u8" ∨ s = "u32") := by
  unfold charShape at h
  split at h
  · rename_i rest ht
    dsimp only at h
    split at h
    · rename_i suf item ha _
      split at h
      · rename_i ok
        cases h
        have ok : charsText suf = "u8" ∨ charsText suf = "u32" := by simpa using ok
        have parts : ∃ pre, rest = pre ++ '_' :: suf :=
          ⟨_, (by rw [← ha]; exact (List.take_append_drop _ _).symm)⟩
        obtain ⟨pre, hp⟩ := parts
        have no : '_' ∉ (charsText suf).toList := by
          rcases ok with e | e <;> rw [e] <;> decide +kernel
        refine ⟨'\'' :: pre, charsText suf, item, ?_, rfl, ok⟩
        rw [ht, hp, ← List.cons_append]
        have := split_join ('\'' :: pre) no
        rwa [charsText_chars] at this
      · cases h
    · cases h
  · cases h

/-! ## A literal of a body -/

/-- The parts of a literal are a literal of the view. -/
theorem literal_ok {t : Tok} (h : satisfies t .literal = true) :
    L3.SourceRecord.literal (literalParts t).1 (literalParts t).2 = true := by
  have some' : (literalShape? t).isSome = true := h
  obtain ⟨shape, hs⟩ := Option.isSome_iff_exists.mp some'
  unfold literalShape? at hs
  unfold literalParts
  cases sh : t.shape with
  | num =>
    rw [sh] at hs
    change numericShape t.text = some shape at hs
    obtain ⟨b, s, split', num⟩ := numeral_of hs
    dsimp only
    rw [split']
    dsimp only
    cases num with
    | int hi =>
      have p := (int_suffix hi).2
      have hp : (primTy s).isSome = true := by
        cases e : primTy s with
        | none => rw [e] at p; cases p
        | some _ => rfl
      rw [ite_eq_left hp]
      simp only [L3.SourceRecord.literal, p, spelled_back split', hs, Option.isSome_some, Bool.true_or, Bool.and_self]
    | float hf =>
      have p := float_suffix hf
      have hp : (primTy s).isSome = true := by
        cases e : primTy s with
        | none => rw [e] at p; cases p
        | some _ => rfl
      rw [ite_eq_left hp]
      simp only [L3.SourceRecord.literal, p, spelled_back split', hs, Option.isSome_some, Bool.true_or, Bool.and_self]
    | generic e up _ =>
      rw [upper_suffix e up]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, L3.SourceRecord.literal, Modules.Path.single?,
        Option.any_some, spelled_back split', hs]
  | chr =>
    rw [sh] at hs
    change charShape t.text = some shape at hs
    obtain ⟨b, s, item, split', rfl, two⟩ := char_parts hs
    dsimp only
    rw [split']
    dsimp only
    have p : (primTy s).any (fun t => t.isInteger || t.isFloat) = true := by
      rcases two with rfl | rfl <;> decide +kernel
    have hp : (primTy s).isSome = true := by
      rcases two with rfl | rfl <;> decide +kernel
    rw [ite_eq_left hp]
    simp only [L3.SourceRecord.literal, p, spelled_back split', hs, Option.isSome_some, Bool.or_true, Bool.and_self]
  | lower =>
    rw [sh] at hs
    dsimp only at hs ⊢
    split at hs
    · rename_i e
      exact e
    · cases hs
  | _ => rw [sh] at hs; cases hs

/-- A suffix writes no path that is not one name. -/
theorem literal_covers {f : FileId} {r : RecordView} {text : String} {w : TyW}
    (h : L3.SourceRecord.literal text w = true) : tokensCovered f r w = true := by
  unfold L3.SourceRecord.literal at h
  split at h
  · rfl
  · rfl
  · rename_i q
    unfold tokensCovered
    rw [List.all_cons, List.all_nil, Bool.and_true]
    refine (role_type f r q).trans (covered_single ?_)
    cases e : q.single? with
    | none => rw [e] at h; cases h
    | some _ => rfl
  · cases h

/-! ## Numbers written from their values -/

theorem digit_not {c : Char} (h : c.isDigit = true) : c ≠ '-' ∧ c ≠ '.' := by
  constructor <;> (rintro rfl; revert h; decide)

theorem int_shape {s : String} (hs : (intSuffixes.find? (·.1 == s)).isSome = true) {ds : List Char} (ne : ds ≠ [])
    (all : ds.all Char.isDigit = true) {text : String} (neg : Bool)
    (ht : text.toList = (if neg then '-' :: ds else ds) ++ '_' :: s.toList) : (numericShape text).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  have ok : (!ds.isEmpty && ds.all Char.isDigit) = true := by simp [ne, all]
  have sig : signed (if neg then '-' :: ds else ds) = (neg, ds) := by
    cases neg with
    | true => rfl
    | false =>
      cases ds with
      | nil => exact absurd rfl ne
      | cons c cs => exact signed_digit (digit_not (List.all_eq_true.mp all c (by simp))).1
  rw [numeric_split (by rw [ht]; exact split_join _ (int_suffix hs).1), sig]
  unfold shapeOf
  rw [hx]
  dsimp only
  rw [ite_eq_left ok]
  rfl

theorem nat_chars (n : Nat) : (toString n).toList ≠ [] ∧ (toString n).toList.all Char.isDigit = true := by
  constructor
  · intro e
    exact Nat.repr_ne_empty (n := n) (String.toList_inj.mp e)
  · exact List.all_eq_true.mpr (L3.digits_toList n)

theorem int_spelled (i : Int) {s : String} (hs : (intSuffixes.find? (·.1 == s)).isSome = true) :
    (numericShape s!"{i}_{s}").isSome = true := by
  cases i with
  | ofNat n =>
    refine int_shape hs (nat_chars n).1 (nat_chars n).2 false ?_
    rw [joined_int]
    rfl
  | negSucc n =>
    refine int_shape hs (nat_chars (n + 1)).1 (nat_chars (n + 1)).2 true ?_
    rw [joined_int]
    have : toString (Int.negSucc n) = "-" ++ toString (n + 1) := rfl
    rw [this, String.toList_append, show "-".toList = ['-'] by decide +kernel]
    rfl

theorem body_float {b : List Char} (dot : '.' ∈ b) : bodyInt b = none := by
  have no : ∀ {ds : List Char}, '.' ∈ ds → (ds.isEmpty || !ds.all Char.isDigit) = true := by
    intro ds h
    have : ds.all Char.isDigit = false := by
      cases e : ds.all Char.isDigit with
      | false => rfl
      | true => exact absurd rfl (digit_not (List.all_eq_true.mp e _ h)).2
    rw [this]
    simp
  unfold bodyInt
  split
  · rename_i ds
    have : '.' ∈ ds := by simpa using dot
    rw [ite_eq_left (no this)]
  · rw [ite_eq_left (no dot)]

/-! ## Const values [CONST-2] -/

/-- A stream that is one value, whatever follows it. -/
def OneValue (ts : List CVTok) : Prop :=
  ∀ m rest, L3.SourceRecord.values (m + 1) (ts ++ rest) = L3.SourceRecord.values m rest

theorem values_flatten : ∀ {xs : List (List CVTok)}, (∀ x ∈ xs, OneValue x) → ∀ m rest,
    L3.SourceRecord.values (m + xs.length) (xs.flatten ++ rest) = L3.SourceRecord.values m rest
  | [], _, m, rest => by simp
  | x :: xs, h, m, rest => by
    have e : m + (x :: xs).length = (m + xs.length) + 1 := by simp; omega
    rw [e, List.flatten_cons, List.append_assoc, h x (by simp)]
    exact values_flatten (fun y hy => h y (by simp [hy])) m rest

theorem one_value {ts : List CVTok} (h : OneValue ts) : L3.SourceRecord.values 1 ts = true := by
  have := h 0 []
  rw [List.append_nil] at this
  rw [this]
  simp [L3.SourceRecord.values]

theorem literal_value {t : Tok} (h : satisfies t .literal = true) : ∃ v, literalValue t = some v ∧ OneValue [v] ∧
    ∀ q xs y fs, v ≠ .construct q xs y fs := by
  have some' : (literalShape? t).isSome = true := h
  obtain ⟨shape, hs⟩ := Option.isSome_iff_exists.mp some'
  have num : ∀ {i s}, (numericShape s!"{i}_{s}").isSome = true → OneValue [CVTok.num i s] := by
    intro i s ok m rest
    rw [List.cons_append, L3.SourceRecord.values]
    simp only [ok, Bool.true_and, List.nil_append]
  unfold literalValue
  rw [hs]
  unfold literalShape? at hs
  cases sh : t.shape with
  | num =>
    rw [sh] at hs
    change numericShape t.text = some shape at hs
    obtain ⟨b, s, split', numeral⟩ := numeral_of hs
    cases numeral with
    | @int neg ds hi ne all hb =>
      dsimp only
      rw [split']
      have : ∃ i, bodyInt b = some i := by
        have ok : (ds.isEmpty || !ds.all Char.isDigit) = false := by simp [ne, all]
        rw [hb]
        cases neg with
        | true => exact ⟨-(Int.ofNat (decimalOf ds)), by simp only [↓reduceIte, bodyInt, ok, Bool.false_eq_true]⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          unfold bodyInt
          split
          · rename_i r
            exact absurd rfl (digit_not (List.all_eq_true.mp all '-' (by simp))).1
          · rw [ite_eq_right (by rw [ok]; exact Bool.false_ne_true)]
            exact ⟨_, rfl⟩
      obtain ⟨i, hi'⟩ := this
      refine ⟨.num i s, by simp [hi'], num (int_spelled i hi), by simp⟩
    | @float neg w r e hf dot =>
      dsimp only
      rw [split']
      refine ⟨.float (charsText b) s, by simp [body_float dot], ?_, by simp⟩
      intro m rest
      rw [List.cons_append, L3.SourceRecord.values]
      simp only [spelled_back split', hs, List.nil_append]
    | @generic one c cs e up hb =>
      dsimp only
      rw [split']
      have back := spelled_back split'
      cases one with
      | true =>
        have hb : b = ['1'] := hb
        subst hb
        refine ⟨.num 1 s, by simp [show bodyInt ['1'] = some 1 by decide +kernel], num ?_, by simp⟩
        have : s!"{(1 : Int)}_{s}" = t.text := by
          rw [← back]
          apply String.toList_inj.mp
          rw [joined_int, joined, charsText_chars, show (toString (1 : Int)).toList = ['1'] by decide +kernel]
        rw [this, hs]
        rfl
      | false =>
        have hb : b = ['0'] := hb
        subst hb
        refine ⟨.num 0 s, by simp [show bodyInt ['0'] = some 0 by decide +kernel], num ?_, by simp⟩
        have : s!"{(0 : Int)}_{s}" = t.text := by
          rw [← back]
          apply String.toList_inj.mp
          rw [joined_int, joined, charsText_chars, show (toString (0 : Int)).toList = ['0'] by decide +kernel]
        rw [this, hs]
        rfl
  | chr =>
    rw [sh] at hs
    change charShape t.text = some shape at hs
    obtain ⟨b, s, item, _, rfl, two⟩ := char_parts hs
    refine ⟨_, rfl, num (int_spelled _ ?_), by simp⟩
    rcases two with rfl | rfl <;> decide +kernel
  | lower =>
    rw [sh] at hs
    dsimp only at hs
    split at hs
    · cases hs
      refine ⟨_, rfl, ?_, by simp⟩
      intro m rest
      rw [List.cons_append, L3.SourceRecord.values, List.nil_append]
    · cases hs
  | _ => rw [sh] at hs; cases hs

theorem string_text {t : Tok} (h : satisfies t .string = true) : literalValue t = none ∧ ∃ s, stringText t = some s := by
  simp only [satisfies, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨items, hi⟩ := Option.isSome_iff_exists.mp h.2
  constructor
  · unfold literalValue literalShape?
    rw [h.1]
  · exact ⟨_, by unfold stringText; rw [hi]; rfl⟩

end Kernel.ReadRecords
