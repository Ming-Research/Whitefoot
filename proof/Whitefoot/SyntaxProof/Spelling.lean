import Whitefoot.SyntaxProof.Shared

/-!
# Literal spellings and construct forms

The raw characters of a number can be read back from its shape. For integers
we recover the sign and digits from the value. For floats and quoted items
legality already compares with a single spelling determined by the value.

The match and construct proofs use only their local selection conditions.
The atom proof takes `GrammarUnambiguous` as its sole premise. An atom and
a call or truth application on the same tokens would give different trees
of one expression.
-/

namespace Kernel

theorem textItemSpellingUnique : TextItemSpellingUnique := by
  intro q a b ha hb hv
  simp only [TextItem.legal, Bool.and_eq_true, beq_iff_eq] at ha hb
  exact ha.2.trans ((congrArg (canonicalItem q) hv).trans hb.2.symm)

namespace Spelling

/-! ## Reading a numeric shape back -/

private theorem charsText_list (xs : List Char) : (charsText xs).toList = xs := by
  have aux (cs : List Char) (s : String) : (cs.foldl String.push s).toList = s.toList ++ cs := by
    induction cs generalizing s with
    | nil => simp
    | cons c cs ih => simp [ih, String.toList_push]
  simpa [charsText] using aux xs ""

private theorem span_eq (p : Char → Bool) (cs : List Char) :
    cs.takeWhile p ++ cs.drop (cs.takeWhile p).length = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : p c = true <;> simp [h, ih]

private theorem last_separator (rev : List Char)
    (h : (rev.takeWhile (· != '_')).length ≠ rev.length) :
    rev = rev.takeWhile (· != '_') ++ '_' :: rev.drop ((rev.takeWhile (· != '_')).length + 1) := by
  induction rev with
  | nil => exact False.elim (h rfl)
  | cons c cs ih =>
    by_cases hc : c = '_'
    · subst c
      simp
    · simp [hc] at h
      simpa [hc] using congrArg (List.cons c) (ih h)

private theorem suffix_eq {cs body : List Char} {suf : String}
    (h : splitSuffix cs = some (body, suf)) : cs = body ++ '_' :: suf.toList := by
  simp only [splitSuffix] at h
  split at h
  · contradiction
  · rename_i hlen
    have rev := last_separator cs.reverse (by simpa using hlen)
    cases h
    simpa [charsText_list, List.reverse_append] using congrArg List.reverse rev

private def sign (neg : Bool) : List Char := if neg then ['-'] else []

private def exponent : Option (Bool × List Char) → List Char
  | none => []
  | some (neg, ds) => 'e' :: (if neg then '-' :: ds else ds)

private def floatBody (neg : Bool) (whole frac : List Char)
    (exp : Option (Bool × List Char)) : List Char :=
  sign neg ++ whole ++ '.' :: frac ++ exponent exp

/-- Exact reconstruction for both cases that can have a numeric denotation. -/
private def recovers (cs : List Char) : Option LiteralShape → Prop
  | some (.int neg ds suf) =>
    cs = sign neg ++ ds ++ '_' :: suf.toList ∧ ds ≠ [] ∧ ds.all Char.isDigit = true
  | some (.float neg whole frac exp suf) =>
    cs = floatBody neg whole frac exp ++ '_' :: suf.toList
  | _ => True

private theorem numeric_recovers (a : String) : recovers a.toList (numericShape a) := by
  unfold numericShape
  split
  · exact True.intro
  · rename_i body suf hs
    have orig := suffix_eq hs
    let signed := match body with
      | '-' :: rest => (true, rest)
      | _ => (false, body)
    have hb : body = sign signed.1 ++ signed.2 := by
      dsimp only [signed]
      split <;> rfl
    rw [hb] at orig
    simp only
    split
    · change recovers a.toList (if !signed.2.isEmpty && signed.2.all Char.isDigit then
          some (.int signed.1 signed.2 suf) else none)
      split
      · rename_i hd
        exact ⟨orig, by simpa using (Bool.and_eq_true_iff.mp hd).1, (Bool.and_eq_true_iff.mp hd).2⟩
      · exact True.intro
    · split
      · let whole := signed.2.takeWhile (· != '.')
        have hw : whole ++ signed.2.drop whole.length = signed.2 := span_eq _ _
        split
        · rename_i afterDot hd
          change signed.2.drop whole.length = '.' :: afterDot at hd
          rw [hd] at hw
          let frac := afterDot.takeWhile Char.isDigit
          have hf : frac ++ afterDot.drop frac.length = afterDot := span_eq _ _
          rw [← hw, ← hf] at orig
          -- An absent exponent consumes nothing. A present one retains its sign and digits.
          split
          · rename_i e hexp
            have tail : afterDot.drop frac.length = exponent e := by
              split at hexp <;> try split at hexp
              all_goals first | contradiction | (cases hexp; first | assumption | rfl)
            change recovers a.toList (if noLeadingZero whole && !frac.isEmpty then
                some (.float signed.1 whole frac e suf) else none)
            split
            · rw [tail] at orig
              simpa only [recovers, floatBody, List.append_assoc, List.cons_append] using orig
            · exact True.intro
          · exact True.intro
        · exact True.intro
      · split <;> first | exact True.intro | (split <;> exact True.intro)

/-! ## Decimal integers -/

private def step (n : Nat) (c : Char) : Nat := n * 10 + (c.toNat - '0'.toNat)

private def decimal (xs : List Char) : Nat := xs.foldl step 0

/-- A nonempty sequence of digits starting with a nonzero digit stays positive. -/
private theorem zero_head {xs : List Char} (hd : xs.all Char.isDigit = true)
    (hz : decimal xs = 0) (hn : xs ≠ []) : xs.head? = some '0' := by
  have lower (ys : List Char) (n : Nat) : n ≤ ys.foldl step n := by
    induction ys generalizing n with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      exact Nat.le_trans (show n ≤ step n y by unfold step; omega) (ih _)
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.all_cons] at hd
    have hx := Char.isDigit_iff_toNat.mp (Bool.and_eq_true_iff.mp hd).1
    have h := lower xs (step 0 x)
    change (xs.foldl step (step 0 x)) = 0 at hz
    rw [hz] at h
    unfold step at h
    have : x = '0' := Char.toNat_inj.mp (by omega)
    simp [this]

/-- Removing the final digit never leaves a leading zero, even for the single zero. -/
private theorem prefix_nonzero {xs : List Char} {c : Char}
    (h : xs ++ [c] = ['0'] ∨ (xs ++ [c]).head? ≠ some '0') : xs.head? ≠ some '0' := by
  cases xs with
  | nil => simp
  | cons x xs => simpa using h

private theorem decimal_snoc (xs : List Char) (c : Char) :
    decimal (xs ++ [c]) = decimal xs * 10 + (c.toNat - '0'.toNat) := by
  simp [decimal, step]

/-- Read the digits from the units end. Equal values force equal last digits
and equal quotients. The prefixes are either both empty or both nonempty,
since a nonempty prefix has positive value. -/
private theorem decimal_rev (xs ys : List Char)
    (dx : xs.all Char.isDigit = true) (dy : ys.all Char.isDigit = true)
    (zx : xs.reverse = ['0'] ∨ xs.reverse.head? ≠ some '0')
    (zy : ys.reverse = ['0'] ∨ ys.reverse.head? ≠ some '0')
    (empty : xs = [] ↔ ys = [])
    (eq : decimal xs.reverse = decimal ys.reverse) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (empty.mp rfl).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact empty.mpr rfl
    | cons y ys =>
      simp only [List.all_cons, Bool.and_eq_true] at dx dy
      rw [List.reverse_cons] at zx zy
      rw [List.reverse_cons, List.reverse_cons, decimal_snoc, decimal_snoc] at eq
      have hx := Char.isDigit_iff_toNat.mp dx.1
      have hy := Char.isDigit_iff_toNat.mp dy.1
      have nine : '9'.toNat = '0'.toNat + 9 := by decide
      have last : x = y := Char.toNat_inj.mp (by omega)
      have pref : decimal xs.reverse = decimal ys.reverse := by omega
      have nx := prefix_nonzero zx
      have ny := prefix_nonzero zy
      have same : xs = [] ↔ ys = [] := by
        constructor
        · rintro rfl
          apply Classical.byContradiction
          intro hn
          exact ny (zero_head (by simpa using dy.2) pref.symm (by simpa using hn))
        · rintro rfl
          apply Classical.byContradiction
          intro hn
          exact nx (zero_head (by simpa using dx.2) pref (by simpa using hn))
      rw [last, ih ys dx.2 dy.2 (.inr nx) (.inr ny) same pref]

private theorem integer_data {a : String} {s : LiteralShape} {suf : String} {v : Int}
    (shape : numericShape a = some s) (legal : s.legal = true)
    (value : intValue? s = some (suf, v)) :
    ∃ ds : List Char, a.toList = sign (decide (v < 0)) ++ ds ++ '_' :: suf.toList ∧
      ds ≠ [] ∧ ds.all Char.isDigit = true ∧ (ds = ['0'] ∨ ds.head? ≠ some '0') ∧
      decimal ds = v.natAbs := by
  cases s with
  | int neg ds suffix =>
    have raw := numeric_recovers a
    rw [shape] at raw
    obtain ⟨orig, ne, digits⟩ := raw
    change some (suffix, if neg then -(decimal ds : Int) else (decimal ds : Int)) = some (suf, v) at value
    cases value
    simp only [LiteralShape.legal] at legal
    split at legal
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at legal
      have minus : ¬(neg = true ∧ decimal ds = 0) := by
        have h : (!(neg && decimal ds == 0)) = true := legal.1.1.2
        rintro ⟨rfl, hz⟩
        simp [hz] at h
      refine ⟨ds, ?_, ne, digits, legal.1.1.1, ?_⟩
      · have hs : decide ((if neg then -(decimal ds : Int) else (decimal ds : Int)) < 0) = neg := by
          cases neg with
          | false => simp
          | true =>
            have nz : decimal ds ≠ 0 := fun h => minus ⟨rfl, h⟩
            simp [Nat.pos_of_ne_zero nz]
        rw [hs]
        exact orig
      · split <;> omega
    · contradiction
  | _ => simp [intValue?] at value

end Spelling

open Spelling

theorem integerSpellingUnique : IntegerSpellingUnique := by
  intro a b sa sb ha hb la lb someA eq
  cases hv : intValue? sa with
  | none => simp [hv] at someA
  | some pair =>
    obtain ⟨suf, v⟩ := pair
    obtain ⟨xs, ra, na, da, za, va⟩ := integer_data ha la hv
    obtain ⟨ys, rb, nb, db, zb, vb⟩ := integer_data hb lb (eq.symm.trans hv)
    have digits : xs.reverse = ys.reverse := decimal_rev _ _
      (by simpa using da) (by simpa using db) (by simpa using za) (by simpa using zb)
      (by simp [na, nb]) (by simpa using va.trans vb.symm)
    apply String.toList_injective
    rw [ra, rb, List.reverse_inj.mp digits]

namespace Spelling

/-! ## Finite floats -/

/-- The outer sign is present even for zero, whose denotation carries no bits. -/
private theorem float_key {neg signBit : Bool} {whole frac : List Char}
    {exp : Option (Bool × List Char)} {suffix suf : String} {bits : Option FloatBits}
    (h : floatDenotes (.float neg whole frac exp suffix) = some (suf, signBit, bits)) :
    suffix = suf ∧ neg = signBit := by
  simp only [floatDenotes] at h
  split at h
  · contradiction
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact ⟨rfl, rfl⟩

private def floatText (f : FloatFmt) (suf : String) (neg : Bool) (bits : Option FloatBits) : List Char :=
  let body := match bits with
    | none => if neg then ['-', '0', '.', '0'] else ['0', '.', '0']
    | some b => canonicalFloat f b
  body ++ '_' :: suf.toList

private theorem float_data {a : String} {s : LiteralShape} {suf : String}
    {signBit : Bool} {bits : Option FloatBits}
    (shape : numericShape a = some s) (legal : s.legal = true)
    (value : floatDenotes s = some (suf, signBit, bits)) :
    ∃ f, floatFormat? suf = some f ∧ a.toList = floatText f suf signBit bits := by
  cases s with
  | float neg whole frac exp suffix =>
    obtain ⟨rfl, rfl⟩ := float_key value
    have raw := numeric_recovers a
    rw [shape] at raw
    change a.toList = floatBody neg whole frac exp ++ '_' :: suffix.toList at raw
    rw [raw]
    cases fmt : floatFormat? suffix with
    | none => simp only [LiteralShape.legal, fmt, value, Bool.false_eq_true] at legal
    | some f =>
      refine ⟨f, rfl, ?_⟩
      cases bits <;>
        simp only [LiteralShape.legal, fmt, value, beq_iff_eq] at legal <;>
        simp only [floatText] <;>
        exact congrArg (fun xs : List Char => xs ++ '_' :: suffix.toList) legal
  | _ => simp [floatDenotes] at value

end Spelling

theorem floatSpellingUnique : FloatSpellingUnique := by
  intro a b sa sb ha hb la lb someA eq
  cases hv : floatDenotes sa with
  | none => simp [hv] at someA
  | some key =>
    obtain ⟨suf, neg, bits⟩ := key
    obtain ⟨f, fa, ra⟩ := float_data ha la hv
    obtain ⟨g, fb, rb⟩ := float_data hb lb (eq.symm.trans hv)
    have fg := Option.some.inj (fa.symm.trans fb)
    rw [fg] at ra
    exact String.toList_injective (ra.trans rb.symm)

namespace Spelling

/-! ## Integer matches -/

/-- In the cons equation, losing no length requires both the filter of
the head and the recursive removal of duplicates to lose no length. -/
private theorem erase_bound (n : Nat) (xs : List Int) (h : xs.length ≤ n) :
    xs.eraseDups.length ≤ xs.length ∧ (xs.eraseDups.length = xs.length → xs.Nodup) := by
  induction n generalizing xs with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
    simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      let keep := fun y : Int => !(y == x)
      have len := List.length_filter_le keep xs
      have ⟨bound, nodup⟩ := ih (xs.filter keep) (Nat.le_trans len (Nat.le_of_succ_le_succ h))
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      refine ⟨Nat.succ_le_succ (Nat.le_trans bound len), fun eq => ?_⟩
      have same : (xs.filter keep).eraseDups.length = xs.length := Nat.succ.inj eq
      rw [same] at bound
      have all := List.length_filter_eq_length_iff.mp (Nat.le_antisymm len bound)
      have unchanged := List.filter_eq_self.mpr all
      rw [unchanged] at same nodup
      refine List.nodup_cons.mpr ⟨?_, nodup same⟩
      intro hx
      have := all x hx
      simp [keep] at this

private theorem arms_nodup (arms : List (Option Int))
    (values : (arms.filterMap id).Nodup) (elses : (arms.filter (·.isNone)).length ≤ 1) :
    arms.Nodup := by
  induction arms with
  | nil => exact List.nodup_nil
  | cons arm arms ih =>
    rw [List.nodup_cons]
    cases arm with
    | none =>
      have noElse : arms.filter (·.isNone) = [] := by simpa using elses
      refine ⟨fun hm => ?_, ih (by simpa using values) (by simp [noElse])⟩
      have mem : none ∈ arms.filter (·.isNone) := List.mem_filter.mpr ⟨hm, rfl⟩
      simp [noElse] at mem
    | some x =>
      have hv : x ∉ arms.filterMap id ∧ (arms.filterMap id).Nodup := by simpa [List.nodup_cons] using values
      exact ⟨fun hm => hv.1 (List.mem_filterMap.mpr ⟨some x, hm, rfl⟩),
        ih hv.2 (by simpa using elses)⟩

private theorem same_index {arms : List (Option Int)} {i j : Nat} {x : Option Int}
    (nd : arms.Nodup) (hi : arms[i]? = some x) (hj : arms[j]? = some x) : i = j := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
  exact (List.Nodup.getElem?_inj lt nd).mp (hi.trans hj.symm)

end Spelling

theorem integerMatchSelectsOne : IntegerMatchSelectsOne := by
  intro arms admitted v
  simp only [admittedArmSet, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admitted
  have nd := arms_nodup arms ((erase_bound _ _ (Nat.le_refl _)).2 admitted.1.1.2) admitted.1.2
  constructor
  · intro i j hi hj
    rcases hi with hi | ⟨hi, ni⟩ <;> rcases hj with hj | ⟨hj, nj⟩
    · exact same_index nd hi hj
    · exact False.elim (nj (List.mem_of_getElem? hi))
    · exact False.elim (ni (List.mem_of_getElem? hj))
    · exact same_index nd hi hj
  · intro covered
    by_cases hit : some v ∈ arms
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hit
      exact ⟨i, .inl hi⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (covered.resolve_right hit)
      exact ⟨i, .inr ⟨hi, hit⟩⟩

namespace Spelling

/-! ## Construct forms -/

/-- Keep the selectors in table order, including any repetitions. -/
private def selectors (form alt : String) : List Selects :=
  (constructTable.filter (fun r => r.form == form && r.alt == alt)).map (·.selects)

private theorem rows_length {n : Tree} {form alt : String} (c : CalleeClass)
    (h : formOf n = some (form, alt)) :
    (rowsOf c n).length = ((selectors form alt).filter (fun s => s.holds c n)).length := by
  simp only [rowsOf, h, selectors, List.filter_map, List.length_map, List.filter_filter,
    Function.comp_def, Bool.and_comm]

/-- The possible lists for one form. Only the call selectors depend on
facts established while classifying the node itself. -/
private inductive Choices (n : Tree) : List Selects → Prop
  | plain : Choices n [.always]
  | update : Choices n [.inPlaceUpdate false, .inPlaceUpdate true]
  | subscript : Choices n [.rangeTail false, .rangeTail true]
  | marked (m : String) : hasLeaf n.kids m = true → Choices n [.marker m]
  | call : hasLeaf n.kids "musttail" = false → hasLeaf n.kids "spawn" = false →
      Choices n [.callee .function, .callee .operation, .callee .construction, .callee .exchange]

private theorem Choices.one {n : Tree} {ss : List Selects} (c : CalleeClass)
    (h : Choices n ss) : (ss.filter (fun s => s.holds c n)).length = 1 := by
  cases h with
  | plain => rfl
  | update =>
    cases h : isInPlaceUpdate n.kids <;> simp [Selects.holds, h]
  | subscript =>
    cases h : hasNode n.kids "range_tail" <;> simp [Selects.holds, h]
  | marked m hm => simp [Selects.holds, hm]
  | call hm hs => cases c <;> simp [Selects.holds, hm, hs]

/-- For the default branch of `formOf`, check each name against the actual
table. The four names handled by the preceding branches use alternatives. -/
private theorem table_names :
    (constructTable.all fun r =>
      r.form == "let_stmt" || r.form == "atom" || r.form == "psuffix" || r.form == "call" ||
      selectors r.form "" == [.always] ||
      selectors r.form "" == [.inPlaceUpdate false, .inPlaceUpdate true]) = true := by
  decide +kernel

private theorem default_choices (n : Tree) (p : String) (present : constructTable.any (·.form == p) = true)
    (hl : p ≠ "let_stmt") (ha : p ≠ "atom") (hp : p ≠ "psuffix") (hc : p ≠ "call") :
    Choices n (selectors p "") := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp present
  have check := List.all_eq_true.mp table_names r hr
  rw [beq_iff_eq.mp he] at check
  simp [hl, ha, hp, hc] at check
  rcases check with h | h
  · rw [h]
    exact .plain
  · rw [h]
    exact .update

private theorem form_choices {n : Tree} {form alt : String}
    (h : formOf n = some (form, alt)) : Choices n (selectors form alt) := by
  cases n with
  | leaf => contradiction
  | node p kids =>
    simp only [formOf] at h
    split at h
    · repeat' split at h
      all_goals cases h <;> exact .plain
    · split at h <;> cases h <;> exact .plain
    · repeat' split at h
      all_goals cases h <;> first | exact .plain | exact .subscript
    · split at h
      · rename_i hm
        cases h
        exact .marked "musttail" hm
      · rename_i hm
        split at h
        · rename_i hs
          cases h
          exact .marked "spawn" hs
        · rename_i hs
          cases h
          exact .call (by simpa [Tree.kids] using hm) (by simpa [Tree.kids] using hs)
    · split at h
      · rename_i present
        cases h
        apply default_choices _ _ present <;> assumption
      · contradiction

end Spelling

theorem constructTableTotal : ConstructTableTotal := by
  intro _ _ _ _ callee _ n _ form
  cases h : formOf n with
  | none => simp [h] at form
  | some key =>
    obtain ⟨p, alt⟩ := key
    exact (rows_length callee h).trans ((form_choices h).one callee)

namespace Spelling

/-! ## Atom-only operands -/

private def exprRhs : Ebnf :=
  .alt [.seq [.ref "atom", .opt (.ref "infix_tail")], .ref "call", .ref "truth_apply"]

private theorem expr_rule : production? "expr" = some ⟨"expr", "GRAM-5", exprRhs⟩ := by
  rfl

private theorem ref_tree {ts : List Tok} {name : String} (h : Derives (.ref name) ts) :
    ∃ kids, Shapes (.ref name) [.node name kids] ∧ Tree.tokensList [.node name kids] = ts := by
  obtain ⟨_, shaped, eq⟩ := derives_iff_shapes.mp h
  cases shaped with
  | ref hp hk => exact ⟨_, .ref hp hk, eq⟩

private theorem excludes (unambiguous : GrammarUnambiguous) {ts : List Tok}
    (formed : ∀ t ∈ ts, t.shaped = true) (atom : Derives (.ref "atom") ts)
    (name : String) (other : name = "call" ∨ name = "truth_apply") :
    ¬ Derives (.ref name) ts := by
  intro derived
  obtain ⟨ka, ha, ea⟩ := ref_tree atom
  obtain ⟨kb, hb, eb⟩ := ref_tree derived
  have left : Shapes exprRhs [.node "atom" ka] :=
    .alt (x := .seq [.ref "atom", .opt (.ref "infix_tail")]) (by simp)
      (.seqCons (a := [.node "atom" ka]) (b := []) ha
        (.seqCons (a := []) (b := []) .optNone .seqNil))
  have right : Shapes exprRhs [.node name kb] := by
    refine Shapes.alt (x := .ref name) ?_ hb
    rcases other with rfl | rfl <;> simp
  have same := unambiguous "expr" _ _ (.ref expr_rule left) (.ref expr_rule right)
    (by change ∀ t ∈ Tree.tokensList [.node "atom" ka], t.shaped = true; rw [ea]; exact formed)
    (ea.trans eb.symm)
  rcases other with rfl | rfl <;> simp at same

end Spelling

/-- The two competing expressions would have the same tokens and different children. -/
theorem atomOnlyPositionsDeriveNoCall_of_grammarUnambiguous
    (h : GrammarUnambiguous) : AtomOnlyPositionsDeriveNoCall := by
  constructor
  · decide +kernel
  · intro ts formed atom
    exact ⟨excludes h formed atom "call" (.inl rfl),
      excludes h formed atom "truth_apply" (.inr rfl)⟩

end Kernel
