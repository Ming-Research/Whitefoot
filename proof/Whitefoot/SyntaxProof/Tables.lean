import Lean
import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.TablesModel
import Whitefoot.SyntaxProof.TablesPacked
import Whitefoot.SyntaxProof.TablesAux
import Whitefoot.SyntaxProof.TablesFirstAuxCheck
import Whitefoot.SyntaxProof.TablesFollowAuxCheck
import Whitefoot.SyntaxProof.TablesFirstCheck
import Whitefoot.SyntaxProof.TablesFollowCheck
import Whitefoot.SyntaxProof.TablesArmsCheck

/-!
# The proof that the grammar is strong LL(2)

Under `GrammarDataLiteral`, the checks apply to the model's lowered
grammar. Each packed set represents exactly the strings of its decoded set.
Thus the model iterates below the decoded tables, and any conflict of its
own rows would have been a conflict of the checked rows.
-/

set_option Elab.async false

namespace Kernel.TablesProof

run_cmd do Lean.logInfo m!"Tables start {← IO.monoMsNow}"

-- The transport proofs use the equations in GrammarDataLiteral. Keep the
-- grammar, the packed numbers and the two iterations opaque here.
attribute [local irreducible] grammarTerms ntNames startNames bnf first2? follow2?
  rulesNats namesLit startsLit firstNats followNats overlapLit extraNats

/-! ## Reading packed sets as the model's sets -/

theorem width_pos : 0 < nLa := Nat.lt_of_le_of_lt (Nat.zero_le _) eofIndex_lt

run_cmd do Lean.logInfo m!"Tables width_pos {← IO.monoMsNow}"

theorem old_last_symbol : nLa - 1 = eofIndex := by
  unfold nLa eofIndex
  exact Nat.add_sub_cancel _ _

run_cmd do Lean.logInfo m!"Tables old_last_symbol {← IO.monoMsNow}"

theorem last_symbol : nLa - 1 = eofIndex := by
  rw [width_eq]
  exact Nat.add_sub_cancel grammarTerms.length 1

run_cmd do Lean.logInfo m!"Tables last_symbol {← IO.monoMsNow}"

/-- A row occupies exactly `nLa` bits. A column at or above the width
must be excluded even if the corresponding bit in the next row is set. -/
structure Represents (p : PSet) (f : F2) : Prop where
  wf : PWF nLa p
  eps : f.eps = p.eps
  one : f.one = p.one
  two : ∀ i j, T2 f i j = (decide (j < nLa) && p.two.testBit (nLa * i + j))

run_cmd do Lean.logInfo m!"Tables Represents {← IO.monoMsNow}"

variable {p q : PSet} {f g : F2}

theorem Represents.le (hf : Represents p f) (hg : Represents q g) (h : subP p q = true) : f.le g := by
  obtain ⟨he, ho, ht⟩ := subP_sound h
  apply le_of
  · rw [hf.eps, hg.eps]
    exact he
  · rw [hf.one, hg.one]
    exact ho
  · intro i j
    rw [hf.two, hg.two, Bool.and_eq_true, Bool.and_eq_true]
    exact fun h => ⟨h.1, ht _ h.2⟩

run_cmd do Lean.logInfo m!"Tables Represents.le {← IO.monoMsNow}"

theorem Represents.firsts (hf : Represents p f) (i : Nat) :
    f.firsts.testBit i = (p.one.testBit i || p.heads.testBit i) := by
  have hr : f.two.getD i 0 ≠ 0 ↔ p.heads.testBit i = true := by
    rw [ne_zero_iff_testBit, hf.wf.heads]
    change (∃ j, T2 f i j = true) ↔ _
    simp only [hf.two, Bool.and_eq_true, decide_eq_true_eq]
  apply bool_eq_of
  · rw [firsts_bit, hf.one, hr, Bool.or_eq_true]
    exact fun h => h.imp_right And.right
  · rw [firsts_bit, hf.one, hr, Bool.or_eq_true]
    exact fun h => h.imp_right fun hh => ⟨lt_of_testBit_of_lt hf.wf.heads_lt hh, hh⟩

run_cmd do Lean.logInfo m!"Tables Represents.firsts {← IO.monoMsNow}"

theorem Represents.cat (hf : Represents p f) (hg : Represents q g) :
    Represents (p.cat q) (f.cat g) := by
  have hw := cat_pwf width_pos hf.wf hg.wf
  refine ⟨hw, ?_, ?_, fun i j => ?_⟩
  · rw [cat_eps, hf.eps, hg.eps]
    rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [cat_one, cat_one_bit, hf.eps, hg.eps, hf.one, hg.one]
  · rw [cat_two, hf.two, hg.two, hf.eps, hf.one, hg.firsts]
    by_cases hj : j < nLa
    · by_cases hi : i < nLa
      · rw [cat_two_bit hf.wf hg.wf hj, decide_eq_true hi, decide_eq_true hj]
        simp
      · have h0 : (p.cat q).two.testBit (nLa * i + j) = false := by
          apply Bool.eq_false_iff.mpr
          exact fun h => hi (hw.row_lt hj h)
        simp [hi, h0]
    · have hm := Nat.or_lt_two_pow hg.wf.one hg.wf.heads_lt
      rw [← Nat.testBit_or, testBit_eq_false_of_lt hm (Nat.le_of_not_gt hj)]
      simp [hj]

run_cmd do Lean.logInfo m!"Tables Represents.cat {← IO.monoMsNow}"

theorem represents_empty : Represents PSet.none F2.empty :=
  ⟨none_pwf _, rfl, rfl, fun i j => by simp [empty_two, PSet.none]⟩

run_cmd do Lean.logInfo m!"Tables represents_empty {← IO.monoMsNow}"

theorem represents_unpacked {e o t : Nat} (hw : PWF nLa (mkPSet nLa e o t)) :
    Represents (mkPSet nLa e o t) (unpackF2 nLa e o t) := by
  refine ⟨hw, rfl, rfl, fun i j => ?_⟩
  change (((List.range nLa).map (rowAt nLa t)).toArray.getD i 0).testBit j =
    (decide (j < nLa) && t.testBit (nLa * i + j))
  by_cases hi : i < nLa
  · rw [getD_of_lt (i := i) ((List.range nLa).map (rowAt nLa t)).toArray
      (by simpa using hi) 0, List.getElem_toArray, List.getElem_map,
      List.getElem_range, rowAt_testBit]
  · have h0 : t.testBit (nLa * i + j) = false :=
      testBit_eq_false_of_lt hw.two (Nat.le_trans (Nat.mul_le_mul_left nLa (Nat.le_of_not_gt hi))
        (Nat.le_add_right _ _))
    rw [getD_of_ge (i := i) ((List.range nLa).map (rowAt nLa t)).toArray
      (by simpa using Nat.le_of_not_gt hi) 0, Nat.zero_testBit, h0, Bool.and_false]

run_cmd do Lean.logInfo m!"Tables represents_unpacked {← IO.monoMsNow}"

theorem represents_table : ∀ (xs : List Nat) (a : Nat),
    PWF nLa ((unpackL nLa xs).getD a PSet.none) →
    Represents ((unpackL nLa xs).getD a PSet.none) ((decodeTable nLa xs).getD a F2.empty)
  | [], _, _ => by simpa [unpackL, decodeTable] using represents_empty
  | [_], _, _ => by simpa [unpackL, decodeTable] using represents_empty
  | [_, _], _, _ => by simpa [unpackL, decodeTable] using represents_empty
  | _ :: _ :: _ :: _, 0, h => by
    rw [unpackL, List.getD_cons_zero] at h ⊢
    rw [decodeTable, List.getD_cons_zero]
    exact represents_unpacked h
  | _ :: _ :: _ :: rest, a + 1, h => by
    rw [unpackL, List.getD_cons_succ] at h ⊢
    rw [decodeTable, List.getD_cons_succ]
    exact represents_table rest a h

run_cmd do Lean.logInfo m!"Tables represents_table {← IO.monoMsNow}"

theorem represents_seq {ps : List PSet} {fs : Array F2}
    (ht : ∀ a, Represents (ps.getD a PSet.none) (fs.getD a F2.empty)) :
    ∀ xs : List Nat, (∀ s ∈ xs, s % 2 = 0 → s / 2 < nLa) →
      Represents (seqP nLa ps xs) (seqSet fs (xs.map decodeSym))
  | [], _ => ⟨epsilon_pwf _, rfl, rfl, fun i j => by
      simp [seqSet, seqP, epsilon_two, PSet.epsilon]⟩
  | s :: rest, h => by
    rw [List.map_cons, seqSet, seqP]
    refine Represents.cat ?_ (represents_seq ht rest fun t h' => h t (List.mem_cons.2 (.inr h')))
    unfold symP decodeSym
    split
    · rename_i hs
      have hi := h s (List.mem_cons.2 (.inl rfl)) (beq_iff_eq.mp hs)
      refine ⟨single_pwf width_pos hi, rfl, ?_, fun i j => ?_⟩
      · simp [symSet, F2.single, PSet.single, bit, Nat.one_shiftLeft]
      · simp [symSet, single_two, PSet.single]
    · exact ht _

run_cmd do Lean.logInfo m!"Tables represents_seq {← IO.monoMsNow}"

/-! ## Transferring the checks to the lowered grammar -/

abbrev RawRule := Nat × List Nat

def decodeRule (r : RawRule) : Nat × List ISym := (r.1, r.2.map decodeSym)

run_cmd do Lean.logInfo m!"Tables decodeRule {← IO.monoMsNow}"

/-- The three checks share the same indexed rules and sets. The hypothesis
about the grammar supplies only the connection to the model's indices. -/
structure Certificate (rs : List RawRule) (fs ls : List PSet) (extra : List (Nat × Nat)) : Prop where
  rules : iRules.toList = rs.map decodeRule
  range : rulesRanged nLa ntNames.length rs = true
  first : ∀ a, Represents (fs.getD a PSet.none) (firstLit.toArray.getD a F2.empty)
  follow : ∀ a, Represents (ls.getD a PSet.none) (followLit.toArray.getD a F2.empty)
  closedF : ∀ r ∈ rs, subP (seqP nLa fs r.2) (fs.getD r.1 PSet.none) = true
  starts : ∀ s ∈ startNames, (ls.getD (ntIndex s) PSet.none).two.testBit
    (nLa * eofIndex + eofIndex) = true
  closedL : ∀ r ∈ rs, followRuleOK nLa fs ls (ls.getD r.1 PSet.none) r.2 = true
  overlaps : ∀ a b, (overlapMasks.getD a 0).testBit b = true → a = b ∨ (a, b) ∈ extra
  disjoint : ∀ r s, (r, s) ∈ pairsOf rs → r.1 = s.1 →
    rowP nLa fs ls r &&& widenP nLa (colMaskGo nLa nLa 0) extra (rowP nLa fs ls s) = 0

run_cmd do Lean.logInfo m!"Tables Certificate {← IO.monoMsNow}"

theorem certificate (data : GrammarDataLiteral) : ∃ rs fs ls extra, Certificate rs fs ls extra := by
  obtain ⟨hr, hn, _, hs, hw, ho⟩ := data
  have hpos : 0 < nLaLit := by rw [← hw]; exact width_pos
  have af := verifyAux_sound hpos firstAuxChecked
  have al := verifyAux_sound hpos followAuxChecked
  have hf := checkFirst_sound firstChecked af
  have hl := checkFollow_sound followChecked af al
  have ha := checkArms_sound armsChecked af al
  rw [← hw, ← hn] at hf
  rw [← hw, ← hs] at hl
  rw [← hw, ← ho] at ha
  refine ⟨rawRules rulesNats.length rulesNats, unpackL nLa firstNats, unpackL nLa followNats,
    flatPairs extraNats, ?_, hf.1, ?_, ?_, hf.2.2, ?_, hl.2.2, ?_, (armsK_sound ha.2).2.2⟩
  · rw [hr, rulesLit, decodeRules_eq]
    rfl
  · intro a
    rw [firstLit, ← hw, getD_toArray]
    exact represents_table _ a (unpackL_pwf _ _ hf.2.1 a)
  · intro a
    rw [followLit, ← hw, getD_toArray]
    exact represents_table _ a (unpackL_pwf _ _ hl.1 a)
  · intro s h
    have he := hl.2.1 (ntIndex s) (List.mem_map_of_mem h)
    rw [last_symbol] at he
    exact he
  · intro a b h
    rw [getD_toList] at h
    have h' := ovK_sound ha.1 a b h
    rw [Nat.zero_add] at h'
    exact h'.imp_left Eq.symm

run_cmd do Lean.logInfo m!"Tables certificate {← IO.monoMsNow}"

variable {rs : List RawRule} {fs ls : List PSet} {extra : List (Nat × Nat)}

theorem Certificate.in_range (c : Certificate rs fs ls extra) {r : RawRule} (hr : r ∈ rs)
    (s : Nat) (hs : s ∈ r.2) :
    (s % 2 = 0 → s / 2 < nLa) ∧ (s % 2 ≠ 0 → s / 2 < ntNames.length) := by
  have hr' := c.range
  rw [rulesRanged, List.all_eq_true] at hr'
  have hsyms := hr' r hr
  rw [Bool.and_eq_true, List.all_eq_true] at hsyms
  have h := hsyms.2 s hs
  by_cases h0 : s % 2 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h0), decide_eq_true_eq] at h
    exact ⟨fun _ => by omega, fun hn => (hn h0).elim⟩
  · rw [ite_eq_right (fun he => h0 (beq_iff_eq.mp he)), decide_eq_true_eq] at h
    exact ⟨fun he => (h0 he).elim, fun _ => h⟩

run_cmd do Lean.logInfo m!"Tables Certificate.in_range {← IO.monoMsNow}"

theorem Certificate.symbol (c : Certificate rs fs ls extra) :
    ∀ r ∈ iRules.toList, ∀ x ∈ r.2, match x with
      | .t i => i < nLa
      | .n a => a < ntNames.length := by
  rw [c.rules]
  intro r hr x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  have h := c.in_range hu s hs
  unfold decodeSym
  by_cases h0 : s % 2 = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h0)]
    exact h.1 h0
  · rw [ite_eq_right (fun he => h0 (beq_iff_eq.mp he))]
    exact h.2 h0

run_cmd do Lean.logInfo m!"Tables Certificate.symbol {← IO.monoMsNow}"

theorem mem_of_listIndex_lt (m : String) : ∀ names : List String,
    listIndex m names < names.length → m ∈ names
  | [], h => by simp [listIndex] at h
  | x :: xs, h => by
    rw [listIndex, List.length_cons] at h
    split at h
    · rename_i he
      exact List.mem_cons.mpr (.inl (beq_iff_eq.mp he))
    · exact List.mem_cons.mpr (.inr (mem_of_listIndex_lt m xs (Nat.lt_of_succ_lt_succ h)))

run_cmd do Lean.logInfo m!"Tables mem_of_listIndex_lt {← IO.monoMsNow}"

theorem Certificate.refs (c : Certificate rs fs ls extra) :
    (bnf.all fun r => r.rhs.all fun
      | .n m => ntNames.contains m
      | .t _ => true) = true := by
  refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun x hx => ?_
  cases x with
  | t _ => rfl
  | n m =>
    have hir : indexRule r ∈ iRules.toList := by
      rw [iRules, List.toList_toArray]
      exact List.mem_map_of_mem hr
    have hx' : ISym.n (ntIndex m) ∈ (indexRule r).2 := List.mem_map.mpr ⟨_, hx, rfl⟩
    exact List.contains_iff_mem.mpr (mem_of_listIndex_lt m ntNames (c.symbol _ hir _ hx'))

run_cmd do Lean.logInfo m!"Tables Certificate.refs {← IO.monoMsNow}"

/-! ## Closure and convergence -/

theorem Certificate.rhs (c : Certificate rs fs ls extra) {r : RawRule} (hr : r ∈ rs) :
    Represents (seqP nLa fs r.2) (seqSet firstLit.toArray (r.2.map decodeSym)) :=
  represents_seq c.first _ fun s hs => (c.in_range hr s hs).1

run_cmd do Lean.logInfo m!"Tables Certificate.rhs {← IO.monoMsNow}"

theorem Certificate.first_closed (c : Certificate rs fs ls extra) :
    ∀ r ∈ iRules.toList, (seqSet firstLit.toArray r.2).le (firstLit.toArray.getD r.1 F2.empty) := by
  rw [c.rules]
  intro r hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  exact (c.rhs hu).le (c.first u.1) (c.closedF u hu)

run_cmd do Lean.logInfo m!"Tables Certificate.first_closed {← IO.monoMsNow}"

theorem Certificate.start_closed (c : Certificate rs fs ls extra) (s : String) (hs : s ∈ startNames) :
    endEnd.le (followLit.toArray.getD (ntIndex s) F2.empty) := by
  apply le_of
  · simp [endEnd_eps]
  · simp [endEnd_one]
  · intro i j h
    rw [endEnd_two, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [← h.1, ← h.2, (c.follow _).two, decide_eq_true eofIndex_lt, Bool.true_and]
    exact c.starts s hs

run_cmd do Lean.logInfo m!"Tables Certificate.start_closed {← IO.monoMsNow}"

theorem splits_map {α β : Type} (f : α → β) : ∀ xs : List α,
    splits (xs.map f) = (splits xs).map fun sr => (f sr.1, sr.2.map f)
  | [] => rfl
  | x :: xs => by rw [List.map_cons, splits, splits, List.map_cons, splits_map f xs]

run_cmd do Lean.logInfo m!"Tables splits_map {← IO.monoMsNow}"

theorem Certificate.follow_closed (c : Certificate rs fs ls extra) :
    ∀ r ∈ iRules.toList, ∀ sr ∈ splits r.2, ∀ b, sr.1 = ISym.n b →
      ((seqSet firstLit.toArray sr.2).cat (followLit.toArray.getD r.1 F2.empty)).le
        (followLit.toArray.getD b F2.empty) := by
  rw [c.rules]
  intro r hr sr hsr b hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
  change sr ∈ splits (u.2.map decodeSym) at hsr
  rw [splits_map] at hsr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hsr
  change decodeSym v.1 = ISym.n b at hb
  unfold decodeSym at hb
  split at hb
  · cases hb
  · rename_i he
    have hodd : v.1 % 2 = 1 := by
      have h0 : v.1 % 2 ≠ 0 := fun h => he (beq_iff_eq.mpr h)
      omega
    have hv' := represents_seq c.first v.2 fun s hs =>
      (c.in_range hu s (splits_sub u.2 v hv s hs)).1
    cases hb
    exact (hv'.cat (c.follow u.1)).le (c.follow (v.1 / 2))
      (followRuleOK_sound (c.closedL u hu) v hv hodd)

run_cmd do Lean.logInfo m!"Tables Certificate.follow_closed {← IO.monoMsNow}"

theorem Certificate.bounded (c : Certificate rs fs ls extra) :
    first2?.isSome = true ∧ follow2?.isSome = true ∧
      TblLe first2 firstLit.toArray ∧ TblLe follow2 followLit.toArray := by
  have ht : ∀ r ∈ iRules.toList, ∀ i, ISym.t i ∈ r.2 → i < nLa :=
    fun r hr i hi => c.symbol r hr (.t i) hi
  obtain ⟨t, h, hOk⟩ := first_bounded firstLit.toArray ht c.first_closed
  have hf : TblOk firstLit.toArray ntNames.length first2 := by
    rw [first2, h]
    exact hOk
  obtain ⟨u, k, kOk⟩ := follow_bounded _ followLit.toArray hf.le hf.wf ht c.start_closed c.follow_closed
  refine ⟨by rw [h]; rfl, by rw [k]; rfl, hf.le, ?_⟩
  rw [follow2, k]
  exact kOk.le

run_cmd do Lean.logInfo m!"Tables Certificate.bounded {← IO.monoMsNow}"

/-! ## Disjointness passes to the smaller rows -/

theorem Certificate.select_bit (c : Certificate rs fs ls extra)
    (hf : TblLe first2 firstLit.toArray) (hl : TblLe follow2 followLit.toArray)
    {r : RawRule} (hr : r ∈ rs) {i j : Nat}
    (h : ((select2 r.1 (r.2.map decodeSym)).getD i 0).testBit j = true) :
    (rowP nLa fs ls r).testBit (nLa * i + j) = true := by
  have hh := le_two (cat_le (seqSet_le hf (r.2.map decodeSym)) (hl r.1)) i j h
  rw [((c.rhs hr).cat (c.follow r.1)).two, Bool.and_eq_true] at hh
  exact hh.2

run_cmd do Lean.logInfo m!"Tables Certificate.select_bit {← IO.monoMsNow}"

theorem Certificate.no_meeting (c : Certificate rs fs ls extra)
    (hf : TblLe first2 firstLit.toArray) (hl : TblLe follow2 followLit.toArray) :
    ∀ r s, (r, s) ∈ pairsOf iRules.toList → r.1 = s.1 →
      rowsMeet (select2 r.1 r.2) (select2 s.1 s.2) = false := by
  rw [c.rules, pairsOf_map]
  intro r s hrs he
  obtain ⟨⟨u, v⟩, huv, h⟩ := List.mem_map.mp hrs
  change (decodeRule u, decodeRule v) = (r, s) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  apply Bool.eq_false_iff.mpr
  intro hm
  obtain ⟨a, b, i, j, _, hb, hi, hab, hx, hij, hy⟩ := rowsMeet_sem hm
  obtain ⟨hu, hv⟩ := mem_pairsOf huv
  have h1 := c.select_bit hf hl hu (i := a) (j := i) hx
  have h2 := c.select_bit hf hl hv (i := b) (j := j) hy
  have hw := widenP_bit hb hi h2 (c.overlaps a b hab) (c.overlaps i j hij)
  have hz := congrArg (fun m : Nat => m.testBit (nLa * a + i)) (c.disjoint u v huv he)
  change (_ &&& _ : Nat).testBit (nLa * a + i) = (0 : Nat).testBit (nLa * a + i) at hz
  rw [Nat.testBit_and, h1, hw, Nat.zero_testBit] at hz
  cases hz

run_cmd do Lean.logInfo m!"Tables Certificate.no_meeting {← IO.monoMsNow}"

theorem Certificate.no_conflicts (c : Certificate rs fs ls extra)
    (hf : TblLe first2 firstLit.toArray) (hl : TblLe follow2 followLit.toArray) :
    conflicts.isEmpty = true := by
  apply conflicts_isEmpty
  intro a ha x y h
  have hp := pairsOf_numbered h
  rw [arms_getD a ha, pairsOf_map] at hp
  obtain ⟨⟨r, s⟩, hrs, he⟩ := List.mem_map.mp hp
  obtain ⟨hr, hs⟩ := mem_pairsOf hrs
  have h1 : r.1 = a := beq_iff_eq.mp (List.mem_filter.mp hr).2
  have h2 : s.1 = a := beq_iff_eq.mp (List.mem_filter.mp hs).2
  have hn := c.no_meeting hf hl r s (pairsOf_filter (fun u => u.1 == a) hrs) (h1.trans h2.symm)
  have hm := congrArg (fun p : (List ISym × Array Nat) × (List ISym × Array Nat) =>
    rowsMeet p.1.2 p.2.2) he
  exact hm.symm.trans hn

run_cmd do Lean.logInfo m!"Tables Certificate.no_conflicts {← IO.monoMsNow}"

/-- The computed tables settle within the model's fuel and lie below the
literal tables. The grammar data premise says nothing about either table. -/
theorem grammarTablesBoundedOfData : GrammarDataLiteral → GrammarTablesBounded := by
  intro h
  obtain ⟨_, _, _, _, c⟩ := certificate h
  obtain ⟨hf, hl, hF, hL⟩ := c.bounded
  refine ⟨hf, hl, fun a => ?_⟩
  rw [← getD_toArray firstLit, ← getD_toArray followLit]
  exact ⟨hF a, hL a⟩

run_cmd do Lean.logInfo m!"Tables grammarTablesBoundedOfData {← IO.monoMsNow}"

/-- GRAM-1 for the lowered grammar, conditional on its literal data. -/
theorem grammarStrongLL2OfData : GrammarDataLiteral → GrammarStrongLL2 := by
  intro h
  obtain ⟨_, _, _, _, c⟩ := certificate h
  obtain ⟨hf, hl, hF, hL⟩ := c.bounded
  unfold GrammarStrongLL2 strongLL2
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hf, hl⟩, c.refs⟩, c.no_conflicts hF hL⟩

run_cmd do Lean.logInfo m!"Tables grammarStrongLL2OfData {← IO.monoMsNow}"

end Kernel.TablesProof
