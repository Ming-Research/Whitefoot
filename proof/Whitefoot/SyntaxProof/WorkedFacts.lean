import Whitefoot.SyntaxProof.WorkedChars

/-!
# What the worked example's kernel checks mean

Each function the kernel checks evaluate (`WorkedChars.lean`) is the
model's: a judgment over a token's characters is the judgment over its
text, the segment starts of a source record are the offsets of its lines
that are starts, and a record whose segments each form, pass terminal
membership and derive passes segment judgment.
-/

namespace Kernel

/-! ## Trees of characters -/

mutual
/-- A `CTree`'s tree has its tokens. -/
theorem CTree.tokens_toTree : ∀ c : CTree, (CTree.toTree c).tokens = (CTree.ctoks c).map CTok.tok
  | .leaf t => by simp [CTree.toTree, CTree.ctoks, Tree.tokens]
  | .node p kids => by
    simp only [CTree.toTree, CTree.ctoks, Tree.tokens]
    exact CTree.tokens_toTreeList kids

/-- The trees of a list of `CTree`s have their tokens. -/
theorem CTree.tokens_toTreeList : ∀ ks : List CTree,
    Tree.tokensList (CTree.toTreeList ks) = (CTree.ctoksList ks).map CTok.tok
  | [] => by simp [CTree.toTreeList, CTree.ctoksList, Tree.tokensList]
  | k :: ks => by
    simp only [CTree.toTreeList, CTree.ctoksList, Tree.tokensList, List.map_append]
    rw [CTree.tokens_toTree k, CTree.tokens_toTreeList ks]
end

/-- The tokens of a list of `CTree`s are each tree's. -/
theorem CTree.ctoksList_eq (ks : List CTree) : CTree.ctoksList ks = ks.flatMap CTree.ctoks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [CTree.ctoksList, ih]

/-- The trees of two lists of `CTree`s, one after the other. -/
theorem CTree.toTreeList_append (a b : List CTree) :
    CTree.toTreeList (a ++ b) = CTree.toTreeList a ++ CTree.toTreeList b := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [CTree.toTreeList, ih]

/-- A token of some items of the example is a token of the example. -/
theorem ctoks_sub (run : List CTree) (hrun : ∀ c ∈ run, c ∈ exItems) :
    ∀ t ∈ CTree.ctoksList run, t ∈ CTree.ctoksList exItems := by
  intro t ht
  rw [CTree.ctoksList_eq] at ht ⊢
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp ht
  exact List.mem_flatMap.mpr ⟨c, hrun c hc, htc⟩

/-! ## A token's judgments over its characters -/

/-- `stringItems` of the string of some characters reads them. -/
theorem stringItems_ofList (cs : List Char) : stringItems (String.ofList cs) = stringItemsC cs := by
  unfold stringItems stringItemsC
  rw [String.toList_ofList]

/-- `satC` with the model's reserved words is `satisfies`. -/
theorem satisfies_tok (t : CTok) (x : Terminal) : satisfies t.tok x = satC reservedWords t x := by
  cases x
  case string =>
    have h : satisfies t.tok .string = (t.shape == .str && (stringItems (String.ofList t.chars)).isSome) := rfl
    rw [h, stringItems_ofList]
    rfl
  all_goals rfl

/-- `valueLegalC` is `valueLegal`. -/
theorem valueLegal_tok (t : CTok) : valueLegal t.tok = valueLegalC t := by
  obtain ⟨sh, cs, a, b⟩ := t
  cases sh
  case str =>
    have h : valueLegal (CTok.tok ⟨.str, cs, a, b⟩) = strLegal (stringItems (String.ofList cs)) := rfl
    rw [h, stringItems_ofList]
    rfl
  all_goals rfl

/-- `tokSatsBy` with the model's terminal predicates and `satisfies` is
`tokSats`. -/
theorem tokSats_eq (t : Tok) : tokSats t = tokSatsBy grammarTerms (satisfies t) t.text := rfl

/-- `shapedOf` of a token's own shape, text and bytes. -/
theorem shapedC_eq (t : CTok) :
    shapedC t = shapedOf t.tok.shape t.tok.text (bytesOf t.tok.text) := by
  simp only [shapedC, CTok.tok, bytesOf, String.toList_ofList]

/-- `Tok.shaped` is `shapedOf` of the token's own shape, text and bytes. -/
theorem shaped_eq (u : Tok) : u.shaped = shapedOf u.shape u.text (bytesOf u.text) := by
  unfold Tok.shaped shapedOf
  cases formSegment 0 (bytesOf u.text) with
  | error e => rfl
  | ok l => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-! ## Segments of a source record

`isStart` reads the FIRST set of `item`, which neither the elaborator nor
the kernel finishes evaluating. The lemmas below unfold `isStart` only to
show that it depends on the lower word alone; the rest of the proof keeps
the line test a variable. -/

/-- The lower word at the start of some bytes is the text of its bytes. -/
theorem lowerWordAt_eq (bs : Bytes) : lowerWordAt bs = (lowerBytesAt bs).map asciiText := by
  cases bs with
  | nil => rfl
  | cons b rest => cases h : isLowerByte b <;> simp [lowerWordAt, lowerBytesAt, h]

/-- Lines that begin with the same lower word are starts alike. -/
theorem isStart_congr {k : RecordKind} {bs bs' : Bytes} (h : lowerWordAt bs = lowerWordAt bs') :
    isStart k bs = isStart k bs' := by
  unfold isStart
  rw [h]

/-- A line that begins with no lower word is no start. -/
theorem isStart_none {k : RecordKind} {bs : Bytes} (h : lowerWordAt bs = none) : isStart k bs = false := by
  unfold isStart
  rw [h]

/-- A record's segment starts are the offsets of its lines that are starts. -/
theorem startsFrom_eq (kind : RecordKind) (bs : Bytes) : ∀ (acc : List Nat) (pos : Nat) (ls : Bool),
    startsFrom kind acc pos ls bs =
      acc.reverse ++ ((lineStarts pos ls bs).filter fun x => isStart kind x.2).map (·.1) := by
  induction bs with
  | nil => intro acc pos ls; simp [startsFrom, lineStarts]
  | cons b rest ih =>
    intro acc pos ls
    simp only [startsFrom, lineStarts, ih, List.filter_append, List.map_append, ← List.append_assoc]
    congr 1
    cases ls with
    | false => simp
    | true => cases h : isStart kind (b :: rest) <;> simp [h]

/-- A line test that depends on the lower word alone and holds of no line
without one takes, on a line of a word class below 4, its value on that
class's word. -/
theorem isStart_class (q : Bytes → Bool)
    (hq : ∀ bs bs', lowerWordAt bs = lowerWordAt bs' → q bs = q bs')
    (hn : ∀ bs, lowerWordAt bs = none → q bs = false)
    (bs : Bytes) (h : wordClass bs < 4) :
    q bs = qOf (q aliasB) (q enumB) (q fnB) (wordClass bs) := by
  have hw : ∀ v, lowerBytesAt bs = some v → lowerBytesAt v = some v → q bs = q v := by
    intro v h1 h2
    apply hq
    rw [lowerWordAt_eq, lowerWordAt_eq, h1, h2]
  unfold wordClass at h ⊢
  by_cases ha : lowerBytesAt bs = some aliasB
  · rw [if_pos ha]
    exact hw aliasB ha (by decide)
  · rw [if_neg ha] at h ⊢
    by_cases he : lowerBytesAt bs = some enumB
    · rw [if_pos he]
      exact hw enumB he (by decide)
    · rw [if_neg he] at h ⊢
      by_cases hf : lowerBytesAt bs = some fnB
      · rw [if_pos hf]
        exact hw fnB hf (by decide)
      · rw [if_neg hf] at h ⊢
        by_cases h0 : lowerBytesAt bs = none
        · rw [if_pos h0]
          exact hn bs (by simp [lowerWordAt_eq, h0])
        · rw [if_neg h0] at h
          exact absurd h (Nat.lt_irrefl 4)

/-- Raw formation of a `formsTo` segment gives the tokens. -/
theorem tokEq_eq {u : Tok} {t : CTok} (h : tokEq u t = true) : u = t.tok := by
  obtain ⟨s1, x1, a1, b1⟩ := u
  obtain ⟨s2, cs, a2, b2⟩ := t
  simp only [tokEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp [CTok.tok, h1, h2, h3, h4]

/-- A list of tokens `tokListEq` relates to `CTok`s is theirs. -/
theorem tokListEq_eq : ∀ (us : List Tok) (ts : List CTok), tokListEq us ts = true → us = ts.map CTok.tok
  | [], [], _ => rfl
  | u :: us, t :: ts, h => by
    simp only [tokListEq, Bool.and_eq_true] at h
    rw [List.map_cons, tokEq_eq h.1, tokListEq_eq us ts h.2]
  | [], _ :: _, h => by simp [tokListEq] at h
  | _ :: _, [], h => by simp [tokListEq] at h

/-- What `formsTo` checks. -/
theorem formsTo_eq {s : Nat} {bs : Bytes} {ts : List CTok} (h : formsTo s bs ts = true) :
    formSegment s bs = .ok (ts.map CTok.tok) := by
  unfold formsTo at h
  split at h
  · rename_i us hus
    rw [hus, tokListEq_eq us ts h]
  · simp at h

/-- A list whose every element a function maps to `none`. -/
theorem filterMap_none {α β : Type} (l : List α) (f : α → Option β) (h : ∀ a ∈ l, f a = none) :
    l.filterMap f = [] := List.filterMap_eq_nil_iff.mpr h

/-- A segment that forms, whose tokens pass terminal membership and value
judgment, and whose tokens derive its start production passes. -/
theorem judgeSegment_pass {kind : RecordKind} {pos : Nat} {bs : Bytes} {toks : List Tok} {n : Tree}
    (hf : formSegment pos bs = .ok toks)
    (hm : ∀ t ∈ toks, (tokSats t).isEmpty = false ∧ valueLegal t = true)
    (hd : derive kind.segmentStart toks = .ok n) :
    judgeSegment kind pos bs = ([], toks) := by
  simp only [judgeSegment, hf]
  rw [filterMap_none toks _ ?h1, filterMap_none toks _ ?h2]
  · simp [hd]
  case h1 => intro t ht; simp [(hm t ht).1]
  case h2 => intro t ht; simp [(hm t ht).1, (hm t ht).2]

/-- Segments that each pass give no failure, and their tokens. -/
theorem passes_eq (R : List (Nat × Nat)) (T : Nat × Nat → List Tok) :
    ((R.map fun p => (([] : List SyntaxFailure), T p)).map (·.1)).filter (fun fs => !fs.isEmpty) = [] ∧
    (R.map fun p => (([] : List SyntaxFailure), T p)).flatMap (·.2) = R.flatMap T := by
  induction R with
  | nil => exact ⟨rfl, rfl⟩
  | cons p R ih => simp_all

/-- A record whose segments, given as ranges `R` mapped by `off`, each pass
with tokens `T` passes segment judgment with their tokens. -/
theorem segmentFailures_of (kind : RecordKind) (bs : Bytes) (R : List (Nat × Nat)) (off : Nat → Nat)
    (T : Nat × Nat → List Tok)
    (hseg : segments kind bs = R.map fun p => (off p.1, off p.2))
    (hj : ∀ p ∈ R, judgeSegment kind (off p.1) ((bs.drop (off p.1)).take (off p.2 - off p.1)) = ([], T p)) :
    segmentFailures kind bs = ([], R.flatMap T) := by
  have key : ((segments kind bs).map fun (s, e) => judgeSegment kind s ((bs.drop s).take (e - s))) =
      R.map fun p => (([] : List SyntaxFailure), T p) := by
    rw [hseg, List.map_map]
    apply List.map_congr_left
    intro p hp
    exact hj p hp
  show ((((segments kind bs).map fun (s, e) => judgeSegment kind s ((bs.drop s).take (e - s))).map (·.1)).filter
      fun fs => !fs.isEmpty,
    ((segments kind bs).map fun (s, e) => judgeSegment kind s ((bs.drop s).take (e - s))).flatMap (·.2)) = _
  rw [key, (passes_eq R T).1, (passes_eq R T).2]

/-- A record that passes segment judgment and derives passes. -/
theorem judgeRecord_pass {kind : RecordKind} {bs : Bytes} {toks : List Tok} {n : Tree}
    (hfail : segmentFailures kind bs = ([], toks)) (hd : derive kind.start toks = .ok n) :
    judgeRecord kind bs = .derived n toks := by
  unfold judgeRecord
  rw [hfail]
  simp [hd]

/-- The production `program`. -/
theorem production_program :
    production? "program" = some ⟨"program", "GRAM-2", .star (.ref "item")⟩ := by
  unfold production?
  rw [show grammar = (⟨"program", "GRAM-2", .star (.ref "item")⟩ : Production) :: grammar.tail from rfl]
  simp

end Kernel
