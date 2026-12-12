import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.RenderLexTables

/-!
# The proof that a rendering forms its tokens again

The canonical rendering of a start production's tree over shaped tokens,
naming no field by a mode word, forms its tokens again. The grammar and
lowering premises give the restrictions on adjacent terminal predicates.
The lexical argument uses those restrictions wherever the layout emits
no gap. At a gap, a space or LF suffices to keep the preceding token.
-/

namespace Kernel

namespace RenderLex

/-- Conditions on the following bytes that preserve a whole token. A
numeric run ends before two dots only when the token's own final byte
cannot combine with the first of those dots. -/
def Stops (sh : Shape) (w : Bytes) : Bytes → Bool
  | [] => true
  | bs@(b :: rest) =>
    match sh with
    | .lower => !isLowerCont b && (modeSuffix bs).isNone
    | .label => !isLowerCont b
    | .opname | .chr => !isWordByte b
    | .upper => !isUpperCont b
    | .num => !isWordByte b && b != 0x2B && b != 0x2D &&
        (b != 0x2E || (rest.head? == some 0x2E && w.getLast? != some 0x2E))
    | .oper => !isLowerByte b &&
        (w != [0x2D] || (!isDigitByte b && b != 0x3E)) &&
        (w != [0x2F] || (b != 0x2F && b != 0x2A))
    | .punct => match w with
      | [c] => !compoundPunct.contains (asciiText [c, b])
      | _ => true
    | .str => true

/-! ## From the checked masks to adjacent leaves -/

/-- A pair of terminal predicates witnesses that the tokens can touch
under the restrictions checked by the grammar table. -/
def Compatible (x y : Tok) : Prop :=
  ∃ a b, satisfies x a = true ∧ satisfies y b = true ∧ pairSafe a b = true

def Neighbors : List Tok → Prop
  | x :: y :: xs => Compatible x y ∧ Neighbors (y :: xs)
  | _ => True

theorem neighbors_tail {x : Tok} {xs : List Tok} (h : Neighbors (x :: xs)) : Neighbors xs := by
  cases xs with
  | nil => exact True.intro
  | cons y ys => exact h.2

private theorem neighbors_append (xs ys : List Tok) (a : Neighbors xs) (b : Neighbors ys)
    (cross : ∀ x y, xs.getLast? = some x → ys.head? = some y → Compatible x y) :
    Neighbors (xs ++ ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact True.intro
      | cons y ys => exact ⟨cross x y rfl rfl, b⟩
    | cons y xs =>
      exact ⟨a.1, ih a.2 (fun u v hu hv => cross u v hu hv)⟩

private theorem mask_hit (p : Terminal → Bool) (ts : List Terminal) (i : Nat)
    (hi : i < ts.length) (hp : p (ts.getD i default) = true) :
    (termMask p ts).testBit i = true := by
  induction ts generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a ts ih =>
    cases i with
    | zero =>
      rw [List.getD_cons_zero] at hp
      rw [termMask, Nat.testBit_or, ite_eq_left hp] <;> rfl
    | succ i =>
      rw [List.getD_cons_succ] at hp
      rw [termMask, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [ih i (Nat.lt_of_succ_lt_succ hi) hp]

private theorem row_hit (ts : List Terminal) (i : Nat) (hi : i < ts.length) (b : Terminal)
    (rows : List ((Terminal → Bool) × (Terminal → Bool)))
    (h : rows.any (fun row => row.1 (ts.getD i default) && row.2 b) = true) :
    (unsafeLeft (rows.map fun row => (termMask row.1 ts, row.2)) b).testBit i = true := by
  induction rows with
  | nil => simp at h
  | cons r rs ih =>
    simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [unsafeLeft, List.map_cons, List.foldr_cons]
    rcases h with ⟨hp, hq⟩ | ht
    · rw [ite_eq_left hq, Nat.testBit_or, mask_hit _ _ _ hi hp, Bool.true_or]
    · have e := ih ht
      unfold unsafeLeft at e
      split
      · rw [Nat.testBit_or, e, Bool.or_true]
      · exact e

private theorem safe_of_clear (ts : List Terminal) (i j : Nat)
    (hi : i < ts.length) (hj : j < ts.length)
    (clear : ((unsafeMasks ts).getD j 0).testBit i = false) :
    pairSafe (ts.getD i default) (ts.getD j default) = true := by
  unfold pairSafe
  cases h : hazards.any (fun r => r.1 (ts.getD i default) && r.2 (ts.getD j default)) with
  | false => rfl
  | true =>
    have hit := row_hit ts i hi (ts.getD j default) hazards h
    simp only [unsafeMasks, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at clear hit
    rw [hit] at clear
    contradiction

private theorem bit_mono {m n i : Nat} (sub : m ||| n = n) (hit : m.testBit i = true) :
    n.testBit i = true := by
  have h := congrArg (fun v : Nat => v.testBit i) sub
  simpa only [Nat.testBit_or, hit, Bool.true_or] using h.symm

private theorem bit_clear {m n i : Nat} (disjoint : m &&& n = 0) (hit : m.testBit i = true) :
    n.testBit i = false := by
  have h := congrArg (fun v : Nat => v.testBit i) disjoint
  simpa only [Nat.testBit_and, hit, Bool.true_and, Nat.zero_testBit] using h

/-- A nonempty yield exposes one last terminal. Its first token can follow
any terminal whose bit is clear in the first exclusion mask. -/
structure Covered (ts : List Tok) (nul : Bool) (last before : Nat) : Prop where
  empty : ts = [] → nul = true
  finish : ∀ x, ts.getLast? = some x → ∃ i, i < eofIndex ∧
    satisfies x (grammarTerms.getD i default) = true ∧ last.testBit i = true
  start : ∀ y, ts.head? = some y → ∀ i, i < eofIndex → before.testBit i = false →
    ∀ x, satisfies x (grammarTerms.getD i default) = true → Compatible x y
  pairs : Neighbors ts

private theorem cover_leaf (i : Nat) (x : Tok) (hi : i < eofIndex)
    (sat : satisfies x (termsArray.getD i default) = true) :
    Covered [x] false (bit i) (badLit.getD i 0) := by
  have eq : termsArray.getD i default = grammarTerms.getD i default := by
    simp only [termsArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getD_eq_getElem?_getD]
  rw [eq] at sat
  refine ⟨by simp, ?_, ?_, True.intro⟩
  · intro y h
    have e : x = y := Option.some.inj h
    subst y
    exact ⟨i, hi, sat, by rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow_self]⟩
  · intro y h j hj clear z hz
    have e : x = y := Option.some.inj h
    subst y
    rw [← unsafe_eq] at clear
    exact ⟨_, _, hz, sat, safe_of_clear _ j i hj hi clear⟩

private theorem or_clear {a b : Bool} (e : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all

private theorem last_append_cons {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys).getLast? = (y :: ys).getLast? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons z zs => exact ih

private theorem cover_append {xs ys : List Tok} {nx ny : Bool} {lx ly bx by' : Nat}
    (a : Covered xs nx lx bx) (b : Covered ys ny ly by') (disjoint : lx &&& by' = 0) :
    Covered (xs ++ ys) (nx && ny) ((if ny then lx else 0) ||| ly)
      (bx ||| (if nx then by' else 0)) := by
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := List.append_eq_nil_iff.mp h
    rw [a.empty hl, b.empty hr, Bool.true_and]
  · intro x hx
    cases ys with
    | nil =>
      rw [List.append_nil] at hx
      obtain ⟨i, hi, hs, ht⟩ := a.finish x hx
      exact ⟨i, hi, hs, by rw [ite_eq_left (b.empty rfl), Nat.testBit_or, ht, Bool.true_or]⟩
    | cons y ys =>
      rw [last_append_cons] at hx
      obtain ⟨i, hi, hs, ht⟩ := b.finish x hx
      exact ⟨i, hi, hs, by rw [Nat.testBit_or, ht, Bool.or_true]⟩
  · intro y hy i hi clear
    rw [Nat.testBit_or] at clear
    replace clear := or_clear clear
    cases xs with
    | nil =>
      rw [ite_eq_left (a.empty rfl)] at clear
      exact b.start y hy i hi clear.2
    | cons x xs => exact a.start y hy i hi clear.1
  · apply neighbors_append _ _ a.pairs b.pairs
    intro x y hx hy
    obtain ⟨i, hi, hs, hit⟩ := a.finish x hx
    exact b.start y hy i hi (bit_clear disjoint hit) x hs

private theorem cover_rule {ts : List Tok} {nul nul' : Bool} {l l' b b' : Nat}
    (c : Covered ts nul l b) (hn : ts = [] → nul' = true)
    (hl : l ||| l' = l') (hb : b ||| b' = b') :
    Covered ts nul' l' b' := by
  refine ⟨hn, ?_, ?_, c.pairs⟩
  · intro x hx
    obtain ⟨i, hi, hs, hit⟩ := c.finish x hx
    exact ⟨i, hi, hs, bit_mono hl hit⟩
  · intro y hy i hi clear
    apply c.start y hy i hi
    cases e : b.testBit i with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (clear.symm.trans (bit_mono hb e)))

mutual
private theorem empty_terms : ∀ t : LTree, t.yield = [] → t.terms = []
  | .leaf _ _, h => by simp [LTree.yield] at h
  | .node _ ks, h => by
    rw [LTree.terms]
    rw [LTree.yield] at h
    exact empty_terms_list ks h

private theorem empty_terms_list : ∀ ks : List LTree, LTree.yieldList ks = [] → LTree.termsList ks = []
  | [], _ => rfl
  | k :: ks, h => by
    rw [LTree.yieldList] at h
    obtain ⟨hl, hr⟩ := List.append_eq_nil_iff.mp h
    rw [LTree.termsList, empty_terms k hl, empty_terms_list ks hr, List.nil_append]
end

private theorem eps_get (fs : List F2) (a : Nat) :
    (fs.map (·.eps)).getD a false = (fs.getD a F2.empty).eps := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fs[a]? <;> rfl

private theorem nullable_of_empty (hb : GrammarTablesBounded) (hf : FirstSound)
    (t : LTree) (hw : t.wf = true) (h : t.yield = []) : nullable epsLit t.sym = true := by
  have ht := hf t hw
  rw [empty_terms t h, List.take_nil] at ht
  cases hs : t.sym with
  | t i =>
    rw [hs] at ht
    change false = true at ht
    contradiction
  | n a =>
    rw [hs] at ht
    rw [nullable, ← eps_eq, eps_get]
    exact (hb.2.2 a).1 [] ht

private theorem rule_mem (hd : GrammarDataLiteral) {r : Nat} (hr : r < iRules.size) :
    ruleAt r ∈ rulesLit := by
  have he : ruleAt r = iRules[r] := by
    rw [ruleAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some]
  rw [← hd.1, he]
  exact Array.getElem_mem_toList hr

private theorem rule_cover (rule : Nat × List ISym) (hm : rule ∈ rulesLit) :
    (ends epsLit lastLit rule.2 ||| lastLit.getD rule.1 0) = lastLit.getD rule.1 0 ∧
    (begins epsLit badLit beforeLit rule.2 ||| beforeLit.getD rule.1 0) = beforeLit.getD rule.1 0 ∧
    adjacent epsLit lastLit badLit beforeLit rule.2 = true := by
  have l := last_ok
  have f := first_ok
  have p := pairs_ok
  unfold lastClosed at l
  unfold firstClosed at f
  unfold pairsOK at p
  exact ⟨beq_iff_eq.mp (List.all_eq_true.mp l rule hm),
         beq_iff_eq.mp (List.all_eq_true.mp f rule hm), List.all_eq_true.mp p rule hm⟩

mutual
private theorem cover_tree (hd : GrammarDataLiteral) (hb : GrammarTablesBounded) (hf : FirstSound) :
    ∀ t : LTree, t.wf = true → Covered t.yield (nullable epsLit t.sym)
      (lastMask lastLit t.sym) (blocked badLit beforeLit t.sym)
  | .leaf i x, hw => by
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact cover_leaf i x hw.1 hw.2
  | .node r ks, hw => by
    have hn := nullable_of_empty hb hf _ hw
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨hr, hs⟩, hk⟩ := hw
    obtain ⟨hl, hb', hp⟩ := rule_cover _ (rule_mem hd hr)
    rw [← hs] at hl hb' hp
    exact cover_rule (cover_kids hd hb hf ks hk hp) hn hl hb'

private theorem cover_kids (hd : GrammarDataLiteral) (hb : GrammarTablesBounded) (hf : FirstSound) :
    ∀ ks : List LTree, LTree.wfList ks = true →
      adjacent epsLit lastLit badLit beforeLit (ks.map LTree.sym) = true →
      Covered (LTree.yieldList ks) ((ks.map LTree.sym).all (nullable epsLit))
        (ends epsLit lastLit (ks.map LTree.sym)) (begins epsLit badLit beforeLit (ks.map LTree.sym))
  | [], _, _ => by
    simp only [LTree.yieldList, List.map_nil, List.all_nil, ends, begins]
    exact ⟨fun _ => rfl, by simp, by simp, True.intro⟩
  | k :: ks, hw, ha => by
    rw [LTree.wfList, Bool.and_eq_true] at hw
    rw [List.map_cons, adjacent, Bool.and_eq_true, beq_iff_eq] at ha
    rw [LTree.yieldList, List.map_cons, List.all_cons, ends, begins]
    exact cover_append (cover_tree hd hb hf k hw.1) (cover_kids hd hb hf ks hw.2 ha.2) ha.1
end

theorem neighbors (hd : GrammarDataLiteral) (hb : GrammarTablesBounded) (hf : FirstSound)
    (hl : LoweringExact) (kind : RecordKind) (t : Tree) (ht : Shapes (.ref kind.start) [t]) :
    Neighbors t.tokens := by
  have hp : (production? kind.start).isSome = true := by cases kind <;> decide +kernel
  cases he : production? kind.start with
  | none => rw [he] at hp; contradiction
  | some p =>
    obtain ⟨lt, hw, _, hflat⟩ := (hl _ p t he).mp ht
    have hy := LTree.tokens_flatten lt
    rw [hflat, Tree.tokensList, Tree.tokensList, List.append_nil] at hy
    rw [hy]
    exact (cover_tree hd hb hf lt hw).pairs

/-! ## Tokens and gaps of the rendering -/

mutual
private theorem node_tokens (d : Nat) (pending : Option (Nat × Bool)) :
    ∀ t : Tree, (renderNode d pending t).map Piece.tok = t.tokens
  | .leaf _ => by simp only [renderNode, List.map_cons, List.map_nil, Tree.tokens]
  | .node p ks => by
    rw [renderNode, Tree.tokens]
    exact kids_tokens p d _ pending 0 false false ks

private theorem kids_tokens (p : String) (d : Nat) (splitHeader' : Bool)
    (pending : Option (Nat × Bool)) (inside : Nat) (afterOpen inHeader : Bool) :
    ∀ ks, (renderKids p d splitHeader' pending inside afterOpen inHeader ks).map Piece.tok =
      Tree.tokensList ks
  | [] => by simp only [renderKids, Tree.tokensList, List.map_nil]
  | .leaf t :: rest => by
    simp only [renderKids, Tree.tokensList, Tree.tokens, List.cons_append, List.nil_append]
    repeat' first
      | (rw [List.map_cons]; exact congrArg (List.cons t) (kids_tokens p d _ _ _ _ _ rest))
      | split
  | .node q ks :: rest => by
    simp only [renderKids, Tree.tokensList, List.map_append]
    rw [kids_tokens p d _ _ _ _ _ rest]
    split
    · rw [node_tokens _ _ (.node q ks)]
    · split <;> rw [node_tokens _ _ (.node q ks)]
end

private theorem item_tokens (prev : Option String) :
    ∀ ts, (renderItems prev ts).map Piece.tok = Tree.tokensList ts
  | [] => rfl
  | t :: ts => by
    cases prev <;> simp only [renderItems, List.map_append, node_tokens, item_tokens _ ts, Tree.tokensList]

theorem forest_tokens {s : String} {t : Tree} (h : Shapes (.ref s) [t]) :
    (renderItems none (forest t)).map Piece.tok = t.tokens := by
  rw [item_tokens]
  cases h with
  | ref => rfl

private theorem bytes_append (s t : String) : bytesOf (s ++ t) = bytesOf s ++ bytesOf t := by
  simp only [bytesOf, String.toList_append, List.map_append]

private theorem chars_list (cs : List Char) : (charsText cs).toList = cs := by
  have aux : ∀ s : String, (cs.foldl String.push s).toList = s.toList ++ cs := by
    induction cs with
    | nil => simp
    | cons c cs ih => intro s; simp [ih, String.toList_push]
  simpa [charsText] using aux ""

private theorem bytes_spaces (n : Nat) : bytesOf (spaces n) = List.replicate n 32 := by
  rw [spaces, bytesOf, chars_list, List.map_replicate]
  rfl

/-- A gap as bytes, before appending the token or any later pieces. -/
def gap (prev : Option Piece) (x : Piece) : Bytes :=
  match prev, x.brk with
  | none, _ => []
  | some _, some (d, blank) => (if blank then [10, 10] else [10]) ++ List.replicate (2 * d) 32
  | some p, none => bytesOf (sameLineGap p x)

def laid : Option Piece → List Piece → Bytes
  | _, [] => [10]
  | prev, x :: xs => gap prev x ++ (bytesOf x.tok.text ++ laid (some x) xs)

theorem layout_bytes (acc : String) (prev : Option Piece) (xs : List Piece) :
    bytesOf (layoutText acc prev xs) = bytesOf acc ++ laid prev xs := by
  induction xs generalizing prev acc with
  | nil =>
    rw [layoutText, bytes_append, laid]
    rfl
  | cons x xs ih =>
    cases prev with
    | none =>
      simp only [layoutText, ih, show bytesOf "" = [] from rfl, bytes_append, laid, gap, List.nil_append,
        List.append_assoc]
    | some p =>
      cases h : x.brk with
      | none => simp only [layoutText, ih, bytes_append, laid, gap, h, List.append_assoc]
      | some brk =>
        obtain ⟨d, blank⟩ := brk
        cases blank <;> simp only [layoutText, ih, laid, gap, h, Bool.false_eq_true, ↓reduceIte,
          bytes_append, bytes_spaces, List.append_assoc] <;> rfl

/-- The layout exceptions only insert spaces. -/
theorem gap_cases (p x : Piece) :
    (gap (some p) x = [] ∧ (leftAttach.contains p.tok.text = true ∨
      rightAttach.contains x.tok.text = true)) ∨
    gap (some p) x = [32] ∨
    ∃ d, gap (some p) x = 10 :: List.replicate d 32 ∨
      gap (some p) x = 10 :: 10 :: List.replicate d 32 := by
  unfold gap
  cases x.brk with
  | some brk =>
    obtain ⟨d, b⟩ := brk
    right; right; refine ⟨2 * d, ?_⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  | none =>
    dsimp only
    unfold sameLineGap
    dsimp only
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · rename_i h
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        exact Or.inl ⟨rfl, h.imp And.left And.left⟩
      · exact Or.inr (Or.inl rfl)

/-! ## Runs in a single token -/

private theorem ascii_list (bs : Bytes) : (asciiText bs).toList = bs.map Char.ofNat := by
  have aux : ∀ s : String, (bs.foldl (fun a b => a.push (Char.ofNat b)) s).toList =
      s.toList ++ bs.map Char.ofNat := by
    induction bs with
    | nil => simp
    | cons b bs ih => intro s; simp [ih, String.toList_push]
  simpa [asciiText] using aux ""

private theorem ascii_length (bs : Bytes) : (asciiText bs).length = bs.length := by
  rw [← String.length_toList, ascii_list, List.length_map]

private theorem bytes_length (s : String) : (bytesOf s).length = s.length := by
  simp [bytesOf, String.length_toList]

private theorem span_le (p : Nat → Bool) (bs : Bytes) : spanWhile p bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [spanWhile, List.length_cons]
    split <;> omega

private theorem span_append (p : Nat → Bool) (xs ys : Bytes) (hy : spanWhile p ys = 0) :
    spanWhile p (xs ++ ys) = spanWhile p xs := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, spanWhile, ih]

private theorem span_all (p : Nat → Bool) (xs : Bytes) (h : xs.all p = true) :
    spanWhile p xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [spanWhile, ite_eq_left h.1, ih h.2, List.length_cons]

private def numByte (prev b : Nat) : Bool :=
  isWordByte b || b == 46 || ((b == 43 || b == 45) && (prev == 101 || prev == 69))

private theorem num_step (p b : Nat) (bs : Bytes) (h : b = 46 → bs.head? ≠ some 46) :
    numericRun p (b :: bs) = if numByte p b then numericRun b bs + 1 else 0 := by
  by_cases e : b = 46
  · subst b
    cases bs with
    | nil => rfl
    | cons x xs =>
      have hx : x ≠ 46 := fun he => h rfl (congrArg some he)
      simp [numericRun, numByte, hx]
  · simp [numericRun, numByte, e]

private theorem num_le (p : Nat) (xs : Bytes) : numericRun p xs ≤ xs.length := by
  induction xs generalizing p with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : x = 46 ∧ xs.head? = some 46
    · obtain ⟨rfl, h⟩ := h
      cases xs with
      | nil => contradiction
      | cons y ys =>
        obtain rfl : y = 46 := Option.some.inj h
        exact Nat.zero_le _
    · rw [num_step p x xs (fun e e' => h ⟨e, e'⟩), List.length_cons]
      split
      · exact Nat.succ_le_succ (ih x)
      · exact Nat.zero_le _

/-- At an internal position the next byte is unchanged. At the last
position a new double dot must not start one byte before the cut. -/
private theorem num_append (p : Nat) (xs ys : Bytes) (hy : ∀ q, numericRun q ys = 0)
    (cut : xs.getLast? = some 46 → ys.head? ≠ some 46) :
    numericRun p (xs ++ ys) = numericRun p xs := by
  induction xs generalizing p with
  | nil => exact hy p
  | cons x xs ih =>
    have tail : xs.getLast? = some 46 → ys.head? ≠ some 46 := by
      cases xs with
      | nil => simp
      | cons => exact cut
    by_cases h : x = 46 ∧ xs.head? = some 46
    · obtain ⟨rfl, h⟩ := h
      cases xs with
      | nil => contradiction
      | cons y zs =>
        obtain rfl : y = 46 := Option.some.inj h
        rfl
    · have h' : x = 46 → (xs ++ ys).head? ≠ some 46 := by
        intro e
        cases xs with
        | nil => exact cut (congrArg some e)
        | cons z zs => exact fun e' => h ⟨e, e'⟩
      rw [List.cons_append, num_step p x _ h', num_step p x xs (fun e e' => h ⟨e, e'⟩),
        ih x tail]

private def wordHead (xs : Bytes) : Bool := (xs.head?.map isWordByte).getD false

private def matchMode (xs : Bytes) (w : String) : Option Nat :=
  let ws := bytesOf w
  if xs.take ws.length == ws && !wordHead (xs.drop ws.length) then some (ws.length + 1)
  else none

private theorem mode_hit (xs : Bytes) (ws : List String) (n : Nat)
    (h : ws.findSome? (matchMode xs) = some n) :
    ∃ w ∈ ws, ∃ rest, xs = bytesOf w ++ rest ∧ wordHead rest = false ∧
      n = (bytesOf w).length + 1 := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    rw [List.findSome?_cons] at h
    cases e : matchMode xs w with
    | none =>
      rw [e] at h
      obtain ⟨v, hv, hr⟩ := ih h
      exact ⟨v, List.mem_cons_of_mem _ hv, hr⟩
    | some k =>
      rw [e] at h
      have kn : k = n := Option.some.inj h
      unfold matchMode at e
      dsimp only at e
      split at e
      · rename_i m
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at m
        refine ⟨w, by simp, xs.drop (bytesOf w).length, ?_, m.2, ?_⟩
        · exact (List.take_append_drop (bytesOf w).length xs).symm.trans
            (congrArg (· ++ xs.drop (bytesOf w).length) m.1)
        · exact kn.symm.trans (Option.some.inj e).symm
      · contradiction

private theorem mode_parts {xs : Bytes} {n : Nat} (h : modeSuffix xs = some n) :
    ∃ w ∈ modeWords, ∃ rest, xs = 46 :: (bytesOf w ++ rest) ∧ wordHead rest = false ∧
      n = (bytesOf w).length + 1 := by
  unfold modeSuffix at h
  split at h
  · rename_i ys
    obtain ⟨w, hw, rest, e, hn, hk⟩ := mode_hit ys modeWords n h
    exact ⟨w, hw, rest, congrArg (List.cons 46) e, hn, hk⟩
  · contradiction

private theorem mode_bound {xs : Bytes} {n : Nat} (h : modeSuffix xs = some n) :
    0 < n ∧ n ≤ xs.length := by
  obtain ⟨w, _, rest, rfl, _, rfl⟩ := mode_parts h
  simp

private theorem mode_bytes : ∀ w ∈ modeWords,
    (bytesOf w).all isWordByte = true ∧ (bytesOf w).all isLowerCont = true ∧
    isLowerByte ((bytesOf w).headD 0) = true := by
  decide +kernel

private theorem mem_take_cross (xs : Bytes) (y : Nat) (ys : Bytes) (n : Nat)
    (h : xs.length < n) : y ∈ (xs ++ y :: ys).take n := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ n => simp
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.cons_append, List.take_succ_cons]
      exact List.mem_cons_of_mem x (ih n (Nat.lt_of_succ_lt_succ h))

/-- Appending a non-word byte cannot complete an incomplete match of a
mode word, since every byte of a mode word is a word byte. -/
private theorem match_append (xs ys : Bytes) (hy : wordHead ys = false)
    (w : String) (hw : w ∈ modeWords) : matchMode (xs ++ ys) w = matchMode xs w := by
  unfold matchMode
  by_cases h : (bytesOf w).length ≤ xs.length
  · have he : wordHead (xs.drop (bytesOf w).length ++ ys) =
        wordHead (xs.drop (bytesOf w).length) := by
      cases xs.drop (bytesOf w).length with
      | nil => exact hy
      | cons => rfl
    simp only [List.take_append_of_le_length h, List.drop_append_of_le_length h, he]
  · have h1 : xs.take (bytesOf w).length ≠ bytesOf w := by
      intro e
      have := congrArg List.length e
      rw [List.length_take] at this
      omega
    have h2 : (xs ++ ys).take (bytesOf w).length ≠ bytesOf w := by
      intro e
      have m := (mode_bytes w hw).1
      rw [← e] at m
      cases ys with
      | nil => exact h1 (by simpa using e)
      | cons y ys =>
        have ymem := mem_take_cross xs y ys (bytesOf w).length (by omega)
        have yes := List.all_eq_true.mp m y ymem
        change isWordByte y = false at hy
        rw [hy] at yes
        contradiction
    simp [h1, h2]

private theorem mode_append (xs ys : Bytes) (hy : wordHead ys = false) {n : Nat}
    (hs : modeSuffix xs = some n) : modeSuffix (xs ++ ys) = some n := by
  obtain ⟨w, hw, rest, rfl, _, rfl⟩ := mode_parts hs
  suffices e : ∀ ws : List String, (∀ v ∈ ws, v ∈ modeWords) →
      ws.findSome? (matchMode ((bytesOf w ++ rest) ++ ys)) =
        ws.findSome? (matchMode (bytesOf w ++ rest)) from
    (e modeWords (fun _ h => h)).trans hs
  intro ws
  induction ws with
  | nil => intro; rfl
  | cons v ws ih =>
    intro sub
    rw [List.findSome?_cons, List.findSome?_cons, match_append _ _ hy v (sub v (by simp)),
      ih (fun u hu => sub u (by simp [hu]))]

/-! ## A closed quote stays closed when more bytes follow -/

private theorem utf_ascii {b : Nat} (hb : b < 128) (xs : Bytes) :
    utf8Length (b :: xs) = some 1 := by
  simp only [utf8Length, ite_eq_left hb]

private theorem ascii_of_utf {b n : Nat} {xs : Bytes} (h : utf8Length (b :: xs) = some n)
    (hn : ¬ n > 1) : b < 128 := by
  by_cases hb : b < 128
  · exact hb
  · simp only [utf8Length, ite_eq_right hb] at h
    repeat' split at h
    all_goals simp_all <;> omega

/-- The cursor is `k` bytes past the opening quote. Every successful
recursive call moves within the original bytes. An escaped byte and its
backslash move the cursor by two while consuming just one unit of fuel. -/
private theorem quote_closed (q : Nat) (hq : q < 128) (op op' extra : Nat) (ys : Bytes)
    (n fuel k : Nat) (xs : Bytes) (hk : 0 < k)
    (h : scanQuoted q op fuel (op + k) xs = .closed n) :
    n + 2 ≤ k + xs.length ∧ scanQuoted q op' (extra + fuel) (op' + k) (xs ++ ys) = .closed n := by
  induction fuel generalizing k xs with
  | zero => simp [scanQuoted] at h
  | succ fuel ih =>
    cases xs with
    | nil => simp [scanQuoted] at h
    | cons b bs =>
      simp only [scanQuoted] at h
      cases hu : utf8Length (b :: bs) with
      | none => simp [hu] at h
      | some len =>
        simp only [hu] at h
        simp only [List.cons_append, List.length_cons, Nat.add_succ extra fuel, scanQuoted]
        by_cases close : b = q
        · subst b
          simp only [beq_self_eq_true, ↓reduceIte, Quoted.closed.injEq] at h
          simp only [utf_ascii hq, beq_self_eq_true, ↓reduceIte, Quoted.closed.injEq]
          omega
        have notClose : (b == q) = false := beq_eq_false_iff_ne.mpr close
        simp only [notClose, Bool.false_eq_true, ↓reduceIte] at h
        by_cases escape : b = 92
        · subst b
          have ha : 92 < 128 := by decide
          simp only [beq_self_eq_true, ↓reduceIte] at h
          simp only [utf_ascii ha, notClose, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
          cases bs with
          | nil => contradiction
          | cons c cs =>
            cases hv : utf8Length (c :: cs) with
            | none => simp [hv] at h
            | some m =>
              simp only [hv] at h
              split at h
              · contradiction
              · rename_i hm
                have hc := ascii_of_utf hv hm
                split at h
                · rename_i ok
                  rw [Nat.add_assoc] at h
                  obtain ⟨bound, he⟩ := ih (k + 2) cs (by omega) h
                  simp only [List.length_cons, List.cons_append, utf_ascii hc, show ¬ (1 : Nat) > 1 by decide,
                   ok, ↓reduceIte, Nat.add_assoc]
                  exact ⟨by omega, he⟩
                · contradiction
        · have notEsc : (b == 92) = false := beq_eq_false_iff_ne.mpr escape
          simp only [notEsc, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i short
            have hb := ascii_of_utf hu short
            split at h
            · rename_i raw
              rw [Nat.add_assoc] at h
              obtain ⟨bound, he⟩ := ih (k + 1) bs (by omega) h
              simp only [utf_ascii hb, notClose, notEsc, Bool.false_eq_true,
                show ¬ (1 : Nat) > 1 by decide, raw, ↓reduceIte, Nat.add_assoc]
              exact ⟨by omega, he⟩
            · contradiction

private theorem quote_append (q : Nat) (hq : q < 128) (pos : Nat) (xs ys : Bytes) (n : Nat)
    (h : scanQuoted q 0 (xs.length + 1) 1 xs = .closed n) :
    n + 1 ≤ xs.length ∧
    scanQuoted q pos ((xs ++ ys).length + 1) (pos + 1) (xs ++ ys) = .closed n := by
  obtain ⟨bound, eq⟩ := quote_closed q hq 0 pos ys.length ys n (xs.length + 1) 1 xs (by decide) h
  rw [List.length_append, Nat.add_comm xs.length ys.length, Nat.add_assoc]
  exact ⟨by omega, eq⟩

/-! ## One token in isolation and at the head of a stream -/

/-- The first token cannot be longer than the stream. Equality forces
the first cursor itself to form the token, with no leading trivia. -/
private theorem first_length (t : Tok) (ts : List Tok) (fuel pos : Nat) (bs : Bytes)
    (h : formTokens fuel pos bs = .ok (t :: ts)) :
    t.text.length ≤ bs.length ∧ (bs.length ≤ t.text.length →
      ∃ n, formAt pos bs = .token t.shape n ∧ bs.length ≤ n ∧ asciiText bs = t.text) := by
  induction fuel generalizing pos bs with
  | zero => cases bs <;> simp [formTokens] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp [formTokens] at h
    | cons b bs =>
      simp only [formTokens] at h
      cases e : formAt pos (b :: bs) with
      | defect => simp [e] at h
      | trivia n =>
        simp only [e] at h
        split at h
        · simp at h
        · rename_i ne
          have hn := (ih _ _ h).1
          rw [List.length_drop, List.length_cons] at hn
          have hn0 : n ≠ 0 := fun e0 => ne (beq_iff_eq.mpr e0)
          simp only [List.length_cons]
          constructor
          · omega
          · intro; omega
      | token sh n =>
        simp only [e] at h
        split at h
        · simp only [Except.ok.injEq, List.cons.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [ascii_length, List.length_take]
          constructor
          · omega
          · intro hn
            have le : (b :: bs).length ≤ n := by omega
            exact ⟨n, rfl, le, by rw [List.take_of_length_le le]⟩
        · contradiction

private theorem shaped_head (t : Tok) (h : t.shaped = true) :
    ∃ n, formAt 0 (bytesOf t.text) = .token t.shape n ∧
      (bytesOf t.text).length ≤ n ∧ asciiText (bytesOf t.text) = t.text := by
  unfold Tok.shaped at h
  split at h
  · rename_i u hu
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2]
    rw [← h.2] at hu
    exact (first_length u [] _ _ _ hu).2 (by rw [bytes_length]; exact Nat.le_refl _)
  · contradiction

/-- Offsets and sufficient amounts of fuel are arbitrary so an induction
step may consume a whole form and pass the remaining fuel to its tail. -/
def Reads (bs : Bytes) (ts : List Tok) : Prop :=
  ∀ pos fuel, bs.length < fuel → ∃ us,
    formTokens fuel pos bs = .ok us ∧ us.map eraseTok = ts.map eraseTok

private theorem read_trivia {w bs : Bytes} {ts : List Tok} (hw : w ≠ [])
    (h : ∀ pos, formAt pos (w ++ bs) = .trivia w.length) (tail : Reads bs ts) :
    Reads (w ++ bs) ts := by
  intro pos fuel hf
  rw [List.length_append] at hf
  have hp : w.length ≠ 0 := by simpa using hw
  cases fuel with
  | zero => omega
  | succ fuel =>
    obtain ⟨us, eq, out⟩ := tail (pos + w.length) fuel (by omega)
    refine ⟨us, ?_, out⟩
    cases w with
    | nil => contradiction
    | cons b ws =>
      simp only [List.cons_append, formTokens]
      rw [← List.cons_append, h pos]
      simp only [beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte, List.drop_left, eq]

private theorem read_token {x : Tok} {xs : List Tok} {bs : Bytes} (w : Bytes)
    (hw : w ≠ []) (txt : asciiText w = x.text)
    (h : ∀ pos, formAt pos (w ++ bs) = .token x.shape w.length) (tail : Reads bs xs) :
    Reads (w ++ bs) (x :: xs) := by
  intro pos fuel hf
  rw [List.length_append] at hf
  have hp : w.length ≠ 0 := by simpa using hw
  cases fuel with
  | zero => omega
  | succ fuel =>
    obtain ⟨us, eq, out⟩ := tail (pos + w.length) fuel (by omega)
    refine ⟨{ x with start := pos, stop := pos + w.length } :: us, ?_, ?_⟩
    · cases w with
      | nil => contradiction
      | cons b ws =>
        simp only [List.cons_append, formTokens]
        rw [← List.cons_append, h pos]
        simp only [List.drop_left, eq, List.take_left, txt]
    · rw [List.map_cons, List.map_cons, out]
      rfl

private theorem read_lf {bs : Bytes} {ts : List Tok} (h : Reads bs ts) : Reads (10 :: bs) ts := by
  apply read_trivia (w := [10]) (by decide) _ h
  intro pos
  rfl

private theorem read_spaces {bs : Bytes} {ts : List Tok} (h : Reads bs ts)
    (hs : spanWhile (· == 32) bs = 0) (d : Nat) : Reads (List.replicate d 32 ++ bs) ts := by
  cases d with
  | zero => exact h
  | succ d =>
    apply read_trivia _ _ h
    · simp
    · intro pos
      have e : ∀ rest, formAt pos (32 :: rest) = .trivia (spanWhile (· == 32) (32 :: rest)) :=
        fun _ => rfl
      have all : ∀ d, spanWhile (· == 32) (List.replicate d 32) = d := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [List.replicate_succ, spanWhile, ite_eq_left (by decide), ih]
      have er := span_append (· == 32) (List.replicate (d + 1) 32) bs hs
      rw [all] at er
      rw [List.length_replicate, List.replicate_succ, List.cons_append, e]
      exact congrArg Formed.trivia (by simpa only [List.replicate_succ, List.cons_append] using er)

/-! ## Forming the same token before additional bytes -/

private theorem stop_lower {w ys : Bytes} (h : Stops .lower w ys = true) :
    spanWhile isLowerCont ys = 0 ∧ modeSuffix ys = none := by
  cases ys with
  | nil => exact ⟨rfl, rfl⟩
  | cons b ys =>
    simp only [Stops, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    exact ⟨by simp [spanWhile, h.1], h.2⟩

private theorem stop_word {w ys : Bytes} {sh : Shape} (h : Stops sh w ys = true)
    (hs : sh = .opname ∨ sh = .chr) :
    wordHead ys = false ∧ spanWhile isWordByte ys = 0 ∧ spanWhile isLowerCont ys = 0 := by
  cases ys with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b xs =>
    have hw : isWordByte b = false := by
      rcases hs with rfl | rfl <;> simpa [Stops] using h
    have hl : isLowerCont b = false := by
      simp only [isWordByte, isLetterByte] at hw
      unfold isLowerCont
      obtain ⟨h1, he⟩ := or_clear hw
      obtain ⟨h2, hd⟩ := or_clear h1
      rw [(or_clear h2).1, hd, he]
      rfl
    exact ⟨hw, by simp [spanWhile, hw], by simp [spanWhile, hl]⟩

private theorem stop_num (p : Nat) (xs ys pre : Bytes)
    (h : Stops .num (pre ++ xs) ys = true) :
    numericRun p (xs ++ ys) = numericRun p xs := by
  cases ys with
  | nil => simp
  | cons b ys =>
    simp only [Stops, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hw, hp⟩, hm⟩, dot⟩ := h
    apply num_append
    · intro q
      by_cases eq : b = 46
      · have e := (dot.resolve_left (fun f => f eq)).1
        subst b
        cases ys with
        | nil => contradiction
        | cons c cs =>
          obtain rfl : c = 46 := Option.some.inj e
          rfl
      · rw [num_step q b ys (fun e => False.elim (eq e))]
        simp [numByte, hw, hp, hm, eq]
    · intro last head
      have eq : b = 46 := Option.some.inj head
      have ne := (dot.resolve_left (fun f => f eq)).2
      apply ne
      cases xs with
      | nil => contradiction
      | cons x xs =>
        exact (last_append_cons pre x xs).trans last

/-- Exactly two single-byte operators can change the dispatch at the
start of the token. With a longer token the lookahead is already inside. -/
private theorem dispatch (b : Nat) (xs ys : Bytes) (sh : Shape) (n : Nat)
    (h : formAt 0 (b :: xs) = .token sh n) (hs : Stops sh (b :: xs) ys = true) :
    (b == 47 && ((xs ++ ys).head? == some 47 || (xs ++ ys).head? == some 42)) =
      (b == 47 && (xs.head? == some 47 || xs.head? == some 42)) ∧
    (b == 45 && ((xs ++ ys).head?.map isDigitByte).getD false) =
      (b == 45 && (xs.head?.map isDigitByte).getD false) ∧
    (b == 45 && (xs ++ ys).head? != some 62) = (b == 45 && xs.head? != some 62) := by
  cases xs with
  | cons => exact ⟨rfl, rfl, rfl⟩
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons c cs =>
      by_cases slash : b = 47
      · subst b
        have he : Formed.token .oper 1 = .token sh n := h
        obtain ⟨rfl, rfl⟩ := Formed.token.inj he
        simp [Stops] at hs
        simp [hs]
      by_cases minus : b = 45
      · subst b
        have he : Formed.token .oper 1 = .token sh n := h
        obtain ⟨rfl, rfl⟩ := Formed.token.inj he
        simp [Stops] at hs
        have ne : (some c != some 62) = true := bne_iff_ne.mpr (by simp [hs])
        simp [hs, ne] <;> rfl
      simp [beq_eq_false_iff_ne.mpr minus, beq_eq_false_iff_ne.mpr slash]

private theorem stop_operator {w ys : Bytes} (h : Stops .oper w ys = true) :
    spanWhile isLowerByte ys = 0 := by
  cases ys with
  | nil => rfl
  | cons b ys =>
    simp only [Stops, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [spanWhile, h.1.1]

private theorem single_not_compound (b : Nat) :
    compoundPunct.contains (asciiText [b]) = false := by
  have all : compoundPunct.all (fun s => s.length == 2) = true := by decide +kernel
  cases h : compoundPunct.contains (asciiText [b]) with
  | false => rfl
  | true =>
    have e := List.all_eq_true.mp all _ (List.contains_iff_mem.mp h)
    simp [ascii_length] at e

private theorem punct_test (b : Nat) (xs ys : Bytes)
    (hs : Stops .punct (b :: xs) ys = true) :
    compoundPunct.contains (asciiText ((b :: (xs ++ ys)).take 2)) =
      compoundPunct.contains (asciiText ((b :: xs).take 2)) := by
  cases xs with
  | cons => rfl
  | nil =>
    cases ys with
    | nil => rfl
    | cons c cs =>
      change compoundPunct.contains (asciiText [b, c]) = compoundPunct.contains (asciiText [b])
      rw [single_not_compound]
      simpa [Stops] using hs

private def lowerAt (xs : Bytes) : Formed :=
  let k := spanWhile isLowerCont xs
  match modeSuffix (xs.drop k) with
  | some n => .token .opname (k + 1 + n)
  | none => .token .lower (k + 1)

private theorem lower_append (b : Nat) (xs ys : Bytes) (sh : Shape) (n : Nat)
    (h : lowerAt xs = .token sh n) (hn : xs.length + 1 ≤ n)
    (hs : Stops sh (b :: xs) ys = true) :
    lowerAt (xs ++ ys) = .token sh (xs.length + 1) := by
  have le := span_le isLowerCont xs
  simp only [lowerAt] at h ⊢
  cases e : modeSuffix (xs.drop (spanWhile isLowerCont xs)) with
  | none =>
    simp only [e, Formed.token.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨stop, mode⟩ := stop_lower hs
    have eq : spanWhile isLowerCont xs = xs.length := by omega
    rw [span_append _ _ _ stop, eq, List.drop_left, mode]
  | some k =>
    simp only [e, Formed.token.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨word, _, stop⟩ := stop_word hs (Or.inl rfl)
    have len := (mode_bound e).2
    rw [List.length_drop] at len
    rw [span_append _ _ _ stop, List.drop_append_of_le_length le, mode_append _ _ word e]
    have eq : spanWhile isLowerCont xs + 1 + k = xs.length + 1 := by omega
    exact congrArg (Formed.token .opname) eq

private def quoteAt (pos b : Nat) (xs : Bytes) : Formed :=
  match scanQuoted b pos (xs.length + 1) (pos + 1) xs with
  | .defect r s e what => .defect r s e what
  | .closed k =>
    if b == 39 then .token .chr (k + 2 + spanWhile isWordByte (xs.drop (k + 1)))
    else .token .str (k + 2)

private theorem quoted_append (pos b : Nat) (hb : b < 128) (xs ys : Bytes) (sh : Shape) (n : Nat)
    (h : quoteAt 0 b xs = .token sh n) (hn : xs.length + 1 ≤ n)
    (hs : Stops sh (b :: xs) ys = true) :
    quoteAt pos b (xs ++ ys) = .token sh (xs.length + 1) := by
  unfold quoteAt at h ⊢
  cases e : scanQuoted b 0 (xs.length + 1) (0 + 1) xs with
  | defect => simp [e] at h
  | closed k =>
    obtain ⟨le, eq⟩ := quote_append b hb pos xs ys k e
    simp only [e] at h
    simp only [eq]
    split at h
    · rename_i chr
      obtain ⟨rfl, rfl⟩ := Formed.token.inj h
      have bound := span_le isWordByte (xs.drop (k + 1))
      rw [List.length_drop] at bound
      rw [ite_eq_left chr, List.drop_append_of_le_length le,
        span_append _ _ _ (stop_word hs (Or.inr rfl)).2.1]
      exact congrArg (Formed.token .chr) (by omega)
    · rename_i str
      obtain ⟨rfl, rfl⟩ := Formed.token.inj h
      rw [ite_eq_right str]
      exact congrArg (Formed.token .str) (by omega)

private theorem first_ascii {b pos n : Nat} {xs : Bytes} {sh : Shape}
    (h : formAt pos (b :: xs) = .token sh n) : b < 128 := by
  simp only [formAt] at h
  cases hu : utf8Length (b :: xs) with
  | none => simp [hu] at h
  | some k =>
    simp only [hu] at h
    by_cases large : k > 1
    · rw [ite_eq_left large] at h
      contradiction
    · exact ascii_of_utf hu large

/-- If the first cursor covers the entire spelling in isolation, it
covers exactly that spelling again under the stop condition. -/
private theorem extend (pos b : Nat) (xs ys : Bytes) (sh : Shape) (n : Nat)
    (h : formAt 0 (b :: xs) = .token sh n) (hn : xs.length + 1 ≤ n)
    (hs : Stops sh (b :: xs) ys = true) :
    formAt pos (b :: (xs ++ ys)) = .token sh (xs.length + 1) := by
  have hb := first_ascii h
  obtain ⟨slash, neg, minus⟩ := dispatch b xs ys sh n h hs
  simp only [formAt, utf_ascii hb, show ¬ (1 : Nat) > 1 by decide, ↓reduceIte] at h ⊢
  rw [slash, neg, minus]
  by_cases control : isControl b = true
  · rw [ite_eq_left control] at h
    contradiction
  rw [ite_eq_right control] at h ⊢
  by_cases comment : (b == 47 && (xs.head? == some 47 || xs.head? == some 42)) = true
  · rw [ite_eq_left comment] at h
    contradiction
  rw [ite_eq_right comment] at h ⊢
  by_cases space : (b == 32) = true
  · rw [ite_eq_left space] at h
    contradiction
  rw [ite_eq_right space] at h ⊢
  by_cases lf : (b == 10) = true
  · rw [ite_eq_left lf] at h
    contradiction
  rw [ite_eq_right lf] at h ⊢
  by_cases lower : isLowerByte b = true
  · rw [ite_eq_left lower] at h ⊢
    exact lower_append b xs ys sh n h hn hs
  rw [ite_eq_right lower] at h ⊢
  by_cases upper : isUpperByte b = true
  · rw [ite_eq_left upper] at h
    obtain ⟨rfl, rfl⟩ := Formed.token.inj h
    have stop : spanWhile isUpperCont ys = 0 := by
      cases ys with
      | nil => rfl
      | cons y ys =>
        have he : isUpperCont y = false := by simpa [Stops] using hs
        simp [spanWhile, he]
    rw [ite_eq_left upper, span_append _ _ _ stop]
    have := span_le isUpperCont xs
    exact congrArg (Formed.token .upper) (by omega)
  rw [ite_eq_right upper] at h ⊢
  by_cases label : (b == 64) = true
  · rw [ite_eq_left label] at h ⊢
    cases xs with
    | nil => contradiction
    | cons c cs =>
      simp only [List.cons_append]
      dsimp only at h
      split at h
      · rename_i start
        obtain ⟨rfl, rfl⟩ := Formed.token.inj h
        have stop : spanWhile isLowerCont ys = 0 := by
          cases ys with
          | nil => rfl
          | cons y ys =>
            have he : isLowerCont y = false := by simpa [Stops] using hs
            simp [spanWhile, he]
        rw [ite_eq_left start, span_append _ _ _ stop]
        have := span_le isLowerCont cs
        rw [List.length_cons] at hn ⊢
        exact congrArg (Formed.token .label) (by omega)
      · contradiction
  rw [ite_eq_right label] at h ⊢
  by_cases digit : isDigitByte b = true
  · rw [ite_eq_left digit] at h
    obtain ⟨rfl, rfl⟩ := Formed.token.inj h
    rw [ite_eq_left digit, stop_num b xs ys [b] hs]
    have := num_le b xs
    exact congrArg (Formed.token .num) (by omega)
  rw [ite_eq_right digit] at h ⊢
  by_cases negative : (b == 45 && (xs.head?.map isDigitByte).getD false) = true
  · rw [ite_eq_left negative] at h ⊢
    cases xs with
    | nil => simp at negative
    | cons d ds =>
      obtain ⟨rfl, rfl⟩ := Formed.token.inj h
      simp only [List.cons_append, stop_num d ds ys [b, d] hs]
      have := num_le d ds
      rw [List.length_cons] at hn ⊢
      exact congrArg (Formed.token .num) (by omega)
  rw [ite_eq_right negative] at h ⊢
  by_cases op : (b == 43 || b == 42 || b == 47 || b == 37 ||
      (b == 45 && xs.head? != some 62)) = true
  · rw [ite_eq_left op] at h
    obtain ⟨rfl, rfl⟩ := Formed.token.inj h
    rw [ite_eq_left op, span_append _ _ _ (stop_operator hs)]
    have := span_le isLowerByte xs
    exact congrArg (Formed.token .oper) (by omega)
  rw [ite_eq_right op] at h ⊢
  by_cases quoted : (b == 39 || b == 34) = true
  · rw [ite_eq_left quoted] at h ⊢
    exact quoted_append pos b hb xs ys sh n h hn hs
  rw [ite_eq_right quoted] at h ⊢
  split at h
  · rename_i two
    obtain ⟨rfl, rfl⟩ := Formed.token.inj h
    rw [punct_test b xs ys hs, ite_eq_left two]
    have ne : xs ≠ [] := by
      intro e
      subst xs
      change compoundPunct.contains (asciiText [b]) = true at two
      rw [single_not_compound] at two
      contradiction
    have : xs.length ≠ 0 := by simpa using ne
    exact congrArg (Formed.token .punct) (by omega)
  rename_i two
  split at h
  · contradiction
  rename_i bang
  split at h
  · rename_i single
    obtain ⟨rfl, rfl⟩ := Formed.token.inj h
    rw [punct_test b xs ys hs, ite_eq_right two, ite_eq_right bang, ite_eq_left single]
    exact congrArg (Formed.token .punct) (by omega)
  · contradiction

private theorem text_ne_nil (t : Tok) (ht : t.shaped = true) : bytesOf t.text ≠ [] := by
  obtain ⟨n, he, _⟩ := shaped_head t ht
  intro h
  rw [h] at he
  contradiction

theorem form_before (x : Tok) (ht : x.shaped = true) (ys : Bytes)
    (hs : Stops x.shape (bytesOf x.text) ys = true) (pos : Nat) :
    formAt pos (bytesOf x.text ++ ys) = .token x.shape (bytesOf x.text).length := by
  obtain ⟨n, he, le, _⟩ := shaped_head x ht
  cases h : bytesOf x.text with
  | nil => exact False.elim (text_ne_nil x ht h)
  | cons b bs =>
    rw [h] at he le hs
    exact extend pos b bs ys x.shape n he le hs

/-! ## A numeric spelling before a range -/

/-- A final dot is in the part after the last underscore. -/
private theorem suffix_dot (cs body : List Char) (s : String)
    (h : splitSuffix (cs ++ ['.']) = some (body, s)) : '.' ∈ s.toList := by
  simp only [splitSuffix, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append] at h
  split at h
  · contradiction
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [chars_list]
    simp

private theorem generic_no_dot (cs : List Char) (dot : '.' ∈ cs) (c : Char) (rest : List Char)
    (he : cs = c :: rest) : ¬ (c.isUpper && rest.all (fun x => x.isAlpha || x.isDigit)) = true := by
  rw [he, List.mem_cons] at dot
  intro h
  rw [Bool.and_eq_true] at h
  rcases dot with rfl | m
  · exact Bool.false_ne_true h.1
  · exact Bool.false_ne_true (List.all_eq_true.mp h.2 '.' m)

private theorem numeric_dot (text : String) (cs : List Char) (endDot : text.toList = cs ++ ['.']) :
    numericShape text = none := by
  unfold numericShape
  rw [endDot]
  cases splitEq : splitSuffix (cs ++ ['.']) with
  | none => rfl
  | some parts =>
    obtain ⟨body, s⟩ := parts
    have dot := suffix_dot cs body s splitEq
    have ints : intSuffixes.find? (fun p => p.1 == s) = none := by
      rw [List.find?_eq_none]
      intro p hp e
      have free : ∀ q ∈ intSuffixes, '.' ∉ q.1.toList := by decide +kernel
      exact free p hp (by rw [beq_iff_eq.mp e]; exact dot)
    have floats : floatFormat? s = none := by
      unfold floatFormat?
      split
      · exact False.elim ((by decide +kernel : '.' ∉ "f32".toList) dot)
      · exact False.elim ((by decide +kernel : '.' ∉ "f64".toList) dot)
      · rfl
    simp only [ints, floats, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split
    · apply ite_eq_right
      exact generic_no_dot _ dot _ _ (by assumption)
    · apply ite_eq_right
      exact generic_no_dot _ dot _ _ (by assumption)
    · rfl

private theorem last_split (xs : Bytes) (e : xs.getLast? = some 46) : ∃ pre, xs = pre ++ [46] := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => exact ⟨[], congrArg (fun n => [n]) (Option.some.inj e)⟩
    | cons c cs =>
      obtain ⟨pre, hp⟩ := ih e
      exact ⟨b :: pre, congrArg (List.cons b) hp⟩

private theorem numeric_end (x : Tok) (ht : x.shaped = true) (hn : x.shape = .num)
    (hv : satisfies x .digits = true ∨ satisfies x .literal = true) :
    (bytesOf x.text).getLast? ≠ some 46 := by
  intro last
  obtain ⟨pre, hp⟩ := last_split _ last
  obtain ⟨_, _, _, txt⟩ := shaped_head x ht
  have dot : x.text.toList = pre.map Char.ofNat ++ ['.'] := by
    rw [hp] at txt
    rw [← txt, ascii_list, List.map_append]
    rfl
  rcases hv with hd | hl
  · simp only [satisfies, Bool.and_eq_true] at hd
    exact Bool.false_ne_true (List.all_eq_true.mp hd.2 '.' (by simp [dot]))
  · simp only [satisfies, literalShape?, hn, numeric_dot _ _ dot, Option.isSome_none] at hl
    contradiction

/-! ## What the terminal restrictions say about the tokens -/

private theorem shape_text {x : Tok} (h : x.shaped = true) {s : String} (e : x.text = s)
    {sh : Shape} {k : Nat} (formed : formAt 0 (bytesOf s) = .token sh k) : x.shape = sh := by
  obtain ⟨n, he, _⟩ := shaped_head x h
  rw [e, formed] at he
  exact (Formed.token.inj he).1.symm

private theorem fixed_only {x : Tok} {a : Terminal} (h : satisfies x a = true)
    (hs : x.shape = .punct ∨ x.shape = .oper) : a = .fixed x.text := by
  cases a with
  | fixed s => exact congrArg Terminal.fixed (beq_iff_eq.mp h).symm
  | _ => rcases hs with hs | hs <;> simp [satisfies, hs, literalShape?] at h

private theorem fixed_at {x : Tok} {a : Terminal} (ht : x.shaped = true) (ha : satisfies x a = true)
    {s : String} (e : x.text = s) {sh : Shape} {k : Nat}
    (formed : formAt 0 (bytesOf s) = .token sh k) (hs : sh = .punct ∨ sh = .oper) :
    a = .fixed s := by
  rw [fixed_only ha (by rw [shape_text ht e formed]; exact hs), e]

private theorem name_shape {x : Tok} {a : Terminal} (ha : satisfies x a = true)
    (hn : fieldName a = true) : x.shape = .lower ∨ x.shape = .upper := by
  simp only [fieldName, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with rfl | rfl <;> simp [satisfies] at ha <;> simp [ha]

private theorem place_not_num {x : Tok} {a : Terminal} (ht : x.shaped = true)
    (ha : satisfies x a = true) (hp : placeEnd a = true) : x.shape ≠ .num := by
  simp only [placeEnd, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ((h | rfl) | rfl) | rfl
  · rcases name_shape ha h with e | e <;> simp [e]
  all_goals
    simp only [satisfies, beq_iff_eq] at ha
    have eq := shape_text ht ha (sh := .punct) (k := 1) rfl
    simp [eq]

private theorem range_last {x : Tok} {a : Terminal} (ht : x.shaped = true)
    (ha : satisfies x a = true) (hp : rangeEnd a = true) (hn : x.shape = .num) :
    (bytesOf x.text).getLast? ≠ some 46 := by
  simp only [rangeEnd, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with (((h | rfl) | rfl) | rfl) | rfl
  · exact False.elim (place_not_num ht ha h hn)
  · exact numeric_end x ht hn (Or.inr ha)
  · exact numeric_end x ht hn (Or.inl ha)
  all_goals
    simp only [satisfies, beq_iff_eq] at ha
    rw [ha]
    decide +kernel

private theorem after_dot {x y : Tok} (hx : x.shaped = true) (h : Compatible x y)
    (eq : x.text = ".") : y.shape = .lower ∨ y.shape = .upper := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  have ea := fixed_at hx ha eq (sh := .punct) (k := 1) rfl (Or.inl rfl)
  apply name_shape hb
  simp only [pairSafe, hazards, List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at hp
  have first := hp.1
  simpa [ea] using first

private theorem before_dot {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (eq : y.text = ".") : x.shape ≠ .num := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  have eb := fixed_at hy hb eq (sh := .punct) (k := 1) rfl (Or.inl rfl)
  apply place_not_num hx ha
  simp only [pairSafe, hazards, List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at hp
  simpa [eb] using hp.2.1

private theorem before_range {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (eq : y.text = "..") (hn : x.shape = .num) :
    (bytesOf x.text).getLast? ≠ some 46 := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  have eb := fixed_at hy hb eq (sh := .punct) (k := 2) rfl (Or.inl rfl)
  refine range_last hx ha ?_ hn
  simp only [pairSafe, hazards, List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at hp
  simpa [eb] using hp.2.2.1

private theorem before_gt {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (eq : y.text = ">") : x.text ≠ "-" ∧ x.text ≠ "=" := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  have eb := fixed_at hy hb eq (sh := .punct) (k := 1) rfl (Or.inl rfl)
  rw [eb] at hp
  constructor
  · intro he
    rw [fixed_at hx ha he (sh := .oper) (k := 1) rfl (Or.inr rfl)] at hp
    exact (by decide +kernel : pairSafe (.fixed "-") (.fixed ">") ≠ true) hp
  · intro he
    rw [fixed_at hx ha he (sh := .punct) (k := 1) rfl (Or.inl rfl)] at hp
    exact (by decide +kernel : pairSafe (.fixed "=") (.fixed ">") ≠ true) hp

private theorem before_colon {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (eq : y.text = ":" ∨ y.text = "::") : x.text ≠ ":" := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  intro he
  rw [fixed_at hx ha he (sh := .punct) (k := 1) rfl (Or.inl rfl)] at hp
  rcases eq with e | e
  · rw [fixed_at hy hb e (sh := .punct) (k := 1) rfl (Or.inl rfl)] at hp
    exact (by decide +kernel : pairSafe (.fixed ":") (.fixed ":") ≠ true) hp
  · rw [fixed_at hy hb e (sh := .punct) (k := 2) rfl (Or.inl rfl)] at hp
    exact (by decide +kernel : pairSafe (.fixed ":") (.fixed "::") ≠ true) hp

/-- An initial equals sign forms one of just three fixed terminals. -/
private theorem after_lt {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (eq : x.text = "<") (bs : Bytes) (head : bytesOf y.text = 61 :: bs) :
    False := by
  obtain ⟨a, b, ha, hb, hp⟩ := h
  rw [fixed_at hx ha eq (sh := .punct) (k := 1) rfl (Or.inl rfl)] at hp
  obtain ⟨n, he, hn, txt⟩ := shaped_head y hy
  rw [head] at he hn txt
  have dispatchEq : formAt 0 (61 :: bs) =
      (if compoundPunct.contains (asciiText ((61 :: bs).take 2)) then Formed.token .punct 2
       else .token .punct 1) := by rfl
  rw [dispatchEq] at he
  split at he
  · rename_i two
    obtain ⟨hs, rfl⟩ := Formed.token.inj he
    rw [List.take_of_length_le hn, txt] at two
    rw [fixed_only hb (Or.inl hs.symm)] at hp
    have all : ∀ s ∈ compoundPunct, (bytesOf s).head? = some 61 →
        pairSafe (.fixed "<") (.fixed s) ≠ true := by decide +kernel
    exact all y.text (List.contains_iff_mem.mp two) (by rw [head]; rfl) hp
  · obtain ⟨hs, rfl⟩ := Formed.token.inj he
    have e : bs = [] := by
      rw [List.length_cons] at hn
      have : bs.length = 0 := by omega
      simpa using this
    subst bs
    rw [fixed_only hb (Or.inl hs.symm), ← txt] at hp
    exact (by decide +kernel : pairSafe (.fixed "<") (.fixed "=") ≠ true) hp

/-! ## Attached tokens -/

private theorem ascii_code : ∀ b ∈ List.range 128, (Char.ofNat b).toNat = b := by
  decide +kernel

private theorem pair_bytes {a b : Nat} (ha : a < 128) (hb : b < 128) :
    bytesOf (asciiText [a, b]) = [a, b] := by
  rw [bytesOf, ascii_list]
  simp only [List.map_cons, List.map_nil, ascii_code a (List.mem_range.mpr ha),
    ascii_code b (List.mem_range.mpr hb)]

private theorem one_text {x : Tok} (hx : x.shaped = true) {a : Nat} (e : bytesOf x.text = [a]) :
    x.text = asciiText [a] := by
  obtain ⟨_, _, _, he⟩ := shaped_head x hx
  rw [e] at he
  exact he.symm

/-- Read the two bytes of a possible compound back from the table. Both
bytes are ASCII because they begin shaped tokens or layout whitespace. -/
private theorem punct_stops {x : Tok} (hx : x.shaped = true) (b : Nat) (rest : Bytes)
    (hb : b < 128)
    (gt : b = 62 → x.text ≠ "-" ∧ x.text ≠ "=")
    (eq : b = 61 → x.text ≠ "=" ∧ x.text ≠ "!" ∧ x.text ≠ "<" ∧ x.text ≠ ">")
    (dot : b = 46 → x.text ≠ ".") (colon : b = 58 → x.text ≠ ":") :
    Stops .punct (bytesOf x.text) (b :: rest) = true := by
  cases e : bytesOf x.text with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | cons => rfl
    | nil =>
      obtain ⟨n, he, _⟩ := shaped_head x hx
      rw [e] at he
      have ha := first_ascii he
      have tx := one_text hx e
      have table : ∀ s ∈ compoundPunct,
          bytesOf s ∈ [[45, 62], [61, 62], [46, 46], [61, 61], [33, 61],
            [60, 61], [62, 61], [58, 58]] := by decide +kernel
      change (!compoundPunct.contains (asciiText [a, b])) = true
      cases hc : compoundPunct.contains (asciiText [a, b]) with
      | false => rfl
      | true =>
        have mem := table _ (List.contains_iff_mem.mp hc)
        rw [pair_bytes ha hb] at mem
        simp at mem
        rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim ((gt rfl).1 tx)
        · exact False.elim ((gt rfl).2 tx)
        · exact False.elim (dot rfl tx)
        · exact False.elim ((eq rfl).1 tx)
        · exact False.elim ((eq rfl).2.1 tx)
        · exact False.elim ((eq rfl).2.2.1 tx)
        · exact False.elim ((eq rfl).2.2.2 tx)
        · exact False.elim (colon rfl tx)

private theorem head_bytes {x : Tok} (hx : x.shaped = true) :
    ∃ b bs, bytesOf x.text = b :: bs ∧ b < 128 := by
  obtain ⟨_, he, _⟩ := shaped_head x hx
  cases e : bytesOf x.text with
  | nil => exact False.elim (text_ne_nil x hx e)
  | cons b bs =>
    rw [e] at he
    exact ⟨b, bs, rfl, first_ascii he⟩

private theorem dot_head {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (bs : Bytes) (head : bytesOf y.text = 46 :: bs) : x.text ≠ "." := by
  intro eq
  obtain ⟨n, he, _⟩ := shaped_head y hy
  rw [head] at he
  have p : formAt 0 (46 :: bs) =
      (if compoundPunct.contains (asciiText ((46 :: bs).take 2)) then Formed.token .punct 2
       else .token .punct 1) := by rfl
  rw [p] at he
  have ep : Shape.punct = y.shape := by split at he <;> exact (Formed.token.inj he).1
  rcases after_dot hx h eq with e | e <;> rw [e] at ep <;> contradiction

private theorem left_stop {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (left : leftAttach.contains x.text = true) (tail : Bytes) :
    Stops x.shape (bytesOf x.text) (bytesOf y.text ++ tail) = true := by
  have mem := List.contains_iff_mem.mp left
  have punct : x.shape = .punct := by
    simp only [leftAttach, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e | e | e | e | e | e | e
    all_goals first
      | exact shape_text hx e (k := 1) rfl
      | exact shape_text hx e (k := 2) rfl
  have others : ∀ s ∈ leftAttach, s ≠ "-" ∧ s ≠ "=" ∧ s ≠ "!" ∧ s ≠ ">" ∧ s ≠ ":" := by
    decide +kernel
  obtain ⟨minus, equal, bang, gt, colon⟩ := others _ mem
  obtain ⟨b, bs, he, hb⟩ := head_bytes hy
  rw [punct, he, List.cons_append]
  apply punct_stops hx b _ hb
  · exact fun _ => ⟨minus, equal⟩
  · intro be
    subst b
    exact ⟨equal, bang, fun lt => after_lt hx hy h lt bs he, gt⟩
  · intro be
    subst b
    exact dot_head hx hy h bs he
  · exact fun _ => colon

/-- The right attachment set and both whitespace bytes have these
properties. Only a dot can start a mode suffix or continue a number. -/
private def boundaryByte (b : Nat) : Bool :=
  decide (b < 128) && !isWordByte b && b != 43 && b != 45 && b != 42 && b != 47 && b != 61

private theorem boundary_stop {x : Tok} (hx : x.shaped = true) (b : Nat) (rest : Bytes)
    (safe : boundaryByte b = true)
    (gt : b = 62 → x.text ≠ "-" ∧ x.text ≠ "=")
    (colon : b = 58 → x.text ≠ ":") (dot : b = 46 → x.text ≠ ".")
    (mode : b = 46 → x.shape = .lower → modeSuffix (46 :: rest) = none)
    (num : b = 46 → x.shape = .num →
      rest.head? = some 46 ∧ (bytesOf x.text).getLast? ≠ some 46) :
    Stops x.shape (bytesOf x.text) (b :: rest) = true := by
  simp only [boundaryByte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne] at safe
  obtain ⟨⟨⟨⟨⟨⟨hb, hw⟩, plus⟩, minus⟩, star⟩, slash⟩, eq⟩ := safe
  have bits := hw
  unfold isWordByte at bits
  obtain ⟨h1, under⟩ := or_clear bits
  obtain ⟨letter, digit⟩ := or_clear h1
  have lower := (or_clear (show (isLowerByte b || isUpperByte b) = false from letter)).1
  have lc : isLowerCont b = false := by simp [isLowerCont, lower, digit, under]
  have uc : isUpperCont b = false := by simp [isUpperCont, letter, digit]
  cases hs : x.shape with
  | punct => exact punct_stops hx _ _ hb gt (fun he => False.elim (eq he)) dot colon
  | lower =>
    have m : modeSuffix (b :: rest) = none := by
      by_cases e : b = 46
      · subst b; exact mode rfl hs
      · simp [modeSuffix, e]
    simp [Stops, lc, m]
  | upper => simp [Stops, uc]
  | label => simp [Stops, lc]
  | chr | opname => simp [Stops, hw]
  | str => rfl
  | oper =>
    have ok : bytesOf x.text ≠ [45] ∨ b ≠ 62 := by
      by_cases e : b = 62
      · exact Or.inl (fun w => (gt e).1 (one_text hx w))
      · exact Or.inr e
    simp only [Stops, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne]
    exact ⟨⟨lower, ok.imp id (fun ne => ⟨digit, ne⟩)⟩, Or.inr ⟨slash, star⟩⟩
  | num =>
    simp only [Stops, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨hw, plus⟩, minus⟩, ?_⟩
    by_cases e : b = 46
    · exact Or.inr (num e hs)
    · exact Or.inl e

private theorem whitespace_stop {x : Tok} (hx : x.shaped = true) (b : Nat) (rest : Bytes)
    (ws : b = 10 ∨ b = 32) : Stops x.shape (bytesOf x.text) (b :: rest) = true := by
  rcases ws with rfl | rfl <;> apply boundary_stop hx <;> first | decide | (intro h; contradiction)

private theorem right_heads : ∀ s ∈ rightAttach,
    let b := (bytesOf s).headD 0
    boundaryByte b = true ∧ (b = 62 → s = ">") ∧ (b = 58 → s = ":" ∨ s = "::") ∧
      (b = 46 → s = "." ∨ s = "..") := by
  decide +kernel

private theorem right_stop {x y : Tok} (hx : x.shaped = true) (hy : y.shaped = true)
    (h : Compatible x y) (right : rightAttach.contains y.text = true) (tail : Bytes)
    (mode : y.text = "." → x.shape = .lower → modeSuffix (46 :: tail) = none) :
    Stops x.shape (bytesOf x.text) (bytesOf y.text ++ tail) = true := by
  obtain ⟨b, bs, he, _⟩ := head_bytes hy
  have hh := right_heads _ (List.contains_iff_mem.mp right)
  rw [he] at hh
  obtain ⟨safe, gt, colon, dot⟩ := hh
  rw [he, List.cons_append]
  apply boundary_stop hx b _ safe
  · exact fun be => before_gt hx hy h (gt be)
  · exact fun be => before_colon hx hy h (colon be)
  · intro be
    subst b
    exact dot_head hx hy h bs he
  · intro be low
    rcases dot be with one | two
    · rw [one] at he
      have empty : [] = bs := (List.cons.inj (show [46] = b :: bs from he)).2
      subst bs
      exact mode one low
    · rw [two] at he
      have also : [46] = bs := (List.cons.inj (show [46, 46] = b :: bs from he)).2
      subst bs
      rfl
  · intro be numeric
    rcases dot be with one | two
    · exact False.elim (before_dot hx hy h one numeric)
    · rw [two] at he
      have also : [46] = bs := (List.cons.inj (show [46, 46] = b :: bs from he)).2
      subst bs
      exact ⟨rfl, before_range hx hy h two numeric⟩

/-! ## A dot and the token after it -/

private theorem read_first {bs : Bytes} {x : Tok} {xs : List Tok} (read : Reads bs (x :: xs))
    {sh : Shape} {n : Nat} (h : formAt 0 bs = .token sh n) :
    x.shape = sh ∧ x.text = asciiText (bs.take n) := by
  obtain ⟨ts, eq, out⟩ := read 0 (bs.length + 1) (by omega)
  cases bs with
  | nil => contradiction
  | cons b bs =>
    simp only [formTokens, h] at eq
    split at eq
    · obtain rfl := Except.ok.inj eq
      rw [List.map_cons, List.map_cons] at out
      have e := (List.cons.inj out).1.symm
      exact ⟨congrArg Tok.shape e, congrArg Tok.text e⟩
    · contradiction

private theorem lower_dispatch (b : Nat) (rest : Bytes) (hb : isLowerByte b = true) :
    formAt 0 (b :: rest) = lowerAt rest := by
  have bounds := hb
  simp only [isLowerByte, Bool.and_eq_true, decide_eq_true_eq] at bounds
  have ascii : b < 128 := by omega
  have control : isControl b = false := by
    simp [isControl, show ¬ b < 32 by omega, show b ≠ 127 by omega]
  have slash : (b == 47) = false := beq_eq_false_iff_ne.mpr (by omega)
  have space : (b == 32) = false := beq_eq_false_iff_ne.mpr (by omega)
  have lf : (b == 10) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [formAt, utf_ascii ascii, show ¬ (1 : Nat) > 1 by decide, control, slash,
    space, lf, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A mode word followed by a non-word byte is an entire lower word or
the base of an operation name. The field grammar excludes the latter. -/
private theorem read_mode {z : Tok} {zs : List Tok} {w : String} {rest : Bytes}
    (hw : w ∈ modeWords) (stop : wordHead rest = false)
    (read : Reads (bytesOf w ++ rest) (z :: zs)) :
    z.shape = .opname ∨ z.text = w := by
  have round : ∀ s ∈ modeWords, asciiText (bytesOf s) = s := by decide +kernel
  have txt := round _ hw
  obtain ⟨_, all, low⟩ := mode_bytes w hw
  have stop' : spanWhile isLowerCont rest = 0 := by
    have e : Stops .opname [] rest = true := by
      cases rest with
      | nil => rfl
      | cons b bs =>
        change isWordByte b = false at stop
        simp [Stops, stop]
    exact (stop_word e (Or.inl rfl)).2.2
  cases e : bytesOf w with
  | nil =>
    rw [e] at low
    contradiction
  | cons b bs =>
    rw [e] at txt low read all
    rw [List.all_cons, Bool.and_eq_true] at all
    rw [List.cons_append] at read
    have hf := lower_dispatch b (bs ++ rest) low
    simp only [lowerAt, span_append _ _ _ stop', span_all _ _ all.2, List.drop_left] at hf
    split at hf
    · exact Or.inl (read_first read hf).1
    · right
      have text := (read_first read hf).2
      change z.text = asciiText (((b :: bs) ++ rest).take (b :: bs).length) at text
      rw [List.take_left] at text
      exact text.trans txt

private theorem no_mode {x y : Tok} (hy : y.shaped = true) (ys : List Piece)
    (neighbors' : Neighbors (y :: ys.map Piece.tok))
    (free : modeStepFree (x :: y :: ys.map Piece.tok) = true)
    (p : Piece) (read : Reads (laid (some p) ys) (ys.map Piece.tok))
    (dot : y.text = ".") (low : x.shape = .lower) :
    modeSuffix (46 :: laid (some p) ys) = none := by
  cases ys with
  | nil => rfl
  | cons z zs =>
    cases e : modeSuffix (46 :: laid (some p) (z :: zs)) with
    | none => rfl
    | some n =>
      obtain ⟨w, hw, rest, bytes, stop, _⟩ := mode_parts e
      rw [(List.cons.inj bytes).2] at read
      rw [List.map_cons] at read neighbors' free
      rcases read_mode hw stop read with op | text
      · rcases after_dot hy neighbors'.1 dot with e | e <;> rw [op] at e <;> contradiction
      · simp [modeStepFree, low, dot, text] at free
        exact False.elim (free.1 hw)

/-! ## Reading the complete layout -/

private theorem skip_gap (prev : Option Piece) (x : Piece) (hx : x.tok.shaped = true)
    (xs : List Piece)
    (h : Reads (bytesOf x.tok.text ++ laid (some x) xs) (x.tok :: xs.map Piece.tok)) :
    Reads (laid prev (x :: xs)) ((x :: xs).map Piece.tok) := by
  have space : spanWhile (· == 32) (bytesOf x.tok.text ++ laid (some x) xs) = 0 := by
    obtain ⟨b, bs, e, _⟩ := head_bytes hx
    have ne : b ≠ 32 := by
      intro eq
      subst b
      obtain ⟨n, he, _⟩ := shaped_head _ hx
      rw [e] at he
      change Formed.trivia (spanWhile (· == 32) (32 :: bs)) = .token x.tok.shape n at he
      contradiction
    simp [e, spanWhile, ne]
  rw [laid, List.map_cons]
  cases prev with
  | none => exact h
  | some p =>
    rcases gap_cases p x with ⟨empty, _⟩ | single | ⟨d, line | blank⟩
    · rw [empty]; exact h
    · rw [single]; exact read_spaces h space 1
    · rw [line, List.cons_append]
      exact read_lf (read_spaces h space d)
    · rw [blank, List.cons_append, List.cons_append]
      exact read_lf (read_lf (read_spaces h space d))

/-- For the mode-suffix test one token of lookahead beyond a dot is
needed. Keep the reading of the bytes after the first piece as well. -/
private def TailRead : List Piece → Prop
  | [] => True
  | p :: ps => Reads (laid (some p) ps) (ps.map Piece.tok)

private theorem free_tail (x : Tok) (ts : List Tok) (h : modeStepFree (x :: ts) = true) :
    modeStepFree ts = true := by
  cases ts with
  | nil => simp [modeStepFree]
  | cons y ts =>
    cases ts with
    | nil => simp [modeStepFree]
    | cons z zs =>
      rw [modeStepFree, Bool.and_eq_true] at h
      exact h.2

private theorem layout_stop (x : Piece) (xs : List Piece) (hx : x.tok.shaped = true)
    (shaped : ∀ t ∈ xs.map Piece.tok, t.shaped = true)
    (pairs : Neighbors (x.tok :: xs.map Piece.tok))
    (free : modeStepFree (x.tok :: xs.map Piece.tok) = true)
    (tail : TailRead xs) :
    Stops x.tok.shape (bytesOf x.tok.text) (laid (some x) xs) = true := by
  cases xs with
  | nil => exact whitespace_stop hx 10 [] (Or.inl rfl)
  | cons y ys =>
    rw [List.map_cons] at shaped pairs free
    have hy := shaped y.tok (by simp)
    rw [laid]
    rcases gap_cases x y with ⟨empty, left | right⟩ | single | ⟨d, line | blank⟩
    · rw [empty, List.nil_append]
      exact left_stop hx hy pairs.1 left _
    · rw [empty, List.nil_append]
      exact right_stop hx hy pairs.1 right _ (no_mode hy ys pairs.2 free y tail)
    · rw [single, List.cons_append]
      exact whitespace_stop hx 32 _ (Or.inr rfl)
    · rw [line, List.cons_append]
      exact whitespace_stop hx 10 _ (Or.inl rfl)
    · rw [blank, List.cons_append]
      exact whitespace_stop hx 10 _ (Or.inl rfl)

theorem reads_layout (ps : List Piece) (shaped : ∀ t ∈ ps.map Piece.tok, t.shaped = true)
    (pairs : Neighbors (ps.map Piece.tok)) (free : modeStepFree (ps.map Piece.tok) = true) :
    ∀ prev, Reads (laid prev ps) (ps.map Piece.tok) ∧ TailRead ps := by
  induction ps with
  | nil =>
    intro prev
    refine ⟨read_lf (bs := []) ?_, True.intro⟩
    intro pos fuel _
    exact ⟨[], by simp [formTokens], rfl⟩
  | cons x xs ih =>
    intro prev
    rw [List.map_cons] at shaped pairs free
    have hx := shaped x.tok (by simp)
    have ht : ∀ t ∈ xs.map Piece.tok, t.shaped = true :=
      fun t h => shaped t (List.mem_cons_of_mem _ h)
    obtain ⟨read, tail⟩ := ih ht (neighbors_tail pairs) (free_tail _ _ free) (some x)
    have stop := layout_stop x xs hx ht pairs free tail
    obtain ⟨_, _, _, txt⟩ := shaped_head _ hx
    have h := read_token (x := x.tok) _ (text_ne_nil _ hx) txt (form_before _ hx _ stop) read
    exact ⟨skip_gap prev x hx xs h, read⟩

end RenderLex

open RenderLex in
/-- Rendering and raw formation preserve the shapes, spellings and order
of a derivation's tokens. Their source offsets can change. -/
theorem renderLexes_of (hd : GrammarDataLiteral) (hb : GrammarTablesBounded)
    (hf : FirstSound) (hl : LoweringExact) : RenderLexes := by
  intro kind t ht shaped free
  have pairs := neighbors hd hb hf hl kind t ht
  have tokens := forest_tokens ht
  rw [← tokens] at shaped free pairs
  have read := (reads_layout _ shaped pairs free none).1
  rw [tokens] at read
  rw [rendering, layout_bytes, show bytesOf "" = [] from rfl, List.nil_append, formSegment]
  exact read _ _ (Nat.lt_succ_self _)

end Kernel
