import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.RenderLexTables

/-!
# The proof that a rendering forms its tokens again

Proves `RenderLexes`: the canonical rendering of a start production's tree
over shaped tokens, naming no field by a mode word, forms its tokens again. It
may take `LexShaped`, `GrammarDataLiteral`, `GrammarTablesBounded`,
`FirstSound`, `FollowSound` and `LoweringExact` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L2.md`, "The pieces
of the proofs", names every piece's statements and premises.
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

private theorem last_append_cons (xs : List Tok) (y : Tok) (ys : List Tok) :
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
  | .leaf _ => rfl
  | .node p ks => by
    rw [renderNode, Tree.tokens]
    exact kids_tokens p d _ pending 0 false false ks

private theorem kids_tokens (p : String) (d : Nat) (splitHeader' : Bool)
    (pending : Option (Nat × Bool)) (inside : Nat) (afterOpen inHeader : Bool) :
    ∀ ks, (renderKids p d splitHeader' pending inside afterOpen inHeader ks).map Piece.tok =
      Tree.tokensList ks
  | [] => rfl
  | .leaf t :: rest => by
    rw [renderKids, Tree.tokensList, Tree.tokens, List.cons_append, List.nil_append]
    repeat' first
      | (rw [List.map_cons]; exact congrArg (List.cons t) (kids_tokens p d _ _ _ _ _ rest))
      | split
  | .node q ks :: rest => by
    rw [renderKids, Tree.tokensList, List.map_append, kids_tokens p d _ _ _ _ _ rest]
    split
    · rw [node_tokens _ _ (.node q ks)]
    · split <;> rw [node_tokens _ _ (.node q ks)]
end

private theorem item_tokens (prev : Option String) :
    ∀ ts, (renderItems prev ts).map Piece.tok = Tree.tokensList ts
  | [] => rfl
  | t :: ts => by
    rw [renderItems, List.map_append, node_tokens, item_tokens _ ts, Tree.tokensList]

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
    rw [layoutText, ih, bytes_append, bytes_append, laid, List.append_assoc, List.append_assoc]
    cases prev with
    | none => rfl
    | some p =>
      cases h : x.brk with
      | none => simp only [gap, h]
      | some brk =>
        obtain ⟨d, blank⟩ := brk
        cases blank <;> simp only [gap, h, Bool.false_eq_true, ↓reduceIte, bytes_append, bytes_spaces] <;> rfl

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
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · rename_i h
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        exact Or.inl ⟨rfl, h.imp And.left And.left⟩
      · exact Or.inr (Or.inl rfl)

end RenderLex

end Kernel
