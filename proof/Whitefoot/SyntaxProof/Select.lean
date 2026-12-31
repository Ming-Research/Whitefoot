module

public import Whitefoot.SyntaxProof.Shared
public import Whitefoot.SyntaxProof.SelectData

/-!
# The proofs of the analysis tables' meaning

Proves `TablesClosed`, outright, and `FirstSound`, `FollowSound` and
`ArmChoiceExact`: a settled table holds each rule's contribution, a lowered
tree's lookahead lies in its symbol's tables, and the recognizer's choice at a
node is the node's rule. It may take `GrammarStrongLL2` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L2.md`, "The pieces
of the proofs", names every piece's statements and premises.

The arguments are general: the kernel evaluates none of the model's tables,
which it cannot (`LEAN-L2.md`, "What the kernel evaluates"), and the facts of
the grammar's own data the arguments need are `SelectData.lean`'s. A round of
`firstStep` or `followStep` only adds strings to a table, so a table it leaves
as it is equals every table between, and each rule's contribution is in it
(`TablesClosed`). A tree's first two terminals then lie in its symbol's
`FIRST_2`, and what follows a child in its node's (`FirstSound`,
`FollowSound`). At a node, its own arm's `SELECT_2` row holds the two
lookahead symbols its tree gives, and an earlier arm whose row matched them
would share a row with it on symbols one token pair can match, which
`strongLL2` excludes (`ArmChoiceExact`).
-/

@[expose] public section


namespace Kernel

namespace SelectProof

/-! ## The constants by their definitions

The tables and the lowered grammar are made irreducible below, so that no
elaboration step evaluates them; these equations are how the proofs read
them. -/

theorem nLa_eq : nLa = eofIndex + 1 := rfl
theorem eofIndex_eq : eofIndex = grammarTerms.length := rfl
theorem termIndex_eq (x : Terminal) : termIndex x = listIndex x grammarTerms := rfl
theorem ntIndex_eq (m : String) : ntIndex m = listIndex m ntNames := rfl
theorem ntNames_eq : ntNames = (bnf.map fun r => r.lhs).eraseDups := rfl
theorem bnf_eq : bnf = grammar.flatMap lowerProduction := rfl
theorem termsArray_eq : termsArray = grammarTerms.toArray := rfl
theorem iRules_toList : iRules.toList = bnf.map indexRule := rfl
theorem first2_eq : first2 = first2?.getD (Array.replicate ntNames.length F2.empty) := rfl
theorem follow2_eq : follow2 = follow2?.getD (Array.replicate ntNames.length F2.empty) := rfl
theorem first2?_eq : first2? = fixpoint firstStep tableFuel (Array.replicate ntNames.length F2.empty) := rfl
theorem startNames_eq : startNames = ["program", "graph_file", "graph_segment"] := rfl

/-- The table `follow2?` starts from: `SOURCE_END` twice at each start
production. -/
def followInit : Array F2 :=
  startNames.foldl (fun acc s => acc.set! (ntIndex s) endEnd) (Array.replicate ntNames.length F2.empty)

theorem follow2?_eq : follow2? = fixpoint followStep tableFuel followInit := rfl

attribute [local irreducible] grammarTerms ntNames bnf iRules termsArray fixedAtoms reservedWords
  first2? follow2? first2 follow2 arms overlapMasks conflicts strongLL2 externalIndices nLa eofIndex
  tableFuel

theorem eof_lt : eofIndex < nLa := by rw [nLa_eq]; omega

/-! ## Arrays and lists -/

theorem getD_lt {α : Type} (xs : Array α) (i : Nat) (d : α) (h : i < xs.size) : xs.getD i d = xs[i] := by
  first
  | exact dite_eq_left h
  | simp [Array.getD, h]
  | simp [h]

theorem getD_ge {α : Type} (xs : Array α) (i : Nat) (d : α) (h : xs.size ≤ i) : xs.getD i d = d := by
  have h' : ¬ i < xs.size := Nat.not_lt.mpr h
  first
  | exact dite_eq_right h'
  | simp [Array.getD, h']
  | simp [h']

theorem lt_of_getD_ne {xs : Array Nat} {i : Nat} (h : xs.getD i 0 ≠ 0) : i < xs.size := by
  rcases Nat.lt_or_ge i xs.size with hlt | hge
  · exact hlt
  · exact absurd (getD_ge xs i 0 hge) h

theorem arr_ext_getD {α : Type} {xs ys : Array α} (d : α) (hs : xs.size = ys.size)
    (h : ∀ i, xs.getD i d = ys.getD i d) : xs = ys := by
  apply Array.ext hs
  intro i h1 h2
  have := h i
  rw [getD_lt xs i d h1, getD_lt ys i d h2] at this
  exact this

theorem size_modify' {α : Type} (xs : Array α) (a : Nat) (g : α → α) : (xs.modify a g).size = xs.size := by
  first
  | exact Array.size_modify ..
  | simp

theorem getD_modify {α : Type} (xs : Array α) (a b : Nat) (g : α → α) (d : α) :
    (xs.modify a g).getD b d = if a = b ∧ b < xs.size then g (xs.getD b d) else xs.getD b d := by
  by_cases hb : b < xs.size
  · rw [getD_lt (xs.modify a g) b d (by rw [size_modify']; exact hb), getD_lt xs b d hb]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left (And.intro rfl hb)]
      first
      | simp [Array.getElem_modify]
      | simp [Array.getElem_modify_self]
      | simp
    · rw [ite_eq_right (show ¬ (a = b ∧ b < xs.size) from fun h => hab h.1)]
      first
      | simp [Array.getElem_modify, hab]
      | simp [Array.getElem_modify_of_ne hab]
      | simp [hab]
  · rw [getD_ge (xs.modify a g) b d (by rw [size_modify']; omega), getD_ge xs b d (by omega),
      ite_eq_right (show ¬ (a = b ∧ b < xs.size) from fun h => hb h.2)]

theorem size_set!' {α : Type} (xs : Array α) (i : Nat) (v : α) : (xs.set! i v).size = xs.size := by
  first
  | exact Array.size_set! ..
  | simp

theorem getD_set! {α : Type} (xs : Array α) (i b : Nat) (v d : α) :
    (xs.set! i v).getD b d = if i = b ∧ b < xs.size then v else xs.getD b d := by
  by_cases hb : b < xs.size
  · rw [getD_lt (xs.set! i v) b d (by rw [size_set!']; exact hb), getD_lt xs b d hb]
    by_cases hib : i = b
    · subst hib
      rw [ite_eq_left (And.intro rfl hb)]
      first
      | simp [Array.set!]
      | simp [Array.getElem_setIfInBounds]
      | simp [Array.getElem_set!]
      | simp
    · rw [ite_eq_right (show ¬ (i = b ∧ b < xs.size) from fun h => hib h.1)]
      have hbi : b ≠ i := fun e => hib e.symm
      first
      | (simp [Array.set!]; done)
      | (simp; done)
      | (simp [Array.getElem_set!, hib, hbi]; done)
      | (simp [Array.set!, Array.setIfInBounds]; done)
      | (simp only [Array.set!, Array.setIfInBounds]
         split <;> simp [Array.getElem_set, hib])
  · rw [getD_ge (xs.set! i v) b d (by rw [size_set!']; omega), getD_ge xs b d (by omega),
      ite_eq_right (show ¬ (i = b ∧ b < xs.size) from fun h => hb h.2)]

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  by_cases h : i < n
  · rw [getD_lt (Array.ofFn f) i d (by rw [Array.size_ofFn]; exact h), dite_eq_left h]
    simp
  · rw [getD_ge (Array.ofFn f) i d (by rw [Array.size_ofFn]; omega), dite_eq_right h]

theorem getD_replicate {α : Type} (n i : Nat) (v : α) : (Array.replicate n v).getD i v = v := by
  by_cases h : i < n
  · rw [getD_lt (Array.replicate n v) i v (by simpa using h)]
    simp
  · rw [getD_ge (Array.replicate n v) i v (by simp; omega)]

theorem getD_toArray {α : Type} (l : List α) (i : Nat) (d : α) : l.toArray.getD i d = l.getD i d := by
  by_cases h : i < l.length
  · rw [getD_lt l.toArray i d (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · rw [getD_ge l.toArray i d (by simp; omega)]
    have hn : l[i]? = none := by simp; omega
    simp [List.getD_eq_getElem?_getD, hn]

theorem getD_append_len {α : Type} (d : α) :
    ∀ (pre L : List α) (k : Nat), (pre ++ L).getD (pre.length + k) d = L.getD k d
  | [], L, k => by simp
  | a :: pre, L, k => by
    have ih := getD_append_len d pre L k
    rw [List.cons_append, List.length_cons, show pre.length + 1 + k = (pre.length + k) + 1 by omega]
    first
    | (rw [List.getD_cons_succ]; exact ih)
    | exact ih
    | simpa using ih

theorem foldl_ext {α β : Type} (f g : β → α → β) (h : ∀ b x, f b x = g b x) :
    ∀ (L : List α) (b : β), L.foldl f b = L.foldl g b
  | [], _ => rfl
  | x :: L, b => by
    rw [List.foldl_cons, List.foldl_cons, h b x]
    exact foldl_ext f g h L (g b x)

theorem mem_split {α : Type} {a : α} : ∀ (l : List α), a ∈ l → ∃ s t, l = s ++ a :: t
  | [], h => absurd h (by simp)
  | x :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, hst⟩ := mem_split l h
      exact ⟨x :: s, t, by simp [hst]⟩

theorem mem_splits_of {α : Type} {s : α} {post : List α} :
    ∀ (pre : List α), (s, post) ∈ splits (pre ++ s :: post)
  | [] => List.mem_cons_self ..
  | _ :: pre => List.mem_cons_of_mem _ (mem_splits_of pre)

theorem of_mem_splits {α : Type} {y : α × List α} :
    ∀ (l : List α), y ∈ splits l → ∃ pre, l = pre ++ y.1 :: y.2
  | [], h => absurd h (by simp [splits])
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], rfl⟩
    · obtain ⟨pre, hpre⟩ := of_mem_splits xs h
      exact ⟨x :: pre, by simp [hpre]⟩

theorem pairsOf_append {α : Type} {a b : α} :
    ∀ (l1 l2 : List α), a ∈ l1 → b ∈ l2 → (a, b) ∈ pairsOf (l1 ++ l2)
  | [], _, ha, _ => absurd ha (by simp)
  | x :: l1, l2, ha, hb => by
    show (a, b) ∈ (l1 ++ l2).map (fun y => (x, y)) ++ pairsOf (l1 ++ l2)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_append_right _ hb, rfl⟩)
    · exact List.mem_append_right _ (pairsOf_append l1 l2 ha hb)

theorem zip_mem {α : Type} {y : α} :
    ∀ (l : List α) (ns : List Nat), l.length ≤ ns.length → y ∈ l → ∃ m, (m, y) ∈ ns.zip l
  | [], _, _, h => absurd h (by simp)
  | _ :: _, [], hlen, _ => absurd hlen (by simp)
  | x :: l, n :: ns, hlen, h => by
    have hlen' : l.length ≤ ns.length := by simp at hlen; omega
    show ∃ m, (m, y) ∈ (n, x) :: ns.zip l
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, List.mem_cons_self ..⟩
    · obtain ⟨m, hm⟩ := zip_mem l ns hlen' h
      exact ⟨m, List.mem_cons_of_mem _ hm⟩

theorem pairsOf_zip {α : Type} {a b : α} :
    ∀ (l : List α) (ns : List Nat), l.length ≤ ns.length → (a, b) ∈ pairsOf l →
      ∃ p1 p2, (p1, p2) ∈ pairsOf (ns.zip l) ∧ p1.2 = a ∧ p2.2 = b
  | [], _, _, h => absurd h (by simp [pairsOf])
  | _ :: _, [], hlen, _ => absurd hlen (by simp)
  | x :: l, n :: ns, hlen, h => by
    have hlen' : l.length ≤ ns.length := by simp at hlen; omega
    have h' : (a, b) ∈ l.map (fun y => (x, y)) ++ pairsOf l := h
    show ∃ p1 p2, (p1, p2) ∈ (ns.zip l).map (fun q => ((n, x), q)) ++ pairsOf (ns.zip l) ∧
      p1.2 = a ∧ p2.2 = b
    rcases List.mem_append.mp h' with h' | h'
    · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h'
      obtain ⟨m, hm⟩ := zip_mem l ns hlen' hy
      have hxy' := Prod.mk.inj hxy
      exact ⟨(n, x), (m, y), List.mem_append_left _ (List.mem_map.mpr ⟨(m, y), hm, rfl⟩), hxy'.1, hxy'.2⟩
    · obtain ⟨p1, p2, hp, h1, h2⟩ := pairsOf_zip l ns hlen' h'
      exact ⟨p1, p2, List.mem_append_right _ hp, h1, h2⟩

theorem find?_mid {α : Type} (P : α → Bool) (e : α) (L2 : List α) (he : P e = true) :
    ∀ (L1 : List α), (∀ x ∈ L1, P x = false) → (L1 ++ e :: L2).find? P = some e
  | [], _ => by simp [he]
  | x :: L1, h => by
    have hx : P x = false := h x (List.mem_cons_self ..)
    have ih := find?_mid P e L2 he L1 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.cons_append]
    first
    | (simp only [List.find?, hx]; exact ih)
    | (simp only [List.find?_cons, hx]; exact ih)
    | simp [hx, ih]

/-! ## Indices in lists -/

theorem listIndex_cons {α : Type} [BEq α] (x y : α) (ys : List α) :
    listIndex x (y :: ys) = if x == y then 0 else listIndex x ys + 1 := rfl

theorem listIndex_lt {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), x ∈ l → listIndex x l < l.length
  | [], h => absurd h (by simp)
  | y :: ys, h => by
    rw [listIndex_cons]
    by_cases hxy : (x == y) = true
    · rw [ite_eq_left hxy]; simp
    · rw [ite_eq_right hxy]
      have hx : x ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (beq_iff_eq.mpr h) hxy
        · exact h
      have := listIndex_lt x ys hx
      simp only [List.length_cons]
      omega

theorem mem_of_listIndex_lt {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), listIndex x l < l.length → x ∈ l
  | [], h => absurd h (by simp)
  | y :: ys, h => by
    rw [listIndex_cons] at h
    by_cases hxy : (x == y) = true
    · exact List.mem_cons.mpr (Or.inl (beq_iff_eq.mp hxy))
    · rw [ite_eq_right hxy] at h
      simp only [List.length_cons] at h
      exact List.mem_cons_of_mem _ (mem_of_listIndex_lt x ys (by omega))

theorem getElem?_listIndex {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α), x ∈ l → l[listIndex x l]? = some x
  | [], h => absurd h (by simp)
  | y :: ys, h => by
    rw [listIndex_cons]
    by_cases hxy : (x == y) = true
    · rw [ite_eq_left hxy]
      simp [beq_iff_eq.mp hxy]
    · rw [ite_eq_right hxy]
      have hx : x ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (beq_iff_eq.mpr h) hxy
        · exact h
      first
      | (rw [List.getElem?_cons_succ]; exact getElem?_listIndex x ys hx)
      | exact getElem?_listIndex x ys hx

theorem mem_of_getElem? {α : Type} {x : α} : ∀ (l : List α) (i : Nat), l[i]? = some x → x ∈ l
  | [], _, h => by simp at h
  | y :: ys, 0, h => by
    have : y = x := by simpa using h
    rw [this]; exact List.mem_cons_self ..
  | _ :: ys, i + 1, h => by
    have h' : ys[i]? = some x := by simpa using h
    exact List.mem_cons_of_mem _ (mem_of_getElem? ys i h')

theorem listIndex_of_getElem? {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (x : α), l[i]? = some x → listIndex x l = i
  | [], _, _, _, h => by simp at h
  | y :: ys, hnd, i, x, h => by
    rw [List.nodup_cons] at hnd
    rw [listIndex_cons]
    cases i with
    | zero =>
      have : y = x := by simpa using h
      rw [this]; simp
    | succ i =>
      have h' : ys[i]? = some x := by simpa using h
      have hx : x ∈ ys := mem_of_getElem? ys i h'
      have hxy : ¬ (x == y) = true := by
        rw [beq_iff_eq]; intro e; rw [e] at hx; exact hnd.1 hx
      rw [ite_eq_right hxy, listIndex_of_getElem? ys hnd.2 i x h']

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by
    show ([] : List α).Nodup
    exact List.Pairwise.nil
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_eraseDups n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at ha
      simp at ha
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega)

/-! ## Bits -/

theorem testBit_bit (i j : Nat) : Nat.testBit (bit i) j = decide (i = j) := by
  unfold bit
  first
  | rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  | rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  | simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem ne_zero_of_testBit {n j : Nat} (h : Nat.testBit n j = true) : n ≠ 0 := by
  intro h0
  rw [h0, Nat.zero_testBit] at h
  exact Bool.false_ne_true h

theorem exists_testBit_of_ne_zero {n : Nat} (h : n ≠ 0) : ∃ j, Nat.testBit n j = true := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  cases hj : Nat.testBit n j
  · rfl
  · exact absurd ⟨j, hj⟩ hn

theorem testBit_foldl_or (g : Nat → Nat) : ∀ (L : List Nat) (m j : Nat),
    Nat.testBit (L.foldl (fun acc i => acc ||| g i) m) j = true ↔
      Nat.testBit m j = true ∨ ∃ i ∈ L, Nat.testBit (g i) j = true
  | [], m, j => by simp
  | i :: L, m, j => by
    simp only [List.foldl_cons]
    rw [testBit_foldl_or g L, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨k, hk, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, hk, h⟩

theorem testBit_foldl_cond (p : Nat → Bool) (L : List Nat) (m j : Nat) :
    Nat.testBit (L.foldl (fun m i => if p i = true then m ||| bit i else m) m) j = true ↔
      Nat.testBit m j = true ∨ (j ∈ L ∧ p j = true) := by
  have hf : (fun m i => if p i = true then m ||| bit i else m) =
      (fun m i => m ||| (if p i = true then bit i else 0)) := by
    funext m i
    by_cases h : p i = true
    · simp [h]
    · simp [h]
  rw [hf, testBit_foldl_or]
  constructor
  · rintro (h | ⟨k, hk, h⟩)
    · exact Or.inl h
    · by_cases hpk : p k = true
      · rw [ite_eq_left hpk, testBit_bit] at h
        have hkj : k = j := of_decide_eq_true h
        rw [← hkj]
        exact Or.inr ⟨hk, hpk⟩
      · rw [ite_eq_right hpk, Nat.zero_testBit] at h
        exact absurd h Bool.false_ne_true
  · rintro (h | ⟨hj, hpj⟩)
    · exact Or.inl h
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [ite_eq_left hpj, testBit_bit]
      simp

theorem testBit_maskOf (xs : List Nat) (j : Nat) : Nat.testBit (maskOf xs) j = true ↔ j ∈ xs := by
  unfold maskOf
  rw [testBit_foldl_or bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, testBit_bit, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro h; exact ⟨j, h, rfl⟩

/-- Every bit of a mask is the index of a lookahead symbol. -/
def BitsOk (m : Nat) : Prop := ∀ j, Nat.testBit m j = true → j < nLa

theorem bitsOk_zero : BitsOk 0 := by
  intro j h
  rw [Nat.zero_testBit] at h
  exact absurd h Bool.false_ne_true

theorem bitsOk_or {a b : Nat} (ha : BitsOk a) (hb : BitsOk b) : BitsOk (a ||| b) := by
  intro j h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha j) (hb j)

theorem bitsOk_bit {i : Nat} (hi : i < nLa) : BitsOk (bit i) := by
  intro j h
  rw [testBit_bit] at h
  have := of_decide_eq_true h
  omega

theorem bitsOk_ite {a : Nat} (c : Prop) [Decidable c] (ha : BitsOk a) : BitsOk (if c then a else 0) := by
  split
  · exact ha
  · exact bitsOk_zero

/-! ## Sets of strings of at most two symbols -/

/-- A set whose array has a row for each lookahead symbol and whose masks
name lookahead symbols only. -/
def F2Ok (f : F2) : Prop := f.two.size = nLa ∧ BitsOk f.one ∧ ∀ i, BitsOk (f.two.getD i 0)

/-- A table of a set for each nonterminal, each of them `F2Ok`. -/
def TabOk (T : Array F2) : Prop := T.size = ntNames.length ∧ ∀ a, F2Ok (T.getD a F2.empty)

theorem empty_two : F2.empty.two = Array.replicate nLa 0 := rfl
theorem single_one (i : Nat) : (F2.single i).one = bit i := rfl
theorem single_two (i : Nat) : (F2.single i).two = Array.replicate nLa 0 := rfl
theorem epsilon_two : F2.epsilon.two = Array.replicate nLa 0 := rfl
theorem union_eps (f g : F2) : (f.union g).eps = (f.eps || g.eps) := rfl
theorem union_one (f g : F2) : (f.union g).one = (f.one ||| g.one) := rfl
theorem union_two (f g : F2) : (f.union g).two = orArrays f.two g.two := rfl
theorem cat_eps (f g : F2) : (f.cat g).eps = (f.eps && g.eps) := rfl
theorem cat_one (f g : F2) :
    (f.cat g).one = ((if f.eps = true then g.one else 0) ||| (if g.eps = true then f.one else 0)) := rfl
theorem endEnd_two : endEnd.two = (Array.replicate nLa 0).set! eofIndex (bit eofIndex) := rfl
theorem has_long (f : F2) (a b c : Nat) (l : List Nat) : f.has (a :: b :: c :: l) = false := rfl

theorem orArrays_size (a b : Array Nat) : (orArrays a b).size = nLa := by
  unfold orArrays
  simp

theorem orArrays_getD (a b : Array Nat) (i : Nat) :
    (orArrays a b).getD i 0 = if i < nLa then a.getD i 0 ||| b.getD i 0 else 0 := by
  unfold orArrays
  rw [getD_ofFn]
  by_cases h : i < nLa
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

theorem cat_two_size (f g : F2) : (f.cat g).two.size = nLa := by
  unfold F2.cat
  simp

theorem cat_two_getD (f g : F2) (i : Nat) (hi : i < nLa) :
    (f.cat g).two.getD i 0 =
      (f.two.getD i 0 ||| (if f.eps = true then g.two.getD i 0 else 0) |||
        (if Nat.testBit f.one i = true then g.firsts else 0)) := by
  unfold F2.cat
  simp only [getD_ofFn, dite_eq_left hi]

theorem testBit_firsts (g : F2) (y : Nat) :
    Nat.testBit g.firsts y = true ↔ Nat.testBit g.one y = true ∨ (y < nLa ∧ g.two.getD y 0 ≠ 0) := by
  unfold F2.firsts
  refine (testBit_foldl_cond (fun i => g.two.getD i 0 != 0) (List.range nLa) g.one y).trans ?_
  simp only [List.mem_range, bne_iff_ne, ne_eq]

theorem has_two_lt {f : F2} (hf : F2Ok f) {i j : Nat} (h : Nat.testBit (f.two.getD i 0) j = true) :
    i < nLa ∧ j < nLa := by
  refine ⟨?_, hf.2.2 i j h⟩
  have := lt_of_getD_ne (ne_zero_of_testBit h)
  rw [hf.1] at this
  exact this

theorem bitsOk_firsts {g : F2} (hg : F2Ok g) : BitsOk g.firsts := by
  intro j h
  rcases (testBit_firsts g j).mp h with h | ⟨hj, _⟩
  · exact hg.2.1 j h
  · exact hj

theorem F2Ok_empty : F2Ok F2.empty :=
  ⟨by rw [empty_two]; simp, bitsOk_zero, fun i => by rw [empty_two, getD_replicate]; exact bitsOk_zero⟩

theorem F2Ok_epsilon : F2Ok F2.epsilon :=
  ⟨by rw [epsilon_two]; simp, bitsOk_zero, fun i => by rw [epsilon_two, getD_replicate]; exact bitsOk_zero⟩

theorem F2Ok_single {i : Nat} (hi : i < nLa) : F2Ok (F2.single i) :=
  ⟨by rw [single_two]; simp, by rw [single_one]; exact bitsOk_bit hi,
    fun k => by rw [single_two, getD_replicate]; exact bitsOk_zero⟩

theorem F2Ok_union {f g : F2} (hf : F2Ok f) (hg : F2Ok g) : F2Ok (f.union g) := by
  refine ⟨by rw [union_two, orArrays_size], by rw [union_one]; exact bitsOk_or hf.2.1 hg.2.1, ?_⟩
  intro i
  rw [union_two, orArrays_getD]
  split
  · exact bitsOk_or (hf.2.2 i) (hg.2.2 i)
  · exact bitsOk_zero

theorem F2Ok_cat {f g : F2} (hf : F2Ok f) (hg : F2Ok g) : F2Ok (f.cat g) := by
  refine ⟨cat_two_size f g, ?_, ?_⟩
  · rw [cat_one]
    exact bitsOk_or (bitsOk_ite _ hg.2.1) (bitsOk_ite _ hf.2.1)
  · intro i
    by_cases hi : i < nLa
    · rw [cat_two_getD f g i hi]
      exact bitsOk_or (bitsOk_or (hf.2.2 i) (bitsOk_ite _ (hg.2.2 i))) (bitsOk_ite _ (bitsOk_firsts hg))
    · rw [getD_ge (f.cat g).two i 0 (by rw [cat_two_size]; omega)]
      exact bitsOk_zero

theorem F2Ok_endEnd : F2Ok endEnd := by
  refine ⟨?_, bitsOk_zero, ?_⟩
  · rw [endEnd_two, size_set!']
    simp
  · intro i
    rw [endEnd_two, getD_set!]
    split
    · exact bitsOk_bit eof_lt
    · rw [getD_replicate]
      exact bitsOk_zero

theorem single_has (i : Nat) : (F2.single i).has [i] = true := by
  show Nat.testBit (F2.single i).one i = true
  rw [single_one, testBit_bit]
  simp

theorem endEnd_has : endEnd.has [eofIndex, eofIndex] = true := by
  show Nat.testBit (endEnd.two.getD eofIndex 0) eofIndex = true
  have hlt : eofIndex < (Array.replicate nLa 0).size := by simp [eof_lt]
  rw [endEnd_two, getD_set!, ite_eq_left (And.intro rfl hlt), testBit_bit]
  simp

theorem firsts_of_has {g : F2} (hg : F2Ok g) {y : Nat} {v' : List Nat}
    (h : g.has ((y :: v').take 2) = true) : Nat.testBit g.firsts y = true := by
  rw [testBit_firsts]
  rcases v' with _ | ⟨z, v''⟩
  · exact Or.inl h
  · have h' : Nat.testBit (g.two.getD y 0) z = true := h
    exact Or.inr ⟨(has_two_lt hg h').1, ne_zero_of_testBit h'⟩

/-- The first two symbols of a concatenation lie in the truncated
concatenation of two sets that hold the first two symbols of its parts. -/
theorem cat_has {f g : F2} (hf : F2Ok f) (hg : F2Ok g) (u v : List Nat)
    (hu : f.has (u.take 2) = true) (hv : g.has (v.take 2) = true) :
    (f.cat g).has ((u ++ v).take 2) = true := by
  rcases u with _ | ⟨x, _ | ⟨x2, u'⟩⟩
  · have he : f.eps = true := hu
    rcases v with _ | ⟨y, _ | ⟨z, v'⟩⟩
    · have hg' : g.eps = true := hv
      show (f.cat g).eps = true
      simp [cat_eps, he, hg']
    · have hg' : Nat.testBit g.one y = true := hv
      show Nat.testBit (f.cat g).one y = true
      simp [cat_one, he, Nat.testBit_or, hg']
    · have hg' : Nat.testBit (g.two.getD y 0) z = true := hv
      have hy : y < nLa := (has_two_lt hg hg').1
      show Nat.testBit ((f.cat g).two.getD y 0) z = true
      rw [cat_two_getD f g y hy, Nat.testBit_or, Nat.testBit_or, ite_eq_left he, hg']
      try simp
  · have hx' : Nat.testBit f.one x = true := hu
    have hx : x < nLa := hf.2.1 x hx'
    rcases v with _ | ⟨y, v'⟩
    · have hg' : g.eps = true := hv
      show Nat.testBit (f.cat g).one x = true
      simp [cat_one, hg', Nat.testBit_or, hx']
    · have hfy : Nat.testBit g.firsts y = true := firsts_of_has hg hv
      show Nat.testBit ((f.cat g).two.getD x 0) y = true
      simp [cat_two_getD f g x hx, hx', Nat.testBit_or, hfy]
  · have hxy : Nat.testBit (f.two.getD x 0) x2 = true := hu
    have hx : x < nLa := (has_two_lt hf hxy).1
    show Nat.testBit ((f.cat g).two.getD x 0) x2 = true
    rw [cat_two_getD f g x hx, Nat.testBit_or, Nat.testBit_or, hxy]
    try simp

theorem union_has_right {f s : F2} (hs : F2Ok s) : ∀ (w : List Nat), s.has w = true → (f.union s).has w = true
  | [], h => by
    have h' : s.eps = true := h
    show (f.union s).eps = true
    simp [union_eps, h']
  | [i], h => by
    have h' : Nat.testBit s.one i = true := h
    show Nat.testBit (f.union s).one i = true
    simp [union_one, Nat.testBit_or, h']
  | [i, j], h => by
    have h' : Nat.testBit (s.two.getD i 0) j = true := h
    have hi : i < nLa := (has_two_lt hs h').1
    show Nat.testBit ((f.union s).two.getD i 0) j = true
    rw [union_two, orArrays_getD, ite_eq_left hi, Nat.testBit_or, h']
    try simp
  | a :: b :: c :: l, h => by
    rw [has_long] at h
    exact absurd h Bool.false_ne_true

/-! ## Tables that grow -/

/-- Every bit of the first mask is a bit of the second. -/
def NSub (a b : Nat) : Prop := ∀ i, Nat.testBit a i = true → Nat.testBit b i = true

theorem NSub_antisymm {a b : Nat} (h1 : NSub a b) (h2 : NSub b a) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases ha : Nat.testBit a i
  · cases hb : Nat.testBit b i
    · rfl
    · have := h2 i hb
      rw [ha] at this
      exact absurd this Bool.false_ne_true
  · exact (h1 i ha).symm

/-- Every string of the first set is a string of the second, mask by mask,
with arrays of one size. -/
def F2Below (f g : F2) : Prop :=
  (f.eps = true → g.eps = true) ∧ NSub f.one g.one ∧ f.two.size = g.two.size ∧
    ∀ i, NSub (f.two.getD i 0) (g.two.getD i 0)

theorem F2Below_refl (f : F2) : F2Below f f :=
  ⟨id, fun _ h => h, rfl, fun _ _ h => h⟩

theorem F2Below_trans {f g h : F2} (h1 : F2Below f g) (h2 : F2Below g h) : F2Below f h :=
  ⟨fun e => h2.1 (h1.1 e), fun i e => h2.2.1 i (h1.2.1 i e), h1.2.2.1.trans h2.2.2.1,
    fun i j e => h2.2.2.2 i j (h1.2.2.2 i j e)⟩

theorem F2Below_antisymm {f g : F2} (h1 : F2Below f g) (h2 : F2Below g f) : f = g := by
  obtain ⟨e1, o1, s1, t1⟩ := h1
  obtain ⟨e2, o2, _, t2⟩ := h2
  have he : f.eps = g.eps := by
    cases hf : f.eps
    · cases hg : g.eps
      · rfl
      · have := e2 hg
        rw [hf] at this
        exact absurd this Bool.false_ne_true
    · exact (e1 hf).symm
  have ho : f.one = g.one := NSub_antisymm o1 o2
  have ht : f.two = g.two := arr_ext_getD 0 s1 (fun i => NSub_antisymm (t1 i) (t2 i))
  rcases f with ⟨fe, fo, ft⟩
  rcases g with ⟨ge, go, gt⟩
  have he' : fe = ge := he
  have ho' : fo = go := ho
  have ht' : ft = gt := ht
  rw [he', ho', ht']

theorem has_of_below {f g : F2} (h : F2Below f g) : ∀ (w : List Nat), f.has w = true → g.has w = true
  | [], hw => h.1 hw
  | [i], hw => h.2.1 i hw
  | [i, j], hw => h.2.2.2 i j hw
  | a :: b :: c :: l, hw => by
    rw [has_long] at hw
    exact absurd hw Bool.false_ne_true

theorem below_union {f : F2} (hf : f.two.size = nLa) (s : F2) : F2Below f (f.union s) := by
  refine ⟨fun h => by simp [union_eps, h], fun i h => by simp [union_one, Nat.testBit_or, h],
    by rw [hf, union_two, orArrays_size], fun i j h => ?_⟩
  rw [union_two, orArrays_getD]
  by_cases hi : i < nLa
  · rw [ite_eq_left hi, Nat.testBit_or, h]
    try simp
  · rw [getD_ge f.two i 0 (by omega), Nat.zero_testBit] at h
    exact absurd h Bool.false_ne_true

/-- A table grows into another: one size, and each set lies below the other
table's. -/
def TBelow (x y : Array F2) : Prop :=
  x.size = y.size ∧ ∀ a, F2Below (x.getD a F2.empty) (y.getD a F2.empty)

theorem TBelow_refl (x : Array F2) : TBelow x x := ⟨rfl, fun _ => F2Below_refl _⟩

theorem TBelow_trans (x y z : Array F2) (h1 : TBelow x y) (h2 : TBelow y z) : TBelow x z :=
  ⟨h1.1.trans h2.1, fun a => F2Below_trans (h1.2 a) (h2.2 a)⟩

theorem TBelow_antisymm (x y : Array F2) (h1 : TBelow x y) (h2 : TBelow y x) : x = y :=
  arr_ext_getD F2.empty h1.1 (fun a => F2Below_antisymm (h1.2 a) (h2.2 a))

theorem tabOk_replicate : TabOk (Array.replicate ntNames.length F2.empty) :=
  ⟨by simp, fun a => by rw [getD_replicate]; exact F2Ok_empty⟩

theorem tabOk_modify_union {T : Array F2} (hT : TabOk T) {s : F2} (hs : F2Ok s) (a : Nat) :
    TabOk (T.modify a (fun f => f.union s)) := by
  refine ⟨by rw [size_modify']; exact hT.1, fun c => ?_⟩
  rw [getD_modify]
  split
  · exact F2Ok_union (hT.2 c) hs
  · exact hT.2 c

theorem TBelow_modify_union {T : Array F2} (hT : TabOk T) (a : Nat) (s : F2) :
    TBelow T (T.modify a (fun f => f.union s)) := by
  refine ⟨(size_modify' _ _ _).symm, fun c => ?_⟩
  rw [getD_modify]
  split
  · exact below_union (hT.2 c).1 s
  · exact F2Below_refl _

theorem tabOk_set! {T : Array F2} (hT : TabOk T) {v : F2} (hv : F2Ok v) (i : Nat) :
    TabOk (T.set! i v) := by
  refine ⟨by rw [size_set!']; exact hT.1, fun c => ?_⟩
  rw [getD_set!]
  split
  · exact hv
  · exact hT.2 c

/-- The symbols of a right side that are terminals are lookahead symbols. -/
def TermsOk (l : List ISym) : Prop := ∀ i, ISym.t i ∈ l → i < nLa

theorem symSet_ok {T : Array F2} (hT : TabOk T) :
    ∀ (s : ISym), (∀ i, s = ISym.t i → i < nLa) → F2Ok (symSet T s)
  | .t i, h => F2Ok_single (h i rfl)
  | .n a, _ => hT.2 a

theorem seqSet_ok {T : Array F2} (hT : TabOk T) : ∀ (l : List ISym), TermsOk l → F2Ok (seqSet T l)
  | [], _ => F2Ok_epsilon
  | s :: l, h =>
    F2Ok_cat (symSet_ok hT s (fun i hi => h i (by rw [← hi]; exact List.mem_cons_self ..)))
      (seqSet_ok hT l (fun i hi => h i (List.mem_cons_of_mem _ hi)))

/-! ## Folds and fixpoints that only grow -/

theorem foldl_inv_grow {α β : Type} (R : β → β → Prop) (Inv : β → Prop) (P : α → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z) (f : β → α → β)
    (hinv : ∀ b x, P x → Inv b → Inv (f b x)) (hgrow : ∀ b x, P x → Inv b → R b (f b x)) :
    ∀ (L : List α), (∀ x ∈ L, P x) → ∀ b, Inv b → Inv (L.foldl f b) ∧ R b (L.foldl f b)
  | [], _, b, hb => ⟨hb, hrefl b⟩
  | x :: L, hP, b, hb => by
    have hx : P x := hP x (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := foldl_inv_grow R Inv P hrefl htrans f hinv hgrow L
      (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (f b x) (hinv b x hx hb)
    exact ⟨h1, htrans _ _ _ (hgrow b x hx hb) h2⟩

/-- A fold whose every step grows a value and which ends where it began
leaves the value as it is at every step. -/
theorem foldl_fixed {α β : Type} (R : β → β → Prop) (Inv : β → Prop) (P : α → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hanti : ∀ x y, R x y → R y x → x = y) (f : β → α → β)
    (hinv : ∀ b x, P x → Inv b → Inv (f b x)) (hgrow : ∀ b x, P x → Inv b → R b (f b x)) :
    ∀ (L : List α), (∀ x ∈ L, P x) → ∀ b, Inv b → L.foldl f b = b → ∀ x ∈ L, f b x = b
  | [], _, _, _, _, x, hx => absurd hx (by simp)
  | y :: L, hP, b, hb, hfix, x, hx => by
    have hy : P y := hP y (List.mem_cons_self ..)
    have hP' : ∀ z ∈ L, P z := fun z hz => hP z (List.mem_cons_of_mem _ hz)
    have hfix' : L.foldl f (f b y) = b := hfix
    obtain ⟨_, hR⟩ := foldl_inv_grow R Inv P hrefl htrans f hinv hgrow L hP' (f b y) (hinv b y hy hb)
    rw [hfix'] at hR
    have hfy : f b y = b := hanti _ _ hR (hgrow b y hy hb)
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hfy
    · rw [hfy] at hfix'
      exact foldl_fixed R Inv P hrefl htrans hanti f hinv hgrow L hP' b hb hfix' x hx'

theorem f2_beq_parts {f g : F2} (h : (f == g) = true) : f.eps = g.eps ∧ f.one = g.one ∧ f.two = g.two := by
  rcases f with ⟨e1, o1, t1⟩
  rcases g with ⟨e2, o2, t2⟩
  first
  | (have h2 : (e1 == e2 && (o1 == o2 && t1 == t2)) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at h2
     exact ⟨h2.1, h2.2.1, h2.2.2⟩)
  | (have h2 : (e1 == e2 && o1 == o2 && t1 == t2) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at h2
     exact ⟨h2.1.1, h2.1.2, h2.2⟩)
  | (have h2 : (e1 == e2 && (o1 == o2 && (t1 == t2 && true))) = true := h
     simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h2
     exact ⟨h2.1, h2.2.1, h2.2.2⟩)
  | (simp only [BEq.beq, Bool.and_eq_true, beq_iff_eq] at h
     exact ⟨h.1, h.2.1, h.2.2⟩)

theorem f2_eq_of_beq {f g : F2} (h : (f == g) = true) : f = g := by
  obtain ⟨h1, h2, h3⟩ := f2_beq_parts h
  rcases f with ⟨e1, o1, t1⟩
  rcases g with ⟨e2, o2, t2⟩
  have h1' : e1 = e2 := h1
  have h2' : o1 = o2 := h2
  have h3' : t1 = t2 := h3
  rw [h1', h2', h3']

theorem f2_beq_refl (f : F2) : (f == f) = true := by
  rcases f with ⟨e, o, t⟩
  first
  | exact (show (e == e && (o == o && t == t)) = true by simp)
  | exact (show (e == e && o == o && t == t) = true by simp)
  | exact (show (e == e && (o == o && (t == t && true))) = true by simp)
  | simp [BEq.beq]

instance f2LawfulBEq : LawfulBEq F2 where
  eq_of_beq h := f2_eq_of_beq h
  rfl := f2_beq_refl _

theorem arr_eq_of_beq {x y : Array F2} (h : (x == y) = true) : x = y := by
  first
  | exact eq_of_beq h
  | exact beq_iff_eq.mp h

theorem fixpoint_spec (step : Array F2 → Array F2) (Inv : Array F2 → Prop) (R : Array F2 → Array F2 → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hinv : ∀ x, Inv x → Inv (step x)) (hgrow : ∀ x, Inv x → R x (step x)) :
    ∀ (n : Nat) (x T : Array F2), Inv x → fixpoint step n x = some T → Inv T ∧ R x T ∧ step T = T
  | 0, _, _, _, h => by simp [fixpoint] at h
  | n + 1, x, T, hx, h => by
    simp only [fixpoint] at h
    split at h
    · rename_i hc
      have hT : x = T := Option.some.inj h
      subst hT
      exact ⟨hx, hrefl x, arr_eq_of_beq hc⟩
    · obtain ⟨h1, h2, h3⟩ := fixpoint_spec step Inv R hrefl htrans hinv hgrow n (step x) T (hinv x hx) h
      exact ⟨h1, htrans _ _ _ (hgrow x hx) h2, h3⟩

/-! ## The lowered grammar's indices

Every rule's left side and every nonterminal of a right side is a defined
nonterminal, and every terminal of a right side a terminal predicate of the
grammar. The nonterminals of a right side follow from the lowering: each is a
production reference or a decision of the same production, and a decision
has a rule when its choice has an arm (`SelectData.lean`). -/

/-- Every nonterminal a lowering writes, in its symbols or in a right side of
its rules, is one of `names` or the left side of one of its rules. -/
def LowOk (names : List String) (syms : List GramSym) (rules : List Rule) : Prop :=
  ∀ m, (GramSym.n m ∈ syms ∨ ∃ ρ ∈ rules, GramSym.n m ∈ ρ.rhs) → m ∈ names ∨ ∃ ρ ∈ rules, ρ.lhs = m

/-- `LowOk` of the arms of a choice and their rules. -/
def AltsOk (names : List String) (arms : List (List GramSym)) (rules : List Rule) : Prop :=
  ∀ m, ((∃ a ∈ arms, GramSym.n m ∈ a) ∨ ∃ ρ ∈ rules, GramSym.n m ∈ ρ.rhs) → m ∈ names ∨ ∃ ρ ∈ rules, ρ.lhs = m

theorem lift_left {names : List String} {r1 : List Rule} (r2 : List Rule) {m : String}
    (h : m ∈ names ∨ ∃ ρ ∈ r1, ρ.lhs = m) : m ∈ names ∨ ∃ ρ ∈ r1 ++ r2, ρ.lhs = m := by
  rcases h with h | ⟨ρ, hρ, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨ρ, List.mem_append_left _ hρ, e⟩

theorem lift_right {names : List String} (r1 : List Rule) {r2 : List Rule} {m : String}
    (h : m ∈ names ∨ ∃ ρ ∈ r2, ρ.lhs = m) : m ∈ names ∨ ∃ ρ ∈ r1 ++ r2, ρ.lhs = m := by
  rcases h with h | ⟨ρ, hρ, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨ρ, List.mem_append_right _ hρ, e⟩

theorem lowOk_nil {names : List String} {syms : List GramSym} (h : ∀ m, GramSym.n m ∉ syms) :
    LowOk names syms [] := by
  intro m hm
  rcases hm with hm | ⟨ρ, hρ, _⟩
  · exact absurd hm (h m)
  · exact absurd hρ (by simp)

theorem lowOk_seq {names : List String} {s1 s2 : List GramSym} {r1 r2 : List Rule}
    (h1 : LowOk names s1 r1) (h2 : LowOk names s2 r2) : LowOk names (s1 ++ s2) (r1 ++ r2) := by
  intro m hm
  rcases hm with hm | ⟨ρ, hρ, hm⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact lift_left r2 (h1 m (Or.inl hm))
    · exact lift_right r1 (h2 m (Or.inl hm))
  · rcases List.mem_append.mp hρ with hρ | hρ
    · exact lift_left r2 (h1 m (Or.inr ⟨ρ, hρ, hm⟩))
    · exact lift_right r1 (h2 m (Or.inr ⟨ρ, hρ, hm⟩))

theorem altsOk_cons {names : List String} {s1 : List GramSym} {r1 : List Rule}
    {arms : List (List GramSym)} {r2 : List Rule}
    (h1 : LowOk names s1 r1) (h2 : AltsOk names arms r2) : AltsOk names (s1 :: arms) (r1 ++ r2) := by
  intro m hm
  rcases hm with ⟨a, ha, hm⟩ | ⟨ρ, hρ, hm⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact lift_left r2 (h1 m (Or.inl hm))
    · exact lift_right r1 (h2 m (Or.inl ⟨a, ha, hm⟩))
  · rcases List.mem_append.mp hρ with hρ | hρ
    · exact lift_left r2 (h1 m (Or.inr ⟨ρ, hρ, hm⟩))
    · exact lift_right r1 (h2 m (Or.inr ⟨ρ, hρ, hm⟩))

theorem lowOk_alt {names : List String} {nm : String} {arms : List (List GramSym)} {rules : List Rule}
    (ih : AltsOk names arms rules) (hne : arms ≠ []) :
    LowOk names [GramSym.n nm] (rules ++ arms.map fun a => ({ lhs := nm, rhs := a } : Rule)) := by
  intro m hm
  rcases hm with hm | ⟨ρ, hρ, hm⟩
  · have hmn : m = nm := by simpa using hm
    rw [hmn]
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil arms hne
    exact Or.inr ⟨{ lhs := nm, rhs := a }, List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩), rfl⟩
  · rcases List.mem_append.mp hρ with hρ | hρ
    · exact lift_left _ (ih m (Or.inr ⟨ρ, hρ, hm⟩))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hρ
      exact lift_left _ (ih m (Or.inl ⟨a, ha, hm⟩))

theorem lowOk_rep {names : List String} {nm : String} {s1 : List GramSym} {r1 : List Rule}
    (ih : LowOk names s1 r1) {syms body : List GramSym}
    (hsyms : ∀ m, GramSym.n m ∈ syms → GramSym.n m ∈ s1 ∨ m = nm)
    (hbody : ∀ m, GramSym.n m ∈ body → GramSym.n m ∈ s1 ∨ m = nm) :
    LowOk names syms (r1 ++ [{ lhs := nm, rhs := body }, { lhs := nm, rhs := [] }]) := by
  have hdef : ∃ ρ ∈ r1 ++ [{ lhs := nm, rhs := body }, { lhs := nm, rhs := [] }], ρ.lhs = nm :=
    ⟨{ lhs := nm, rhs := body }, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have lift : ∀ m, (GramSym.n m ∈ s1 ∨ m = nm) →
      m ∈ names ∨ ∃ ρ ∈ r1 ++ [{ lhs := nm, rhs := body }, { lhs := nm, rhs := [] }], ρ.lhs = m := by
    intro m h
    rcases h with h | h
    · exact lift_left _ (ih m (Or.inl h))
    · rw [h]; exact Or.inr hdef
  intro m hm
  rcases hm with hm | ⟨ρ, hρ, hm⟩
  · exact lift m (hsyms m hm)
  · rcases List.mem_append.mp hρ with hρ | hρ
    · exact lift_left _ (ih m (Or.inr ⟨ρ, hρ, hm⟩))
    · simp only [List.mem_cons] at hρ
      rcases hρ with rfl | rfl | hρ
      · exact lift m (hbody m hm)
      · exact absurd hm (by simp)
      · exact absurd hρ (by simp)

theorem mem_or_self {s1 : List GramSym} {m nm : String} (h : GramSym.n m ∈ s1 ++ [GramSym.n nm]) :
    GramSym.n m ∈ s1 ∨ m = nm := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

mutual
theorem lowerE_ok (names : List String) (prod : String) :
    ∀ (path : List Nat) (e : Ebnf), Ebnf.refsDefinedIn names e = true →
      LowOk names (lowerE prod path e).1 (lowerE prod path e).2
  | _, .term _, _ => by
    simp only [lowerE]
    exact lowOk_nil (fun m h => by simp at h)
  | _, .ref n, h => by
    have hc : names.contains n = true := by simpa only [Ebnf.refsDefinedIn] using h
    simp only [lowerE]
    intro m hm
    rcases hm with hm | ⟨ρ, hρ, _⟩
    · have hmn : m = n := by simpa using hm
      rw [hmn]
      exact Or.inl (List.contains_iff_mem.mp hc)
    · exact absurd hρ (by simp)
  | path, .seq xs, h => by
    simp only [lowerE]
    exact lowerSeq_ok names prod path 0 xs (by simpa only [Ebnf.refsDefinedIn] using h)
  | path, .alt xs, h => by
    simp only [Ebnf.refsDefinedIn, Bool.and_eq_true] at h
    obtain ⟨hne, hxs⟩ := h
    obtain ⟨hok, hnonempty⟩ := lowerAlts_ok names prod path 0 xs hxs
    simp only [lowerE]
    apply lowOk_alt hok
    apply hnonempty
    intro hnil
    rw [hnil] at hne
    exact absurd hne (by simp)
  | path, .opt x, h => by
    simp only [lowerE]
    exact lowOk_rep (lowerE_ok names prod (path ++ [0]) x (by simpa only [Ebnf.refsDefinedIn] using h))
      (fun m hm => Or.inr (by simpa using hm)) (fun m hm => Or.inl hm)
  | path, .star x, h => by
    simp only [lowerE]
    exact lowOk_rep (lowerE_ok names prod (path ++ [0]) x (by simpa only [Ebnf.refsDefinedIn] using h))
      (fun m hm => Or.inr (by simpa using hm)) (fun m hm => mem_or_self hm)
  | path, .plus x, h => by
    simp only [lowerE]
    exact lowOk_rep (lowerE_ok names prod (path ++ [0]) x (by simpa only [Ebnf.refsDefinedIn] using h))
      (fun m hm => mem_or_self hm) (fun m hm => mem_or_self hm)

theorem lowerSeq_ok (names : List String) (prod : String) :
    ∀ (path : List Nat) (i : Nat) (xs : List Ebnf), Ebnf.refsDefinedInList names xs = true →
      LowOk names (lowerSeq prod path i xs).1 (lowerSeq prod path i xs).2
  | _, _, [], _ => by
    simp only [lowerSeq]
    exact lowOk_nil (fun m h => by simp at h)
  | path, i, x :: xs, h => by
    simp only [Ebnf.refsDefinedInList, Bool.and_eq_true] at h
    simp only [lowerSeq]
    exact lowOk_seq (lowerE_ok names prod (path ++ [i]) x h.1) (lowerSeq_ok names prod path (i + 1) xs h.2)

theorem lowerAlts_ok (names : List String) (prod : String) :
    ∀ (path : List Nat) (i : Nat) (xs : List Ebnf), Ebnf.refsDefinedInList names xs = true →
      AltsOk names (lowerAlts prod path i xs).1 (lowerAlts prod path i xs).2 ∧
        (xs ≠ [] → (lowerAlts prod path i xs).1 ≠ [])
  | _, _, [], _ => by
    refine ⟨?_, fun h => absurd rfl h⟩
    simp only [lowerAlts]
    intro m hm
    rcases hm with ⟨a, ha, _⟩ | ⟨ρ, hρ, _⟩
    · exact absurd ha (by simp)
    · exact absurd hρ (by simp)
  | path, i, x :: xs, h => by
    simp only [Ebnf.refsDefinedInList, Bool.and_eq_true] at h
    simp only [lowerAlts]
    exact ⟨altsOk_cons (lowerE_ok names prod (path ++ [i]) x h.1) (lowerAlts_ok names prod path (i + 1) xs h.2).1,
      fun _ => List.cons_ne_nil _ _⟩
end

theorem mem_bnf {ρ : Rule} (h : ρ ∈ bnf) : ∃ p ∈ grammar, ρ ∈ lowerProduction p := by
  rw [bnf_eq] at h
  exact List.mem_flatMap.mp h

theorem lhs_mem {ρ : Rule} (h : ρ ∈ bnf) : ρ.lhs ∈ ntNames := by
  rw [ntNames_eq]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨ρ, h, rfl⟩)

theorem prod_name_mem {q : Production} (hq : q ∈ grammar) : q.name ∈ ntNames :=
  lhs_mem (ρ := { lhs := q.name, rhs := (lowerE q.name [] q.rhs).1 })
    (by rw [bnf_eq]; exact List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self ..⟩)

theorem rhs_nt_mem {ρ : Rule} (hρ : ρ ∈ bnf) {m : String} (hm : GramSym.n m ∈ ρ.rhs) : m ∈ ntNames := by
  obtain ⟨p, hp, hρp⟩ := mem_bnf hρ
  have hwf : Ebnf.refsDefinedIn grammarNames p.rhs = true := (List.all_eq_true.mp grammarRefsDefined) p hp
  have hok := lowerE_ok grammarNames p.name [] p.rhs hwf
  have hcases : m ∈ grammarNames ∨ ∃ ρ' ∈ (lowerE p.name [] p.rhs).2, ρ'.lhs = m := by
    simp only [lowerProduction, List.mem_cons] at hρp
    rcases hρp with rfl | hρ'
    · exact hok m (Or.inl hm)
    · exact hok m (Or.inr ⟨ρ, hρ', hm⟩)
  rcases hcases with hm' | ⟨ρ', hρ', hlhs⟩
  · unfold grammarNames at hm'
    obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hm'
    rw [← hqm]
    exact prod_name_mem hq
  · rw [← hlhs]
    apply lhs_mem
    rw [bnf_eq]
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_of_mem _ hρ'⟩

theorem term_mem {ρ : Rule} (hρ : ρ ∈ bnf) {x : Terminal} (hx : GramSym.t x ∈ ρ.rhs) : x ∈ grammarTerms := by
  unfold grammarTerms
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_filterMap.mpr ⟨.t x, hx, rfl⟩⟩)

theorem ntIndex_lt {m : String} (h : m ∈ ntNames) : ntIndex m < ntNames.length := by
  rw [ntIndex_eq]
  exact listIndex_lt m ntNames h

theorem termIndex_lt {x : Terminal} (h : x ∈ grammarTerms) : termIndex x < eofIndex := by
  rw [termIndex_eq, eofIndex_eq]
  exact listIndex_lt x grammarTerms h

theorem iRule_ok {r : Nat × List ISym} (hr : r ∈ iRules.toList) :
    r.1 < ntNames.length ∧ (∀ b, ISym.n b ∈ r.2 → b < ntNames.length) ∧
      (∀ i, ISym.t i ∈ r.2 → i < eofIndex) := by
  rw [iRules_toList] at hr
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
  refine ⟨ntIndex_lt (lhs_mem hρ), ?_, ?_⟩
  · intro b hb
    unfold indexRule at hb
    obtain ⟨s, hs, hsb⟩ := List.mem_map.mp hb
    cases s with
    | t x => simp at hsb
    | n m =>
      have hmb : ntIndex m = b := by simpa using hsb
      rw [← hmb]
      exact ntIndex_lt (rhs_nt_mem hρ hs)
  · intro i hi
    unfold indexRule at hi
    obtain ⟨s, hs, hsi⟩ := List.mem_map.mp hi
    cases s with
    | t x =>
      have hxi : termIndex x = i := by simpa using hsi
      rw [← hxi]
      exact termIndex_lt (term_mem hρ hs)
    | n m => simp at hsi

theorem termsOk_of_rule {r : Nat × List ISym} (hr : r ∈ iRules.toList) : TermsOk r.2 := by
  intro i hi
  have := (iRule_ok hr).2.2 i hi
  rw [nLa_eq]
  omega

theorem ruleAt_mem {r : Nat} (h : r < iRules.size) : ruleAt r ∈ iRules.toList := by
  unfold ruleAt
  rw [getD_lt _ _ _ h]
  first
  | exact Array.getElem_mem_toList h
  | exact Array.getElem_mem_toList _ h
  | simp

theorem start_index {s : String} (hs : s ∈ startNames) : ntIndex s < ntNames.length := by
  rw [startNames_eq] at hs
  have hc : grammarNames.contains s = true := (List.all_eq_true.mp startNamesDefined) s hs
  have hm : s ∈ grammarNames := List.contains_iff_mem.mp hc
  unfold grammarNames at hm
  obtain ⟨q, hq, hqs⟩ := List.mem_map.mp hm
  rw [← hqs]
  exact ntIndex_lt (prod_name_mem hq)

theorem grammarTerms_nodup : grammarTerms.Nodup := by
  unfold grammarTerms
  exact nodup_eraseDups _ _ (Nat.le_refl _)

theorem termsArray_getD_of {i : Nat} {x : Terminal} (h : grammarTerms[i]? = some x) :
    termsArray.getD i default = x := by
  rw [termsArray_eq, getD_toArray, List.getD_eq_getElem?_getD, h, Option.getD_some]

theorem termsArray_getD_index {x : Terminal} (h : x ∈ grammarTerms) : termsArray.getD (termIndex x) default = x :=
  termsArray_getD_of (by rw [termIndex_eq]; exact getElem?_listIndex x grammarTerms h)

/-! ## The tables settle closed -/

/-- One step of `firstStep`'s loop over the lowered rules. -/
def fstep (acc : Array F2) (x : Nat × List ISym) : Array F2 :=
  acc.modify x.1 fun f => f.union (seqSet acc x.2)

/-- One step of `followStep`'s loop over the suffixes of a rule of left side
`a`. -/
def istep (a : Nat) (acc2 : Array F2) : ISym × List ISym → Array F2
  | (.t _, _) => acc2
  | (.n b, rest) => acc2.modify b fun f => f.union ((seqSet first2 rest).cat (acc2.getD a F2.empty))

/-- One step of `followStep`'s loop over the lowered rules. -/
def ostep (acc : Array F2) (x : Nat × List ISym) : Array F2 :=
  (splits x.2).foldl (istep x.1) acc

/-- One step of the loop that builds `arms`. -/
def astep (acc : Array (List (List ISym × Array Nat))) (x : Nat × List ISym) :
    Array (List (List ISym × Array Nat)) :=
  acc.modify x.1 fun l => l ++ [(x.2, select2 x.1 x.2)]

theorem firstStep_eq (tbl : Array F2) : firstStep tbl = iRules.toList.foldl fstep tbl := by
  unfold firstStep
  first
  | rw [← Array.foldl_toList]
  | rw [Array.foldl_eq_foldl_toList]
  exact foldl_ext _ _ (fun acc x => by obtain ⟨a, rhs⟩ := x; rfl) _ _

theorem followStep_eq (tbl : Array F2) : followStep tbl = iRules.toList.foldl ostep tbl := by
  unfold followStep
  first
  | rw [← Array.foldl_toList]
  | rw [Array.foldl_eq_foldl_toList]
  refine foldl_ext _ _ (fun acc x => ?_) _ _
  obtain ⟨a, rhs⟩ := x
  show List.foldl _ acc (splits rhs) = List.foldl (istep a) acc (splits rhs)
  exact foldl_ext _ _ (fun acc2 y => by obtain ⟨s, rest⟩ := y; cases s <;> rfl) _ _

theorem arms_eq : arms = iRules.toList.foldl astep (Array.replicate ntNames.length []) := by
  unfold arms
  first
  | rw [← Array.foldl_toList]
  | rw [Array.foldl_eq_foldl_toList]
  exact foldl_ext _ _ (fun acc x => by obtain ⟨a, rhs⟩ := x; rfl) _ _

theorem fstep_ok (b : Array F2) (x : Nat × List ISym) (hx : TermsOk x.2) (hb : TabOk b) :
    TabOk (fstep b x) ∧ TBelow b (fstep b x) :=
  ⟨tabOk_modify_union hb (seqSet_ok hb x.2 hx) x.1, TBelow_modify_union hb x.1 _⟩

theorem firstStep_ok (x : Array F2) (hx : TabOk x) : TabOk (firstStep x) ∧ TBelow x (firstStep x) := by
  rw [firstStep_eq]
  exact foldl_inv_grow TBelow TabOk (fun y : Nat × List ISym => TermsOk y.2) TBelow_refl TBelow_trans fstep
    (fun b y hy hb => (fstep_ok b y hy hb).1) (fun b y hy hb => (fstep_ok b y hy hb).2)
    iRules.toList (fun y hy => termsOk_of_rule hy) x hx

theorem first_fix {T : Array F2} (h : first2? = some T) : TabOk T ∧ firstStep T = T := by
  rw [first2?_eq] at h
  obtain ⟨h1, -, h3⟩ := fixpoint_spec firstStep TabOk TBelow TBelow_refl TBelow_trans
    (fun x hx => (firstStep_ok x hx).1) (fun x hx => (firstStep_ok x hx).2) tableFuel _ T tabOk_replicate h
  exact ⟨h1, h3⟩

theorem first2_of {T : Array F2} (h : first2? = some T) : first2 = T := by
  rw [first2_eq, h, Option.getD_some]

theorem tabOk_first2 : TabOk first2 := by
  rw [first2_eq]
  cases h : first2? with
  | none => exact tabOk_replicate
  | some T => exact (first_fix h).1

theorem first_closed {T : Array F2} (hok : TabOk T) (hfix : firstStep T = T) :
    ∀ r ∈ iRules.toList, (seqSet T r.2).le (T.getD r.1 F2.empty) := by
  intro r hr w hw
  rw [firstStep_eq] at hfix
  have hstep := foldl_fixed TBelow TabOk (fun y : Nat × List ISym => TermsOk y.2) TBelow_refl TBelow_trans
    TBelow_antisymm fstep (fun b y hy hb => (fstep_ok b y hy hb).1) (fun b y hy hb => (fstep_ok b y hy hb).2)
    iRules.toList (fun y hy => termsOk_of_rule hy) T hok hfix r hr
  have hr1 : r.1 < T.size := by rw [hok.1]; exact (iRule_ok hr).1
  have heq : (T.getD r.1 F2.empty).union (seqSet T r.2) = T.getD r.1 F2.empty := by
    have := congrArg (fun A => A.getD r.1 F2.empty) hstep
    simp only [fstep, getD_modify, hr1, and_self, ite_true] at this
    exact this
  rw [← heq]
  exact union_has_right (seqSet_ok hok r.2 (termsOk_of_rule hr)) w hw

theorem istep_ok (a : Nat) (acc2 : Array F2) (y : ISym × List ISym) (hy : TermsOk y.2) (h : TabOk acc2) :
    TabOk (istep a acc2 y) ∧ TBelow acc2 (istep a acc2 y) := by
  obtain ⟨s, rest⟩ := y
  cases s with
  | t i => exact ⟨h, TBelow_refl _⟩
  | n b =>
    have hs : F2Ok ((seqSet first2 rest).cat (acc2.getD a F2.empty)) :=
      F2Ok_cat (seqSet_ok tabOk_first2 rest hy) (h.2 a)
    exact ⟨tabOk_modify_union h hs b, TBelow_modify_union h b _⟩

theorem termsOk_of_split {l : List ISym} {y : ISym × List ISym} (hl : TermsOk l) (hy : y ∈ splits l) :
    TermsOk y.2 := by
  obtain ⟨pre, hpre⟩ := of_mem_splits l hy
  intro i hi
  apply hl i
  rw [hpre]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)

theorem ostep_ok (acc : Array F2) (x : Nat × List ISym) (hx : TermsOk x.2) (h : TabOk acc) :
    TabOk (ostep acc x) ∧ TBelow acc (ostep acc x) :=
  foldl_inv_grow TBelow TabOk (fun y : ISym × List ISym => TermsOk y.2) TBelow_refl TBelow_trans (istep x.1)
    (fun b y hy hb => (istep_ok x.1 b y hy hb).1) (fun b y hy hb => (istep_ok x.1 b y hy hb).2)
    (splits x.2) (fun _ hy => termsOk_of_split hx hy) acc h

theorem followStep_ok (x : Array F2) (hx : TabOk x) : TabOk (followStep x) ∧ TBelow x (followStep x) := by
  rw [followStep_eq]
  exact foldl_inv_grow TBelow TabOk (fun y : Nat × List ISym => TermsOk y.2) TBelow_refl TBelow_trans ostep
    (fun b y hy hb => (ostep_ok b y hy hb).1) (fun b y hy hb => (ostep_ok b y hy hb).2)
    iRules.toList (fun y hy => termsOk_of_rule hy) x hx

theorem tabOk_foldl_set : ∀ (L : List String) (acc : Array F2), TabOk acc →
    TabOk (L.foldl (fun acc s => acc.set! (ntIndex s) endEnd) acc)
  | [], _, h => h
  | s :: L, _, h => tabOk_foldl_set L _ (tabOk_set! h F2Ok_endEnd (ntIndex s))

theorem tabOk_followInit : TabOk followInit := tabOk_foldl_set startNames _ tabOk_replicate

theorem foldl_set_keep {v : F2} (k : String → Nat) :
    ∀ (L : List String) (acc : Array F2) (j : Nat), acc.getD j F2.empty = v →
      (L.foldl (fun acc s => acc.set! (k s) v) acc).getD j F2.empty = v
  | [], _, _, h => h
  | s :: L, acc, j, h => by
    simp only [List.foldl_cons]
    apply foldl_set_keep k L
    rw [getD_set!]
    split
    · rfl
    · exact h

theorem foldl_set_mem {v : F2} (k : String → Nat) :
    ∀ (L : List String) (acc : Array F2), (∀ s ∈ L, k s < acc.size) →
      ∀ s ∈ L, (L.foldl (fun acc s => acc.set! (k s) v) acc).getD (k s) F2.empty = v
  | [], _, _, s, hs => absurd hs (by simp)
  | s' :: L, acc, hk, s, hs => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · apply foldl_set_keep k L
      rw [getD_set!, ite_eq_left ⟨rfl, hk s (List.mem_cons_self ..)⟩]
    · apply foldl_set_mem k L _ _ s hs
      intro s'' hs''
      rw [size_set!']
      exact hk s'' (List.mem_cons_of_mem _ hs'')

theorem followInit_start {s : String} (hs : s ∈ startNames) : followInit.getD (ntIndex s) F2.empty = endEnd := by
  unfold followInit
  apply foldl_set_mem ntIndex startNames _ _ s hs
  intro s' hs'
  rw [Array.size_replicate]
  exact start_index hs'

theorem follow_fix {U : Array F2} (h : follow2? = some U) : TabOk U ∧ TBelow followInit U ∧ followStep U = U := by
  rw [follow2?_eq] at h
  exact fixpoint_spec followStep TabOk TBelow TBelow_refl TBelow_trans
    (fun x hx => (followStep_ok x hx).1) (fun x hx => (followStep_ok x hx).2) tableFuel _ U tabOk_followInit h

theorem follow2_of {U : Array F2} (h : follow2? = some U) : follow2 = U := by
  rw [follow2_eq, h, Option.getD_some]

theorem tabOk_follow2 : TabOk follow2 := by
  rw [follow2_eq]
  cases h : follow2? with
  | none => exact tabOk_replicate
  | some U => exact (follow_fix h).1

theorem follow_closed {U : Array F2} (hok : TabOk U) (hfix : followStep U = U) :
    ∀ r ∈ iRules.toList, ∀ (pre post : List ISym) (b : Nat), r.2 = pre ++ ISym.n b :: post →
      ((seqSet first2 post).cat (U.getD r.1 F2.empty)).le (U.getD b F2.empty) := by
  intro r hr pre post b hrb w hw
  rw [followStep_eq] at hfix
  have hout := foldl_fixed TBelow TabOk (fun y : Nat × List ISym => TermsOk y.2) TBelow_refl TBelow_trans
    TBelow_antisymm ostep (fun b y hy hb => (ostep_ok b y hy hb).1) (fun b y hy hb => (ostep_ok b y hy hb).2)
    iRules.toList (fun y hy => termsOk_of_rule hy) U hok hfix r hr
  have hsplit : (ISym.n b, post) ∈ splits r.2 := by rw [hrb]; exact mem_splits_of pre
  have hin := foldl_fixed TBelow TabOk (fun y : ISym × List ISym => TermsOk y.2) TBelow_refl TBelow_trans
    TBelow_antisymm (istep r.1) (fun b y hy hb => (istep_ok r.1 b y hy hb).1)
    (fun b y hy hb => (istep_ok r.1 b y hy hb).2) (splits r.2)
    (fun y hy => termsOk_of_split (termsOk_of_rule hr) hy) U hok hout (ISym.n b, post) hsplit
  have hb : b < U.size := by
    rw [hok.1]
    exact (iRule_ok hr).2.1 b (by rw [hrb]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have heq : (U.getD b F2.empty).union ((seqSet first2 post).cat (U.getD r.1 F2.empty)) = U.getD b F2.empty := by
    have := congrArg (fun A => A.getD b F2.empty) hin
    simp only [istep, getD_modify, hb, and_self, ite_true] at this
    exact this
  rw [← heq]
  have hpost : TermsOk post := termsOk_of_split (termsOk_of_rule hr) hsplit
  exact union_has_right (F2Ok_cat (seqSet_ok tabOk_first2 post hpost) (hok.2 _)) w hw

theorem tc_first : ∀ T, first2? = some T → ∀ r ∈ iRules.toList, (seqSet T r.2).le (T.getD r.1 F2.empty) := by
  intro T hT
  obtain ⟨hok, hfix⟩ := first_fix hT
  exact first_closed hok hfix

theorem tc_follow : ∀ U, follow2? = some U →
    (∀ s ∈ startNames, endEnd.le (U.getD (ntIndex s) F2.empty)) ∧
    ∀ r ∈ iRules.toList, ∀ (pre post : List ISym) (b : Nat), r.2 = pre ++ ISym.n b :: post →
      ((seqSet first2 post).cat (U.getD r.1 F2.empty)).le (U.getD b F2.empty) := by
  intro U hU
  obtain ⟨hok, hgrow, hfix⟩ := follow_fix hU
  refine ⟨?_, follow_closed hok hfix⟩
  intro s hs w hw
  have hb := hgrow.2 (ntIndex s)
  rw [followInit_start hs] at hb
  exact has_of_below hb w hw

theorem first_closed_global (h : first2?.isSome = true) :
    ∀ r ∈ iRules.toList, (seqSet first2 r.2).le (first2.getD r.1 F2.empty) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
  rw [first2_of hT]
  exact tc_first T hT

/-! ## The first two terminals of a tree -/

mutual
theorem tree_first (T : Array F2) (hT : TabOk T)
    (hcl : ∀ r ∈ iRules.toList, (seqSet T r.2).le (T.getD r.1 F2.empty)) :
    ∀ lt : LTree, lt.wf = true → F2Ok (symSet T lt.sym) ∧ (symSet T lt.sym).has (lt.terms.take 2) = true
  | .leaf i tok, h => by
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi0, _⟩ := h
    have hi : i < nLa := by rw [nLa_eq]; omega
    exact ⟨F2Ok_single hi, single_has i⟩
  | .node r kids, h => by
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hr, hk⟩, hw⟩ := h
    have hmem := ruleAt_mem hr
    have hl := kids_first T hT hcl kids hw
    refine ⟨hT.2 (ruleAt r).1, ?_⟩
    show (T.getD (ruleAt r).1 F2.empty).has ((LTree.termsList kids).take 2) = true
    apply hcl _ hmem
    rw [← hk]
    exact hl.2

theorem kids_first (T : Array F2) (hT : TabOk T)
    (hcl : ∀ r ∈ iRules.toList, (seqSet T r.2).le (T.getD r.1 F2.empty)) :
    ∀ ks : List LTree, LTree.wfList ks = true →
      F2Ok (seqSet T (ks.map LTree.sym)) ∧ (seqSet T (ks.map LTree.sym)).has ((LTree.termsList ks).take 2) = true
  | [], _ => ⟨F2Ok_epsilon, rfl⟩
  | k :: ks, h => by
    simp only [LTree.wfList, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := tree_first T hT hcl k h.1
    obtain ⟨h3, h4⟩ := kids_first T hT hcl ks h.2
    exact ⟨F2Ok_cat h1 h3, cat_has h1 h3 _ _ h2 h4⟩
end

theorem wfList_suffix : ∀ (k1 : List LTree) (k : LTree) (k2 : List LTree),
    LTree.wfList (k1 ++ k :: k2) = true → LTree.wf k = true ∧ LTree.wfList k2 = true
  | [], k, k2, h => by
    simp only [List.nil_append, LTree.wfList, Bool.and_eq_true] at h
    exact h
  | x :: k1, k, k2, h => by
    simp only [List.cons_append, LTree.wfList, Bool.and_eq_true] at h
    exact wfList_suffix k1 k k2 h.2

theorem yieldList_append : ∀ (a b : List LTree), LTree.yieldList (a ++ b) = LTree.yieldList a ++ LTree.yieldList b
  | [], b => rfl
  | k :: a, b => by
    show LTree.yield k ++ LTree.yieldList (a ++ b) = (LTree.yield k ++ LTree.yieldList a) ++ LTree.yieldList b
    rw [yieldList_append a b, List.append_assoc]

theorem take_two {w : List Nat} (hw : w.length = 2) : w.take 2 = w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · simp at hw
  · simp at hw
  · rfl
  · simp at hw <;> omega

theorem follow_sound (h1 : first2?.isSome = true) (h2 : follow2?.isSome = true)
    (r : Nat) (k1 : List LTree) (k : LTree) (k2 : List LTree) (b : Nat) (w : List Nat)
    (hwf : (LTree.node r (k1 ++ k :: k2)).wf = true) (hk : k.sym = .n b) (hw : w.length = 2)
    (hfw : (follow2.getD (ruleAt r).1 F2.empty).has w = true) :
    (follow2.getD b F2.empty).has ((LTree.termsList k2 ++ w).take 2) = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp h2
  have hu2 : follow2 = U := follow2_of hU
  simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
  obtain ⟨⟨hr, hkids⟩, hwl⟩ := hwf
  have hrhs : (ruleAt r).2 = k1.map LTree.sym ++ ISym.n b :: k2.map LTree.sym := by
    rw [← hkids, List.map_append, List.map_cons, hk]
  have hmem := ruleAt_mem hr
  have hcl := (tc_follow U hU).2 (ruleAt r) hmem _ _ b hrhs
  obtain ⟨-, hwl2⟩ := wfList_suffix k1 k k2 hwl
  have hkf := kids_first first2 tabOk_first2 (first_closed_global h1) k2 hwl2
  have hUok : TabOk U := by rw [← hu2]; exact tabOk_follow2
  have hv : (U.getD (ruleAt r).1 F2.empty).has (w.take 2) = true := by
    rw [take_two hw, ← hu2]
    exact hfw
  rw [hu2]
  exact hcl _ (cat_has hkf.1 (hUok.2 _) (LTree.termsList k2) w hkf.2 hv)

/-! ## What a shaped token satisfies -/

/-- The external terminal predicates, in `externalIndices`' order. -/
def extList : List Terminal := [Terminal.digits, .ident, .typeid, .label, .opname, .literal, .string]

theorem takeWhile_digits : ∀ (l : List Char), (∀ c ∈ l, c.isDigit = true) → l.takeWhile (· != '_') = l
  | [], _ => rfl
  | c :: l, h => by
    have hd := h c (List.mem_cons_self ..)
    have hc : (c != '_') = true := by
      have hne : c ≠ '_' := by
        intro e
        rw [e] at hd
        exact absurd hd (by decide)
      simpa using hne
    have ih := takeWhile_digits l (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    first
    | (rw [List.takeWhile_cons_of_pos hc, ih])
    | (simp only [List.takeWhile, hc]; rw [ih])

theorem splitSuffix_digits (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) : splitSuffix cs = none := by
  have hw : cs.reverse.takeWhile (· != '_') = cs.reverse :=
    takeWhile_digits _ (fun c hc => h c (List.mem_reverse.mp hc))
  unfold splitSuffix
  first
  | (simp only [hw, List.length_reverse, beq_self_eq_true, ite_true]; done)
  | simp [hw]

theorem numericShape_digits (s : String) (h : s.toList.all Char.isDigit = true) : numericShape s = none := by
  unfold numericShape
  simp only [splitSuffix_digits s.toList (List.all_eq_true.mp h)]

theorem digits_not_literal (t : Tok) (h : satisfies t .digits = true) : satisfies t .literal = false := by
  simp only [satisfies, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsh, -⟩, hall⟩ := h
  simp only [satisfies, literalShape?, hsh]
  simp [numericShape_digits _ hall]

theorem mem_atoms_acc (x : String) :
    ∀ (L : List Production) (acc : List String), x ∈ acc → x ∈ L.foldl (fun acc p => acc ++ p.rhs.atoms) acc
  | [], _, h => h
  | _ :: L, _, h => mem_atoms_acc x L _ (List.mem_append_left _ h)

theorem mem_atoms_fold (x : String) :
    ∀ (L : List Production) (acc : List String) (p : Production), p ∈ L → x ∈ p.rhs.atoms →
      x ∈ L.foldl (fun acc p => acc ++ p.rhs.atoms) acc
  | [], _, _, hp, _ => absurd hp (by simp)
  | q :: L, acc, p, hp, hx => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact mem_atoms_acc x L _ (List.mem_append_right _ hx)
    · exact mem_atoms_fold x L _ p hp hx

theorem mem_dedupe_fold (x : String) : ∀ (L acc : List String), (x ∈ acc ∨ x ∈ L) →
    x ∈ L.foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) acc
  | [], _, h => h.elim id (fun h => absurd h (by simp))
  | s :: L, acc, h => by
    simp only [List.foldl_cons]
    apply mem_dedupe_fold x L
    rcases h with h | h
    · left
      split
      · exact h
      · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        split
        · rename_i hc
          exact List.contains_iff_mem.mp hc
        · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · exact Or.inr h

theorem unit_mem_fixedAtoms : "unit" ∈ fixedAtoms := by
  obtain ⟨p, hp, hu⟩ := List.any_eq_true.mp unitIsAtom
  have hu' : "unit" ∈ p.rhs.atoms := List.contains_iff_mem.mp hu
  unfold fixedAtoms
  exact mem_dedupe_fold "unit" _ [] (Or.inr (mem_atoms_fold "unit" grammar [] p hp hu'))

theorem unit_reserved : reservedWords.contains "unit" = true := by
  unfold reservedWords
  rw [List.contains_iff_mem, List.mem_filter]
  refine ⟨unit_mem_fixedAtoms, ?_⟩
  decide +kernel

theorem ident_not_literal (t : Tok) (h : satisfies t .ident = true) : satisfies t .literal = false := by
  simp only [satisfies, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hsh, hres⟩ := h
  simp only [satisfies, literalShape?, hsh]
  by_cases hu : t.text = "unit"
  · exfalso
    rw [hu, unit_reserved] at hres
    exact absurd hres (by decide)
  · simp [hu]

/-- A token satisfies at most one external terminal predicate: they admit
different shapes, except `"[0-9]+"` and `literal`, which a numeric token of
digits alone does not both satisfy, having no suffix, and IDENT and
`literal`, which `unit`, a fixed atom, does not both satisfy. -/
theorem externals_exclusive (t : Tok) (x y : Terminal) (hx : x ∈ extList) (hy : y ∈ extList)
    (sx : satisfies t x = true) (sy : satisfies t y = true) : x = y := by
  simp only [extList, List.mem_cons, List.mem_nil_iff, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | rfl
  | (exfalso; rw [digits_not_literal t sx] at sy; exact Bool.false_ne_true sy)
  | (exfalso; rw [digits_not_literal t sy] at sx; exact Bool.false_ne_true sx)
  | (exfalso; rw [ident_not_literal t sx] at sy; exact Bool.false_ne_true sy)
  | (exfalso; rw [ident_not_literal t sy] at sx; exact Bool.false_ne_true sx)
  | (exfalso; revert sx sy; cases hsh : t.shape <;> simp [satisfies, literalShape?, hsh])

theorem tokSats_cases {t : Tok} {i : Nat} (h : i ∈ tokSats t) :
    (i = termIndex (.fixed t.text) ∧ i < eofIndex) ∨
      ∃ x, x ∈ extList ∧ x ∈ grammarTerms ∧ i = termIndex x ∧ satisfies t x = true := by
  simp only [tokSats, List.mem_append] at h
  rcases h with h | h
  · left
    by_cases hc : termIndex (.fixed t.text) < eofIndex
    · rw [ite_eq_left hc] at h
      have hi : i = termIndex (.fixed t.text) := List.mem_singleton.mp h
      exact ⟨hi, by rw [hi]; exact hc⟩
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)
  · right
    obtain ⟨⟨x, j⟩, hxj, hsome⟩ := List.mem_filterMap.mp h
    have hs : (if satisfies t x = true then some j else none) = some i := hsome
    have hext : (x, j) ∈ externalIndices := hxj
    unfold externalIndices at hext
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hext
    by_cases hcont : grammarTerms.contains y = true
    · rw [ite_eq_left hcont] at hy'
      have hpair := Prod.mk.inj (Option.some.inj hy')
      have hyx : y = x := hpair.1
      have hjy : termIndex y = j := hpair.2
      rw [← hyx] at hs
      by_cases hsat : satisfies t y = true
      · rw [ite_eq_left hsat] at hs
        have hji : j = i := Option.some.inj hs
        exact ⟨y, hy, List.contains_iff_mem.mp hcont, by rw [← hji, ← hjy], hsat⟩
      · rw [ite_eq_right hsat] at hs
        exact absurd hs (by simp)
    · rw [ite_eq_right hcont] at hy'
      exact absurd hy' (by simp)

theorem tokSats_term {t : Tok} {i : Nat} (h : i ∈ tokSats t) :
    i < eofIndex ∧ termIndex (termsArray.getD i default) = i ∧
      satisfies t (termsArray.getD i default) = true ∧
      (termsArray.getD i default = .fixed t.text ∨ termsArray.getD i default ∈ extList) := by
  rcases tokSats_cases h with ⟨hi, hlt⟩ | ⟨x, hx, hm, hi, hs⟩
  · have hm : Terminal.fixed t.text ∈ grammarTerms := by
      apply mem_of_listIndex_lt
      rw [← termIndex_eq, ← eofIndex_eq, ← hi]
      exact hlt
    rw [hi, termsArray_getD_index hm]
    exact ⟨by rw [← hi]; exact hlt, rfl, by simp [satisfies], Or.inl rfl⟩
  · rw [hi, termsArray_getD_index hm]
    exact ⟨termIndex_lt hm, rfl, hs, Or.inr hx⟩

theorem shaped_form {t : Tok} (h : t.shaped = true) :
    ∃ u, formSegment 0 (bytesOf t.text) = .ok [u] ∧ u.shape = t.shape ∧ u.text = t.text := by
  unfold Tok.shaped at h
  cases hf : formSegment 0 (bytesOf t.text) with
  | error e =>
    rw [hf] at h
    exact absurd h (by simp)
  | ok toks =>
    rw [hf] at h
    match toks, h with
    | [u], h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨u, rfl, h.1, h.2⟩
    | [], h => exact absurd h (by simp)
    | _ :: _ :: _, h => exact absurd h (by simp)

theorem laOverlap_self (i : Nat) : laOverlap i i = true := by
  unfold laOverlap
  simp

theorem laOverlap_fixed_ext {i j : Nat} {s : String} {e : Terminal} {u : Tok}
    (hij : i ≠ j) (hi : i < eofIndex) (hj : j < eofIndex)
    (hxi : termsArray.getD i default = .fixed s) (hxj : termsArray.getD j default = e) (he : e ∈ extList)
    (hu : formSegment 0 (bytesOf s) = .ok [u]) (hsat : satisfies u e = true) : laOverlap i j = true := by
  have h1 : ¬ (i == j) = true := by simpa using hij
  have h2 : ¬ (i == eofIndex || j == eofIndex) = true := by
    have a : i ≠ eofIndex := Nat.ne_of_lt hi
    have b : j ≠ eofIndex := Nat.ne_of_lt hj
    simp [a, b]
  unfold laOverlap
  rw [ite_eq_right h1, ite_eq_right h2, hxi, hxj]
  simp only [extList, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (simp only [hu]; exact hsat)
  | simp [hu, hsat]

theorem laOverlap_ext_fixed {i j : Nat} {s : String} {e : Terminal} {u : Tok}
    (hij : i ≠ j) (hi : i < eofIndex) (hj : j < eofIndex)
    (hxi : termsArray.getD i default = e) (hxj : termsArray.getD j default = .fixed s) (he : e ∈ extList)
    (hu : formSegment 0 (bytesOf s) = .ok [u]) (hsat : satisfies u e = true) : laOverlap i j = true := by
  have h1 : ¬ (i == j) = true := by simpa using hij
  have h2 : ¬ (i == eofIndex || j == eofIndex) = true := by
    have a : i ≠ eofIndex := Nat.ne_of_lt hi
    have b : j ≠ eofIndex := Nat.ne_of_lt hj
    simp [a, b]
  unfold laOverlap
  rw [ite_eq_right h1, ite_eq_right h2, hxi, hxj]
  simp only [extList, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (simp only [hu]; exact hsat)
  | simp [hu, hsat]

/-- The lookahead symbols of a shaped token overlap pairwise: its fixed atom's
one formed token is the token itself, and it satisfies at most one external
predicate. -/
def PW (l : List Nat) : Prop := ∀ i ∈ l, ∀ j ∈ l, laOverlap i j = true

theorem tokSats_overlap {t : Tok} (ht : t.shaped = true) {i j : Nat}
    (hi : i ∈ tokSats t) (hj : j ∈ tokSats t) : laOverlap i j = true := by
  by_cases hij : i = j
  · rw [hij]; exact laOverlap_self j
  obtain ⟨hi1, hi2, hi3, hi4⟩ := tokSats_term hi
  obtain ⟨hj1, hj2, hj3, hj4⟩ := tokSats_term hj
  have hne : termsArray.getD i default ≠ termsArray.getD j default := by
    intro e
    apply hij
    rw [← hi2, ← hj2, e]
  obtain ⟨u, hu, hus, hut⟩ := shaped_form ht
  rcases hi4 with hfi | hei <;> rcases hj4 with hfj | hej
  · exact absurd (hfi.trans hfj.symm) hne
  · exact laOverlap_fixed_ext hij hi1 hj1 hfi rfl hej hu
      (by rw [satisfies_of_shape_text hus hut]; exact hj3)
  · exact laOverlap_ext_fixed hij hi1 hj1 rfl hfj hei hu
      (by rw [satisfies_of_shape_text hus hut]; exact hi3)
  · exact absurd (externals_exclusive t _ _ hei hej hi3 hj3) hne

theorem tokSats_pw {t : Tok} (ht : t.shaped = true) : PW (tokSats t) :=
  fun _ hi _ hj => tokSats_overlap ht hi hj

theorem ext_in_filterMap {tok : Tok} {x : Terminal} (hx : x ∈ extList) (hm : x ∈ grammarTerms)
    (hs : satisfies tok x = true) :
    termIndex x ∈ externalIndices.filterMap (fun (y, j) => if satisfies tok y then some j else none) := by
  refine List.mem_filterMap.mpr ⟨(x, termIndex x), ?_, ?_⟩
  · unfold externalIndices
    exact List.mem_filterMap.mpr ⟨x, hx,
      show (if grammarTerms.contains x = true then some (x, termIndex x) else none) = some (x, termIndex x) by
        rw [ite_eq_left (List.contains_iff_mem.mpr hm)]⟩
  · show (if satisfies tok x = true then some (termIndex x) else none) = some (termIndex x)
    rw [ite_eq_left hs]

theorem leaf_in_tokSats {i : Nat} {tok : Tok} (hi : i < eofIndex)
    (hs : satisfies tok (termsArray.getD i default) = true) : i ∈ tokSats tok := by
  have hil : i < grammarTerms.length := by rw [← eofIndex_eq]; exact hi
  have hx : grammarTerms[i]? = some grammarTerms[i] := List.getElem?_eq_getElem hil
  have hxa : termsArray.getD i default = grammarTerms[i] := termsArray_getD_of hx
  have hxi : termIndex grammarTerms[i] = i := by
    rw [termIndex_eq]
    exact listIndex_of_getElem? grammarTerms grammarTerms_nodup i _ hx
  have hxm : grammarTerms[i] ∈ grammarTerms := by
    first
    | exact List.getElem_mem hil
    | exact List.getElem_mem _ _ hil
    | simp
  rw [hxa] at hs
  generalize grammarTerms[i] = x at hs hxi hxm
  simp only [tokSats, List.mem_append]
  rcases x with s | _ | _ | _ | _ | _ | _ | _
  · left
    have hst : tok.text = s := by simpa [satisfies] using hs
    rw [hst, hxi, ite_eq_left hi]
    exact List.mem_singleton.mpr rfl
  all_goals
    right
    rw [← hxi]
    exact ext_in_filterMap (by simp [extList]) hxm hs

/-! ## The lookahead sets around a node -/

/-- The terminals of a list of leaves lie, one by one, in the sets of their
tokens. -/
def termsIn : List Nat → List (List Nat) → Prop
  | [], [] => True
  | t :: ts, Y :: Ys => t ∈ Y ∧ termsIn ts Ys
  | _, _ => False

theorem termsIn_append : ∀ (a : List Nat) (A : List (List Nat)) (b : List Nat) (B : List (List Nat)),
    termsIn a A → termsIn b B → termsIn (a ++ b) (A ++ B)
  | [], [], _, _, _, hb => hb
  | _ :: a, _ :: A, b, B, h, hb => by
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, termsIn_append a A b B h2 hb⟩
  | [], _ :: _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, h, _ => False.elim h

mutual
theorem terms_in : ∀ lt : LTree, lt.wf = true → termsIn lt.terms (lt.yield.map tokSats)
  | .leaf i tok, h => by
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨leaf_in_tokSats h.1 h.2, trivial⟩
  | .node _ kids, h => by
    simp only [LTree.wf, Bool.and_eq_true] at h
    exact terms_inList kids h.2

theorem terms_inList : ∀ ks : List LTree, LTree.wfList ks = true →
    termsIn (LTree.termsList ks) ((LTree.yieldList ks).map tokSats)
  | [], _ => trivial
  | k :: ks, h => by
    simp only [LTree.wfList, Bool.and_eq_true] at h
    have := termsIn_append _ _ _ _ (terms_in k h.1) (terms_inList ks h.2)
    rw [← List.map_append] at this
    exact this
end

theorem laOf_cons_zero (Y : List Nat) (L : List (List Nat)) : laOf (Y :: L) 0 = Y := by
  first
  | simp [laOf]
  | rfl

theorem laOf_cons_one (Y : List Nat) (L : List (List Nat)) : laOf (Y :: L) 1 = laOf L 0 := by
  first
  | simp [laOf]
  | rfl

theorem take2_in {ts : List Nat} {Ys : List (List Nat)} (h : termsIn ts Ys) (las : List (List Nat))
    {i0 j0 : Nat} (hi : i0 ∈ laOf las 0) (hj : j0 ∈ laOf las 1) :
    ∃ x y, (ts ++ [i0, j0]).take 2 = [x, y] ∧ x ∈ laOf (Ys ++ las) 0 ∧ y ∈ laOf (Ys ++ las) 1 := by
  match ts, Ys, h with
  | [], [], _ =>
    refine ⟨i0, j0, rfl, ?_, ?_⟩
    · rw [List.nil_append]; exact hi
    · rw [List.nil_append]; exact hj
  | [t0], [Y0], h =>
    obtain ⟨h0, _⟩ := h
    refine ⟨t0, i0, rfl, ?_, ?_⟩
    · rw [List.cons_append, laOf_cons_zero]; exact h0
    · rw [List.cons_append, laOf_cons_one, List.nil_append]; exact hi
  | t0 :: t1 :: _, Y0 :: Y1 :: _, h =>
    obtain ⟨h0, h1, _⟩ := h
    refine ⟨t0, t1, rfl, ?_, ?_⟩
    · rw [List.cons_append, laOf_cons_zero]; exact h0
    · rw [List.cons_append, laOf_cons_one, List.cons_append, laOf_cons_zero]; exact h1
  | [], _ :: _, h => exact False.elim h
  | _ :: _, [], h => exact False.elim h
  | [_], _ :: _ :: _, h =>
    obtain ⟨_, h2⟩ := h
    exact False.elim h2
  | _ :: _ :: _, [_], h =>
    obtain ⟨_, h2⟩ := h
    exact False.elim h2

theorem pw_eof : PW [eofIndex] := by
  intro i hi j hj
  rw [List.mem_singleton] at hi hj
  rw [hi, hj]
  exact laOverlap_self _

theorem pw_nil_laOf (k : Nat) : PW (laOf [] k) := by
  have : laOf [] k = [eofIndex] := by simp [laOf]
  rw [this]
  exact pw_eof

theorem pw_las {las : List (List Nat)} (hl : ∀ l ∈ las.take 2, PW l) : ∀ k, k < 2 → PW (laOf las k) := by
  intro k hk
  match las, k, hk, hl with
  | [], k, _, _ => exact pw_nil_laOf k
  | l0 :: _, 0, _, hl =>
    rw [laOf_cons_zero]
    exact hl l0 (List.mem_cons_self ..)
  | [_], 1, _, _ =>
    rw [laOf_cons_one]
    exact pw_nil_laOf 0
  | _ :: l1 :: _, 1, _, hl =>
    rw [laOf_cons_one, laOf_cons_zero]
    exact hl l1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | _, k + 2, hk, _ => exact absurd hk (by omega)

theorem pw_laOf {Ys las : List (List Nat)} (hY : ∀ Y ∈ Ys, PW Y) (hl : ∀ l ∈ las.take 2, PW l) :
    ∀ k, k < 2 → PW (laOf (Ys ++ las) k) := by
  intro k hk
  match Ys, k, hk, hY with
  | [], k, hk, _ =>
    rw [List.nil_append]
    exact pw_las hl k hk
  | Y0 :: _, 0, _, hY =>
    rw [List.cons_append, laOf_cons_zero]
    exact hY Y0 (List.mem_cons_self ..)
  | [_], 1, _, _ =>
    rw [List.cons_append, laOf_cons_one, List.nil_append]
    exact pw_las hl 0 (by decide)
  | _ :: Y1 :: _, 1, _, hY =>
    rw [List.cons_append, laOf_cons_one, List.cons_append, laOf_cons_zero]
    exact hY Y1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | _, k + 2, hk, _ => exact absurd hk (by omega)

theorem take1_sub {las : List (List Nat)} {l : List Nat} (h : l ∈ las.take 1) : l ∈ las.take 2 := by
  match las, h with
  | [], h => exact absurd h (by simp)
  | l0 :: _, h =>
    have : l = l0 := by simpa using h
    rw [this]
    exact List.mem_cons_self ..

theorem pw_take2 {Ys las : List (List Nat)} (hY : ∀ Y ∈ Ys, PW Y) (hl : ∀ l ∈ las.take 2, PW l) :
    ∀ l ∈ (Ys ++ las).take 2, PW l := by
  intro l hm
  match Ys, hY, hm with
  | [], _, hm => exact hl l hm
  | [Y0], hY, hm =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hY _ (List.mem_cons_self ..)
    · exact hl l (take1_sub hm)
  | Y0 :: Y1 :: _, hY, hm =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hY _ (List.mem_cons_self ..)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hY _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact absurd hm (by simp)

theorem laAt_mid (pre Ys las : List (List Nat)) (k : Nat) :
    laAt (pre ++ Ys ++ las).toArray (pre.length + k) = laOf (Ys ++ las) k := by
  unfold laAt laOf
  rw [getD_toArray, List.append_assoc, getD_append_len]

/-! ## The recognizer's choice -/

/-- The test `chooseArm` applies to an arm's `SELECT_2` rows at a position. -/
def armMatches (sats : Array (List Nat)) (p : Nat) (x : List ISym × Array Nat) : Bool :=
  (laAt sats p).any fun i => (x.2.getD i 0 &&& maskOf (laAt sats (p + 1))) != 0

private theorem chooseWith_of
    {A : Array (List (List ISym × Array Nat))} {sats : Array (List Nat)} {a p : Nat} {rhs0 : List ISym}
    (hfind : ((A.getD a []).find? (armMatches sats p)).map (·.1) = some rhs0)
    (hsingle : ∀ rhs sel, A.getD a [] = [(rhs, sel)] → rhs = rhs0) :
    chooseArmWith A sats a p = some rhs0 := by
  dsimp only [chooseArmWith]
  generalize A.getD a [] = xs at hfind hsingle ⊢
  rcases xs with _ | ⟨⟨rhs1, sel1⟩, _ | ⟨e2, t⟩⟩
  · simp at hfind
  · have := hsingle rhs1 sel1 rfl
    subst this
    rfl
  · exact hfind

theorem chooseArm_of {sats : Array (List Nat)} {a p : Nat} {rhs0 : List ISym}
    (hfind : ((arms.getD a []).find? (armMatches sats p)).map (·.1) = some rhs0)
    (hsingle : ∀ rhs sel, arms.getD a [] = [(rhs, sel)] → rhs = rhs0) :
    chooseArm sats a p = some rhs0 := by
  rw [show chooseArm = chooseArmWith arms from rfl]
  exact chooseWith_of (A := arms) (sats := sats) (a := a) (p := p) hfind hsingle

theorem arms_fold_getD : ∀ (L : List (Nat × List ISym)) (acc : Array (List (List ISym × Array Nat))) (A : Nat),
    A < acc.size → (L.foldl astep acc).getD A [] =
      acc.getD A [] ++ (L.filter (fun x => x.1 == A)).map (fun x => (x.2, select2 x.1 x.2))
  | [], acc, A, _ => by simp
  | x :: L, acc, A, hA => by
    rw [List.foldl_cons, arms_fold_getD L (astep acc x) A (by unfold astep; rw [size_modify']; exact hA)]
    unfold astep
    rw [getD_modify]
    by_cases hx : x.1 = A
    · rw [ite_eq_left ⟨hx, hA⟩]
      simp [hx]
    · rw [ite_eq_right (fun h => hx h.1)]
      simp [hx]

theorem arms_getD {A : Nat} (hA : A < ntNames.length) :
    arms.getD A [] = (iRules.toList.filter (fun x => x.1 == A)).map (fun x => (x.2, select2 x.1 x.2)) := by
  rw [arms_eq, arms_fold_getD _ _ A (by simpa using hA), getD_replicate]
  simp

theorem select2_size (a : Nat) (rhs : List ISym) : (select2 a rhs).size = nLa := cat_two_size _ _

theorem select2_index_lt {a : Nat} {rhs : List ISym} {i : Nat} (h : (select2 a rhs).getD i 0 ≠ 0) : i < nLa := by
  have := lt_of_getD_ne h
  rw [select2_size] at this
  exact this

theorem select2_bits {a : Nat} {rhs : List ISym} (hP : TermsOk rhs) (i j : Nat)
    (h : Nat.testBit ((select2 a rhs).getD i 0) j = true) : j < nLa :=
  (F2Ok_cat (seqSet_ok tabOk_first2 rhs hP) (tabOk_follow2.2 a)).2.2 i j h

theorem mem_maskIndices {m b : Nat} : b ∈ maskIndices m ↔ b < nLa ∧ Nat.testBit m b = true := by
  unfold maskIndices
  rw [List.mem_filter, List.mem_range]

theorem testBit_overlapMasks {a b : Nat} (ha : a < nLa) (hb : b < nLa) :
    Nat.testBit (overlapMasks.getD a 0) b = true ↔ laOverlap a b = true := by
  unfold overlapMasks
  rw [getD_ofFn, dite_eq_left ha]
  have h := testBit_foldl_cond (fun j => laOverlap a j) (List.range nLa) 0 b
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at h
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

theorem testBit_widen (m y : Nat) :
    Nat.testBit (widen m) y = true ↔ ∃ i ∈ maskIndices m, Nat.testBit (overlapMasks.getD i 0) y = true := by
  unfold widen
  rw [testBit_foldl_or (fun i => overlapMasks.getD i 0)]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]

theorem rowsMeet_of {xr yr : Array Nat} {i' x j' y : Nat}
    (hi' : i' < nLa) (hx : x < nLa) (hj' : j' < nLa) (hy : y < nLa)
    (hxr : Nat.testBit (xr.getD i' 0) j' = true) (hyr : Nat.testBit (yr.getD x 0) y = true)
    (ho1 : laOverlap i' x = true) (ho2 : laOverlap j' y = true) : rowsMeet xr yr = true := by
  unfold rowsMeet
  rw [List.any_eq_true]
  refine ⟨i', List.mem_range.mpr hi', ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true]
  refine ⟨ne_zero_of_testBit hxr, x, mem_maskIndices.mpr ⟨hx, (testBit_overlapMasks hi' hx).mpr ho1⟩, ?_⟩
  apply ne_zero_of_testBit (j := y)
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨(testBit_widen _ _).mpr ⟨j', mem_maskIndices.mpr ⟨hj', hxr⟩, (testBit_overlapMasks hj' hy).mpr ho2⟩,
    hyr⟩

/-- Two arms of one decision whose rows one token pair can match are a
conflict, which `strongLL2` excludes. -/
theorem conflict_absurd (hs : GrammarStrongLL2) {A : Nat} (hA : A < ntNames.length)
    {L1 L2 : List (List ISym × Array Nat)} {e e' : List ISym × Array Nat}
    (hl : arms.getD A [] = L1 ++ e :: L2) (he' : e' ∈ L1) (hmeet : rowsMeet e'.2 e.2 = true) : False := by
  have hpair : (e', e) ∈ pairsOf (arms.getD A []) := by
    rw [hl]
    exact pairsOf_append L1 (e :: L2) he' (List.mem_cons_self ..)
  obtain ⟨p1, p2, hp, h1, h2⟩ := pairsOf_zip (arms.getD A []) (List.range (arms.getD A []).length)
    (by simp) hpair
  have hc : (ntNames.getD A "", p1.1, p2.1) ∈ conflicts := by
    unfold conflicts
    refine List.mem_flatMap.mpr ⟨A, List.mem_range.mpr hA, ?_⟩
    refine List.mem_filterMap.mpr ⟨(p1, p2), hp, ?_⟩
    show (if rowsMeet p1.2.2 p2.2.2 = true then some (ntNames.getD A "", p1.1, p2.1) else none) = _
    rw [h1, h2, ite_eq_left hmeet]
  have hne : conflicts.isEmpty = false := by
    cases hcs : conflicts with
    | nil =>
      rw [hcs] at hc
      exact absurd hc (by simp)
    | cons _ _ => rfl
  unfold GrammarStrongLL2 strongLL2 at hs
  rw [hne] at hs
  simp at hs

theorem choose_exact (hs : GrammarStrongLL2)
    (hfirst : ∀ r ∈ iRules.toList, (seqSet first2 r.2).le (first2.getD r.1 F2.empty))
    (r : Nat) (kids : List LTree) (pre las : List (List Nat))
    (hwf : (LTree.node r kids).wf = true) (hsh : ∀ t ∈ LTree.yieldList kids, t.shaped = true)
    (had : admissible (ruleAt r).1 las = true) :
    chooseArm (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray (ruleAt r).1 pre.length =
      some (ruleAt r).2 := by
  simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
  obtain ⟨⟨hr, hkids⟩, hwl⟩ := hwf
  have hmem : ruleAt r ∈ iRules.toList := ruleAt_mem hr
  have hA : (ruleAt r).1 < ntNames.length := (iRule_ok hmem).1
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at had
  obtain ⟨hpwl, i0, hi0, j0, hj0, hf0⟩ := had
  have hin := terms_inList kids hwl
  obtain ⟨x, y, hxy, hx, hy⟩ := take2_in hin las hi0 hj0
  have hpwY : ∀ Y ∈ (LTree.yieldList kids).map tokSats, PW Y := by
    intro Y hY
    obtain ⟨t, ht, hYt⟩ := List.mem_map.mp hY
    rw [← hYt]
    exact tokSats_pw (hsh t ht)
  have hpw0 := pw_laOf hpwY hpwl 0 (by decide)
  have hpw1 := pw_laOf hpwY hpwl 1 (by decide)
  have hkf := kids_first first2 tabOk_first2 hfirst kids hwl
  rw [hkids] at hkf
  have hcat := cat_has hkf.1 (tabOk_follow2.2 (ruleAt r).1) (LTree.termsList kids) [i0, j0] hkf.2 hf0
  rw [hxy] at hcat
  have hsel0 : Nat.testBit ((select2 (ruleAt r).1 (ruleAt r).2).getD x 0) y = true := hcat
  have hxlt : x < nLa := select2_index_lt (ne_zero_of_testBit hsel0)
  have hylt : y < nLa := select2_bits (termsOk_of_rule hmem) x y hsel0
  have hla0 : laAt (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray pre.length =
      laOf ((LTree.yieldList kids).map tokSats ++ las) 0 := laAt_mid pre _ las 0
  have hla1 : laAt (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray (pre.length + 1) =
      laOf ((LTree.yieldList kids).map tokSats ++ las) 1 := laAt_mid pre _ las 1
  have harms := arms_getD hA
  have he : ((ruleAt r).2, select2 (ruleAt r).1 (ruleAt r).2) ∈ arms.getD (ruleAt r).1 [] := by
    rw [harms]
    exact List.mem_map.mpr ⟨ruleAt r, List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩
  obtain ⟨L1, L2, hl⟩ := mem_split _ he
  have hPe : armMatches (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray pre.length
      ((ruleAt r).2, select2 (ruleAt r).1 (ruleAt r).2) = true := by
    have hand : ((select2 (ruleAt r).1 (ruleAt r).2).getD x 0 &&&
        maskOf (laOf ((LTree.yieldList kids).map tokSats ++ las) 1)) ≠ 0 := by
      apply ne_zero_of_testBit (j := y)
      rw [Nat.testBit_and, hsel0, (testBit_maskOf _ _).mpr hy]
      rfl
    have hany : (laOf ((LTree.yieldList kids).map tokSats ++ las) 0).any (fun i =>
        ((select2 (ruleAt r).1 (ruleAt r).2).getD i 0 &&&
          maskOf (laOf ((LTree.yieldList kids).map tokSats ++ las) 1)) != 0) = true :=
      List.any_eq_true.mpr ⟨x, hx, bne_iff_ne.mpr hand⟩
    rw [← hla0, ← hla1] at hany
    exact hany
  have hP1 : ∀ e' ∈ L1, armMatches (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray pre.length e' =
      false := by
    intro e' he'
    cases hm : armMatches (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray pre.length e' with
    | false => rfl
    | true =>
      exfalso
      have he'l : e' ∈ arms.getD (ruleAt r).1 [] := by
        rw [hl]
        exact List.mem_append_left _ he'
      rw [harms] at he'l
      obtain ⟨r', hr'f, he'eq⟩ := List.mem_map.mp he'l
      have hr'mem : r' ∈ iRules.toList := (List.mem_filter.mp hr'f).1
      subst he'eq
      have hm' : (laAt (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray pre.length).any (fun i =>
          ((select2 r'.1 r'.2).getD i 0 &&&
            maskOf (laAt (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray (pre.length + 1))) != 0) =
          true := hm
      rw [hla0, hla1] at hm'
      obtain ⟨i', hi', hne⟩ := List.any_eq_true.mp hm'
      have hne' : ((select2 r'.1 r'.2).getD i' 0 &&&
          maskOf (laOf ((LTree.yieldList kids).map tokSats ++ las) 1)) ≠ 0 := bne_iff_ne.mp hne
      obtain ⟨j', hj'⟩ := exists_testBit_of_ne_zero hne'
      rw [Nat.testBit_and, Bool.and_eq_true] at hj'
      obtain ⟨hj'1, hj'2⟩ := hj'
      have hj'm : j' ∈ laOf ((LTree.yieldList kids).map tokSats ++ las) 1 := (testBit_maskOf _ _).mp hj'2
      have hi'lt : i' < nLa := select2_index_lt (ne_zero_of_testBit hj'1)
      have hj'lt : j' < nLa := select2_bits (termsOk_of_rule hr'mem) i' j' hj'1
      have hmeet : rowsMeet (select2 r'.1 r'.2) (select2 (ruleAt r).1 (ruleAt r).2) = true :=
        rowsMeet_of hi'lt hxlt hj'lt hylt hj'1 hsel0 (hpw0 i' hi' x hx) (hpw1 j' hj'm y hy)
      exact conflict_absurd hs hA hl he' hmeet
  have hfind : (arms.getD (ruleAt r).1 []).find? (armMatches (pre ++ (LTree.yieldList kids).map tokSats ++ las).toArray
      pre.length) = some ((ruleAt r).2, select2 (ruleAt r).1 (ruleAt r).2) := by
    rw [hl]
    exact find?_mid _ _ L2 hPe L1 hP1
  apply chooseArm_of
  · rw [hfind] <;> rfl
  · intro rhs sel hs1
    rw [hs1] at he
    exact (Prod.mk.inj (List.mem_singleton.mp he)).1.symm

theorem start_admissible {a : Nat} (h : endEnd.le (follow2.getD a F2.empty)) : admissible a [] = true := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  refine ⟨fun l hl => absurd hl (by simp), eofIndex, ?_, eofIndex, ?_, h _ endEnd_has⟩
  · show eofIndex ∈ ([] : List (List Nat)).getD 0 [eofIndex]
    simp
  · show eofIndex ∈ ([] : List (List Nat)).getD 1 [eofIndex]
    simp

theorem child_admissible (h1 : first2?.isSome = true) (h2 : follow2?.isSome = true)
    {r : Nat} {las : List (List Nat)} (k1 : List LTree) (k : LTree) (k2 : List LTree) (b : Nat)
    (hwf : (LTree.node r (k1 ++ k :: k2)).wf = true)
    (hsh : ∀ t ∈ LTree.yieldList (k1 ++ k :: k2), t.shaped = true)
    (had : admissible (ruleAt r).1 las = true) (hk : k.sym = .n b) :
    admissible b ((LTree.yieldList k2).map tokSats ++ las) = true := by
  have hwf' := hwf
  simp only [LTree.wf, Bool.and_eq_true] at hwf'
  obtain ⟨-, hwl2⟩ := wfList_suffix k1 k k2 hwf'.2
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at had ⊢
  obtain ⟨hpwl, i0, hi0, j0, hj0, hf0⟩ := had
  have hin := terms_inList k2 hwl2
  obtain ⟨x, y, hxy, hx, hy⟩ := take2_in hin las hi0 hj0
  have hsh2 : ∀ t ∈ LTree.yieldList k2, t.shaped = true := by
    intro t ht
    apply hsh t
    rw [yieldList_append]
    exact List.mem_append_right _ (List.mem_append_right _ ht)
  have hpwY : ∀ Y ∈ (LTree.yieldList k2).map tokSats, PW Y := by
    intro Y hY
    obtain ⟨t, ht, hYt⟩ := List.mem_map.mp hY
    rw [← hYt]
    exact tokSats_pw (hsh2 t ht)
  refine ⟨fun l hl => pw_take2 hpwY hpwl l hl, x, hx, y, hy, ?_⟩
  have := follow_sound h1 h2 r k1 k k2 b [i0, j0] hwf hk rfl hf0
  rw [hxy] at this
  exact this

end SelectProof

open SelectProof in
/-- `TablesClosed`: a settled `FIRST_2` or `FOLLOW_2` table holds each lowered
rule's contribution, and `SOURCE_END` twice at each start production. -/
theorem tablesClosed : TablesClosed := by
  unfold TablesClosed
  exact ⟨tc_first, tc_follow⟩

open SelectProof in
/-- `FirstSound`, given that `FIRST_2` settles. -/
theorem firstSound_of (hb : GrammarTablesBounded) : FirstSound := by
  unfold FirstSound
  obtain ⟨h1, -, -⟩ := hb
  intro lt hlt
  exact (tree_first first2 tabOk_first2 (first_closed_global h1) lt hlt).2

open SelectProof in
/-- `FollowSound`, given that `FIRST_2` and `FOLLOW_2` settle. -/
theorem followSound_of (hb : GrammarTablesBounded) : FollowSound := by
  unfold FollowSound
  obtain ⟨h1, h2, -⟩ := hb
  intro r k1 k k2 b w hwf hk hw hfw
  exact follow_sound h1 h2 r k1 k k2 b w hwf hk hw hfw

open SelectProof in
/-- `ArmChoiceExact`, given that the grammar is strong LL(2) and that its
tables settle. -/
theorem armChoiceExact_of (hs : GrammarStrongLL2) (hb : GrammarTablesBounded) : ArmChoiceExact := by
  unfold ArmChoiceExact
  obtain ⟨h1, h2, -⟩ := hb
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp h2
  have hstart : ∀ s ∈ startNames, endEnd.le (follow2.getD (ntIndex s) F2.empty) := by
    rw [follow2_of hU]
    exact (tc_follow U hU).1
  refine ⟨fun s hs' => start_admissible (hstart s hs'), ?_⟩
  intro r kids pre las hwf hsh had
  refine ⟨choose_exact hs (first_closed_global h1) r kids pre las hwf hsh had, ?_⟩
  intro k1 k k2 b hkids hk
  subst hkids
  exact child_admissible h1 h2 k1 k k2 b hwf hsh had hk

end Kernel
