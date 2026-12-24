import Lean
import Whitefoot.SyntaxStatements

/-!
# Lemmas more than one piece of part L2's proofs needs

The derivation relation and the derivation trees describe the same token
sequences; a lowered tree's flattening keeps its tokens; and a token's
terminal predicates and its being shaped read only its shape and text, not
its range. With them, the proof of `ConditionalFormsNeverCompete`, which the
kernel evaluates. `research/investigations/spec-redesign/LEAN-L2.md`, "The
pieces of the proofs", names what each piece proves.
-/

namespace Kernel

/-- The tokens of two lists of trees, one after the other. -/
theorem Tree.tokensList_append (a b : List Tree) :
    Tree.tokensList (a ++ b) = Tree.tokensList a ++ Tree.tokensList b := by
  induction a with
  | nil => simp [Tree.tokensList]
  | cons n ns ih => simp [Tree.tokensList, ih, List.append_assoc]

/-- A right-hand side derives a token sequence exactly when it has derivation
trees whose tokens are that sequence. -/
theorem derives_iff_shapes {x : Ebnf} {ts : List Tok} :
    Derives x ts ↔ ∃ ns, Shapes x ns ∧ Tree.tokensList ns = ts := by
  constructor
  · intro h
    induction h with
    | @term x tok hs => exact ⟨[.leaf tok], .term hs, by simp [Tree.tokensList, Tree.tokens]⟩
    | @ref name p ts hp _ ih =>
      obtain ⟨ns, hns, e⟩ := ih
      exact ⟨[.node name ns], .ref hp hns, by simp [Tree.tokensList, Tree.tokens, e]⟩
    | seqNil => exact ⟨[], .seqNil, by simp [Tree.tokensList]⟩
    | seqCons _ _ ih1 ih2 =>
      obtain ⟨a, ha, ea⟩ := ih1
      obtain ⟨b, hb, eb⟩ := ih2
      exact ⟨a ++ b, .seqCons ha hb, by rw [Tree.tokensList_append, ea, eb]⟩
    | alt hm _ ih =>
      obtain ⟨a, ha, ea⟩ := ih
      exact ⟨a, .alt hm ha, ea⟩
    | optNone => exact ⟨[], .optNone, by simp [Tree.tokensList]⟩
    | optSome _ ih =>
      obtain ⟨a, ha, ea⟩ := ih
      exact ⟨a, .optSome ha, ea⟩
    | starNil => exact ⟨[], .starNil, by simp [Tree.tokensList]⟩
    | starCons _ _ ih1 ih2 =>
      obtain ⟨a, ha, ea⟩ := ih1
      obtain ⟨b, hb, eb⟩ := ih2
      exact ⟨a ++ b, .starCons ha hb, by rw [Tree.tokensList_append, ea, eb]⟩
    | plus _ _ ih1 ih2 =>
      obtain ⟨a, ha, ea⟩ := ih1
      obtain ⟨b, hb, eb⟩ := ih2
      exact ⟨a ++ b, .plus ha hb, by rw [Tree.tokensList_append, ea, eb]⟩
  · rintro ⟨ns, h, rfl⟩
    induction h with
    | term hs => simpa [Tree.tokensList, Tree.tokens] using Derives.term hs
    | @ref name p kids hp _ ih => simpa [Tree.tokensList, Tree.tokens] using Derives.ref hp ih
    | seqNil => simpa [Tree.tokensList] using Derives.seqNil
    | seqCons _ _ ih1 ih2 => rw [Tree.tokensList_append]; exact .seqCons ih1 ih2
    | alt hm _ ih => exact .alt hm ih
    | optNone => simpa [Tree.tokensList] using Derives.optNone
    | optSome _ ih => exact .optSome ih
    | starNil => simpa [Tree.tokensList] using Derives.starNil
    | starCons _ _ ih1 ih2 => rw [Tree.tokensList_append]; exact .starCons ih1 ih2
    | plus _ _ ih1 ih2 => rw [Tree.tokensList_append]; exact .plus ih1 ih2

mutual
/-- A lowered tree's flattening derives the tokens the tree derives. -/
theorem LTree.tokens_flatten : ∀ lt : LTree, Tree.tokensList lt.flatten = lt.yield
  | .leaf _ tok => by simp [LTree.flatten, LTree.yield, Tree.tokensList, Tree.tokens]
  | .node r kids => by
    simp only [LTree.flatten, LTree.yield]
    split
    · simp [Tree.tokensList, Tree.tokens, LTree.tokens_flattenList kids]
    · exact LTree.tokens_flattenList kids

/-- The flattenings of a list of lowered trees derive the tokens the list
derives. -/
theorem LTree.tokens_flattenList : ∀ ks : List LTree, Tree.tokensList (LTree.flattenList ks) = LTree.yieldList ks
  | [] => by simp [LTree.flattenList, LTree.yieldList, Tree.tokensList]
  | k :: ks => by
    simp only [LTree.flattenList, LTree.yieldList]
    rw [Tree.tokensList_append, LTree.tokens_flatten k, LTree.tokens_flattenList ks]
end

/-- Whether a token satisfies a terminal predicate reads only its shape and
text. -/
theorem satisfies_of_shape_text {t u : Tok} (hs : t.shape = u.shape) (ht : t.text = u.text) (x : Terminal) :
    satisfies t x = satisfies u x := by
  obtain ⟨s, w, a, b⟩ := t
  obtain ⟨s', w', a', b'⟩ := u
  dsimp only at hs ht
  subst hs
  subst ht
  cases x <;> rfl

/-- Whether a token is shaped reads only its shape and text. -/
theorem shaped_of_shape_text {t u : Tok} (hs : t.shape = u.shape) (ht : t.text = u.text) :
    t.shaped = u.shaped := by
  obtain ⟨s, w, a, b⟩ := t
  obtain ⟨s', w', a', b'⟩ := u
  dsimp only at hs ht
  subst hs
  subst ht
  rfl

/-- The text of a shaped token is not empty. -/
theorem shaped_ne_nil {t : Tok} (h : t.shaped = true) : bytesOf t.text ≠ [] := by
  intro he
  unfold Tok.shaped at h
  split at h
  · rename_i u hu
    rw [he, show formSegment 0 [] = .ok [] from rfl] at hu
    cases hu
  · cases h

/-- GRAM-7's statement, evaluated by the kernel over the grammar data. -/
theorem conditionalFormsNeverCompete : ConditionalFormsNeverCompete := by
  unfold ConditionalFormsNeverCompete
  decide +kernel

theorem takeWhile_append_drop (p : Char → Bool) (ds : List Char) :
    ds.takeWhile p ++ ds.drop (ds.takeWhile p).length = ds := by
  have hd := List.takeWhile_append_dropWhile (p := p) (l := ds)
  have h := congrArg (List.drop (ds.takeWhile p).length) hd
  rw [List.drop_append_length] at h
  rw [← h, hd]

theorem charsText_toList (cs : List Char) : (charsText cs).toList = cs := by
  suffices h : ∀ acc : String, (cs.foldl String.push acc).toList = acc.toList ++ cs by
    simpa [charsText] using h ""
  induction cs with
  | nil => intro acc; simp
  | cons c cs ih => intro acc; simp [List.foldl_cons, ih, String.toList_push]

theorem ascii_of_utf8Length {b len : Nat} {bs : Bytes}
    (h : utf8Length (b :: bs) = some len) (hl : ¬ len > 1) : b < 128 := by
  apply Classical.byContradiction
  intro hb
  simp only [utf8Length, ite_eq_right hb] at h
  repeat' split at h
  all_goals cases h <;> omega

theorem utf8Length_ascii {b : Nat} (hb : b < 128) (bs : Bytes) : utf8Length (b :: bs) = some 1 := by
  simp only [utf8Length, ite_eq_left hb]

theorem asciiText_toList (bs : Bytes) : (asciiText bs).toList = bs.map Char.ofNat := by
  suffices h : ∀ s : String,
      (bs.foldl (fun a b => a.push (Char.ofNat b)) s).toList = s.toList ++ bs.map Char.ofNat by
    simpa [asciiText] using h ""
  induction bs with
  | nil => simp
  | cons b bs ih => intro s; simp [List.foldl_cons, ih, String.toList_push]

/-- Outside the two-dot stop, a numeric run takes its next byte by a
single test. Cutting a suffix cannot introduce a second dot. -/
theorem numericRun_cons (prev b : Nat) (bs : Bytes)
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

theorem production?_mem {n : String} {p : Production} (h : production? n = some p) : p ∈ grammar ∧ p.name = n := by
  unfold production? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem getElem?_listIndex {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → l[listIndex x l]? = some x
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    rw [listIndex]
    by_cases he : (x == y) = true
    · rw [ite_eq_left he, beq_iff_eq.mp he] <;> rfl
    · rw [ite_eq_right he, List.getElem?_cons_succ]
      exact getElem?_listIndex ((List.mem_cons.mp h).resolve_left (fun hxy => he (beq_iff_eq.mpr hxy)))

/-- A lowered rule by index is the lowered grammar's rule at that position. -/
theorem ruleAt_eq (r : Nat) : ruleAt r = (bnf.map indexRule)[r]?.getD (0, []) := by
  unfold ruleAt iRules
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]

theorem lhs_mem_ntNames {r : Rule} (hr : r ∈ bnf) : r.lhs ∈ ntNames := by
  unfold ntNames
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- A prefix longer than the bytes before one reaches it. -/
theorem mem_take_append (xs : Bytes) (y : Nat) (ys : Bytes) (n : Nat)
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

/-- A value whose index lies inside the list is a member. -/
theorem mem_of_listIndex_lt {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, listIndex x l < l.length → x ∈ l
  | [], h => by simp [listIndex] at h
  | y :: ys, h => by
    simp only [listIndex] at h
    by_cases hxy : (x == y) = true
    · rw [beq_iff_eq.mp hxy]
      exact List.mem_cons_self
    · rw [ite_eq_right hxy] at h
      simp only [List.length_cons] at h
      exact List.mem_cons_of_mem _ (mem_of_listIndex_lt (by omega))

theorem mem_grammarTerms {ρ : Rule} (hρ : ρ ∈ bnf) {x : Terminal} (hx : GramSym.t x ∈ ρ.rhs) : x ∈ grammarTerms := by
  unfold grammarTerms
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨ρ, hρ, List.mem_filterMap.mpr ⟨.t x, hx, rfl⟩⟩)

/-- The terminal predicate of an index. -/
theorem termsArray_getD {i : Nat} {x : Terminal} (h : grammarTerms[i]? = some x) : termsArray.getD i default = x := by
  unfold termsArray
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, h, Option.getD_some]

/-- The index of a member lies inside the list. -/
theorem listIndex_lt {α : Type} [BEq α] [LawfulBEq α] {x : α} : ∀ {l : List α}, x ∈ l → listIndex x l < l.length
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    simp only [listIndex]
    by_cases hxy : (x == y) = true
    · rw [ite_eq_left hxy]
      simp
    · rw [ite_eq_right hxy]
      have hm : x ∈ ys := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd (beq_iff_eq.mpr h') hxy
        · exact h'
      have := listIndex_lt hm
      simp only [List.length_cons]
      omega

/-- A terminal of the grammar has an index below `SOURCE_END`'s. -/
theorem termIndex_lt {x : Terminal} (h : x ∈ grammarTerms) : termIndex x < eofIndex := listIndex_lt h

theorem laOverlap_self (i : Nat) : laOverlap i i = true := by
  unfold laOverlap
  simp

theorem spanWhile_le (p : Nat → Bool) : ∀ l : Bytes, spanWhile p l ≤ l.length
  | [] => by simp [spanWhile]
  | c :: l => by
    have := spanWhile_le p l
    simp only [spanWhile, List.length_cons]
    split <;> omega

theorem asciiText_length (l : Bytes) : (asciiText l).length = l.length := by
  rw [← String.length_toList, asciiText_toList, List.length_map]

theorem bytesOf_length (s : String) : (bytesOf s).length = s.length := by
  simp [bytesOf, String.length_toList]

theorem shapes_plus_inv {x : Ebnf} {ns : List Tree} (h : Shapes (.plus x) ns) :
    ∃ a b, ns = a ++ b ∧ Shapes x a ∧ Shapes (.star x) b := by
  cases h with
  | plus ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem shapes_seq_cons_inv {x : Ebnf} {xs : List Ebnf} {ns : List Tree} (h : Shapes (.seq (x :: xs)) ns) :
    ∃ a b, ns = a ++ b ∧ Shapes x a ∧ Shapes (.seq xs) b := by
  cases h with
  | seqCons ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem shapes_seq_nil_inv {ns : List Tree} (h : Shapes (.seq []) ns) : ns = [] := by
  cases h
  rfl

theorem bytesOf_append (a b : String) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp only [bytesOf, String.toList_append, List.map_append]

theorem bytesOf_spaces (n : Nat) : bytesOf (spaces n) = List.replicate n 32 := by
  simp only [bytesOf, spaces, charsText_toList, List.map_replicate]
  rfl

theorem modeStepFree_tail (x : Tok) (ts : List Tok) (h : modeStepFree (x :: ts) = true) :
    modeStepFree ts = true := by
  cases ts with
  | nil => simp [modeStepFree]
  | cons y ts =>
    cases ts with
    | nil => simp [modeStepFree]
    | cons z zs =>
      rw [modeStepFree, Bool.and_eq_true] at h
      exact h.2

/-- The set of one symbol holds its string. -/
theorem single_has (x : Nat) : (F2.single x).has [x] = true := by
  show Nat.testBit (bit x) x = true
  rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

/-- One step of the scanner on a nonempty text. -/
theorem formTokens_cons (F pos b : Nat) (rest : Bytes) : formTokens (F + 1) pos (b :: rest) =
    match formAt pos (b :: rest) with
    | .defect rule s e what => .error { cls := .raw, rule, start := s, stop := e, what }
    | .trivia n => if n == 0 then .ok [] else formTokens F (pos + n) ((b :: rest).drop n)
    | .token shape n =>
      match formTokens F (pos + n) ((b :: rest).drop n) with
      | .ok ts => .ok ({ shape, text := asciiText ((b :: rest).take n), start := pos, stop := pos + n } :: ts)
      | .error e => .error e := rfl

/-- In a list without duplicates made by `eraseDups`, the index of the
element at a position is that position. -/
theorem listIndex_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → ∀ (i : Nat) (x : α), l.eraseDups[i]? = some x →
      listIndex x l.eraseDups = i := by
  intro n
  induction n with
  | zero =>
    intro l hl i x h
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)] at h
    simp at h
  | succ n ih =>
    intro l hl i x h
    cases l with
    | nil => simp at h
    | cons a as =>
      rw [List.eraseDups_cons] at h ⊢
      cases i with
      | zero =>
        have hax : a = x := by simpa using h
        rw [← hax]
        simp only [listIndex]
        rw [ite_eq_left (beq_self_eq_true a)]
      | succ i =>
        rw [List.getElem?_cons_succ] at h
        have hmem := List.mem_of_getElem? h
        simp only [List.mem_eraseDups, List.mem_filter] at hmem
        have hxa : (x == a) = false := by
          cases hb : (x == a)
          · rfl
          · have h2 := hmem.2
            rw [hb] at h2
            exact absurd h2 (by decide)
        have hne : ¬ ((x == a) = true) := by
          rw [hxa]
          decide
        simp only [listIndex]
        rw [ite_eq_right hne]
        have hlen : (as.filter fun b => !b == a).length ≤ n := by
          have := List.length_filter_le (fun b => !b == a) as
          simp only [List.length_cons] at hl
          omega
        rw [ih _ hlen i x h]

/-- The terminal at a position of the grammar's terminals has that position
as its index. -/
theorem termIndex_of_getElem? {i : Nat} {x : Terminal} (h : grammarTerms[i]? = some x) : termIndex x = i := by
  first
  | exact listIndex_eraseDups _ _ (Nat.le_refl _) i x h
  | (unfold termIndex grammarTerms at *; exact listIndex_eraseDups _ _ (Nat.le_refl _) i x h)

/-- An external predicate of the grammar is in `externalIndices` with its
index. -/
theorem mem_externalIndices {x : Terminal} (hm : x ∈ grammarTerms)
    (hx : x ∈ [Terminal.digits, .ident, .typeid, .label, .opname, .literal, .string]) :
    (x, termIndex x) ∈ externalIndices := by
  unfold externalIndices
  rw [List.mem_filterMap]
  refine ⟨x, hx, ?_⟩
  have hc : grammarTerms.contains x = true := List.contains_iff_mem.mpr hm
  show (if grammarTerms.contains x = true then some (x, termIndex x) else none) = some (x, termIndex x)
  rw [ite_eq_left hc]

/-- An external predicate a token satisfies is among its lookahead symbols. -/
theorem ext_mem {t : Tok} {x : Terminal} {i : Nat} (hm : x ∈ grammarTerms)
    (hx : x ∈ [Terminal.digits, .ident, .typeid, .label, .opname, .literal, .string])
    (hs : satisfies t x = true) (hidx : termIndex x = i) :
    i ∈ externalIndices.filterMap (fun (x, j) => if satisfies t x then some j else none) := by
  rw [List.mem_filterMap]
  refine ⟨(x, i), by rw [← hidx]; exact mem_externalIndices hm hx, ?_⟩
  show (if satisfies t x = true then some i else none) = some i
  rw [ite_eq_left hs]

/-- Each terminal of the grammar a token satisfies is among its lookahead
symbols. -/
theorem tokSats_complete {t : Tok} {i : Nat} (hi : i < eofIndex)
    (hs : satisfies t (termsArray.getD i default) = true) : i ∈ tokSats t := by
  have hl : i < grammarTerms.length := hi
  obtain ⟨x, hx⟩ : ∃ x, grammarTerms[i]? = some x := ⟨_, List.getElem?_eq_getElem hl⟩
  rw [termsArray_getD hx] at hs
  have hidx : termIndex x = i := termIndex_of_getElem? hx
  have hm : x ∈ grammarTerms := List.mem_of_getElem? hx
  simp only [tokSats, List.mem_append]
  rcases x with s | _ | _ | _ | _ | _ | _ | _
  · left
    have hts : t.text = s := by simpa [satisfies] using hs
    rw [hts, hidx, ite_eq_left hi]
    exact List.mem_singleton_self i
  all_goals exact Or.inr (ext_mem hm (by simp) hs hidx)

/-! ## `derive` with the recognizer a parameter

`with_param%` makes a constant a parameter of a stored definition, so that a
proof about `derive`'s result need not evaluate the recognizer. -/

open Lean Elab Term Meta in
/-- The value of the definition `f` with each occurrence of the constant `c`
replaced by a new first parameter of `c`'s type. -/
elab "with_param% " f:ident c:ident : term => do
  let fName ← realizeGlobalConstNoOverloadWithInfo f
  let cName ← realizeGlobalConstNoOverloadWithInfo c
  let some v := (← getConstInfo fName).value? | throwError "with_param%: {fName} has no value"
  withLocalDeclD `x (← getConstInfo cName).type fun x =>
    mkLambdaFVars #[x] (v.replace fun e => if e.isConstOf cName then some x else none)

/-- `derive` with the recognizer a parameter. -/
noncomputable def deriveWith :
    (Array Tok → Array (List Nat) → Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat)) →
      String → List Tok → Except SyntaxFailure Tree :=
  with_param% derive recognize

section
attribute [local irreducible] recognize

/-- `derive` is `deriveWith` at `recognize`. -/
theorem derive_eq_with : derive = deriveWith recognize :=
  rfl

end

/-! ## The tokens of a rendering -/

mutual
theorem renderNode_tokens (d : Nat) (pending : Option (Nat × Bool)) :
    ∀ t : Tree, (renderNode d pending t).map Piece.tok = t.tokens
  | .leaf _ => by simp only [renderNode, List.map_cons, List.map_nil, Tree.tokens]
  | .node p ks => by
    rw [renderNode, Tree.tokens]
    exact renderKids_tokens p d _ pending 0 false false ks

theorem renderKids_tokens (p : String) (d : Nat) (splitHeader' : Bool)
    (pending : Option (Nat × Bool)) (inside : Nat) (afterOpen inHeader : Bool) :
    ∀ ks, (renderKids p d splitHeader' pending inside afterOpen inHeader ks).map Piece.tok =
      Tree.tokensList ks
  | [] => by simp only [renderKids, Tree.tokensList, List.map_nil]
  | .leaf t :: rest => by
    simp only [renderKids, Tree.tokensList, Tree.tokens, List.cons_append, List.nil_append]
    repeat' first
      | (rw [List.map_cons]; exact congrArg (List.cons t) (renderKids_tokens p d _ _ _ _ _ rest))
      | split
  | .node q ks :: rest => by
    simp only [renderKids, Tree.tokensList, List.map_append]
    rw [renderKids_tokens p d _ _ _ _ _ rest]
    split
    · rw [renderNode_tokens _ _ (.node q ks)]
    · split <;> rw [renderNode_tokens _ _ (.node q ks)]
end

end Kernel
