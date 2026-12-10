import Lean
import Whitefoot.SyntaxProof.Shared

/-!
# The proofs that the recognizer decides derivation

Proves `RecognitionExact` and `GrammarUnambiguous`: the recognizer accepts
exactly what a start production derives, with its derivation tree, and a
sequence of shaped tokens has at most one tree. It may take `ArmChoiceExact`,
`LoweringExact`, `DerivationStepsBounded` and `GrammarFollowsInhabited` as the
premise of an implication. `research/investigations/spec-redesign/LEAN-L2.md`,
"The pieces of the proofs", names every piece's statements and premises.

The recognizer is a machine over an explicit stack. Two lemmas relate it to
the lowered grammar's trees (`LTree`):

- `sim`: on the lookahead sets of a lowered tree's tokens, with sets after
  them that `admissible` allows, the machine takes exactly the tree's steps
  from the tree's symbol, reads its tokens and adds its flattening to the
  children being built. At each node `ArmChoiceExact` gives the arm the
  machine takes.
- `extract_all`: a run that ends in a result builds, from each symbol it
  starts, a well-formed lowered tree of that symbol over the tokens it reads,
  and goes on from there. It needs no premise: an arm the machine takes is a
  lowered rule, and a terminal it reads is one its token satisfies.

`LoweringExact` turns the trees of the grammar into lowered trees and back.
Completeness runs `sim` from a start production, `SOURCE_END` after it, with
the fuel `DerivationStepsBounded` bounds; soundness reads the tree off a run
with `extract_all`; and two trees of one token sequence are both the output
of one run of `sim`, with a string of the production's `FOLLOW_2`
(`GrammarFollowsInhabited`) as the sets after it.
-/

namespace Kernel

namespace RecognizeProof

/-! ## Lists and arrays -/

/-- The element after a prefix. -/
theorem getElem?_mid {α : Type} (B : List α) (x : α) : ∀ (A : List α), (A ++ [x] ++ B)[A.length]? = some x
  | [] => rfl
  | _ :: A => by
    first
    | exact getElem?_mid B x A
    | simpa using getElem?_mid B x A

/-- An array of a list, read with a default. -/
theorem toArray_getD {α : Type} (l : List α) (i : Nat) (d : α) : l.toArray.getD i d = l[i]?.getD d := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]

/-- The lookahead set after a prefix. -/
theorem laAt_mid (P L : List (List Nat)) (x : List Nat) : laAt (P ++ [x] ++ L).toArray P.length = x := by
  unfold laAt
  rw [toArray_getD, getElem?_mid, Option.getD_some]

/-- The lookahead set of a token of a list. -/
theorem laAt_tok {T : List Tok} {p : Nat} (h : p < T.length) : laAt (T.map tokSats).toArray p = tokSats T[p] := by
  unfold laAt
  rw [toArray_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

/-- The lookahead set past the end: `SOURCE_END`. -/
theorem laAt_past {S : List (List Nat)} {p : Nat} (h : S.length ≤ p) : laAt S.toArray p = [eofIndex] := by
  unfold laAt
  rw [toArray_getD, List.getElem?_eq_none h, Option.getD_none]

/-- A token of a list, read from its array. -/
theorem toks_getD {T : List Tok} {p : Nat} (h : p < T.length) : T.toArray.getD p default = T[p] := by
  rw [toArray_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ## `listIndex` -/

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

/-- A member is at its index. -/
theorem getElem?_listIndex {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → l[listIndex x l]? = some x
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    simp only [listIndex]
    by_cases hxy : (x == y) = true
    · rw [ite_eq_left hxy, beq_iff_eq.mp hxy] <;> rfl
    · rw [ite_eq_right hxy, List.getElem?_cons_succ]
      have hm : x ∈ ys := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd (beq_iff_eq.mpr h') hxy
        · exact h'
      exact getElem?_listIndex hm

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

/-! ## The grammar's data -/

/-- A terminal of a lowered rule is a terminal of the grammar. -/
theorem mem_grammarTerms {rule : Rule} (hr : rule ∈ bnf) {x : Terminal} (hx : GramSym.t x ∈ rule.rhs) :
    x ∈ grammarTerms := by
  unfold grammarTerms
  rw [List.mem_eraseDups, List.mem_flatMap]
  exact ⟨rule, hr, List.mem_filterMap.mpr ⟨.t x, hx, rfl⟩⟩

/-- The left side of a lowered rule is a nonterminal. -/
theorem lhs_mem_ntNames {rule : Rule} (hr : rule ∈ bnf) : rule.lhs ∈ ntNames := by
  unfold ntNames
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨rule, hr, rfl⟩

/-- A terminal of the grammar has an index below `SOURCE_END`'s. -/
theorem termIndex_lt {x : Terminal} (h : x ∈ grammarTerms) : termIndex x < eofIndex := listIndex_lt h

/-- A terminal whose index lies below `SOURCE_END`'s is a terminal of the
grammar. -/
theorem mem_of_termIndex_lt {x : Terminal} (h : termIndex x < eofIndex) : x ∈ grammarTerms := by
  unfold termIndex eofIndex at h
  exact mem_of_listIndex_lt h

/-- A terminal of the grammar is at its index. -/
theorem getElem?_termIndex {x : Terminal} (h : x ∈ grammarTerms) : grammarTerms[termIndex x]? = some x :=
  getElem?_listIndex h

/-- The terminal at a position of the grammar's terminals has that position
as its index. -/
theorem termIndex_of_getElem? {i : Nat} {x : Terminal} (h : grammarTerms[i]? = some x) : termIndex x = i := by
  first
  | exact listIndex_eraseDups _ _ (Nat.le_refl _) i x h
  | (unfold termIndex grammarTerms at *; exact listIndex_eraseDups _ _ (Nat.le_refl _) i x h)

/-- The terminal predicate of an index. -/
theorem termsArray_getD {i : Nat} {x : Terminal} (h : grammarTerms[i]? = some x) : termsArray.getD i default = x := by
  unfold termsArray
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, h, Option.getD_some]

/-- A lowered rule by index is the lowered grammar's rule at that position. -/
theorem ruleAt_eq (r : Nat) : ruleAt r = (bnf.map indexRule)[r]?.getD (0, []) := by
  unfold ruleAt iRules
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]

/-- A lowered rule by an index inside the rules is the index form of a rule of
the lowered grammar. -/
theorem ruleAt_mem {r : Nat} (h : r < iRules.size) : ∃ rule ∈ bnf, indexRule rule = ruleAt r := by
  have hl : r < (bnf.map indexRule).length := by
    first
    | exact h
    | simpa [iRules] using h
  rw [ruleAt_eq, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.mem_map.mp (List.getElem_mem hl)

/-- A rule of the indexed lowered grammar has an index. -/
theorem index_of_mem {e : Nat × List ISym} (h : e ∈ bnf.map indexRule) :
    ∃ r, r < iRules.size ∧ ruleAt r = e := by
  obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp h
  refine ⟨r, ?_, ?_⟩
  · first
    | exact hr
    | simpa [iRules] using hr
  · rw [ruleAt_eq, List.getElem?_eq_getElem hr, Option.getD_some, he]

/-- Each terminal of an indexed lowered rule lies below `SOURCE_END`. -/
theorem rhs_terms_lt {a : Nat} {rhs : List ISym} (h : (a, rhs) ∈ bnf.map indexRule) :
    ∀ i, ISym.t i ∈ rhs → i < eofIndex := by
  intro i hi
  obtain ⟨rule, hr, he⟩ := List.mem_map.mp h
  unfold indexRule at he
  simp only [Prod.mk.injEq] at he
  rw [← he.2, List.mem_map] at hi
  obtain ⟨s, hs, hst⟩ := hi
  cases s with
  | t x =>
    simp only [ISym.t.injEq] at hst
    rw [← hst]
    exact termIndex_lt (mem_grammarTerms hr hs)
  | n m => simp at hst

/-- The left side of a lowered rule by an index inside the rules is a
nonterminal's index. -/
theorem lhs_lt {r : Nat} (h : r < iRules.size) : (ruleAt r).1 < ntNames.length := by
  obtain ⟨rule, hr, he⟩ := ruleAt_mem h
  have e : (indexRule rule).1 = listIndex rule.lhs ntNames := by
    simp only [indexRule, ntIndex]
  rw [← he, e]
  exact listIndex_lt (lhs_mem_ntNames hr)

/-- A well-formed lowered tree of a nonterminal names a nonterminal's index. -/
theorem sym_lt {lt : LTree} {c : Nat} (hwf : lt.wf = true) (hs : lt.sym = .n c) : c < ntNames.length := by
  cases lt with
  | leaf i tok => simp [LTree.sym] at hs
  | node r ks =>
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [LTree.sym, ISym.n.injEq] at hs
    rw [← hs]
    exact lhs_lt hwf.1.1

/-! ## A nonterminal's arms -/

/-- An empty initial table has no arm. -/
theorem not_mem_replicate {β : Type} {n b : Nat} {y : β} : ¬ y ∈ (Array.replicate n ([] : List β)).getD b [] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-- Each arm of a nonterminal is a lowered rule of it. -/
theorem arms_mem {a : Nat} {x : List ISym × Array Nat} (h : x ∈ arms.getD a []) :
    (a, x.1) ∈ bnf.map indexRule := by
  unfold arms at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l : List (Nat × List ISym)) (acc : Array (List (List ISym × Array Nat))),
      (∀ e ∈ l, e ∈ bnf.map indexRule) →
      (∀ b y, y ∈ acc.getD b [] → (b, y.1) ∈ bnf.map indexRule) →
      ∀ b y, y ∈ (l.foldl (fun acc (a, rhs) => acc.modify a fun l => l ++ [(rhs, select2 a rhs)]) acc).getD b [] →
        (b, y.1) ∈ bnf.map indexRule := by
    intro l
    induction l with
    | nil =>
      intro acc _ hacc
      exact hacc
    | cons e l ih =>
      intro acc hl hacc
      rw [List.foldl_cons]
      apply ih _ (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      obtain ⟨a', rhs'⟩ := e
      have he : (a', rhs') ∈ bnf.map indexRule := hl _ List.mem_cons_self
      intro b y hy
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at hy
      by_cases hab : a' = b
      · rw [ite_eq_left hab] at hy
        cases hc : acc[b]? with
        | none =>
          rw [hc] at hy
          simp at hy
        | some l0 =>
          rw [hc] at hy
          simp only [Option.map_some, Option.getD_some, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | hy
          · exact hacc b y (by rw [Array.getD_eq_getD_getElem?, hc]; exact hy)
          · rw [hy, ← hab]
            exact he
      · rw [ite_eq_right hab] at hy
        exact hacc b y (by rw [Array.getD_eq_getD_getElem?]; exact hy)
  exact key _ _ (fun e he => he) (fun b y hy => absurd hy not_mem_replicate) a x h

/-! ## A definition with one of its constants a parameter

`chooseArm` matches on `arms.getD a []` and `derive` on a run of
`recognize`. Checking either against its body, or against a copy written out
again with matchers of its own, took the kernel 32 to 45 s a declaration,
about one evaluation of the grammar's constants each (research record of
part L2, item 874's run over the cases).
`with_param% f c` is the stored value of `f` with the constant `c` made its
first parameter, so that, applied to `c`, it is `f`'s value itself: the kernel
checks `f = (with_param% f c) c` by comparing the two values as they stand,
and every lemma about the copy holds with `c` a variable, where those matches
stop. -/

open Lean Elab Term Meta in
/-- The value of the definition `f` with each occurrence of the constant `c`
replaced by a new first parameter of `c`'s type. -/
elab "with_param% " f:ident c:ident : term => do
  let fName ← realizeGlobalConstNoOverloadWithInfo f
  let cName ← realizeGlobalConstNoOverloadWithInfo c
  let some v := (← getConstInfo fName).value? | throwError "with_param%: {fName} has no value"
  withLocalDeclD `x (← getConstInfo cName).type fun x =>
    mkLambdaFVars #[x] (v.replace fun e => if e.isConstOf cName then some x else none)

/-- `chooseArm` with the arms a parameter. -/
noncomputable def chooseWith :
    Array (List (List ISym × Array Nat)) → Array (List Nat) → Nat → Nat → Option (List ISym) :=
  with_param% chooseArm arms

section
attribute [local irreducible] arms

/-- `chooseArm` is `chooseWith` at `arms`. -/
theorem chooseArm_eq_with : chooseArm = chooseWith arms :=
  rfl

end

/-- The arm `chooseWith` takes is one of the nonterminal's arms. -/
theorem chooseWith_mem {A : Array (List (List ISym × Array Nat))} {sats : Array (List Nat)} {a p : Nat}
    {rhs : List ISym} (h : chooseWith A sats a p = some rhs) : ∃ x ∈ A.getD a [], x.1 = rhs := by
  dsimp only [chooseWith] at h
  revert h
  generalize A.getD a [] = xs
  intro h
  rcases xs with _ | ⟨⟨r0, s0⟩, _ | ⟨y, ys⟩⟩
  · simp at h
  · simp at h
    exact ⟨_, List.mem_singleton_self _, h⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨z, hz, hz1⟩ := h
    exact ⟨z, List.mem_of_find?_eq_some hz, hz1⟩

/-- The arm the recognizer takes is an arm of the nonterminal. -/
theorem chooseArm_mem {sats : Array (List Nat)} {a p : Nat} {rhs : List ISym} (h : chooseArm sats a p = some rhs) :
    ∃ x ∈ arms.getD a [], x.1 = rhs := by
  rw [chooseArm_eq_with] at h
  exact chooseWith_mem h

/-- The arm the recognizer takes is a lowered rule of the nonterminal. -/
theorem chooseArm_rule {sats : Array (List Nat)} {a p : Nat} {rhs : List ISym} (h : chooseArm sats a p = some rhs) :
    (a, rhs) ∈ bnf.map indexRule := by
  obtain ⟨x, hx, hx1⟩ := chooseArm_mem h
  rw [← hx1]
  exact arms_mem hx

/-! ## A token's lookahead symbols -/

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

/-- Each lookahead symbol of a token is a terminal it satisfies. -/
theorem tokSats_sound {t : Tok} {i : Nat} (h : i ∈ tokSats t) :
    i < eofIndex ∧ satisfies t (termsArray.getD i default) = true := by
  simp only [tokSats, List.mem_append] at h
  rcases h with h | h
  · by_cases hlt : termIndex (.fixed t.text) < eofIndex
    · rw [ite_eq_left hlt, List.mem_singleton] at h
      rw [h]
      refine ⟨hlt, ?_⟩
      rw [termsArray_getD (getElem?_termIndex (mem_of_termIndex_lt hlt))]
      simp [satisfies]
    · rw [ite_eq_right hlt] at h
      exact absurd h List.not_mem_nil
  · rw [List.mem_filterMap] at h
    obtain ⟨⟨x, j⟩, hxj, hsome⟩ := h
    have hsome' : (if satisfies t x = true then some j else none) = some i := hsome
    by_cases hsx : satisfies t x = true
    · rw [ite_eq_left hsx] at hsome'
      have hji : j = i := Option.some.inj hsome'
      rw [← hji]
      unfold externalIndices at hxj
      rw [List.mem_filterMap] at hxj
      obtain ⟨y, -, hy⟩ := hxj
      have hy' : (if grammarTerms.contains y = true then some (y, termIndex y) else none) = some (x, j) := hy
      by_cases hc : grammarTerms.contains y = true
      · rw [ite_eq_left hc] at hy'
        have e := Option.some.inj hy'
        simp only [Prod.mk.injEq] at e
        obtain ⟨hyx, hj⟩ := e
        have hm := List.contains_iff_mem.mp hc
        rw [← hj]
        rw [← hyx] at hsx
        exact ⟨termIndex_lt hm, by rw [termsArray_getD (getElem?_termIndex hm)]; exact hsx⟩
      · rw [ite_eq_right hc] at hy'
        cases hy'
    · rw [ite_eq_right hsx] at hsome'
      cases hsome'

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

/-- Every set `laOverlap` relates overlaps itself. -/
theorem laOverlap_self (i : Nat) : laOverlap i i = true := by
  first
  | (unfold laOverlap; rw [ite_eq_left (beq_self_eq_true i)])
  | simp [laOverlap]

/-- A string of a nonterminal's `FOLLOW_2`, as two one-symbol sets, may follow
it. -/
theorem admissible_pair {a i j : Nat} (h : (follow2.getD a F2.empty).has [i, j] = true) :
    admissible a [[i], [j]] = true := by
  have e0 : laOf [[i], [j]] 0 = [i] := rfl
  have e1 : laOf [[i], [j]] 1 = [j] := rfl
  have e2 : List.take 2 [[i], [j]] = [[i], [j]] := rfl
  unfold admissible
  rw [e0, e1, e2]
  simp only [List.all_cons, List.all_nil, List.any_cons, List.any_nil, laOverlap_self, h,
    Bool.and_true, Bool.or_false, Bool.and_self]

/-! ## The recognizer's steps -/

/-- Out of fuel, the recognizer fails. -/
theorem rec_zero {toks : Array Tok} {sats : Array (List Nat)} {st : List Work} {p : Nat} {kids : List Tree}
    {res : List Tree × Nat} : recognize toks sats 0 st p kids ≠ .ok res := by
  intro h
  first
  | cases h
  | (cases st <;> cases h)
  | (cases st <;> simp [recognize] at h)

/-- With an empty stack, the recognizer returns the children it built. -/
theorem rec_nil {toks : Array Tok} {sats : Array (List Nat)} (f p : Nat) (kids : List Tree) :
    recognize toks sats (f + 1) [] p kids = .ok (kids.reverse, p) := by
  first
  | rfl
  | simp [recognize]

/-- The recognizer closes a production's node. -/
theorem rec_close {toks : Array Tok} {sats : Array (List Nat)} (f : Nat) (name : String) (saved : List Tree)
    (st : List Work) (p : Nat) (kids : List Tree) :
    recognize toks sats (f + 1) (.close name saved :: st) p kids =
      recognize toks sats f st p (.node name kids.reverse :: saved) := by
  first
  | rfl
  | simp only [recognize]

/-- The recognizer reads a terminal. -/
theorem rec_t {toks : Array Tok} {sats : Array (List Nat)} (f i : Nat) (st : List Work) (p : Nat)
    (kids : List Tree) :
    recognize toks sats (f + 1) (.sym (.t i) :: st) p kids =
      if (laAt sats p).contains i then
        recognize toks sats f st (p + 1) (.leaf (toks.getD p default) :: kids)
      else
        .error (deriveFailure toks p s!"expected {repr (termsArray.getD i default)}") := by
  first
  | rfl
  | simp only [recognize]

/-! At a nonterminal `recognize` matches on `chooseArm`, which reads `arms`
first. Wherever the elaborator or the kernel reduces that match at a
nonterminal it does not know, it evaluates `arms` over the whole grammar: in
Lean's own equation lemmas for `recognize`, and in the kernel, which unfolds
the matcher of whichever side it reaches first. So the steps at a
nonterminal are proved of `recognizeWith`, the same loop with the choice a
parameter, where the match stops at the parameter, and `recognize_eq_with`
gives `recognize` as `recognizeWith chooseArm`: the two compiled loops agree
node for node, so checking that equation compares the matches on
`chooseArm` argument by argument and reduces none of them. -/

/-- `recognize` with the choice of an arm as a parameter, equation for
equation. -/
def recognizeWith (choose : Array (List Nat) → Nat → Nat → Option (List ISym)) (toks : Array Tok)
    (sats : Array (List Nat)) : Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat)
  | 0, _, p, _ => .error (deriveFailure toks p "recognition did not end")
  | _, [], p, kids => .ok (kids.reverse, p)
  | fuel + 1, w :: st, p, kids =>
    match w with
    | .sym (.t i) =>
      if (laAt sats p).contains i then
        recognizeWith choose toks sats fuel st (p + 1) (.leaf (toks.getD p default) :: kids)
      else
        .error (deriveFailure toks p s!"expected {repr (termsArray.getD i default)}")
    | .sym (.n a) =>
      match choose sats a p with
      | none => .error (deriveFailure toks p s!"no row of {ntArray.getD a ""}")
      | some rhs =>
        if ntIsProduction.getD a false then
          recognizeWith choose toks sats fuel (rhs.map Work.sym ++ Work.close (ntArray.getD a "") kids :: st) p []
        else
          recognizeWith choose toks sats fuel (rhs.map Work.sym ++ st) p kids
    | .close name saved =>
      recognizeWith choose toks sats fuel st p (.node name kids.reverse :: saved)

section
attribute [local irreducible] chooseArm

set_option smartUnfolding false in
/-- `recognize` is `recognizeWith` at `chooseArm`. -/
theorem recognize_eq_with (toks : Array Tok) (sats : Array (List Nat)) (fuel : Nat) (st : List Work) (p : Nat)
    (kids : List Tree) : recognize toks sats fuel st p kids = recognizeWith chooseArm toks sats fuel st p kids :=
  rfl

end

/-- `recognizeWith` expands a nonterminal by the arm it takes. -/
theorem recW_n_some {choose : Array (List Nat) → Nat → Nat → Option (List ISym)} {toks : Array Tok}
    {sats : Array (List Nat)} {f a p : Nat} {st : List Work} {kids : List Tree} {rhs : List ISym}
    (hc : choose sats a p = some rhs) :
    recognizeWith choose toks sats (f + 1) (.sym (.n a) :: st) p kids =
      if ntIsProduction.getD a false then
        recognizeWith choose toks sats f (rhs.map Work.sym ++ Work.close (ntArray.getD a "") kids :: st) p []
      else
        recognizeWith choose toks sats f (rhs.map Work.sym ++ st) p kids := by
  simp only [recognizeWith, hc]

/-- `recognizeWith` fails at a nonterminal where it takes no arm. -/
theorem recW_n_none {choose : Array (List Nat) → Nat → Nat → Option (List ISym)} {toks : Array Tok}
    {sats : Array (List Nat)} {f a p : Nat} {st : List Work} {kids : List Tree} {res : List Tree × Nat}
    (hc : choose sats a p = none) :
    recognizeWith choose toks sats (f + 1) (.sym (.n a) :: st) p kids ≠ .ok res := by
  intro h
  simp only [recognizeWith, hc] at h <;> cases h

/-- The recognizer expands a nonterminal by the arm it takes. -/
theorem rec_n_some {toks : Array Tok} {sats : Array (List Nat)} {f a p : Nat} {st : List Work} {kids : List Tree}
    {rhs : List ISym} (hc : chooseArm sats a p = some rhs) :
    recognize toks sats (f + 1) (.sym (.n a) :: st) p kids =
      if ntIsProduction.getD a false then
        recognize toks sats f (rhs.map Work.sym ++ Work.close (ntArray.getD a "") kids :: st) p []
      else
        recognize toks sats f (rhs.map Work.sym ++ st) p kids := by
  rw [recognize_eq_with, recognize_eq_with, recognize_eq_with]
  exact recW_n_some (choose := chooseArm) hc

/-- The recognizer fails at a nonterminal where it takes no arm. -/
theorem rec_n_none {toks : Array Tok} {sats : Array (List Nat)} {f a p : Nat} {st : List Work} {kids : List Tree}
    {res : List Tree × Nat} (hc : chooseArm sats a p = none) :
    recognize toks sats (f + 1) (.sym (.n a) :: st) p kids ≠ .ok res := by
  rw [recognize_eq_with]
  exact recW_n_none (choose := chooseArm) hc

/-- The steps of a production's node. -/
theorem steps_node_prod {r : Nat} {ks : List LTree} (fuel : Nat)
    (h : ntIsProduction.getD (ruleAt r).1 false = true) :
    (LTree.node r ks).steps + fuel = (LTree.stepsList ks + (fuel + 1)) + 1 := by
  simp only [LTree.steps, ite_eq_left h] <;> omega

/-- The steps of a decision's node. -/
theorem steps_node_dec {r : Nat} {ks : List LTree} (fuel : Nat)
    (h : ¬ ntIsProduction.getD (ruleAt r).1 false = true) :
    (LTree.node r ks).steps + fuel = (LTree.stepsList ks + fuel) + 1 := by
  simp only [LTree.steps, ite_eq_right h] <;> omega

/-- The flattening of a production's node. -/
theorem flatten_node_prod {r : Nat} {ks : List LTree} (h : ntIsProduction.getD (ruleAt r).1 false = true) :
    (LTree.node r ks).flatten = [.node (ntArray.getD (ruleAt r).1 "") (LTree.flattenList ks)] := by
  simp only [LTree.flatten, ite_eq_left h]

/-- The flattening of a decision's node. -/
theorem flatten_node_dec {r : Nat} {ks : List LTree} (h : ¬ ntIsProduction.getD (ruleAt r).1 false = true) :
    (LTree.node r ks).flatten = LTree.flattenList ks := by
  simp only [LTree.flatten, ite_eq_right h]

/-! ## The recognizer follows a lowered tree -/

mutual
/-- On the lookahead sets of a well-formed lowered tree's shaped tokens, with
sets after them that may follow it, the recognizer takes the tree's steps
from its symbol, reads its tokens and adds its flattening to the children
being built. -/
theorem sim (hArm : ArmChoiceExact) (T : List Tok) :
    ∀ (lt : LTree) (A B : List Tok) (P L : List (List Nat)),
    T = A ++ lt.yield ++ B → A.length = P.length → lt.wf = true → (∀ t ∈ lt.yield, t.shaped = true) →
    (∀ a, lt.sym = .n a → admissible a L = true) →
    ∀ (fuel : Nat) (st : List Work) (kids : List Tree),
      recognize T.toArray (P ++ lt.yield.map tokSats ++ L).toArray (lt.steps + fuel) (.sym lt.sym :: st)
          P.length kids =
        recognize T.toArray (P ++ lt.yield.map tokSats ++ L).toArray fuel st (P.length + lt.yield.length)
          (lt.flatten.reverse ++ kids)
  | .leaf i tok, A, B, P, L, hT, hA, hwf, _, _, fuel, st, kids => by
    have hT' : T = A ++ [tok] ++ B := by simpa only [LTree.yield] using hT
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hc : (laAt (P ++ [tokSats tok] ++ L).toArray P.length).contains i = true := by
      rw [laAt_mid]
      exact List.contains_iff_mem.mpr (tokSats_complete hwf.1 hwf.2)
    have htok : T.toArray.getD P.length default = tok := by
      rw [toArray_getD, hT', ← hA, getElem?_mid, Option.getD_some]
    simp only [LTree.yield, LTree.steps, LTree.sym, LTree.flatten, List.map_cons, List.map_nil]
    rw [Nat.add_comm 1 fuel, rec_t, ite_eq_left hc, htok] <;> simp
  | .node r ks, A, B, P, L, hT, hA, hwf, hsh, hadm, fuel, st, kids => by
    have hY : (LTree.node r ks).yield = LTree.yieldList ks := by simp only [LTree.yield]
    have hsym : (LTree.node r ks).sym = .n (ruleAt r).1 := by
      first
      | rfl
      | simp only [LTree.sym]
    have hsh' : ∀ t ∈ LTree.yieldList ks, t.shaped = true := by
      rw [← hY]
      exact hsh
    obtain ⟨hch, hkids⟩ := hArm.2 r ks P L hwf hsh' (hadm _ hsym)
    have hwf' := hwf
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf'
    obtain ⟨⟨_, hmap⟩, hwfl⟩ := hwf'
    rw [← hmap] at hch
    have hT2 : T = A ++ LTree.yieldList ks ++ B := by
      rw [← hY]
      exact hT
    have hlist := simList hArm T ks A B P L hT2 hA hwfl hsh' hkids
    rw [hY, hsym]
    by_cases hp : ntIsProduction.getD (ruleAt r).1 false = true
    · rw [steps_node_prod fuel hp, flatten_node_prod hp, rec_n_some hch, ite_eq_left hp,
        hlist (fuel + 1) (Work.close (ntArray.getD (ruleAt r).1 "") kids :: st) [], rec_close] <;> simp
    · rw [steps_node_dec fuel hp, flatten_node_dec hp, rec_n_some hch, ite_eq_right hp, hlist fuel st kids]

/-- `sim` for the children of a node, one after the other. -/
theorem simList (hArm : ArmChoiceExact) (T : List Tok) :
    ∀ (ks : List LTree) (A B : List Tok) (P L : List (List Nat)),
    T = A ++ LTree.yieldList ks ++ B → A.length = P.length → LTree.wfList ks = true →
    (∀ t ∈ LTree.yieldList ks, t.shaped = true) →
    (∀ (k1 : List LTree) (k : LTree) (k2 : List LTree) (b : Nat), ks = k1 ++ k :: k2 → k.sym = .n b →
      admissible b ((LTree.yieldList k2).map tokSats ++ L) = true) →
    ∀ (fuel : Nat) (st : List Work) (kids : List Tree),
      recognize T.toArray (P ++ (LTree.yieldList ks).map tokSats ++ L).toArray (LTree.stepsList ks + fuel)
          ((ks.map LTree.sym).map Work.sym ++ st) P.length kids =
        recognize T.toArray (P ++ (LTree.yieldList ks).map tokSats ++ L).toArray fuel st
          (P.length + (LTree.yieldList ks).length) ((LTree.flattenList ks).reverse ++ kids)
  | [], _, _, _, _, _, _, _, _, _, fuel, st, kids => by
    simp [LTree.stepsList, LTree.yieldList, LTree.flattenList]
  | k :: ks, A, B, P, L, hT, hA, hwf, hsh, hadm, fuel, st, kids => by
    simp only [LTree.wfList, Bool.and_eq_true] at hwf
    have hYc : LTree.yieldList (k :: ks) = k.yield ++ LTree.yieldList ks := by simp only [LTree.yieldList]
    rw [hYc] at hT hsh
    have hshk : ∀ t ∈ k.yield, t.shaped = true := fun t ht => hsh t (List.mem_append_left _ ht)
    have hshs : ∀ t ∈ LTree.yieldList ks, t.shaped = true := fun t ht => hsh t (List.mem_append_right _ ht)
    have hk := sim hArm T k A (LTree.yieldList ks ++ B) P ((LTree.yieldList ks).map tokSats ++ L)
      (by rw [hT]; simp only [List.append_assoc]) hA hwf.1 hshk (fun b hb => hadm [] k ks b rfl hb)
    have hks := simList hArm T ks (A ++ k.yield) B (P ++ k.yield.map tokSats) L
      (by rw [hT]; simp only [List.append_assoc]) (by simp [hA]) hwf.2 hshs
      (fun k1 k' k2 b he hb => hadm (k :: k1) k' k2 b (by rw [he] <;> rfl) hb)
    have e1 : LTree.stepsList (k :: ks) + fuel = k.steps + (LTree.stepsList ks + fuel) := by
      simp only [LTree.stepsList] <;> omega
    have e2 : ((k :: ks).map LTree.sym).map Work.sym ++ st =
        Work.sym k.sym :: ((ks.map LTree.sym).map Work.sym ++ st) := by
      simp only [List.map_cons, List.cons_append]
    have hsats : P ++ (LTree.yieldList (k :: ks)).map tokSats ++ L =
        P ++ k.yield.map tokSats ++ ((LTree.yieldList ks).map tokSats ++ L) := by
      rw [hYc]
      simp only [List.map_append, List.append_assoc]
    have hsats3 : P ++ k.yield.map tokSats ++ ((LTree.yieldList ks).map tokSats ++ L) =
        P ++ k.yield.map tokSats ++ (LTree.yieldList ks).map tokSats ++ L := by
      simp only [List.append_assoc]
    have hpos : P.length + k.yield.length = (P ++ k.yield.map tokSats).length := by simp
    have hp : (P ++ k.yield.map tokSats).length + (LTree.yieldList ks).length =
        P.length + (LTree.yieldList (k :: ks)).length := by
      simp only [LTree.yieldList, List.length_append, List.length_map] <;> omega
    have hkd : (LTree.flattenList ks).reverse ++ (k.flatten.reverse ++ kids) =
        (LTree.flattenList (k :: ks)).reverse ++ kids := by
      simp only [LTree.flattenList, List.reverse_append, List.append_assoc]
    rw [e1, e2, hsats, hk (LTree.stepsList ks + fuel) ((ks.map LTree.sym).map Work.sym ++ st) kids, hsats3, hpos,
      hks fuel st (k.flatten.reverse ++ kids), hp, hkd]
end

/-! ## A run gives a lowered tree -/

/-- What a run of the recognizer that ends in `res` gives from a symbol on
top of its stack, with fuel `n`: a well-formed lowered tree of the symbol over
the tokens from the position, and a run of the rest of the stack, after the
tree's tokens and with its flattening added, that ends in `res` with less
fuel. -/
abbrev ExtractSym (T : List Tok) (n : Nat) : Prop :=
  ∀ (s : ISym) (st : List Work) (p : Nat) (kids : List Tree) (res : List Tree × Nat),
    (∀ i, s = .t i → i < eofIndex) →
    recognize T.toArray (T.map tokSats).toArray n (.sym s :: st) p kids = .ok res →
    ∃ (lt : LTree) (m : Nat) (B : List Tok), m < n ∧ lt.wf = true ∧ lt.sym = s ∧ T.drop p = lt.yield ++ B ∧
      recognize T.toArray (T.map tokSats).toArray m st (p + lt.yield.length) (lt.flatten.reverse ++ kids) = .ok res

/-- `ExtractSym` for the symbols of an arm, one after the other. -/
theorem extract_seq (T : List Tok) : ∀ (ss : List ISym) (n : Nat), (∀ m ≤ n, ExtractSym T m) →
    ∀ (st : List Work) (p : Nat) (kids : List Tree) (res : List Tree × Nat),
    (∀ i, ISym.t i ∈ ss → i < eofIndex) →
    recognize T.toArray (T.map tokSats).toArray n (ss.map Work.sym ++ st) p kids = .ok res →
    ∃ (lts : List LTree) (m : Nat) (B : List Tok), m ≤ n ∧ LTree.wfList lts = true ∧ lts.map LTree.sym = ss ∧
      T.drop p = LTree.yieldList lts ++ B ∧
      recognize T.toArray (T.map tokSats).toArray m st (p + (LTree.yieldList lts).length)
        ((LTree.flattenList lts).reverse ++ kids) = .ok res := by
  intro ss
  induction ss with
  | nil =>
    intro n _ st p kids res _ h
    refine ⟨[], n, T.drop p, Nat.le_refl n, rfl, rfl, ?_, ?_⟩
    · simp [LTree.yieldList]
    · simpa [LTree.yieldList, LTree.flattenList] using h
  | cons s ss ih =>
    intro n H st p kids res hterms h
    rw [List.map_cons, List.cons_append] at h
    obtain ⟨lt, m1, B1, hm1, hwf, hsym, hdrop, hrec⟩ :=
      H n (Nat.le_refl n) s _ p kids res (fun i hi => hterms i (by rw [← hi]; exact List.mem_cons_self)) h
    obtain ⟨lts, m2, B2, hm2, hwfs, hsyms, hdrop2, hrec2⟩ :=
      ih m1 (fun m hm => H m (by omega)) st _ _ res (fun i hi => hterms i (List.mem_cons_of_mem _ hi)) hrec
    refine ⟨lt :: lts, m2, B2, by omega, ?_, ?_, ?_, ?_⟩
    · simp [LTree.wfList, hwf, hwfs]
    · simp [hsym, hsyms]
    · have h3 : T.drop (p + lt.yield.length) = B1 := by
        rw [← List.drop_drop, hdrop]
        exact List.drop_left
      rw [h3] at hdrop2
      rw [hdrop, hdrop2]
      simp [LTree.yieldList]
    · have e1 : p + (LTree.yieldList (lt :: lts)).length = p + lt.yield.length + (LTree.yieldList lts).length := by
        simp only [LTree.yieldList, List.length_append] <;> omega
      have e2 : (LTree.flattenList (lt :: lts)).reverse ++ kids =
          (LTree.flattenList lts).reverse ++ (lt.flatten.reverse ++ kids) := by
        simp [LTree.flattenList]
      rw [e1, e2]
      exact hrec2

/-- `ExtractSym` holds at every fuel. -/
theorem extract_all (T : List Tok) : ∀ n, ∀ m ≤ n, ExtractSym T m := by
  intro n
  induction n with
  | zero =>
    intro m hm s st p kids res _ h
    rw [Nat.le_zero.mp hm] at h
    exact absurd h rec_zero
  | succ k ih =>
    intro m hm
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact ih m (by omega)
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      intro s st p kids res hterm h
      cases s with
      | t i =>
        rw [rec_t] at h
        by_cases hc : (laAt (T.map tokSats).toArray p).contains i = true
        · rw [ite_eq_left hc] at h
          have hi : i < eofIndex := hterm i rfl
          rcases Nat.lt_or_ge p T.length with hp | hge'
          · rw [laAt_tok hp] at hc
            have hsat := tokSats_sound (List.contains_iff_mem.mp hc)
            rw [toks_getD hp] at h
            refine ⟨.leaf i T[p], k, T.drop (p + 1), Nat.lt_succ_self k, ?_, rfl, ?_, ?_⟩
            · simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq]
              exact hsat
            · simp only [LTree.yield]
              exact List.drop_eq_getElem_cons hp
            · simpa [LTree.yield, LTree.flatten] using h
          · rw [laAt_past (by rw [List.length_map]; omega)] at hc
            have hmem := List.mem_singleton.mp (List.contains_iff_mem.mp hc)
            omega
        · rw [ite_eq_right hc] at h
          cases h
      | n a =>
        cases hc : chooseArm (T.map tokSats).toArray a p with
        | none => exact absurd h (rec_n_none hc)
        | some rhs =>
          rw [rec_n_some hc] at h
          have hmem := chooseArm_rule hc
          obtain ⟨r, hr, hra⟩ := index_of_mem hmem
          have hterms := rhs_terms_lt hmem
          have hwfr : ∀ lts : List LTree, LTree.wfList lts = true → lts.map LTree.sym = rhs →
              (LTree.node r lts).wf = true := by
            intro lts hw hs
            simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨⟨hr, by rw [hra]; exact hs⟩, hw⟩
          have hsr : ∀ lts : List LTree, (LTree.node r lts).sym = .n a := by
            intro lts
            first
            | (show ISym.n (ruleAt r).1 = ISym.n a; rw [hra])
            | simp only [LTree.sym, hra]
            | simp [LTree.sym, hra]
          have hyl : ∀ lts : List LTree, (LTree.node r lts).yield = LTree.yieldList lts := by
            intro lts
            simp only [LTree.yield]
          by_cases hp : ntIsProduction.getD a false = true
          · rw [ite_eq_left hp] at h
            obtain ⟨lts, m1, B, hm1, hwfs, hsyms, hdrop, hrec⟩ := extract_seq T rhs k ih _ p [] res hterms h
            cases m1 with
            | zero => exact absurd hrec rec_zero
            | succ m2 =>
              rw [rec_close] at hrec
              have hp' : ntIsProduction.getD (ruleAt r).1 false = true := by
                rw [hra]
                exact hp
              have hfl : (LTree.node r lts).flatten = [.node (ntArray.getD a "") (LTree.flattenList lts)] := by
                rw [flatten_node_prod hp', hra] <;> rfl
              refine ⟨.node r lts, m2, B, by omega, hwfr lts hwfs hsyms, hsr lts, by rw [hyl]; exact hdrop, ?_⟩
              rw [hfl, hyl]
              simpa using hrec
          · rw [ite_eq_right hp] at h
            obtain ⟨lts, m1, B, hm1, hwfs, hsyms, hdrop, hrec⟩ := extract_seq T rhs k ih st p kids res hterms h
            have hp' : ¬ ntIsProduction.getD (ruleAt r).1 false = true := by
              rw [hra]
              exact hp
            refine ⟨.node r lts, m1, B, by omega, hwfr lts hwfs hsyms, hsr lts, by rw [hyl]; exact hdrop, ?_⟩
            rw [flatten_node_dec hp', hyl]
            exact hrec

/-! ## `derive`

`deriveWith` is `derive` with the recognizer a parameter (`derive_eq_with`),
and `finish` the match on the run with the run a parameter, equated with
`deriveWith` where the recognizer is a variable (`deriveWith_eq_finish`). -/

/-- `derive` with the recognizer a parameter. -/
noncomputable def deriveWith :
    (Array Tok → Array (List Nat) → Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat)) →
      String → List Tok → Except SyntaxFailure Tree :=
  with_param% derive recognize

/-- What `derive` makes of a run of the recognizer. -/
def finish (arr : Array Tok) (r : Except SyntaxFailure (List Tree × Nat)) : Except SyntaxFailure Tree :=
  match r with
  | .ok ([n], p) =>
    if p == arr.size then .ok n else .error (deriveFailure arr p "a token after the derivation")
  | .ok _ => .error (deriveFailure arr 0 "no tree")
  | .error e => .error e

section
attribute [local irreducible] recognize

/-- `derive` is `deriveWith` at `recognize`. -/
theorem derive_eq_with : derive = deriveWith recognize :=
  rfl

end

/-- `deriveWith` is `finish` of its run. -/
theorem deriveWith_eq_finish
    (R : Array Tok → Array (List Nat) → Nat → List Work → Nat → List Tree → Except SyntaxFailure (List Tree × Nat))
    (start : String) (toks : List Tok) :
    deriveWith R start toks = finish toks.toArray
      (R toks.toArray (toks.toArray.map tokSats) ((toks.toArray.size + 1) * 4096) [.sym (.n (ntIndex start))] 0 []) :=
  rfl

/-- `finish` gives a tree only from a run that ends at the last token with
that tree alone. -/
theorem finish_ok {arr : Array Tok} {r : Except SyntaxFailure (List Tree × Nat)} {n : Tree}
    (h : finish arr r = .ok n) : ∃ p, r = .ok ([n], p) ∧ p = arr.size := by
  cases r with
  | error e => simp [finish] at h
  | ok v =>
    obtain ⟨l, p⟩ := v
    match l, h with
    | [n'], h =>
      simp only [finish] at h
      split at h
      · rename_i hp
        cases h
        exact ⟨p, rfl, by simpa using hp⟩
      · cases h
    | [], h => simp [finish] at h
    | _ :: _ :: _, h => simp [finish] at h

/-- `finish` of a run that ends at the last token with one tree is that tree. -/
theorem finish_of {arr : Array Tok} {r : Except SyntaxFailure (List Tree × Nat)} {n : Tree}
    (h : r = .ok ([n], arr.size)) : finish arr r = .ok n := by
  rw [h]
  simp [finish]

/-- A tree `derive` gives is the one tree of a run over all the tokens. -/
theorem derive_ok {start : String} {toks : List Tok} {n : Tree} (h : derive start toks = .ok n) :
    ∃ p, recognize toks.toArray (toks.map tokSats).toArray ((toks.length + 1) * 4096)
        [.sym (.n (ntIndex start))] 0 [] = .ok ([n], p) ∧ p = toks.length := by
  rw [derive_eq_with, deriveWith_eq_finish] at h
  obtain ⟨p, hr, hp⟩ := finish_ok h
  rw [List.map_toArray, List.size_toArray] at hr
  rw [List.size_toArray] at hp
  exact ⟨p, hr, hp⟩

/-- `derive` gives the one tree of a run over all the tokens. -/
theorem derive_of {start : String} {toks : List Tok} {n : Tree}
    (h : recognize toks.toArray (toks.map tokSats).toArray ((toks.length + 1) * 4096)
      [.sym (.n (ntIndex start))] 0 [] = .ok ([n], toks.length)) :
    derive start toks = .ok n := by
  rw [derive_eq_with, deriveWith_eq_finish]
  apply finish_of
  rw [List.map_toArray, List.size_toArray]
  exact h

/-- A production's derivation trees are its node's. -/
theorem shapes_ref_inv {name : String} {ns : List Tree} (h : Shapes (.ref name) ns) :
    ∃ p kids, production? name = some p ∧ ns = [.node name kids] := by
  cases h with
  | ref hp _ => exact ⟨_, _, hp, rfl⟩

end RecognizeProof

open RecognizeProof in
/-- GRAM-1's recognition statement from its joints: a tree the recognizer
builds is a derivation of its tokens, and from a start production it
recognizes every sequence of shaped tokens that derives. -/
theorem recognitionExact_of (hArm : ArmChoiceExact) (hLow : LoweringExact) (hSteps : DerivationStepsBounded) :
    RecognitionExact := by
  intro start toks
  refine ⟨fun hsome n hd => ?_, fun hstart hsh hder => ?_⟩
  · obtain ⟨p, hrec, hp⟩ := derive_ok hd
    obtain ⟨lt, m, B, _, hwf, hsym, hdrop, hrest⟩ :=
      extract_all toks _ _ (Nat.le_refl _) (.n (ntIndex start)) [] 0 [] ([n], p) (fun i hi => by cases hi) hrec
    cases m with
    | zero => exact absurd hrest rec_zero
    | succ m =>
      rw [rec_nil] at hrest
      have e := Except.ok.inj hrest
      simp only [List.append_nil, List.reverse_reverse, Prod.mk.injEq, Nat.zero_add] at e
      obtain ⟨hfl, hlen⟩ := e
      have hY : lt.yield = toks := by
        simp only [List.drop_zero] at hdrop
        have hB : B.length = 0 := by
          have := congrArg List.length hdrop
          simp only [List.length_append] at this
          omega
        rw [List.eq_nil_of_length_eq_zero hB, List.append_nil] at hdrop
        exact hdrop.symm
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hsome
      refine ⟨(hLow start pr n hpr).mpr ⟨lt, hwf, hsym, hfl⟩, ?_⟩
      have ht := LTree.tokens_flatten lt
      rw [hfl, hY] at ht
      simpa [Tree.tokensList] using ht
  · obtain ⟨ns, hns, htoks⟩ := derives_iff_shapes.mp hder
    obtain ⟨pr, kids, hpr, rfl⟩ := shapes_ref_inv hns
    obtain ⟨lt, hwf, hsym, hfl⟩ := (hLow start pr (.node start kids) hpr).mp hns
    have hY : lt.yield = toks := by
      rw [← LTree.tokens_flatten lt, hfl]
      exact htoks
    have hbound := hSteps lt hwf
    rw [hY] at hbound
    obtain ⟨g, hg⟩ : ∃ g, (toks.length + 1) * 4096 = lt.steps + (g + 1) :=
      ⟨(toks.length + 1) * 4096 - lt.steps - 1, by omega⟩
    have hs := sim hArm toks lt [] [] [] [] (by simp [hY]) rfl hwf (by rw [hY]; exact hsh)
      (fun a ha => by
        rw [hsym] at ha
        rw [← ISym.n.inj ha]
        exact hArm.1 start hstart) (g + 1) [] []
    rw [rec_nil] at hs
    simp only [List.length_nil, List.nil_append, List.append_nil, List.reverse_reverse, Nat.zero_add] at hs
    rw [hY, hfl] at hs
    refine ⟨.node start kids, derive_of ?_⟩
    rw [hg, ← hsym]
    exact hs

open RecognizeProof in
/-- GRAM-1's unambiguity from its joints: two derivation trees of one
sequence of shaped tokens from a production are one tree. -/
theorem grammarUnambiguous_of (hArm : ArmChoiceExact) (hLow : LoweringExact) (hFol : GrammarFollowsInhabited) :
    GrammarUnambiguous := by
  intro start a b ha hb hsh hab
  obtain ⟨pr, _, hpr, _⟩ := shapes_ref_inv ha
  obtain ⟨la, hwfa, hsyma, hfla⟩ := (hLow start pr a hpr).mp ha
  obtain ⟨lb, hwfb, hsymb, hflb⟩ := (hLow start pr b hpr).mp hb
  have hYa : la.yield = a.tokens := by
    rw [← LTree.tokens_flatten la, hfla]
    simp [Tree.tokensList]
  have hYb : lb.yield = a.tokens := by
    rw [← LTree.tokens_flatten lb, hflb, hab]
    simp [Tree.tokensList]
  obtain ⟨i, j, hij⟩ := hFol _ (sym_lt hwfa hsyma)
  have hadm : admissible (ntIndex start) [[i], [j]] = true := admissible_pair hij
  have hsa := sim hArm a.tokens la [] [] [] [[i], [j]] (by simp [hYa]) rfl hwfa (by rw [hYa]; exact hsh)
    (fun x hx => by
      rw [hsyma] at hx
      rw [← ISym.n.inj hx]
      exact hadm) (lb.steps + 1) [] []
  have hsb := sim hArm a.tokens lb [] [] [] [[i], [j]] (by simp [hYb]) rfl hwfb (by rw [hYb]; exact hsh)
    (fun x hx => by
      rw [hsymb] at hx
      rw [← ISym.n.inj hx]
      exact hadm) (la.steps + 1) [] []
  rw [rec_nil] at hsa hsb
  rw [hYa, hsyma, hfla] at hsa
  rw [hYb, hsymb, hflb] at hsb
  rw [show la.steps + (lb.steps + 1) = lb.steps + (la.steps + 1) by omega, hsb] at hsa
  have e := Except.ok.inj hsa
  simp at e
  first
  | exact e.symm
  | exact e

end Kernel
