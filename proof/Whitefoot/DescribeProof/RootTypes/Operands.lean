module

public import Whitefoot.DescribeProof.RootTypes.Names

/-!
# The values a part move holds are ones the reading types (#2031)

The first row of a statement that moves a part evaluates atoms of the
statement: operands of its expressions, and the offsets of the places they
borrow (`partMove?`). Each is a node of the statement's own (`Own`), so the
reading types it at the statement's position (`held_reads`). The place a
destructuring moves is one, though the source writes no atom for it. The first
row has acts only where no part it moves is a measure (`partMoveActs`), and
then the part has as a place the type its move has (`held_read`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (production_mem kid_ref inv_seqCons inv_seqNil)
open StateProof StateProof.Extend

/-! ## What the grammar writes -/

theorem ref_one {n : String} {l : List Tree} (h : Shapes (.ref n) l) : ∃ ks, l = [.node n ks] := by
  cases h with
  | ref _ _ => exact ⟨_, rfl⟩

theorem last_node {a b : List Tree} {x z : Tree} (h : b ++ [z] = a ++ [x]) : z = x := by
  have e := congrArg List.getLast? h
  rw [List.getLast?_concat, List.getLast?_concat] at e
  exact Option.some.inj e

theorem infix_production : ∀ p ∈ grammar, "infix_tail" ∈ DeliveryProof.refsE p.rhs → p.name = "expr" := by
  decide +kernel

/-- The operands of an infix are atoms. -/
theorem infix_left {p : String} {a : Tree} {ks : List Tree} (h : Derived (.node p [a, .node "infix_tail" ks])) :
    a.prod = "atom" := by
  obtain ⟨pr, hp, shape⟩ := h
  have hm := production_mem hp
  have named := infix_production pr hm.1 (kid_ref shape (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hm.2] at named
  subst named
  have rhs : pr.rhs = .alt [.seq [.r "atom", .opt (.r "infix_tail")], .r "call", .r "truth_apply"] :=
    DeliveryProof.rhs_of (n := "expr") (by decide +kernel) hp
  rw [rhs] at shape
  cases shape with
  | alt mem shape =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · obtain ⟨l, r, e, h1, _⟩ := inv_seqCons shape
      obtain ⟨_, rfl⟩ := ref_one h1
      rw [(List.cons.inj e).1] <;> rfl
    · obtain ⟨_, e⟩ := ref_one shape
      cases e
    · obtain ⟨_, e⟩ := ref_one shape
      cases e

theorem infix_right {o b : Tree} (h : Derived (.node "infix_tail" [o, b])) : b.prod = "atom" := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.alt [.r "infix_op", .r "compare_op"], .r "atom"] :=
    DeliveryProof.rhs_of (n := "infix_tail") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, e, _, t1⟩ := inv_seqCons shape
  obtain ⟨_, _, rfl, h2, t2⟩ := inv_seqCons t1
  obtain ⟨_, rfl⟩ := ref_one h2
  cases inv_seqNil t2
  rw [List.append_nil] at e
  rw [last_node (b := [o]) (a := l) e] <;> rfl

theorem tail_atom {o b : Tree} (h : Derived (.node "range_tail" [o, b])) : b.prod = "atom" := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.k "..", .r "atom"] := DeliveryProof.rhs_of (n := "range_tail") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, e, _, t1⟩ := inv_seqCons shape
  obtain ⟨_, _, rfl, h2, t2⟩ := inv_seqCons t1
  obtain ⟨_, rfl⟩ := ref_one h2
  cases inv_seqNil t2
  rw [List.append_nil] at e
  rw [last_node (b := [o]) (a := l) e] <;> rfl

theorem field_atom {n c a : Tree} (h : Derived (.node "fieldinit" [n, c, a])) : a.prod = "atom" := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.term .ident, .k ":", .r "atom"] :=
    DeliveryProof.rhs_of (n := "fieldinit") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨l, _, e, _, t1⟩ := inv_seqCons shape
  obtain ⟨m, _, rfl, _, t2⟩ := inv_seqCons t1
  obtain ⟨_, _, rfl, h2, t3⟩ := inv_seqCons t2
  obtain ⟨_, rfl⟩ := ref_one h2
  cases inv_seqNil t3
  rw [List.append_nil, ← List.append_assoc] at e
  rw [last_node (b := [n, c]) (a := l ++ m) e] <;> rfl

theorem stmt_call {c : Tree} {l : List Tree} (h : Derived (.node "expr_stmt" (c :: l))) : c.prod = "call" := by
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.r "call", .k ";"] := DeliveryProof.rhs_of (n := "expr_stmt") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, e, h1, _⟩ := inv_seqCons shape
  obtain ⟨_, rfl⟩ := ref_one h1
  rw [(List.cons.inj e).1] <;> rfl

/-! ## The words a node writes -/

mutual
/-- Whether a right-hand side writes the word `w`. -/
def spellE (w : String) : Ebnf → Bool
  | .term (.fixed s) => s == w
  | .term _ => false
  | .ref _ => false
  | .seq xs => spellL w xs
  | .alt xs => spellL w xs
  | .opt x => spellE w x
  | .star x => spellE w x
  | .plus x => spellE w x

/-- Whether a list of right-hand sides writes the word `w`. -/
def spellL (w : String) : List Ebnf → Bool
  | [] => false
  | x :: xs => spellE w x || spellL w xs
end

theorem spellL_mem {w : String} {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → spellL w xs = false → spellE w x = false
  | [], hx, _ => by cases hx
  | y :: ys, hx, h => by
    rw [show spellL w (y :: ys) = (spellE w y || spellL w ys) from rfl, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact spellL_mem hx h.2

theorem when_formed :
    (match formSegment 0 (bytesOf "when") with
     | Except.ok [u] => u.shape == Shape.lower
     | _ => false) = true := by
  decide +kernel

/-- A readable token spelled as a word the lexer forms has the shape the word is
formed as, unless the word starts as a given name does. -/
theorem readable_text {w : String} {shape : Shape}
    (formed : (match formSegment 0 (bytesOf w) with
      | Except.ok [u] => u.shape == shape
      | _ => false) = true) (plain : w.toList.head? ≠ some '@')
    {t : Tok} (h : t.readable = true) (ht : t.text = w) : t.shape = shape := by
  have h : t.shaped = true := ReadTrees.readable_shaped h (by rw [ht]; exact plain)
  unfold Tok.shaped at h
  rw [ht] at h
  revert h formed
  cases formSegment 0 (bytesOf w) with
  | error e => intro _ h; simp at h
  | ok l =>
    rcases l with _ | ⟨u, _ | ⟨v, l⟩⟩
    · intro _ h; simp at h
    · intro formed h
      simp only [Bool.and_eq_true, beq_iff_eq] at h formed
      rw [← h.1, formed]
    · intro _ h; simp at h

theorem sat_when {tok : Tok} {x : Terminal} (hs : satisfies tok x = true) (hsh : tok.readable = true)
    (ht : tok.text = "when") : x = .fixed "when" := by
  have hp := readable_text when_formed (by decide) hsh ht
  have word : reservedWords.contains "when" = true := by decide +kernel
  cases x with
  | fixed s =>
    have e : tok.text = s := eq_of_beq hs
    rw [← e, ht]
  | ident =>
    unfold satisfies at hs
    rw [ht, word, Bool.not_true, Bool.and_false] at hs
    cases hs
  | _ => simp [satisfies, literalShape?, hp, ht] at hs

/-- A word that only its own fixed atom matches is written where the grammar
writes it alone. -/
theorem shapes_spell {w : String}
    (only : ∀ {tok : Tok} {x : Terminal}, satisfies tok x = true → tok.readable = true → tok.text = w → x = .fixed w)
    {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : spellE w x = false → ∀ t, Tree.leaf t ∈ ns →
    t.readable = true → t.text ≠ w := by
  induction h with
  | term sat =>
    intro no t ht shaped is
    cases List.mem_singleton.1 ht
    cases only sat shaped is
    rw [show spellE w (.term (.fixed w)) = (w == w) from rfl, beq_self_eq_true] at no
    cases no
  | ref _ _ _ => intro _ t ht; cases List.mem_singleton.1 ht
  | seqNil => intro _ t ht; cases ht
  | @seqCons y ys a b _ _ iha ihb =>
    intro no t ht
    rw [show spellE w (.seq (y :: ys)) = (spellE w y || spellL w ys) from rfl, Bool.or_eq_false_iff] at no
    rcases List.mem_append.1 ht with ht | ht
    · exact iha no.1 t ht
    · exact ihb no.2 t ht
  | alt hx _ ih => exact fun no => ih (spellL_mem hx no)
  | optNone => intro _ t ht; cases ht
  | optSome _ ih => exact ih
  | starNil => intro _ t ht; cases ht
  | starCons _ _ iha ihb =>
    intro no t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact iha no t ht
    · exact ihb no t ht
  | plus _ _ iha ihb =>
    intro no t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact iha no t ht
    · exact ihb no t ht

/-- The nodes that write the word `when`. -/
def guardNames : List String := ["atomic_stmt", "ensures_clause", "range_clause"]

theorem when_production : ∀ p ∈ grammar, spellE "when" p.rhs = true → p.name ∈ guardNames := by decide +kernel

theorem no_when {s : Tree} (h : Each Derived s) (other : s.prod ∉ guardNames) :
    ∀ k ∈ s.kids, k.isLeafOf "when" = false := by
  intro k hk
  cases s with
  | leaf _ => cases hk
  | node p ks =>
    cases k with
    | node _ _ => rfl
    | leaf t =>
      obtain ⟨pr, hp, shape⟩ := h.self
      have hm := production_mem hp
      have no : spellE "when" pr.rhs = false := by
        cases e : spellE "when" pr.rhs with
        | false => rfl
        | true =>
          have named := when_production pr hm.1 e
          rw [hm.2] at named
          exact absurd named other
      have shaped : t.readable = true := (h.kid hk).self
      have ne := shapes_spell sat_when shape no t hk shaped
      show (t.text == "when") = false
      simpa using ne

/-! ## The own nodes of a statement -/

/-- A statement a record derives, with its nodes within the fuel its own nodes
are read with. -/
structure Root (t : Tree) : Prop where
  derived : Each Derived t
  small : DeliveryProof.size t ≤ (t.tokens.length + 1) * 128

/-- A node of the statement's own. -/
def Own (t x : Tree) : Prop := x ∈ ownNodes true ((t.tokens.length + 1) * 128) t

theorem root_of {t : Tree} (h : Each Derived t) : Root t := by
  refine ⟨h, ?_⟩
  cases t with
  | leaf t =>
    rw [DeliveryProof.size_leaf]
    omega
  | node p ks =>
    rw [DeliveryProof.size_node]
    have bound := DeliveryProof.bnd_sum ks h.self.bounded
    show _ ≤ ((Tree.tokensList ks).length + 1) * 128
    omega

variable {t x y : Tree}

theorem Own.derived (R : Root t) (h : Own t x) : Each Derived x := R.derived.below (own_desc h)

/-- The nodes of an expression, and those that hold one. -/
def exprNames : List String :=
  ["atom", "place", "borrow_expr", "expr", "call", "infix_tail", "truth_apply", "psuffix", "range_tail", "atom_list",
    "fieldinit_list", "fieldinit"]

theorem names_live : ∀ q ∈ exprNames, Listed.erased true q = false := by decide

theorem names_apart : ∀ q ∈ exprNames, (q == "stmt") = false ∧ (q == "if_stmt" || q == "value_if") = false := by decide

theorem Own.self (live : Listed.erased true t.prod = false) : Own t t :=
  Listed.own_near (Listed.own_self (n := 0) live) (by omega)

/-- A tree with its nodes within the fuel its own nodes are read with, and whose
own nodes of an expression a record derives: a statement, or one up to its
guard. -/
structure Within (t : Tree) : Prop where
  small : DeliveryProof.size t ≤ (t.tokens.length + 1) * 128
  derived : ∀ x, Own t x → x.prod ∈ exprNames → Each Derived x

theorem Root.within (R : Root t) : Within t := ⟨R.small, fun _ h _ => h.derived R⟩

theorem Within.kid (W : Within t) (h : Own t x) (hy : y ∈ x.kids) (is : y.prod ∈ exprNames) : Own t y := by
  refine own_child W.small h hy (names_live _ is) ?_
  unfold Listed.nestedIn
  rw [(names_apart _ is).1, (names_apart _ is).2, Bool.and_false] <;> rfl

theorem Own.kid (R : Root t) (h : Own t x) (hy : y ∈ x.kids) (is : y.prod ∈ exprNames) : Own t y :=
  R.within.kid h hy is

/-! ## The expressions a row evaluates -/

/-- The nodes of an expression are the statement's own, and the operands of an
infix are atoms. -/
structure Sourced (t e : Tree) : Prop where
  own : ∀ k ∈ e.kids, k.prod ∈ exprNames → Own t k
  left : ∀ a ks, e.kids = [a, .node "infix_tail" ks] → a.prod = "atom"

theorem sourced_within (W : Within t) {e : Tree} (h : Own t e) (d : Derived e) : Sourced t e := by
  refine ⟨fun k hk is => W.kid h hk is, fun a ks hk => ?_⟩
  cases e with
  | leaf _ => cases hk
  | node p l =>
    have hk : l = [a, .node "infix_tail" ks] := hk
    subst hk
    exact infix_left d

theorem sourced_own (R : Root t) {e : Tree} (h : Own t e) : Sourced t e :=
  sourced_within R.within h (h.derived R).self

theorem sourced_call {c : Tree} (h : Own t c) : Sourced t (.node "expr" [c]) := by
  refine ⟨fun k hk _ => ?_, fun a ks hk => ?_⟩
  · rw [List.mem_singleton.1 hk]
    exact h
  · cases hk

/-- The expression a `let` evaluates is its only one. -/
theorem let_one {s e e' : Tree} (is : s.prod = "let_stmt") (h : e ∈ rowExprs s) (h' : e' ∈ rowExprs s) : e = e' := by
  have shape : ∃ o : Option Tree, rowExprs s = o.toList := by
    unfold rowExprs
    rw [is]
    exact ⟨_, rfl⟩
  obtain ⟨o, shape⟩ := shape
  rw [shape] at h h'
  have h := Option.mem_toList.1 h
  have h' := Option.mem_toList.1 h'
  exact Option.some.inj (h.symm.trans h')

theorem rights_live : ∀ q ∈ letRights, Listed.erased true q = false ∧ (q == "stmt") = false := by decide

/-- An expression a row evaluates is one of the statement's own, or the move
of the place a destructuring takes apart. -/
theorem row_sourced {s e : Tree} (R : Root s) (he : e ∈ rowExprs s) :
    Sourced s e ∨ ∃ w k, s.prod = "let_stmt" ∧ Own s k ∧ k.prod = "place" ∧
      e = .node "expr" [.node "atom" [.leaf w, k]] := by
  have kid : Listed.erased true s.prod = false → ∀ k ∈ s.kids, (k.prod == "expr") = true → Sourced s k :=
    fun live k hk is => sourced_own R ((Own.self live).kid R hk (by rw [eq_of_beq is]; decide))
  have found : Listed.erased true s.prod = false → ∀ {e}, e ∈ (s.kids.find? (·.prod == "expr")).toList →
      Sourced s e := fun live e he => by
    have he := Option.mem_toList.1 he
    have is := List.find?_some he
    exact kid live _ (List.mem_of_find?_eq_some he) is
  unfold rowExprs at he
  split at he
  · next is =>
    obtain ⟨hk, h⟩ := List.mem_filter.1 he
    exact .inl (kid (by rw [is]; decide) _ hk h)
  · next is => exact .inl (found (by rw [is]; decide) he)
  · next is => exact .inl (found (by rw [is]; decide) he)
  · next is => exact .inl (found (by rw [is]; decide) he)
  · next is => exact .inl (found (by rw [is]; decide) he)
  · next is => exact .inl (found (by rw [is]; decide) he)
  · next is =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 he)
    have own := Own.self (t := s) (by rw [is]; decide)
    have call : c.prod = "call" := by
      obtain ⟨ks, rfl⟩ := node_of is (by decide)
      cases ks with
      | nil => cases hc
      | cons c' l =>
        cases hc
        exact stmt_call R.derived.self
    exact .inl (sourced_call (own.kid R (List.mem_of_mem_head? (Option.mem_def.2 hc)) (by rw [call]; decide)))
  · next is =>
    have own := Own.self (t := s) (by rw [is]; decide)
    obtain ⟨k, hk, h⟩ := List.exists_of_findSome?_eq_some (Option.mem_toList.1 he)
    split at h
    · next call =>
      cases h
      exact .inl (sourced_call (own.kid R hk (by rw [eq_of_beq call]; decide)))
    · split at h
      · next right =>
        obtain ⟨live, apart⟩ := rights_live _ (List.contains_iff_mem.1 right)
        have here : Own s k := by
          refine own_child R.small own hk live ?_
          unfold Listed.nestedIn
          rw [apart, is] <;> rfl
        have expr := List.find?_some h
        exact .inl (sourced_own R (here.kid R (List.mem_of_find?_eq_some h) (by rw [eq_of_beq expr]; decide)))
      · split at h
        · next moves =>
          cases h
          have place := eq_of_beq (Bool.and_eq_true_iff.1 moves).1
          exact .inr ⟨_, k, is, own.kid R hk (by rw [place]; decide), place, rfl⟩
        · cases h
  · cases he

/-- The operands of a statement's own expression are its own atoms. -/
theorem operands_within (W : Within t) {e : Tree} (S : Sourced t e) : ∀ a ∈ operandsOf e, Own t a ∧ a.prod = "atom" := by
  intro a ha
  unfold operandsOf at ha
  split at ha
  · next a' o b hk =>
    have tail : Own t (.node "infix_tail" [o, b]) :=
      S.own _ (by rw [hk]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (show "infix_tail" ∈ exprNames by decide)
    have left := S.left a' [o, b] hk
    have right := infix_right (W.derived _ tail (show "infix_tail" ∈ exprNames by decide)).self
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨S.own _ (by rw [hk]; exact List.mem_cons_self) (by rw [left]; decide), left⟩
    · cases List.mem_singleton.1 ha
      exact ⟨W.kid tail (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [right]; decide), right⟩
  · next ak hk =>
    cases List.mem_singleton.1 ha
    exact ⟨S.own _ (by rw [hk]; exact List.mem_cons_self) (show "atom" ∈ exprNames by decide), rfl⟩
  · next row rest hk =>
    have truth : Own t (.node "truth_apply" (row :: rest)) :=
      S.own _ (by rw [hk]; exact List.mem_cons_self) (show "truth_apply" ∈ exprNames by decide)
    obtain ⟨mem, is⟩ := List.mem_filter.1 ha
    have is := eq_of_beq is
    exact ⟨W.kid truth (List.mem_cons_of_mem _ mem) (by rw [is]; decide), is⟩
  · next ck hk =>
    have call : Own t (.node "call" ck) :=
      S.own _ (by rw [hk]; exact List.mem_cons_self) (show "call" ∈ exprNames by decide)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    unfold callArgs at hp
    split at hp
    · next as found =>
      have list := W.kid call (List.mem_of_find?_eq_some found) (show "atom_list" ∈ exprNames by decide)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      obtain ⟨mem, is⟩ := List.mem_filter.1 hb
      have is := eq_of_beq is
      exact ⟨W.kid list mem (by rw [is]; decide), is⟩
    · next q fs _ found =>
      have named := List.find?_some found
      have list : Own t (.node q fs) := W.kid call (List.mem_of_find?_eq_some found) (by
        rcases Bool.or_eq_true_iff.1 named with h | h
        · rw [eq_of_beq h]
          decide
        · rw [eq_of_beq h]
          decide)
      obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 hp
      obtain ⟨mem, is⟩ := List.mem_filter.1 hi
      obtain ⟨ks, rfl⟩ := node_of (eq_of_beq is) (by decide)
      have init := W.kid list mem (show "fieldinit" ∈ exprNames by decide)
      split at h
      · next n c b hk =>
        cases h
        have hk : ks = [.leaf n, c, b] := hk
        subst hk
        have atom := field_atom (W.derived _ init (show "fieldinit" ∈ exprNames by decide)).self
        exact ⟨W.kid init (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by rw [atom]; decide),
          atom⟩
      · cases h
    · cases hp
  · cases ha

theorem operands_own (R : Root t) {e : Tree} (S : Sourced t e) : ∀ a ∈ operandsOf e, Own t a ∧ a.prod = "atom" :=
  operands_within R.within S

/-! ## The atoms the first row evaluates -/

/-- An atom whose value, as the first row reads it, the reading types with the
statement. Retain the source node too: a moved part is evaluated as
a read of the place, even when a destructuring writes no atom. -/
def Reads (t a : Tree) : Prop :=
  (∃ ks, a = .node "atom" ks) ∧ atomExpr (heldAtom a) ∈ typedTrees t ∧
    (Own t (heldAtom a) ∨ ∃ p, heldAtom a = .node "atom" [p] ∧ Own t p ∧ p.prod = "place")

/-- An operand such that it and each offset of a place it borrows are atoms the
reading types with the statement. -/
structure Operand (t a : Tree) : Prop where
  self : Reads t a
  steps : ∀ amp base steps, a.kids = [.node "borrow_expr" [amp, .node "place" (base :: steps)]] → ∀ step ∈ steps,
    ∀ bracket ks rest, step.kids = bracket :: .node "atom" ks :: rest → Reads t (.node "atom" ks) ∧
      ∀ dots hi close, rest = .node "range_tail" [dots, hi] :: close → Reads t hi

theorem moved_shape {a : Tree} (h : (movedPart? a).isSome = true) :
    ∃ w q x steps, a.kids = [.leaf w, .node q (.node "pbase" [.leaf x] :: steps)] := by
  unfold movedPart? at h
  split at h
  · next w q x steps hk => exact ⟨w, q, x, steps, hk⟩
  · cases h

theorem own_reads (R : Root t) {ks : List Tree} (h : Own t (.node "atom" ks)) : Reads t (.node "atom" ks) := by
  refine ⟨⟨ks, rfl⟩, ?_⟩
  unfold heldAtom
  cases hm : (movedPart? (.node "atom" ks)).isSome with
  | false =>
    rw [ite_eq_right (by decide)]
    exact ⟨Listed.trees_atom h (.inl rfl), .inl h⟩
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨w, q, x, steps, hk⟩ := moved_shape hm
    have hk : ks = [.leaf w, .node q (.node "pbase" [.leaf x] :: steps)] := hk
    subst hk
    obtain ⟨own, is⟩ := List.mem_filter.1 (atom_place (R.derived.imp fun _ h => h.fit) R.small h
      (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    exact ⟨Listed.trees_place own (eq_of_beq is), .inr ⟨_, rfl, own, eq_of_beq is⟩⟩

theorem own_operand (R : Root t) {a : Tree} (h : Own t a) (is : a.prod = "atom") : Operand t a := by
  obtain ⟨ak, rfl⟩ := node_of is (by decide)
  refine ⟨own_reads R h, fun amp base steps hk step hs bracket ks rest hstep => ?_⟩
  have hk : ak = [.node "borrow_expr" [amp, .node "place" (base :: steps)]] := hk
  subst hk
  have borrow := h.kid R List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
  have place := borrow.kid R (List.mem_cons_of_mem _ List.mem_cons_self) (show "place" ∈ exprNames by decide)
  have suffix : step.prod = "psuffix" := (place.derived R).self.fit.2.2 rfl step hs
  have own := place.kid R (List.mem_cons_of_mem _ hs) (by rw [suffix]; decide)
  refine ⟨own_reads R (own.kid R (by rw [hstep]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (show "atom" ∈ exprNames by decide)), fun dots hi close hr => ?_⟩
  subst hr
  have tail := own.kid R (y := .node "range_tail" [dots, hi])
    (by rw [hstep]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (show "range_tail" ∈ exprNames by decide)
  have atom := tail_atom (tail.derived R).self
  obtain ⟨l, rfl⟩ := node_of atom (by decide)
  exact own_reads R (tail.kid R (List.mem_cons_of_mem _ List.mem_cons_self) (show "atom" ∈ exprNames by decide))

/-- The move of the place a destructuring takes apart. -/
theorem taken_operand {k : Tree} {w : Tok} (h : Own t k) (is : k.prod = "place")
    (moved : (movedPart? (.node "atom" [.leaf w, k])).isSome = true) : Operand t (.node "atom" [.leaf w, k]) := by
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, fun _ _ _ hk => by cases hk⟩
  unfold heldAtom
  rw [moved, ite_eq_left rfl]
  exact ⟨Listed.trees_place h is, .inr ⟨k, rfl, h, is⟩⟩

/-! ## The held values -/

/-- Each held value has a name no source writes, and is of an atom the reading
types. -/
def HeldReads (t : Tree) (held : List (String × Tree)) : Prop :=
  ∀ x ∈ held, x.1.toList.head? = some '#' ∧ Reads t x.2

theorem held_name (n : Nat) : (s!"#held{n}").toList.head? = some '#' := by
  show ("#held" ++ toString n).toList.head? = some '#'
  rw [String.toList_append, show "#held".toList = ['#', 'h', 'e', 'l', 'd'] by decide] <;> rfl

theorem slot_name (x : String) : (slotKey x).toList.head? = some '#' := by
  rw [slotKey, String.toList_append, show "#at".toList = ['#', 'a', 't'] by decide] <;> rfl

variable {scope : List (String × String)} {ended : List String}

theorem holdAtom_reads {held : List (String × Tree)} {a : Tree} (hh : HeldReads t held) (ha : Reads t a) :
    HeldReads t (holdAtom scope ended held a).2 := by
  unfold holdAtom
  split
  · exact hh
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hh x hx
    · cases List.mem_singleton.1 hx
      exact ⟨held_name _, ha⟩

theorem holdOffset_reads {held : List (String × Tree)} {a : Tree} (hh : HeldReads t held) (ha : Reads t a) :
    HeldReads t (holdOffset scope ended held a).2 := by
  unfold holdOffset
  split
  · exact hh
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hh x hx
    · cases List.mem_singleton.1 hx
      exact ⟨slot_name _, ha⟩

theorem holdStep_reads {st : List Tree × List (String × Tree)} {step : Tree} (h : HeldReads t st.2)
    (hs : ∀ bracket ks rest, step.kids = bracket :: .node "atom" ks :: rest → Reads t (.node "atom" ks) ∧
      ∀ dots hi close, rest = .node "range_tail" [dots, hi] :: close → Reads t hi) :
    HeldReads t (match st, step with
      | (done, held), step =>
        match step.kids with
        | bracket :: .node "atom" ks :: rest =>
          let (offset, held) := holdOffset scope ended held (.node "atom" ks)
          match rest with
          | .node "range_tail" [dots, hi] :: close =>
            let (upper, held) := holdOffset scope ended held hi
            (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
          | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
        | _ => (done ++ [step], held) : List Tree × List (String × Tree)).2 := by
  obtain ⟨done, held⟩ := st
  dsimp only at h ⊢
  split
  · next bracket ks rest kids =>
    obtain ⟨first, second⟩ := hs bracket ks rest kids
    have offset := holdOffset_reads (scope := scope) (ended := ended) h first
    revert offset
    generalize holdOffset scope ended held (.node "atom" ks) = one
    obtain ⟨offset', held₁⟩ := one
    intro offset
    dsimp only at offset ⊢
    split
    · next dots hi close =>
      have upper := holdOffset_reads (scope := scope) (ended := ended) offset (second dots hi close rfl)
      revert upper
      generalize holdOffset scope ended held₁ hi = two
      obtain ⟨upper', held₂⟩ := two
      exact fun upper => upper
    · exact offset
  · exact h

theorem holdOperand_reads {held : List (String × Tree)} {a : Tree} (hh : HeldReads t held) (ha : Operand t a) :
    HeldReads t (holdOperand scope ended held a).2 := by
  unfold holdOperand
  split
  · next amp base steps kids =>
    exact SourceNames.folded (I := fun st : List Tree × List (String × Tree) => HeldReads t st.2) steps ([], held) hh
      fun st step hs h => holdStep_reads (scope := scope) (ended := ended) h (ha.steps amp base steps kids step hs)
  · exact holdAtom_reads hh ha.self

theorem partMove_reads {s : Tree} {m : PartMove} (e : partMove? scope s = some m)
    (all : ∀ e ∈ rowExprs s, ∀ a ∈ operandsOf e, Operand t a) : HeldReads t m.held := by
  unfold partMove? at e
  generalize endedOwners scope s = ended at e
  cases ended with
  | nil => cases e
  | cons owner owners =>
    have e := Option.some.inj e
    subst e
    exact SourceNames.folded (I := fun st : List Tree × List (String × Tree) => HeldReads t st.2) (rowExprs s) ([], [])
      (f := fun (done, held) e =>
        let ops := operandsOf e
        let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held))
          fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held)
        (done ++ [withOperands e ops'], held))
      (fun _ h => by cases h) fun st e he h' => by
        obtain ⟨done, held⟩ := st
        exact SourceNames.folded (I := fun st : List Tree × List (String × Tree) => HeldReads t st.2)
          ((operandsOf e).drop (updateOperands s)) ((operandsOf e).take (updateOperands s), held)
          (f := fun (done, held) a =>
            let (a', held) := holdOperand scope (owner :: owners) held a
            (done ++ [a'], held))
          h' fun st a ha h'' => by
            obtain ⟨done, held⟩ := st
            exact holdOperand_reads (scope := scope) (ended := owner :: owners) h''
              (all e he a (List.mem_of_mem_drop ha))

/-- A statement that moves a part has an operand that does. -/
theorem partMove_moves {s : Tree} {m : PartMove} (e : partMove? scope s = some m) :
    ∃ e ∈ rowExprs s, ∃ a ∈ operandsOf e, (movedPart? a).isSome = true := by
  cases h : endedOwners scope s with
  | nil =>
    unfold partMove? at e
    rw [h] at e
    cases e
  | cons r l =>
    have mem : r ∈ endedOwners scope s := by
      rw [h]
      exact List.mem_cons_self
    unfold endedOwners at mem
    obtain ⟨x, hx, _⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 mem)
    obtain ⟨a, ha, moved⟩ := List.mem_filterMap.1 hx
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.1 (List.mem_of_mem_drop ha)
    exact ⟨e, he, a, ha, by rw [moved]; rfl⟩

/-- The statement that moves a part is all of it before a guard. -/
theorem partMove_whole {s0 : Tree} (R : Root s0.stmt) {m : PartMove} (e : partMove? scope s0.stmt = some m) :
    beforeGuard s0 = s0.stmt := by
  obtain ⟨e, he, _⟩ := partMove_moves e
  refine Listed.no_guard (fun is => ?_) (no_when R.derived fun mem => ?_)
  · unfold rowExprs at he
    rw [is] at he
    cases he
  · simp only [guardNames, List.mem_cons, List.not_mem_nil, or_false] at mem
    unfold rowExprs at he
    rcases mem with is | is | is <;> (rw [is] at he; cases he)

variable {f : SourceFn} {pos : SPos} {prm : RowParams} {src : Source}

/-- Each value a part move at a position holds is of an atom the reading types
there. -/
theorem held_reads (body : ∀ s ∈ f.body, Each Derived s) {s0 : Tree} (hs : stmtAt f.body pos = some s0)
    {phase : Nat} {m : PartMove} (hm : m ∈ heldMoves prm src f pos phase) : HeldReads (beforeGuard s0) m.held := by
  have R : Root s0.stmt := root_of (down_stmt (each_down Derived) (down_stmtAt (each_down Derived) body hs))
  unfold heldMoves at hm
  rw [hs] at hm
  dsimp only at hm
  split at hm
  · next es i _ stage =>
    obtain ⟨e, he, moves⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hm)
    unfold listStage? at stage
    split at stage
    · next is =>
      have is := eq_of_beq is
      have list : es = s0.stmt.kids.filter (·.prod == "expr") := by
        dsimp only at stage
        repeat' split at stage
        all_goals first
          | (cases stage
             rfl)
          | cases stage
      have mem := List.mem_of_getElem? he
      rw [list] at mem
      obtain ⟨hk, expr⟩ := List.mem_filter.1 mem
      have own := (Own.self (t := s0.stmt) (by rw [is]; decide)).kid R hk (by rw [eq_of_beq expr]; decide)
      rw [Listed.no_guard (by rw [is]; decide) (no_when R.derived (by rw [is]; decide))]
      refine partMove_reads moves fun e' he' a ha => ?_
      have he' : e' = e := by
        have he' : e' ∈ [e].filter (·.prod == "expr") := he'
        exact List.mem_singleton.1 (List.mem_filter.1 he').1
      subst he'
      obtain ⟨own, atom⟩ := operands_own R (sourced_own R own) a ha
      exact own_operand R own atom
    · cases stage
  · have moves := Option.mem_toList.1 hm
    rw [partMove_whole R moves]
    refine partMove_reads moves fun e he a ha => ?_
    rcases row_sourced R he with S | ⟨w, k, is, own, place, rfl⟩
    · obtain ⟨own, atom⟩ := operands_own R S a ha
      exact own_operand R own atom
    · have only : operandsOf (.node "expr" [.node "atom" [.leaf w, k]]) = [.node "atom" [.leaf w, k]] := by
        unfold operandsOf
        rfl
      obtain ⟨e', he', a', ha', moved⟩ := partMove_moves moves
      cases let_one is he he'
      rw [only] at ha ha'
      cases List.mem_singleton.1 ha
      cases List.mem_singleton.1 ha'
      exact taken_operand own place moved

/-! ## What the source says of them -/

variable {σ : StateSetting} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}

/-- The acts read each part a part move takes as a place, and none is a
measure. -/
def MovesParts (σ : StateSetting) (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (m : PartMove) : Prop :=
  ∀ x ∈ m.held, (movedPart? x.2).isSome = true → ∀ p ∈ (heldAtom x.2).kids, p.prod = "place" →
    measured? prm src p = none ∧ ∃ (rd : ActReads σ) (name : String) (fuel : Nat) (r : List (Act σ) × PlaceAt),
      (∀ y, rd.names.lookup y = (scopeAt f pos).lookup y) ∧ placeActs rd name fuel p = some r

theorem place_word : ("place" : String) ≠ "borrow_expr" := by decide

/-- The acts of an atom that reads a place other than a measure read the
place. -/
theorem atom_place_acts {rd : ActReads σ} {name : String} {fuel : Nat} {a : Tree} {l : List Tree}
    (hk : a.kids = [.node "place" l]) (none_ : rd.measure (.node "place" l) = none) {r : List (Act σ) × String}
    (h : atomActs rd name fuel a = some r) : ∃ fuel' r', placeActs rd name fuel' (.node "place" l) = some r' := by
  cases fuel with
  | zero =>
    unfold atomActs at h
    cases h
  | succ fuel =>
    unfold atomActs at h
    split at h
    · next hk' =>
      have e := hk.symm.trans hk'
      cases e
    · next hk' =>
      have e : (Tree.node "place" l) = .node "borrow_expr" _ := (List.cons.inj (hk.symm.trans hk')).1
      exact absurd (congrArg Tree.prod e) place_word
    · cases h
    · next hk' =>
      have e := hk.symm.trans hk'
      cases e
    · next hk' =>
      have e := (List.cons.inj (hk.symm.trans hk')).1
      subst e
      rw [none_] at h
      obtain ⟨r', hp, _⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨fuel, r', hp⟩
    · cases h

/-- The part a moved part's atom takes. -/
theorem moved_kids {a : Tree} (h : (movedPart? a).isSome = true) :
    ∃ q x steps, (heldAtom a).kids = [.node q (.node "pbase" [.leaf x] :: steps)] := by
  obtain ⟨w, q, x, steps, hk⟩ := moved_shape h
  refine ⟨q, x, steps, ?_⟩
  unfold heldAtom
  rw [h, ite_eq_left rfl]
  show a.kids.drop 1 = _
  rw [hk] <;> rfl

/-- The first row has acts only of such a move. -/
theorem acts_parts {rd : ActReads σ} {fuel : Nat} {m : PartMove} {nm : String → String} {acts : List (Act σ)}
    (measure : rd.measure = measured? prm src) (names : ∀ y, rd.names.lookup y = (scopeAt f pos).lookup y)
    (h : partMoveActs rd fuel pos m nm = some acts) : MovesParts σ prm src f pos m := by
  rintro ⟨x, a⟩ hx moved p hp is
  dsimp only at moved hp
  unfold partMoveActs at h
  obtain ⟨holds, h, _⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy⟩ := mapM_each _ h (x, a) hx
  dsimp only at hy
  obtain ⟨no, hy⟩ := guarded hy
  obtain ⟨r, hy, _⟩ := Option.bind_eq_some_iff.1 hy
  have held : (if (movedPart? a).isSome = true then Tree.node a.prod (a.kids.drop 1) else a) = heldAtom a := rfl
  rw [held] at no hy
  rw [moved, Bool.true_and, Bool.not_eq_true'] at no
  have none_ : rd.measure p = none := by
    have no := List.any_eq_false.1 no p hp
    cases e : rd.measure p with
    | none => rfl
    | some _ =>
      rw [e] at no
      exact absurd rfl no
  obtain ⟨q, z, steps, kids⟩ := moved_kids moved
  rw [kids] at hp
  have e := List.mem_singleton.1 hp
  subst e
  have is : q = "place" := is
  subst is
  obtain ⟨fuel', r', hr⟩ := atom_place_acts kids none_ hy
  exact ⟨by rw [← measure]; exact none_, rd, _, fuel', r', names, hr⟩

/-- The source gives a place the acts read a type its form fixes, though its
path may reach none. -/
theorem acts_selected_base {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {r : List (Act σ) × PlaceAt}
    (names : ∀ x steps, p.kids = .node "pbase" [.leaf x] :: steps →
      rd.names.lookup x.text = (scopeAt f pos).lookup x.text) (fit : Each Fit p)
    (h : placeActs rd name fuel p = some r) : ∃ ty, selectedTy sp rootTy pageTy f pos p = some ty := by
  have below : ∀ {x : Tok} {steps : List Tree} {b : String} {held : Bool} {path : SPath},
      p.kids = .node "pbase" [.leaf x] :: steps → (scopeAt f pos).lookup x.text = some b → Below steps held path →
      ∃ ty, selectedTy sp rootTy pageTy f pos p = some ty := fun hk hb reach => by
    unfold selectedTy
    rw [parts_below hk hb reach]
    exact ⟨_, rfl⟩
  cases fuel with
  | zero =>
    unfold placeActs at h
    cases h
  | succ fuel =>
    unfold placeActs at h
    split at h
    · next x steps hk =>
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
      rw [names x steps hk] at hb
      dsimp only at h
      split at h
      · next s rest hd =>
        obtain ⟨rb, forms, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, hrun, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨_, path'⟩, hsteps, _⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨cut, ranged⟩ := cut_first _ _ hd
        have no : ∀ a ∈ steps.takeWhile fun s => !hasNode s.kids "range_tail", hasNode a.kids "range_tail" = false :=
          fun a ha => by simpa using before_first a ha
        have shape : Tree.node p.prod (p.kids.take ((steps.takeWhile fun s =>
            !hasNode s.kids "range_tail").length + 1) ++ [s]) =
            .node p.prod (.node "pbase" [.leaf x] :: ((steps.takeWhile fun s => !hasNode s.kids "range_tail") ++ [s])) := by
          have own : steps.take (steps.takeWhile fun s => !hasNode s.kids "range_tail").length =
              steps.takeWhile fun s => !hasNode s.kids "range_tail" :=
            (congrArg (List.take (steps.takeWhile fun s => !hasNode s.kids "range_tail").length) cut).trans
              (take_own _ _)
          rw [hk, List.take_succ_cons, own] <;> rfl
        rw [shape] at forms hrun
        have base : rb.base =
            .node p.prod (.node "pbase" [.leaf x] :: steps.takeWhile fun s => !hasNode s.kids "range_tail") := by
          rw [run_base forms]
          show Tree.node p.prod ((Tree.node "pbase" [.leaf x] :: (steps.takeWhile fun s =>
            !hasNode s.kids "range_tail")) ++ [s]).dropLast = _
          rw [List.dropLast_concat]
        obtain ⟨held, above, reach⟩ := run_below hrun base no
        have fs : Fit s := (fit.kid (k := s) (by
          rw [hk]
          refine List.mem_cons_of_mem _ ?_
          rw [cut]
          exact List.mem_append_right _ List.mem_cons_self)).self
        exact ⟨_, selected_after fs (hk.trans (congrArg (Tree.node "pbase" [.leaf x] :: ·) cut)) hb no
          (by simpa using ranged) reach forms (steps_as _ _ _ _ _ hsteps)⟩
      · cases steps with
        | nil => exact below (held := false) (path := []) hk hb ⟨rfl, trivial⟩
        | cons s rest =>
          dsimp only at h
          split at h
          · next hs =>
            obtain ⟨⟨_, path⟩, hsteps, _⟩ := Option.map_eq_some_iff.1 h
            refine below (held := true) (path := path) hk hb ⟨?_, steps_as _ _ _ _ _ hsteps⟩
            show (isReferentStep s || false) = true
            rw [hs]
            rfl
          · next hs =>
            obtain ⟨⟨_, path⟩, hsteps, _⟩ := Option.map_eq_some_iff.1 h
            refine below (held := false) (path := path) hk hb ⟨?_, steps_as _ _ _ _ _ hsteps⟩
            show (isReferentStep s || false) = false
            rw [Bool.eq_false_iff.2 hs]
            rfl
    · cases h

theorem acts_selected {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {r : List (Act σ) × PlaceAt}
    (names : ∀ y, rd.names.lookup y = (scopeAt f pos).lookup y) (fit : Each Fit p)
    (h : placeActs rd name fuel p = some r) : ∃ ty, selectedTy sp rootTy pageTy f pos p = some ty :=
  acts_selected_base (fun x _ _ => names x.text) fit h

/-- What the source says of a part move's held values, where the first row has
acts for them. -/
theorem held_read (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (map : MapRead prm sp src f rootTy pageTy)
    (here : pos ∈ fnPositions f) {phase : Nat} {m : PartMove} (hm : m ∈ heldMoves prm src f pos phase)
    (parts : MovesParts σ prm src f pos m) : HeldRead prm sp src f pos m := by
  obtain ⟨s0, hs⟩ : ∃ s0, stmtAt f.body pos = some s0 := by
    cases h : stmtAt f.body pos with
    | some s0 => exact ⟨s0, rfl⟩
    | none =>
      unfold heldMoves at hm
      rw [h] at hm
      cases hm
  have all := held_reads (body_derived reads hf) hs hm
  have typed : ∀ x ∈ m.held, (pos, atomExpr (heldAtom x.2)) ∈ typedExprs f := fun x hx =>
    Listed.typed_at here hs (all x hx).2.2.1
  refine ⟨fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩, typed, fun x a held mem => ?_⟩
  have hx : (x, a) ∈ m.held := StateProof.mem_of_lookup _ held
  have is : heldAtom a = if (movedPart? a).isSome then Tree.node a.prod (a.kids.drop 1) else a := rfl
  cases moved : (movedPart? a).isSome with
  | false =>
    rw [is, moved, ite_eq_right (by decide)]
  | true =>
    obtain ⟨ks, atom⟩ := (all (x, a) hx).2.1
    have atom : a = .node "atom" ks := atom
    subst atom
    obtain ⟨w, q, y, steps, hk⟩ := moved_shape moved
    have hk : ks = [.leaf w, .node q (.node "pbase" [.leaf y] :: steps)] := hk
    subst hk
    have shape : heldAtom (.node "atom" [.leaf w, .node q (.node "pbase" [.leaf y] :: steps)]) =
        .node "atom" [.node q (.node "pbase" [.leaf y] :: steps)] := by
      rw [is, moved, ite_eq_left rfl] <;> rfl
    have there := typed _ hx
    dsimp only at there
    rw [shape] at there ⊢
    have fit : Each Fit (.node q (.node "pbase" [.leaf y] :: steps)) :=
      ((typed_fit reads hf _ there).kid (k := .node "atom" [.node q (.node "pbase" [.leaf y] :: steps)])
        List.mem_cons_self).kid List.mem_cons_self
    have is : q = "place" := fit.self.2.1 rfl
    subst is
    obtain ⟨none_, rd, _, _, _, names, acts⟩ := parts _ hx moved (.node "place" (.node "pbase" [.leaf y] :: steps)) (by
      show _ ∈ (heldAtom _).kids
      rw [shape]
      exact List.mem_cons_self) rfl
    -- The move and the place have the type the place's path reaches.
    have moves := fixed_move (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) pos w
      (.node "place" (.node "pbase" [.leaf y] :: steps))
    have place := fixed_place (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) pos
      "place" (.node "pbase" [.leaf y] :: steps)
    rw [none_, ite_eq_right (by decide)] at place
    obtain ⟨ty, sel⟩ := acts_selected (sp := sp) (rootTy := rootTy) (pageTy := pageTy) names fit acts
    obtain ⟨ty', same⟩ : ∃ X, sourcePlaceTy prm sp src rootTy pageTy f pos
        (.node "place" (.node "pbase" [.leaf y] :: steps)) = some X := by
      cases chosen : entriesBorrow? (prm.key src) (.node "place" (.node "pbase" [.leaf y] :: steps)) with
      | none => exact ⟨ty, (sourcePlaceTy_plain chosen).trans sel⟩
      | some _ => exact ⟨_, sourcePlaceTy_entries chosen⟩
    rw [same] at moves place
    obtain ⟨_, e1, h1⟩ := map.expr mem moves
    obtain ⟨_, e2, h2⟩ := map.expr (e := placeExpr (.node "place" (.node "pbase" [.leaf y] :: steps))) there place
    rw [e1] at e2
    cases e2
    exact h1.trans h2.symm

end Kernel.DescribeProof.RootTypes
