module

public import Whitefoot.DescribeProof.Expressions.Listed
public import Whitefoot.StateReading
public import Whitefoot.StatementNodes
public import Whitefoot.ReadTreesProof

/-!
# The trees a function types (#2031)

Each declaration is readable (`StateReading.derived`). So a word of the source does not start with `#`, as the names of held values
do, and a range step writes its bracket, then an atom (`Fit`). Both hold at
every node of each expression a function types (`typed_fit`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (Desc kid_ref production_mem mem_bracedBlocks)

/-- A property holds at each node of a tree. -/
def Each (P : Tree → Prop) (t : Tree) : Prop := ∀ u, Desc u t → P u

theorem Each.self {P : Tree → Prop} {t : Tree} (h : Each P t) : P t := h t (.refl t)

theorem Each.below {P : Tree → Prop} {t u : Tree} (h : Each P t) (d : Desc u t) : Each P u := fun v hv => h v (hv.trans d)

theorem Each.kid {P : Tree → Prop} {t k : Tree} (h : Each P t) (hk : k ∈ t.kids) : Each P k := by
  cases t with
  | leaf _ => cases hk
  | node p ks => exact h.below (.kid hk (.refl k))

theorem Each.node {P : Tree → Prop} {p : String} {ks : List Tree} (here : P (.node p ks)) (kids : ∀ k ∈ ks, Each P k) :
    Each P (.node p ks) := fun u d => by
  rcases d.node_inv with rfl | ⟨k, hk, d⟩
  · exact here
  · exact kids k hk u d

theorem Each.leaf {P : Tree → Prop} {t : Tok} (here : P (.leaf t)) : Each P (.leaf t) := fun u d => by
  rw [d.leaf_inv]
  exact here

/-- What the lexer and the grammar give a node: a word does not start with
`#`, a node with a range tail is a place's step, which writes a bracket and an
atom before it, only a place has a base, and what follows it there are steps. -/
def Fit : Tree → Prop
  | .leaf t => t.text.toList.head? ≠ some '#'
  | .node p ks => (hasNode ks "range_tail" = true →
      p = "psuffix" ∧ ∃ o a more, ks = .leaf o :: .node "atom" a :: more ∧ o.text = "[") ∧ (hasNode ks "pbase" = true → p = "place") ∧
        (p = "place" → ∀ k ∈ ks.drop 1, k.prod = "psuffix")

/-! ## Words -/

theorem no_form (pos : Nat) (bs : Bytes) {c : Char} (reserved : c = '#' ∨ c = '$') :
    ∃ r s e w, formAt pos (c.toNat :: bs) = .defect r s e w := by
  have two : asciiText (c.toNat :: bs.take 1) ∉ compoundPunct := fun mem => by
    have heads : ∀ s ∈ compoundPunct, s.toList.head? ≠ some c := by
      rcases reserved with rfl | rfl <;> decide +kernel
    refine heads _ mem ?_
    rcases reserved with rfl | rfl <;> cases bs <;> simp [asciiText]
  have one : asciiText [c.toNat] ∉ singlePunct := by rcases reserved with rfl | rfl <;> decide +kernel
  rcases reserved with rfl | rfl
  · change asciiText (35 :: bs.take 1) ∉ compoundPunct at two
    change asciiText [35] ∉ singlePunct at one
    change ∃ r s e w, formAt pos (35 :: bs) = .defect r s e w
    unfold formAt
    simp [utf8Length, isControl, isLowerByte, isUpperByte, isDigitByte, two, one]
  · change asciiText (36 :: bs.take 1) ∉ compoundPunct at two
    change asciiText [36] ∉ singlePunct at one
    change ∃ r s e w, formAt pos (36 :: bs) = .defect r s e w
    unfold formAt
    simp [utf8Length, isControl, isLowerByte, isUpperByte, isDigitByte, two, one]

theorem shaped_reserved {t : Tok} (h : t.shaped = true) {c : Char} (reserved : c = '#' ∨ c = '$') :
    t.text.toList.head? ≠ some c := fun head => by
  cases hl : t.text.toList with
  | nil => rw [hl] at head; cases head
  | cons d cs =>
    rw [hl] at head
    have eq : d = c := Option.some.inj head
    subst d
    have bytes : bytesOf t.text = c.toNat :: cs.map Char.toNat := by
      unfold bytesOf
      rw [hl]
      rfl
    obtain ⟨r, s, e, w, no⟩ := no_form 0 (cs.map Char.toNat) reserved
    unfold Tok.shaped formSegment at h
    rw [bytes] at h
    simp only [formTokens, no] at h
    cases h

theorem shaped_head {t : Tok} (h : t.shaped = true) : t.text.toList.head? ≠ some '#' :=
  shaped_reserved h (.inl rfl)

/-- A readable token cannot start with the reserved hash. -/
theorem readable_head {t : Tok} (h : t.readable = true) : t.text.toList.head? ≠ some '#' := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact shaped_head h
  · rw [ReadTrees.given_head h]
    decide

/-! ## Derivations -/

theorem range_production : ∀ p ∈ grammar, "range_tail" ∈ DeliveryProof.refsE p.rhs → p.name = "psuffix" := by
  decide +kernel

theorem base_production : ∀ p ∈ grammar, "pbase" ∈ DeliveryProof.refsE p.rhs → p.name = "place" := by
  decide +kernel

theorem suffix_shape {p : Production} (h : production? "psuffix" = some p) {ks : List Tree} (shape : Shapes p.rhs ks)
    (range : hasNode ks "range_tail" = true) : ∃ o a more, ks = .leaf o :: .node "atom" a :: more ∧ o.text = "[" := by
  have rhs : p.rhs = .alt [.seq [.k ".", .term .ident], .seq [.k ".", .term .typeid, .k ".", .term .ident],
      .seq [.k "[", .r "atom", .opt (.r "range_tail"), .k "]"], .k "^"] :=
    DeliveryProof.rhs_of (n := "psuffix") (by decide +kernel) h
  rw [rhs] at shape
  have leaf : ∀ {x : Terminal} {l : List Tree}, Shapes (.term x) l → ∃ t, l = [.leaf t] ∧ satisfies t x = true :=
    fun h => by cases h with | term s => exact ⟨_, rfl, s⟩
  have cons : ∀ {x : Ebnf} {xs : List Ebnf} {l : List Tree}, Shapes (.seq (x :: xs)) l →
      ∃ a b, l = a ++ b ∧ Shapes x a ∧ Shapes (.seq xs) b :=
    fun h => by cases h with | seqCons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  have nil : ∀ {l : List Tree}, Shapes (.seq []) l → l = [] := fun h => by cases h; rfl
  cases shape with
  | alt mem shape =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, rfl, h1, t1⟩ := cons shape
      obtain ⟨_, _, rfl, h2, t2⟩ := cons t1
      cases nil t2
      obtain ⟨_, rfl, _⟩ := leaf h1
      obtain ⟨_, rfl, _⟩ := leaf h2
      simp [hasNode, Tree.prod] at range
    · obtain ⟨_, _, rfl, h1, t1⟩ := cons shape
      obtain ⟨_, _, rfl, h2, t2⟩ := cons t1
      obtain ⟨_, _, rfl, h3, t3⟩ := cons t2
      obtain ⟨_, _, rfl, h4, t4⟩ := cons t3
      cases nil t4
      obtain ⟨_, rfl, _⟩ := leaf h1
      obtain ⟨_, rfl, _⟩ := leaf h2
      obtain ⟨_, rfl, _⟩ := leaf h3
      obtain ⟨_, rfl, _⟩ := leaf h4
      simp [hasNode, Tree.prod] at range
    · obtain ⟨_, _, rfl, h1, h⟩ := cons shape
      obtain ⟨_, _, rfl, h2, h⟩ := cons h
      obtain ⟨o, rfl, ho⟩ := leaf h1
      cases h2 with
      | ref _ _ => exact ⟨o, _, _, rfl, eq_of_beq ho⟩
    · obtain ⟨_, rfl, _⟩ := leaf shape
      simp [hasNode, Tree.prod] at range

theorem star_prod {x : Ebnf} {ks : List Tree} (shape : Shapes x ks) : ∀ {q : String}, x = .star (.r q) →
    ∀ k ∈ ks, k.prod = q := by
  induction shape with
  | starNil => intro _ _ k hk; cases hk
  | starCons one _ _ more =>
    intro q e k hk
    cases e
    rcases List.mem_append.1 hk with hk | hk
    · cases one with
      | ref _ _ =>
        cases List.mem_singleton.1 hk
        rfl
    · exact more rfl k hk
  | _ => intro _ e; cases e

theorem place_steps {p : Production} (h : production? "place" = some p) {ks : List Tree} (shape : Shapes p.rhs ks) :
    ∀ k ∈ ks.drop 1, k.prod = "psuffix" := by
  have rhs : p.rhs = .seq [.r "pbase", .star (.r "psuffix")] :=
    DeliveryProof.rhs_of (n := "place") (by decide +kernel) h
  rw [rhs] at shape
  cases shape with
  | seqCons one more =>
    cases one with
    | ref _ _ =>
      cases more with
      | seqCons steps none_ =>
        cases none_
        intro k hk
        rw [List.append_nil] at hk
        exact star_prod steps rfl k hk

/-- A tree is one the grammar derives: a readable word, or a node over the
children its production writes. -/
def Derived : Tree → Prop
  | .leaf t => t.readable = true
  | .node p ks => ∃ pr, production? p = some pr ∧ Shapes pr.rhs ks

/-- Each node of a derivation over readable tokens is one the grammar derives. -/
theorem shapes_derived {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    (∀ t ∈ Tree.tokensList ns, t.readable = true) → ∀ n ∈ ns, Each Derived n := by
  have left : ∀ {a b : List Tree} {t : Tok}, t ∈ Tree.tokensList a → t ∈ Tree.tokensList (a ++ b) := fun h => by
    rw [Tree.tokensList_append]
    exact List.mem_append_left _ h
  have right : ∀ {a b : List Tree} {t : Tok}, t ∈ Tree.tokensList b → t ∈ Tree.tokensList (a ++ b) := fun h => by
    rw [Tree.tokensList_append]
    exact List.mem_append_right _ h
  have both : ∀ {a b : List Tree}, ((∀ t ∈ Tree.tokensList a, t.readable = true) → ∀ n ∈ a, Each Derived n) →
      ((∀ t ∈ Tree.tokensList b, t.readable = true) → ∀ n ∈ b, Each Derived n) →
      (∀ t ∈ Tree.tokensList (a ++ b), t.readable = true) → ∀ n ∈ a ++ b, Each Derived n := fun iha ihb ht n hn => by
    rcases List.mem_append.1 hn with hn | hn
    · exact iha (fun t h => ht t (left h)) n hn
    · exact ihb (fun t h => ht t (right h)) n hn
  induction h with
  | term _ =>
    intro ht n hn
    cases List.mem_singleton.1 hn
    refine .leaf (ht _ ?_)
    simp [Tree.tokensList, Tree.tokens]
  | @ref name p kids hp hs ih =>
    intro ht n hn
    cases List.mem_singleton.1 hn
    have htk : ∀ t ∈ Tree.tokensList kids, t.readable = true := fun t h1 =>
      ht t (by rw [show Tree.tokensList [Tree.node name kids] = Tree.tokensList kids ++ [] from rfl]; simp [h1])
    exact .node ⟨p, hp, hs⟩ (ih htk)
  | seqNil => intro _ n hn; cases hn
  | seqCons _ _ iha ihb => exact both iha ihb
  | alt _ _ ih => exact ih
  | optNone => intro _ n hn; cases hn
  | optSome _ ih => exact ih
  | starNil => intro _ n hn; cases hn
  | starCons _ _ iha ihb => exact both iha ihb
  | plus _ _ iha ihb => exact both iha ihb

theorem named_kid {ks : List Tree} {q : String} (h : hasNode ks q = true) (some_ : q ≠ "") :
    ∃ l, Tree.node q l ∈ ks := by
  obtain ⟨r, hr, e⟩ := List.any_eq_true.1 h
  cases r with
  | leaf t => exact absurd (eq_of_beq e).symm some_
  | node p l => cases (eq_of_beq e : p = q); exact ⟨l, hr⟩

theorem Derived.fit {t : Tree} (h : Derived t) : Fit t := by
  cases t with
  | leaf t => exact readable_head h
  | node p ks =>
    obtain ⟨pr, hp, hs⟩ := h
    have hm := production_mem hp
    refine ⟨fun range => ?_, fun base => ?_, fun is => ?_⟩
    · obtain ⟨l, hr⟩ := named_kid range (by decide)
      have named := range_production pr hm.1 (kid_ref hs hr)
      rw [hm.2] at named
      cases named
      exact ⟨rfl, suffix_shape hp hs range⟩
    · obtain ⟨l, hr⟩ := named_kid base (by decide)
      have named := base_production pr hm.1 (kid_ref hs hr)
      rwa [hm.2] at named
    · subst is
      exact place_steps hp hs

theorem Each.imp {P Q : Tree → Prop} {t : Tree} (h : Each P t) (to : ∀ u, P u → Q u) : Each Q t := fun u d => to u (h u d)

/-- A child of a derived node is bounded by its tokens. -/
theorem Derived.bounded {p : String} {ks : List Tree} (h : Derived (.node p ks)) : ∀ k ∈ ks, DeliveryProof.Bnd k := by
  obtain ⟨pr, hp, hs⟩ := h
  have hm := production_mem hp
  exact DeliveryProof.shapes_bnd hs fun q hq => DeliveryProof.grammar_refs_nonnull pr hm.1 q hq

theorem found_prod {ks : List Tree} {q : String} {k : Tree} (h : ks.find? (·.prod == q) = some k) : k.prod = q :=
  eq_of_beq (by have is := List.find?_some h; exact is)

theorem node_of {x : Tree} {q : String} (is : x.prod = q) (some_ : q ≠ "") : ∃ ks, x = .node q ks := by
  cases x with
  | leaf _ => exact absurd is.symm some_
  | node p ks =>
    have is : p = q := is
    rw [is]
    exact ⟨ks, rfl⟩

/-! ## How many nodes of a kind a production writes -/

mutual
/-- The most nodes named in `S` that a right-hand side writes, two standing
for more than one. -/
def mostE (S : List String) : Ebnf → Nat
  | .term _ => 0
  | .ref q => if S.contains q then 1 else 0
  | .seq xs => sumL S xs
  | .alt xs => maxL S xs
  | .opt x => mostE S x
  | .star x => if mostE S x = 0 then 0 else 2
  | .plus x => if mostE S x = 0 then 0 else 2

/-- The most that a sequence writes. -/
def sumL (S : List String) : List Ebnf → Nat
  | [] => 0
  | x :: xs => mostE S x + sumL S xs

/-- The most that one of the alternatives writes. -/
def maxL (S : List String) : List Ebnf → Nat
  | [] => 0
  | x :: xs => max (mostE S x) (maxL S xs)
end

theorem maxL_mem {S : List String} {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → mostE S x ≤ maxL S xs
  | [], hx => by cases hx
  | y :: ys, hx => by
    rw [show maxL S (y :: ys) = max (mostE S y) (maxL S ys) from rfl]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxL_mem hx) (Nat.le_max_right _ _)

/-- The nodes of a list named in `S`. -/
def among (S : List String) (ns : List Tree) : List Tree := ns.filter fun n => S.contains n.prod

theorem among_append (S : List String) (a b : List Tree) :
    (among S (a ++ b)).length = (among S a).length + (among S b).length := by
  unfold among
  rw [List.filter_append, List.length_append]

theorem among_leaf {S : List String} (word : S.contains "" = false) (t : Tok) : among S [Tree.leaf t] = [] := by
  unfold among
  refine List.filter_eq_nil_iff.2 fun n hn => ?_
  cases List.mem_singleton.1 hn
  show ¬S.contains "" = true
  rw [word]
  decide

theorem among_node (S : List String) (q : String) (kids : List Tree) :
    (among S [Tree.node q kids]).length ≤ if S.contains q then 1 else 0 := by
  unfold among
  cases hq : S.contains q with
  | true => exact List.length_filter_le _ _
  | false =>
    have none_ : [Tree.node q kids].filter (fun n => S.contains n.prod) = [] :=
      List.filter_eq_nil_iff.2 fun n hn => by
        cases List.mem_singleton.1 hn
        show ¬S.contains q = true
        rw [hq]
        decide
    rw [none_]
    exact Nat.zero_le _

theorem most_star {S : List String} {y : Ebnf} {a b : List Tree}
    (iha : mostE S y ≤ 1 → (among S a).length ≤ mostE S y)
    (ihb : mostE S (.star y) ≤ 1 → (among S b).length ≤ mostE S (.star y)) (le : mostE S (.star y) ≤ 1) :
    (among S (a ++ b)).length ≤ mostE S (.star y) := by
  have is : mostE S (.star y) = if mostE S y = 0 then 0 else 2 := rfl
  by_cases zero : mostE S y = 0
  · have h1 := iha (by omega)
    have h2 := ihb le
    rw [among_append]
    omega
  · rw [is, ite_eq_right zero] at le
    omega

theorem shapes_most {S : List String} (word : S.contains "" = false) {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    mostE S x ≤ 1 → (among S ns).length ≤ mostE S x := by
  induction h with
  | term _ => exact fun _ => by rw [among_leaf word]; exact Nat.zero_le _
  | ref _ _ _ => exact fun _ => among_node S _ _
  | seqNil => exact fun _ => Nat.zero_le _
  | @seqCons y ys a b _ _ iha ihb =>
    intro le
    rw [show mostE S (.seq (y :: ys)) = mostE S y + mostE S (.seq ys) from rfl] at le ⊢
    rw [among_append]
    have h1 := iha (by omega)
    have h2 := ihb (by omega)
    omega
  | alt hx _ ih =>
    intro le
    have up := maxL_mem (S := S) hx
    exact Nat.le_trans (ih (Nat.le_trans up le)) up
  | optNone => exact fun _ => Nat.zero_le _
  | optSome _ ih => exact ih
  | starNil => exact fun _ => Nat.zero_le _
  | starCons _ _ iha ihb => exact fun le => most_star iha ihb le
  | plus _ _ iha ihb => exact fun le => most_star iha ihb le

/-- A production that writes at most one node named in `S` has at most one. -/
theorem few_kids {S : List String} (word : S.contains "" = false) {p : String}
    (few : (grammar.all fun pr => pr.name != p || decide (mostE S pr.rhs ≤ 1)) = true) {ks : List Tree}
    (d : Derived (.node p ks)) : (among S ks).length ≤ 1 := by
  obtain ⟨pr, hp, shape⟩ := d
  have hm := production_mem hp
  have few := List.all_eq_true.1 few pr hm.1
  rw [hm.2] at few
  have few : mostE S pr.rhs ≤ 1 := by simpa using few
  exact Nat.le_trans (shapes_most word shape few) few

/-- Two nodes named in `S` of a list that has at most one are one. -/
theorem one_among {S : List String} {ks : List Tree} (le : (among S ks).length ≤ 1) {k k' : Tree} (hk : k ∈ ks)
    (hk' : k' ∈ ks) (is : S.contains k.prod = true) (is' : S.contains k'.prod = true) : k = k' := by
  have h : k ∈ among S ks := List.mem_filter.2 ⟨hk, is⟩
  have h' : k' ∈ among S ks := List.mem_filter.2 ⟨hk', is'⟩
  match among S ks, le, h, h' with
  | [], _, h, _ => cases h
  | [x], _, h, h' => rw [List.mem_singleton.1 h, List.mem_singleton.1 h']
  | _ :: _ :: _, le, _, _ => simp at le

/-- Two nodes of a list named in `S` are one, where a production writes at most
one. -/
theorem one_kid {S : List String} (word : S.contains "" = false) {p : String}
    (few : (grammar.all fun pr => pr.name != p || decide (mostE S pr.rhs ≤ 1)) = true) {ks : List Tree}
    (d : Derived (.node p ks)) {k k' : Tree} (hk : k ∈ ks) (hk' : k' ∈ ks) (is : S.contains k.prod = true)
    (is' : S.contains k'.prod = true) : k = k' :=
  one_among (few_kids word few d) hk hk' is is'

/-- The nodes named in `S` are counted by the productions of the list alone. -/
theorem among_prods (S : List String) (ns : List Tree) :
    (among S ns).length = ((ns.map Tree.prod).filter S.contains).length := by
  rw [List.filter_map, List.length_map]
  rfl

/-- The kids of a `let` whose expression `rowExprs` reads. -/
def letParts : List String := ["call", "ordinary_let_rhs", "propagate_let_rhs", "value_match", "value_if", "place"]

theorem let_parts : (grammar.all fun pr => pr.name != "let_stmt" || decide (mostE letParts pr.rhs ≤ 1)) = true := by
  decide +kernel

/-! ## The nodes of a statement -/

export StatementNodes (Down down_stmt down_blocks down_stmtAt)

theorem each_down (P : Tree → Prop) : Down (Each P) := fun _ _ h hk => h.kid hk

/-- An own node of a tree is one of its nodes. -/
theorem own_desc {ex : Bool} : ∀ {n : Nat} {s x : Tree}, x ∈ ownNodes ex n s → Desc x s
  | 0, _, _, h => by simp [ownNodes] at h
  | _ + 1, .leaf t, x, h => by
    simp only [ownNodes, List.mem_singleton] at h
    subst h
    exact .refl _
  | n + 1, .node p kids, x, h => by
    rw [ownNodes] at h
    dsimp only at h
    split at h
    · cases h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .refl _
      · obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
        split at h
        · cases h
        · exact .kid hk (own_desc h)

/-! ## The trees typed -/

/-- A node with the first of another's children is as fit. -/
theorem Fit.prefix {p : String} {ks more : List Tree} (h : Fit (.node p (ks ++ more))) : Fit (.node p ks) := by
  have wider : ∀ {q}, hasNode ks q = true → hasNode (ks ++ more) q = true := fun h => by
    unfold hasNode at h ⊢
    rw [List.any_append, h]
    rfl
  refine ⟨fun range => ?_, fun base => h.2.1 (wider base), fun is k hk => h.2.2 is k ?_⟩
  rotate_left
  · cases ks with
    | nil => cases hk
    | cons _ _ => exact List.mem_append_left _ hk
  obtain ⟨is, o, a, l, e, ho⟩ := h.1 (wider range)
  cases ks with
  | nil => cases range
  | cons x ks =>
    cases ks with
    | nil =>
      cases e
      simp [hasNode, Tree.prod] at range
    | cons y ks =>
      cases e
      exact ⟨is, o, a, ks, rfl, ho⟩

theorem each_prefix {p : String} {ks more : List Tree} (h : Each Fit (.node p (ks ++ more))) : Each Fit (.node p ks) :=
  .node h.self.prefix fun _ hk => h.kid (List.mem_append_left _ hk)

theorem fit_nil (p : String) : Each Fit (.node p []) :=
  .node ⟨fun range => (by cases range), fun base => (by cases base), fun _ _ hk => (by cases hk)⟩ fun _ hk => by cases hk

theorem fit_take {p : Tree} (n : Nat) (h : Each Fit p) : Each Fit (.node p.prod (p.kids.take n)) := by
  cases p with
  | leaf t =>
    have e : (Tree.leaf t).kids.take n = [] := List.take_nil
    rw [e]
    exact fit_nil _
  | node p ks =>
    have h : Each Fit (.node p (ks.take n ++ ks.drop n)) := by
      rw [List.take_append_drop]
      exact h
    exact each_prefix h

theorem fit_single {p : String} {k : Tree} (h : Each Fit k) (range : k.prod ≠ "range_tail") (base : k.prod ≠ "pbase") :
    Each Fit (.node p [k]) :=
  .node ⟨fun h => absurd (by simpa [hasNode] using h) range, fun h => absurd (by simpa [hasNode] using h) base,
    fun _ _ hk => (by cases hk)⟩
    fun _ hk => by
      cases List.mem_singleton.1 hk
      exact h

theorem fit_borrow {p : Tree} (h : Each Fit p) (range : p.prod ≠ "range_tail") (base : p.prod ≠ "pbase") :
    Each Fit (borrowOf p) := by
  refine fit_single (fit_single (.node ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ fun k hk => ?_) ?_ ?_) ?_ ?_
  · exact absurd (by simpa [hasNode, wordLeaf, Tree.prod] using h) range
  · exact absurd (by simpa [hasNode, wordLeaf, Tree.prod] using h) base
  · exact absurd h (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine .leaf ?_
      show "&".toList.head? ≠ some '#'
      decide
    · exact h
  all_goals simp [Tree.prod]

theorem run_base {p : Tree} {run : RunBorrow} (h : runBorrow? p = some run) :
    run.base = .node p.prod p.kids.dropLast := by
  unfold runBorrow? at h
  obtain ⟨last, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · obtain ⟨tail, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      rfl
    · cases h
  · cases h

/-- A run a place goes on from is its part up to a range step. -/
theorem mem_runsWithin {p w : Tree} : w ∈ runsWithin p ↔ ∃ k, k < p.kids.length ∧
    ((p.kids[k]?).any fun s => hasNode s.kids "range_tail") = true ∧ w = .node p.prod (p.kids.take (k + 1)) := by
  unfold runsWithin
  constructor
  · intro mem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 mem
    obtain ⟨lt, here⟩ := List.mem_filter.1 hk
    exact ⟨k, List.mem_range.1 lt, here, rfl⟩
  · rintro ⟨k, lt, here, rfl⟩
    exact List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 lt, here⟩, rfl⟩

/-- Every range step contributes a borrow, including one whose prefix
already contains other ranges. -/
theorem run_at_step {p step : Tree} {front rest : List Tree} (kids : p.kids = front ++ step :: rest)
    (range : hasNode step.kids "range_tail" = true) :
    Tree.node p.prod (front ++ [step]) ∈ runsWithin p := by
  refine mem_runsWithin.2 ⟨front.length, ?_, ?_, ?_⟩
  · rw [kids, List.length_append, List.length_cons]
    omega
  · rw [kids, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact range
  · rw [kids, List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left] <;> rfl

/-- The run a place's first range step forms is one of them. -/
theorem first_within {p w : Tree} (within : runWithin? p = some w) : w ∈ runsWithin p := by
  unfold runWithin? at within
  obtain ⟨k, found, rfl⟩ := Option.map_eq_some_iff.1 within
  have here := List.find?_some found
  exact mem_runsWithin.2 ⟨k, List.mem_range.1 (List.mem_of_find?_eq_some found), here, rfl⟩

/-- The later run is among the borrows of the original place. Its base
is shorter even if the run ends the place. The suffix is exactly the
part of the place left to walk after the capture. -/
theorem later_within {p first last : Tree} {rest tail : List Tree}
    (prod : first.prod = p.prod) (whole : p.kids = first.kids ++ rest)
    (later : laterRun? first rest = some (last, tail)) :
    last ∈ runsWithin p ∧ p.kids = last.kids ++ tail ∧
      ∀ run, runBorrow? last = some run → run.base.kids.length < p.kids.length := by
  unfold laterRun? at later
  obtain ⟨i, found, later⟩ := Option.bind_eq_some_iff.1 later
  have here := List.find?_some found
  have lt : i < rest.length := List.mem_range.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some found))
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.1 later
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.1 later
  cases later
  refine ⟨mem_runsWithin.2 ⟨first.kids.length + i, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [whole, List.length_append]
    omega
  · rw [whole, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact here
  · rw [whole, Nat.add_assoc, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, prod]
  · change p.kids = (first.kids ++ rest.take (i + 1)) ++ rest.drop (i + 1)
    rw [List.append_assoc, List.take_append_drop, whole]
  · intro run h
    rw [run_base h, whole]
    change (first.kids ++ rest.take (i + 1)).dropLast.length < (first.kids ++ rest).length
    rw [List.length_dropLast, List.length_append, List.length_take, List.length_append]
    omega

/-- Both cuts leave a strictly smaller place to evaluate before the
endpoints. This also covers an empty suffix of a terminal borrow. -/
theorem suffix_within {p first last : Tree} {rest tail : List Tree}
    (initial : runWithin? p = some first) (whole : p.kids = first.kids ++ rest)
    (cut : runSuffix? first rest = some (last, tail)) :
    last ∈ runsWithin p ∧ p.kids = last.kids ++ tail ∧
      ∀ run, runBorrow? last = some run → run.base.kids.length < p.kids.length := by
  have mem := first_within initial
  obtain ⟨k, lt, _, shape⟩ := mem_runsWithin.1 mem
  unfold runSuffix? at cut
  split at cut
  · exact later_within (first := first) (by rw [shape] <;> rfl) whole cut
  · cases cut
    refine ⟨mem, whole, ?_⟩
    intro run h
    rw [run_base h, shape]
    change (p.kids.take (k + 1)).dropLast.length < p.kids.length
    rw [List.length_dropLast, List.length_take]
    omega

/-- What a statement types is fit where the statement is. -/
theorem source_trees_fit {s : Tree} (h : Each Fit s) : ∀ e ∈ sourceTrees s, Each Fit e := by
  have own : ∀ {x}, x ∈ ownNodes true ((s.tokens.length + 1) * 128) s → Each Fit x := fun hx => h.below (own_desc hx)
  have atoms : ∀ a ∈ ((ownNodes true ((s.tokens.length + 1) * 128) s).filter fun n =>
      n.prod == "atom" || n.prod == "call").map atomExpr, Each Fit a := fun a ha => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hn, is⟩ := List.mem_filter.1 hn
    refine fit_single (own hn) (fun e => ?_) fun e => ?_
    all_goals
      rw [e] at is
      revert is
      decide
  have places : ∀ p ∈ (ownNodes true ((s.tokens.length + 1) * 128) s).filter (·.prod == "place"),
      Each Fit p ∧ p.prod = "place" := fun p hp => by
    obtain ⟨hp, is⟩ := List.mem_filter.1 hp
    exact ⟨own hp, eq_of_beq is⟩
  have formed : ∀ a ∈ (((ownNodes true ((s.tokens.length + 1) * 128) s).filter (·.prod == "place")).flatMap
      runsWithin).map borrowOf, Each Fit a := fun a ha => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨fp, is⟩ := places p hp
    obtain ⟨k, _, _, rfl⟩ := mem_runsWithin.1 hq
    refine fit_borrow (fit_take _ fp) ?_ ?_
    all_goals
      show p.prod ≠ _
      rw [is]
      decide
  have base : ∀ {a : Tree} {run : RunBorrow}, Each Fit a → borrowedRun a = some run → Each Fit (placeExpr run.base) := by
    intro a run fa hr
    unfold borrowedRun at hr
    split at hr
    · next x p hk =>
      have fb : Each Fit (.node "borrow_expr" [x, p]) :=
        (fa.kid (k := .node "atom" [.node "borrow_expr" [x, p]]) (by rw [hk]; exact List.mem_cons_self)).kid
          List.mem_cons_self
      have fp : Each Fit p := fb.kid (List.mem_cons_of_mem _ List.mem_cons_self)
      have range : p.prod ≠ "range_tail" := fun is => by
        obtain ⟨_, o, b, more, e, _⟩ := fb.self.1 (by simp [hasNode, is])
        cases e
        exact absurd is (by simp [Tree.prod])
      have base : p.prod ≠ "pbase" := fun is => by
        exact absurd (fb.self.2.1 (by simp [hasNode, is])) (by decide)
      rw [run_base hr, List.dropLast_eq_take]
      refine fit_single (fit_single (fit_take _ fp) range base) ?_ ?_
      all_goals simp [Tree.prod]
    · cases hr
  intro e he
  unfold sourceTrees statementParts at he
  dsimp only at he
  simp only [List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · exact own (List.mem_filter.1 he).1
  · exact atoms e he
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨fp, is⟩ := places p hp
    refine fit_single (fit_single fp ?_ ?_) ?_ ?_
    · rw [is]
      decide
    · rw [is]
      decide
    all_goals simp [Tree.prod]
  · exact formed e he
  · obtain ⟨a, ha, hr⟩ := List.mem_filterMap.1 he
    obtain ⟨run, hrun, rfl⟩ := Option.map_eq_some_iff.1 hr
    rcases List.mem_append.1 ha with ha | ha
    · exact base (atoms a ha) hrun
    · exact base (formed a ha) hrun

theorem trees_fit {s : Tree} (h : Each Fit s) : ∀ e ∈ typedTrees s, Each Fit e := by
  intro e he
  rcases typedTrees_cases he with he | ⟨p, rfl, is, _, hp⟩
  · exact source_trees_fit h e he
  · have fit := source_trees_fit h _ hp
    have fp : Each Fit p := (fit.kid (k := .node "atom" [p]) List.mem_cons_self).kid List.mem_cons_self
    exact fit_borrow fp (by rw [is]; decide) (by rw [is]; decide)

/-! ## The run a place forms -/

theorem own_step {n : Nat} {p : String} {kids : List Tree} {x : Tree} :
    x ∈ ownNodes true (n + 1) (.node p kids) ↔ Listed.erased true p = false ∧
      (x = .node p kids ∨ ∃ k ∈ kids, Listed.nestedIn p k = false ∧ x ∈ ownNodes true n k) := Listed.mem_own

theorem size_pos (t : Tree) : 1 ≤ DeliveryProof.size t := by
  cases t with
  | leaf t => rw [DeliveryProof.size_leaf]; exact Nat.le_refl _
  | node p ks => rw [DeliveryProof.size_node]; omega

/-- A child of an own node is one, where the fuel covers the tree. -/
theorem own_child : ∀ {n : Nat} {s x y : Tree}, DeliveryProof.size s ≤ n → x ∈ ownNodes true n s → y ∈ x.kids →
    Listed.erased true y.prod = false → Listed.nestedIn x.prod y = false → y ∈ ownNodes true n s
  | 0, s, _, _, le, _, _, _, _ => absurd (size_pos s) (by omega)
  | n + 1, .leaf t, x, y, _, hx, hy, _, _ => by
    simp only [ownNodes, List.mem_singleton] at hx
    subst hx
    cases hy
  | n + 1, .node p ks, x, y, le, hx, hy, live, apart => by
    rw [DeliveryProof.size_node] at le
    obtain ⟨here, hx⟩ := own_step.1 hx
    refine own_step.2 ⟨here, .inr ?_⟩
    rcases hx with rfl | ⟨k, hk, nested, hx⟩
    · have small : DeliveryProof.size y ≤ DeliveryProof.sizeL ks := DeliveryProof.size_le_sizeL hy
      have pos := size_pos y
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨y, hy, apart, Listed.own_self live⟩
    · have small : DeliveryProof.size k ≤ DeliveryProof.sizeL ks := DeliveryProof.size_le_sizeL hk
      exact ⟨k, hk, nested, own_child (by omega) hx hy live apart⟩

theorem has_kid {ks : List Tree} {k : Tree} {q : String} (hk : k ∈ ks) (is : k.prod = q) : hasNode ks q = true :=
  List.any_eq_true.2 ⟨k, hk, by simp [is]⟩

/-- Such a node is read as part of its statement. -/
theorem live_of {y : Tree} (is : y.prod = "place" ∨ y.prod = "atom" ∨ y.prod = "borrow_expr") :
    Listed.erased true y.prod = false := by
  rcases is with is | is | is <;> (rw [is]; decide)

theorem apart_of {p : String} {y : Tree} (is : y.prod = "place" ∨ y.prod = "atom" ∨ y.prod = "borrow_expr") :
    Listed.nestedIn p y = false := by
  unfold Listed.nestedIn
  rcases is with is | is | is <;> simp [is]

/-- The place an own atom reads is an own place. -/
theorem atom_place {s p : Tree} {x : Tok} {steps ks : List Tree} (fit : Each Fit s)
    (le : DeliveryProof.size s ≤ (s.tokens.length + 1) * 128)
    (own : .node "atom" ks ∈ ownNodes true ((s.tokens.length + 1) * 128) s) (hp : p ∈ ks)
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) :
    p ∈ (ownNodes true ((s.tokens.length + 1) * 128) s).filter (·.prod == "place") := by
  have fp : Each Fit p := (fit.below (own_desc own)).kid hp
  have is : p.prod = "place" := by
    cases p with
    | leaf _ => cases hk
    | node q l =>
      cases hk
      exact fp.self.2.1 (has_kid List.mem_cons_self rfl)
  exact List.mem_filter.2 ⟨own_child le own hp (live_of (.inl is)) (apart_of (.inl is)), by simp [is]⟩

theorem index_first {P : Nat → Bool} {n k : Nat} (lt : k < n) (here : P k = true) (before : ∀ j < k, P j = false) :
    (List.range n).find? P = some k := by
  refine List.find?_eq_some_iff_getElem.2 ⟨here, k, by simpa using lt, by simp, fun j hj => ?_⟩
  rw [List.getElem_range, before j hj]
  rfl

/-- The borrow of each run a typed place goes on from is typed at the same
position, and so is the place the run is taken of. -/
theorem run_parts {s p w : Tree} {x : Tok} {steps : List Tree} (fit : Each Fit s)
    (le : DeliveryProof.size s ≤ (s.tokens.length + 1) * 128) (typed : placeExpr p ∈ typedTrees s)
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) (within : w ∈ runsWithin p) :
    borrowOf w ∈ (statementParts s).1 ∧ ∀ run, runBorrow? w = some run → placeExpr run.base ∈ (statementParts s).2 := by
  have of_own : ∀ {q : Tree}, q ∈ (ownNodes true ((s.tokens.length + 1) * 128) s).filter (·.prod == "place") →
      w ∈ runsWithin q → borrowOf w ∈ ((((ownNodes true ((s.tokens.length + 1) * 128) s).filter
        (·.prod == "place")).flatMap runsWithin).map borrowOf) := fun hq hw =>
    List.mem_map.2 ⟨w, List.mem_flatMap.2 ⟨_, hq, hw⟩, rfl⟩
  suffices h : borrowOf w ∈ ((((ownNodes true ((s.tokens.length + 1) * 128) s).filter
      (·.prod == "place")).flatMap runsWithin).map borrowOf) by
    unfold statementParts
    dsimp only
    refine ⟨List.mem_append_right _ h, fun run hr => ?_⟩
    refine List.mem_filterMap.2 ⟨_, List.mem_append_right _ h, ?_⟩
    have e : borrowedRun (borrowOf w) = some run := hr
    rw [e]
    rfl
  have base : ∀ {a : Tree} {run : RunBorrow}, borrowedRun a = some run → placeExpr run.base = placeExpr p →
      ∃ b q, a.kids = [.node "atom" [.node "borrow_expr" [b, q]]] ∧ runBorrow? q = some run ∧ p = .node q.prod q.kids.dropLast := by
    intro a run h e
    unfold borrowedRun at h
    split at h
    · next b q hk' =>
      refine ⟨b, q, hk', h, ?_⟩
      rw [run_base h] at e
      unfold placeExpr at e
      injection e with _ e
      injection e with e _
      injection e with _ e
      injection e with e _
      exact e.symm
    · cases h
  rcases typedTrees_cases typed with typed | extra
  case inr =>
    obtain ⟨basePlace, eq, _, _, _⟩ := extra
    have e : p = .node "borrow_expr" [wordLeaf "&", basePlace] := by simpa [placeExpr, borrowOf] using eq
    rw [e] at hk
    cases hk
  unfold sourceTrees statementParts at typed
  dsimp only at typed
  simp only [List.mem_append] at typed
  rcases typed with (((he | he) | he) | he) | he
  · refine of_own (atom_place fit le (own_child le (List.mem_filter.1 he).1 (y := .node "atom" [p]) List.mem_cons_self
      (live_of (.inr (.inl rfl))) (apart_of (.inr (.inl rfl)))) List.mem_cons_self hk) within
  · obtain ⟨n, hn, e⟩ := List.mem_map.1 he
    unfold atomExpr placeExpr at e
    injection e with _ e
    injection e with e _
    subst e
    exact of_own (atom_place fit le (List.mem_filter.1 hn).1 List.mem_cons_self hk) within
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 he
    unfold placeExpr at e
    injection e with _ e
    injection e with e _
    injection e with _ e
    injection e with e _
    subst e
    exact of_own hq within
  · obtain ⟨q, _, e⟩ := List.mem_map.1 he
    unfold borrowOf placeExpr at e
    injection e with _ e
    injection e with e _
    injection e with _ e
    injection e with e _
    subst e
    cases hk
  · obtain ⟨a, ha, hr⟩ := List.mem_filterMap.1 he
    obtain ⟨run, hr, e⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨b, q, hka, hrun, rfl⟩ := base hr e
    have hk : q.kids.dropLast = .node "pbase" [.leaf x] :: steps := hk
    obtain ⟨k, lt, here, rfl⟩ := mem_runsWithin.1 within
    have lt : k < q.kids.dropLast.length := lt
    have entry : ∀ j, j ≤ k → (Tree.node q.prod q.kids.dropLast).kids[j]? = q.kids[j]? := fun j hj => by
      show q.kids.dropLast[j]? = _
      rw [List.dropLast_eq_take, List.getElem?_take, ite_eq_left]
      rw [List.length_dropLast] at lt
      omega
    have same : .node q.prod ((Tree.node q.prod q.kids.dropLast).kids.take (k + 1)) ∈ runsWithin q := by
      rw [List.length_dropLast] at lt
      refine mem_runsWithin.2 ⟨k, by omega, by rw [← entry k (Nat.le_refl _)]; exact here, ?_⟩
      show Tree.node q.prod (q.kids.dropLast.take (k + 1)) = _
      rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
      have hka : [n] = [.node "atom" [.node "borrow_expr" [b, q]]] := hka
      cases hka
      have own := (List.mem_filter.1 hn).1
      have own := own_child le own (y := .node "borrow_expr" [b, q]) List.mem_cons_self
        (live_of (.inr (.inr rfl))) (apart_of (.inr (.inr rfl)))
      have fq : Each Fit q := (fit.below (own_desc own)).kid (List.mem_cons_of_mem _ List.mem_cons_self)
      have mem : Tree.node "pbase" [.leaf x] ∈ q.kids := (List.dropLast_sublist _).subset (by rw [hk]; exact List.mem_cons_self)
      have is : q.prod = "place" := by
        cases q with
        | leaf _ => cases mem
        | node _ l => exact fq.self.2.1 (has_kid mem rfl)
      exact of_own (List.mem_filter.2 ⟨own_child le own (List.mem_cons_of_mem _ List.mem_cons_self) (live_of (.inl is)) (apart_of (.inl is)), by simp [is]⟩) same
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 ha
      cases hka
      obtain ⟨p', hp', hw'⟩ := List.mem_flatMap.1 hw'
      obtain ⟨k', lt', _, rfl⟩ := mem_runsWithin.1 hw'
      have at_ := entry k (Nat.le_refl _)
      have short : k < k' := by
        have : k < ((p'.kids.take (k' + 1)).dropLast).length := lt
        rw [List.length_dropLast, List.length_take] at this
        omega
      have get : (p'.kids.take (k' + 1))[k]? = p'.kids[k]? := by
        rw [List.getElem?_take, ite_eq_left (by omega)]
      rw [at_] at here
      have here : ((p'.kids.take (k' + 1))[k]?).any (fun s => hasNode s.kids "range_tail") = true := here
      rw [get] at here
      have cut : min (min (k + 1) ((p'.kids.take (k' + 1)).length - 1)) (k' + 1) = k + 1 := by
        rw [List.length_take]
        omega
      refine List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨p', hp', mem_runsWithin.2 ⟨k, by omega, here, ?_⟩⟩, rfl⟩
      show Tree.node p'.prod ((p'.kids.take (k' + 1)).dropLast.take (k + 1)) = _
      rw [List.dropLast_eq_take, List.take_take, List.take_take, cut]

/-- The borrow of each run a typed place goes on from is typed at the same
position, and so is the place the run is taken of. -/
theorem run_typed {s p w : Tree} {x : Tok} {steps : List Tree} (fit : Each Fit s)
    (le : DeliveryProof.size s ≤ (s.tokens.length + 1) * 128) (typed : placeExpr p ∈ typedTrees s)
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) (within : w ∈ runsWithin p) :
    borrowOf w ∈ typedTrees s ∧ ∀ run, runBorrow? w = some run → placeExpr run.base ∈ typedTrees s := by
  obtain ⟨formed, bases⟩ := run_parts fit le typed hk within
  exact ⟨source_typed (List.mem_append_left _ formed),
    fun run hr => source_typed (List.mem_append_right _ (bases run hr))⟩

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}

/-- The grammar derives every declaration in the reading. -/
theorem declaration_derived (reads : StateReading src prm sp bound) {d : Tree} (hd : d ∈ src.decls) :
    Each Derived d := by
  have readable := reads.derived d hd
  refine shapes_derived readable.shapes (fun t ht => readable.tokens t ?_) d List.mem_cons_self
  rwa [show Tree.tokensList [d] = d.tokens ++ [] from rfl, List.append_nil] at ht

/-- A function is read from a declaration the grammar derives. -/
theorem decl_derived (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    ∃ d, readFn d = f ∧ Each Derived d := by
  obtain ⟨d, hd, _, read⟩ := reads.functions f hf
  exact ⟨d, read, declaration_derived reads hd⟩

/-- The statements of a function are of a tree the grammar derives. -/
theorem body_derived (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    ∀ s ∈ f.body, Each Derived s := by
  obtain ⟨d, rfl, fit⟩ := decl_derived reads hf
  intro s hs
  have hs := (List.mem_filter.1 hs).1
  cases e : bracedBlocks d.kids with
  | nil =>
    rw [e] at hs
    cases hs
  | cons b l =>
    rw [e] at hs
    exact fit.kid (mem_bracedBlocks (by rw [e]; exact List.mem_cons_self) hs)

/-- A statement up to its guard has its nodes within the fuel its own nodes are
read with. -/
theorem before_small {s : Tree} (here : Each Derived s.stmt) :
    DeliveryProof.size (beforeGuard s) ≤ ((beforeGuard s).tokens.length + 1) * 128 := by
  unfold beforeGuard
  rw [DeliveryProof.size_node]
  have bound := DeliveryProof.bnd_sum (s.stmt.kids.takeWhile fun k => !k.isLeafOf "when") fun k hk => by
    cases hs : s.stmt with
    | leaf t =>
      rw [hs] at hk
      cases hk
    | node p ks =>
      rw [hs] at hk here
      exact here.self.bounded k ((List.takeWhile_sublist _).subset hk)
  show _ ≤ ((Tree.tokensList _).length + 1) * 128
  omega

/-- The guard of a statement is one of its trees. -/
theorem guard_kid {s g : Tree} (hg : atomicGuard? s = some g) : g ∈ s.stmt.kids := by
  unfold atomicGuard? at hg
  split at hg
  · next cut =>
    cases hg
    refine (List.dropWhile_sublist fun k => !k.isLeafOf "when").subset ?_
    rw [cut]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · cases hg

/-- Each statement of a function is one the grammar derives. -/
theorem stmt_derived (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {pos : SPos} {s : Tree} (h : stmtAt f.body pos = some s) : Each Derived s.stmt :=
  down_stmt (each_down Derived) (down_stmtAt (each_down Derived) (body_derived reads hf) h)

/-- The trees typed at one position are those of one tree, a statement up to
its guard or a guard, which is fit and has its nodes within the fuel its own
nodes are read with. -/
theorem typed_root (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    ∀ x ∈ typedExprs f, ∃ s, Each Fit s ∧ DeliveryProof.size s ≤ (s.tokens.length + 1) * 128 ∧ x.2 ∈ typedTrees s ∧
      ∀ e ∈ typedTrees s, (x.1, e) ∈ typedExprs f := by
  intro x hx
  have whole := hx
  unfold typedExprs statementsOf at hx
  obtain ⟨⟨pos, s⟩, hs, hx⟩ := List.mem_flatMap.1 hx
  have all : ∀ y ∈ (typedTrees (beforeGuard s)).map (pos, ·) ++
      (atomicGuard? s).toList.flatMap fun g => (typedTrees g).map (pos ++ [0, 0], ·), y ∈ typedExprs f := fun y hy => by
    unfold typedExprs statementsOf
    exact List.mem_flatMap.2 ⟨_, hs, hy⟩
  obtain ⟨_, _, at_⟩ := List.mem_filterMap.1 hs
  obtain ⟨_, at_, e⟩ := Option.map_eq_some_iff.1 at_
  cases e
  have here := down_stmt (each_down Derived) (down_stmtAt (each_down Derived) (body_derived reads hf) at_)
  rcases List.mem_append.1 hx with hx' | hx'
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx'
    refine ⟨beforeGuard s, ?_, before_small here, he, fun e he => all _ (List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩))⟩
    unfold beforeGuard
    cases hs : s.stmt with
    | leaf t => exact fit_nil _
    | node p ks =>
      rw [hs] at here
      have fit : Each Fit (.node p (ks.takeWhile (fun k => !k.isLeafOf "when") ++
          ks.dropWhile fun k => !k.isLeafOf "when")) := by
        rw [List.takeWhile_append_dropWhile]
        exact here.imp fun _ h => h.fit
      exact each_prefix fit
  · obtain ⟨g, hg, hx'⟩ := List.mem_flatMap.1 hx'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx'
    have kid : g ∈ s.stmt.kids := guard_kid (Option.mem_toList.1 hg)
    refine ⟨g, (here.kid kid).imp fun _ h => h.fit, ?_, he, fun e he => all _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨e, he, rfl⟩⟩))⟩
    cases hs : s.stmt with
    | leaf t =>
      rw [hs] at kid
      cases kid
    | node p ks =>
      rw [hs] at kid here
      have bound := here.self.bounded g kid
      have rank := DeliveryProof.rk_le g
      unfold DeliveryProof.Bnd at bound
      omega

/-- A part borrowed for a later run has the type of the selected base.
The forming act supplies the borrow type. Membership alone would not
supply it, since the reading may leave an expression untyped. -/
theorem run_part_refers (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns)
    {q : SPos} {p w : Tree} {x : Tok} {steps : List Tree} {run : RunBorrow} {ty : σ.Ty}
    (typed : (q, placeExpr p) ∈ typedExprs f) (hk : p.kids = .node "pbase" [.leaf x] :: steps)
    (within : w ∈ runsWithin p) (forms : runBorrow? w = some run)
    (place : run.base.prod = "place") (earlier : (runWithin? run.base).isSome = true)
    (part : runBorrow? run.base = none) (borrow : sp.exprTy f q (borrowOf run.base) = some ty) :
    ∃ t, σ.referent ty = some t ∧ BorrowTarget prm sp src f q run.base t := by
  obtain ⟨s, fit, le, he, all⟩ := typed_root reads hf _ typed
  have base := (run_parts fit le he hk within).2 run forms
  have mem : borrowOf run.base ∈ typedTrees s := by
    unfold typedTrees
    dsimp only
    refine List.mem_append_right _ (List.mem_filterMap.2 ⟨placeExpr run.base, base, ?_⟩)
    simp [runBaseBorrow, placeExpr, place, earlier, part]
  have outright : borrowedOutright (borrowOf run.base) = some run.base := by
    simp [borrowedOutright, borrowOf, Tree.kids, part]
  exact reads.types.borrows f hf _ (all _ mem) run.base ty outright borrow

theorem typed_fit (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) :
    ∀ x ∈ typedExprs f, Each Fit x.2 := by
  intro x hx
  obtain ⟨s, root, _, he, _⟩ := typed_root reads hf x hx
  exact trees_fit root x.2 he

end Reading

end Kernel.DescribeProof.RootTypes
