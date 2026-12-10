import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# The statement structure GIVE-1's judgments read

A derivation over shaped tokens gives each statement, value form and arm the
children its production writes: `W` states them as GIVE-1's functions read
them. A child no statement can lie in is inert: it holds no node of a
production that holds a statement, so every GIVE-1 function finds nothing in
it; and no leaf before a statement block spells a brace, so the blocks
`bracedBlocks` reads are the production's. `SyntaxProof/DeliveryCore.lean`
proves the two judgments agree on `W`; `SyntaxProof/DeliveryTrees.lean`
derives `W` from a derivation.
-/

namespace Kernel

namespace Give

/-- The productions that hold a statement, and the statements. -/
def holdNames : List String :=
  ["program", "item", "fn_decl", "stmt", "let_stmt", "if_stmt", "value_if", "match_stmt", "value_match",
   "arm", "loop_stmt", "for_stmt", "atomic_stmt", "give_stmt", "break_stmt", "continue_stmt",
   "return_stmt", "set_stmt", "expr_stmt", "invariant_stmt"]

mutual
/-- Whether no node of a tree is of `holdNames`. -/
def inert : Tree → Bool
  | .leaf _ => true
  | .node p kids => !holdNames.contains p && inertL kids

/-- Whether no node of a list of trees is of `holdNames`. -/
def inertL : List Tree → Bool
  | [] => true
  | k :: ks => inert k && inertL ks
end

theorem inertL_iff : ∀ (ks : List Tree), inertL ks = true ↔ ∀ k ∈ ks, inert k = true
  | [] => by simp [inertL]
  | k :: ks => by
    rw [show inertL (k :: ks) = (inert k && inertL ks) from rfl, Bool.and_eq_true, inertL_iff ks]
    simp

theorem inert_node (p : String) (kids : List Tree) :
    inert (.node p kids) = true ↔ holdNames.contains p = false ∧ ∀ k ∈ kids, inert k = true := by
  rw [show inert (.node p kids) = (!holdNames.contains p && inertL kids) from rfl, Bool.and_eq_true, inertL_iff]
  cases holdNames.contains p <;> simp

theorem inert_leaf (t : Tok) : inert (.leaf t) = true := rfl

theorem inert_hold {z : Tree} (h : inert z = true) : holdNames.contains z.prod = false := by
  cases z with
  | leaf t => first | rfl | decide
  | node p kids => exact ((inert_node p kids).mp h).1

theorem hold_ne {s : String} (hs : holdNames.contains s = false) (q : String)
    (hq : holdNames.contains q = true) : s ≠ q := by
  intro e
  subst e
  rw [hs] at hq
  cases hq

theorem hold_beq {s : String} (hs : holdNames.contains s = false) (q : String)
    (hq : holdNames.contains q = true) : (s == q) = false := by
  cases h : (s == q)
  · rfl
  · exact absurd (by simpa using h) (hold_ne hs q hq)

/-- An inert tree's production is none that GIVE-1 reads. -/
theorem inert_prod {z : Tree} (h : inert z = true) :
    (z.prod == "if_stmt") = false ∧ (z.prod == "value_if") = false ∧ (z.prod == "value_match") = false ∧
      (z.prod == "arm") = false ∧ (z.prod == "stmt") = false ∧ (z.prod == "give_stmt") = false := by
  have hs := inert_hold h
  exact ⟨hold_beq hs _ (by decide), hold_beq hs _ (by decide), hold_beq hs _ (by decide),
    hold_beq hs _ (by decide), hold_beq hs _ (by decide), hold_beq hs _ (by decide)⟩

theorem fsum_zero {f : Tree → Nat} : ∀ {l : List Tree}, (∀ z ∈ l, f z = 0) → fsum f l = 0
  | [], _ => fsum_nil f
  | z :: l, h => by
    rw [fsum_cons, h z (by simp), fsum_zero (fun w hw => h w (by simp [hw]))]

theorem deliveries_inert : ∀ (g : Nat) (z : Tree), inert z = true → deliveries g z = 0
  | 0, _, _ => by simp [deliveries]
  | _ + 1, .leaf t, _ => deliveries_leaf _ t
  | g + 1, .node p kids, h => by
    have h' := (inert_node p kids).mp h
    rw [deliveries_other (hold_ne h'.1 _ (by decide)) (hold_ne h'.1 _ (by decide))
      (hold_ne h'.1 _ (by decide))]
    exact fsum_zero (fun k hk => deliveries_inert g k (h'.2 k hk))

theorem breaksTo_inert (lbl : Option String) :
    ∀ (g : Nat) (N : List (Option String)) (z : Tree), inert z = true → breaksTo lbl g N z = false
  | 0, _, _, _ => by simp [breaksTo]
  | _ + 1, N, .leaf t, _ => breaksTo_leaf lbl _ N t
  | g + 1, N, .node p kids, h => by
    have h' := (inert_node p kids).mp h
    rw [breaksTo_other (hold_ne h'.1 _ (by decide)) (hold_ne h'.1 _ (by decide))
      (hold_ne h'.1 _ (by decide))]
    exact List.any_eq_false.mpr (fun k hk => by rw [breaksTo_inert lbl g N k (h'.2 k hk)]; simp)

/-! ## The children of a statement -/

/-- Leaves and inert nodes. -/
def Quiet (ks : List Tree) : Prop := ∀ k ∈ ks, inert k = true

/-- Leaves and inert nodes, no leaf opening a block. -/
def Plain (ks : List Tree) : Prop := Quiet ks ∧ NoOpen ks

/-- Statement nodes: each a `stmt` node of one child. -/
def Wrapped (S : List Tree) : Prop := ∀ x ∈ S, ∃ y, x = .node "stmt" [y]

theorem wrapped_nodes {S : List Tree} (h : Wrapped S) : Nodes S := fun k hk => by
  obtain ⟨y, rfl⟩ := h k hk
  exact ⟨_, _, rfl⟩

/-- What a tree is to GIVE-1's judgments: a statement, a value form or an
arm. -/
inductive WKind where
  | stmt
  | value
  | arm

/-- The statements with no block GIVE-1 reads. -/
def simpleNames : List String := ["continue_stmt", "return_stmt", "set_stmt", "expr_stmt", "invariant_stmt"]

/-- The children of a statement, value form or arm as its production writes
them, each statement of its blocks again so: a statement with no block a
path enters has leaves and inert nodes; a binding at most one value form
besides; a conditional, a loop, an atomic statement and an arm a block of
statements between braces after plain children; a match its arms; a
conditional's else a block or a conditional of its own form. -/
inductive W : WKind → Tree → Prop
  | simple {p : String} {kids : List Tree} : p ∈ simpleNames → Quiet kids → W .stmt (.node p kids)
  | give {kids : List Tree} : Quiet kids → W .stmt (.node "give_stmt" kids)
  | brk {kids : List Tree} : Quiet kids → W .stmt (.node "break_stmt" kids)
  | letNone {kids : List Tree} : Quiet kids → W .stmt (.node "let_stmt" kids)
  | letVal {A B : List Tree} {v : Tree} : Quiet A → Quiet B → W .value v →
      W .stmt (.node "let_stmt" (A ++ v :: B))
  | ifThen {A S : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) →
      W .stmt (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c])))
  | ifElse {A S S2 : List Tree} {o c e o2 c2 : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) → e.text ≠ "{" → o2.text = "{" → c2.text = "}" →
      Wrapped S2 → (∀ y, Tree.node "stmt" [y] ∈ S2 → W .stmt y) →
      W .stmt (.node "if_stmt" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))))
  | ifElif {A S : List Tree} {o c e : Tok} {z : Tree} : Plain A → o.text = "{" → c.text = "}" →
      Wrapped S → (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) → e.text ≠ "{" → W .stmt z →
      z.prod = "if_stmt" → W .stmt (.node "if_stmt" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])))
  | matchS {A arms : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" →
      (∀ a ∈ arms, W .arm a) → W .stmt (.node "match_stmt" (A ++ .leaf o :: (arms ++ [.leaf c])))
  | loopS {A S : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) →
      W .stmt (.node "loop_stmt" (A ++ .leaf o :: (S ++ [.leaf c])))
  | forS {A S : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) →
      W .stmt (.node "for_stmt" (A ++ .leaf o :: (S ++ [.leaf c])))
  | atomicS {A S : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) →
      W .stmt (.node "atomic_stmt" (A ++ .leaf o :: (S ++ [.leaf c])))
  | arm {A S : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) →
      W .arm (.node "arm" (A ++ .leaf o :: (S ++ [.leaf c])))
  | vifElse {A S S2 : List Tree} {o c e o2 c2 : Tok} : Plain A → o.text = "{" → c.text = "}" → Wrapped S →
      (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) → e.text ≠ "{" → o2.text = "{" → c2.text = "}" →
      Wrapped S2 → (∀ y, Tree.node "stmt" [y] ∈ S2 → W .stmt y) →
      W .value (.node "value_if" (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))))
  | vifElif {A S : List Tree} {o c e : Tok} {z : Tree} : Plain A → o.text = "{" → c.text = "}" →
      Wrapped S → (∀ y, Tree.node "stmt" [y] ∈ S → W .stmt y) → e.text ≠ "{" → W .value z →
      z.prod = "value_if" → W .value (.node "value_if" (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])))
  | vmatch {A arms : List Tree} {o c : Tok} : Plain A → o.text = "{" → c.text = "}" →
      (∀ a ∈ arms, W .arm a) → W .value (.node "value_match" (A ++ .leaf o :: (arms ++ [.leaf c])))

theorem W.node {k : WKind} {x : Tree} (h : W k x) : ∃ p kids, x = .node p kids := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem W.value_prod {v : Tree} (h : W .value v) : v.prod = "value_if" ∨ v.prod = "value_match" := by
  cases h
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem W.arm_prod {a : Tree} (h : W .arm a) : a.prod = "arm" := by
  cases h
  rfl

/-! ## The blocks of each form -/

theorem bbFrom_one (z : Tree) : bbFrom none [z] = [] := by
  cases z <;> simp [bbFrom]

theorem bbFrom_leaf_skip {e : Tok} (he : e.text ≠ "{") (rest : List Tree) :
    bbFrom none (.leaf e :: rest) = bbFrom none rest := by
  simp [bbFrom, he]

theorem bb_form1 {A S : List Tree} {o c : Tok} (hA : NoOpen A) (ho : o.text = "{") (hc : c.text = "}")
    (hS : Nodes S) : bracedBlocks (A ++ .leaf o :: (S ++ [.leaf c])) = [S] := by
  rw [bracedBlocks_eq, bbFrom_skip _ _ hA, bbFrom_block o c S [] ho hc hS]
  simp [bbFrom]

theorem bb_formElse {A S S2 : List Tree} {o c e o2 c2 : Tok} (hA : NoOpen A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Nodes S) (he : e.text ≠ "{") (ho2 : o2.text = "{") (hc2 : c2.text = "}")
    (hS2 : Nodes S2) :
    bracedBlocks (A ++ .leaf o :: (S ++ .leaf c :: .leaf e :: .leaf o2 :: (S2 ++ [.leaf c2]))) = [S, S2] := by
  rw [bracedBlocks_eq, bbFrom_skip _ _ hA, bbFrom_block o c S _ ho hc hS, bbFrom_leaf_skip he,
    bbFrom_block o2 c2 S2 [] ho2 hc2 hS2]
  simp [bbFrom]

theorem bb_formElif {A S : List Tree} {o c e : Tok} {z : Tree} (hA : NoOpen A) (ho : o.text = "{")
    (hc : c.text = "}") (hS : Nodes S) (he : e.text ≠ "{") :
    bracedBlocks (A ++ .leaf o :: (S ++ [.leaf c, .leaf e, z])) = [S] := by
  rw [bracedBlocks_eq, bbFrom_skip _ _ hA, bbFrom_block o c S _ ho hc hS, bbFrom_leaf_skip he, bbFrom_one]

/-! ## Searching the children -/

theorem find?_none {P : Tree → Bool} : ∀ {l : List Tree}, (∀ z ∈ l, P z = false) → l.find? P = none
  | [], _ => rfl
  | z :: l, h => by
    rw [List.find?_cons, h z (by simp)]
    exact find?_none (fun w hw => h w (by simp [hw]))

theorem find?_skip {P : Tree → Bool} : ∀ {A : List Tree} (rest : List Tree), (∀ z ∈ A, P z = false) →
    (A ++ rest).find? P = rest.find? P
  | [], _, _ => rfl
  | z :: A, rest, h => by
    rw [List.cons_append, List.find?_cons, h z (by simp)]
    exact find?_skip rest (fun w hw => h w (by simp [hw]))

theorem find?_head {P : Tree → Bool} {z : Tree} (l : List Tree) (h : P z = true) : (z :: l).find? P = some z := by
  rw [List.find?_cons, h]

theorem filter_skip {P : Tree → Bool} : ∀ {A : List Tree}, (∀ z ∈ A, P z = false) → A.filter P = []
  | [], _ => rfl
  | z :: A, h => by
    rw [List.filter_cons, h z (by simp)]
    exact filter_skip (fun w hw => h w (by simp [hw]))

theorem filter_keep {P : Tree → Bool} : ∀ {A : List Tree}, (∀ z ∈ A, P z = true) → A.filter P = A
  | [], _ => rfl
  | z :: A, h => by
    have ih : A.filter P = A := filter_keep (fun w hw => h w (by simp [hw]))
    simp [List.filter_cons, h z (by simp), ih]

/-- The list's members that are neither leaves nor inert are those of `S`,
and those of `S` are members. -/
theorem exists_kids {kids S : List Tree} {P : Tree → Prop} (hsub : ∀ z ∈ S, z ∈ kids)
    (hrest : ∀ z ∈ kids, z ∉ S → inert z = true) (hP : ∀ z, inert z = true → ¬ P z) :
    (∃ z ∈ kids, P z) ↔ ∃ z ∈ S, P z := by
  constructor
  · rintro ⟨z, hz, hPz⟩
    rcases Classical.em (z ∈ S) with h | h
    · exact ⟨z, h, hPz⟩
    · exact absurd hPz (hP z (hrest z hz h))
  · rintro ⟨z, hz, hPz⟩
    exact ⟨z, hsub z hz, hPz⟩

end Give

end Kernel
