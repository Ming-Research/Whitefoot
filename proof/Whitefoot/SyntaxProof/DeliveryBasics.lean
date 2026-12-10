import Whitefoot.SyntaxProof.Shared

/-!
# What the proof of GIVE-1's two judgments reads of trees

Sizes, the descendant relation, `bracedBlocks` as a recursion over the
children, sums of deliveries, and the unfolding of GIVE-1's functions at a
node of each production they distinguish. `SyntaxProof/DeliveryCore.lean`
proves the two judgments agree from these.
-/

namespace Kernel

namespace DeliveryProof

/-! ## Sizes -/

mutual
/-- The nodes and leaves of a tree. -/
def size : Tree → Nat
  | .leaf _ => 1
  | .node _ kids => sizeL kids + 1

/-- The nodes and leaves of a list of trees. -/
def sizeL : List Tree → Nat
  | [] => 0
  | k :: ks => size k + sizeL ks
end

theorem size_pos (t : Tree) : 0 < size t := by
  cases t <;> simp [size]

theorem size_node (p : String) (kids : List Tree) : size (.node p kids) = sizeL kids + 1 := by
  simp [size]

theorem sizeL_nil : sizeL [] = 0 := by simp [sizeL]

theorem sizeL_cons (k : Tree) (ks : List Tree) : sizeL (k :: ks) = size k + sizeL ks := by
  simp [sizeL]

theorem sizeL_append (a b : List Tree) : sizeL (a ++ b) = sizeL a + sizeL b := by
  induction a with
  | nil => simp [sizeL_nil]
  | cons k ks ih =>
    rw [List.cons_append, sizeL_cons, sizeL_cons, ih]
    omega

theorem size_le_sizeL {k : Tree} {kids : List Tree} (h : k ∈ kids) : size k ≤ sizeL kids := by
  induction kids with
  | nil => cases h
  | cons a as ih =>
    rw [sizeL_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem sizeL_le_of_sub {a b : List Tree} (h : ∃ c d, b = c ++ a ++ d) : sizeL a ≤ sizeL b := by
  obtain ⟨c, d, rfl⟩ := h
  rw [sizeL_append, sizeL_append]
  omega

/-! ## Descendants -/

/-- A tree is a descendant of another: itself, or a descendant of one of its
children. -/
inductive Desc : Tree → Tree → Prop
  | refl (n : Tree) : Desc n n
  | kid {m k : Tree} {p : String} {kids : List Tree} : k ∈ kids → Desc m k → Desc m (.node p kids)

theorem Desc.trans {a b c : Tree} (h1 : Desc a b) (h2 : Desc b c) : Desc a c := by
  induction h2 with
  | refl => exact h1
  | kid hk _ ih => exact Desc.kid hk ih

theorem Desc.size_le {m n : Tree} (h : Desc m n) : size m ≤ size n := by
  induction h with
  | refl => exact Nat.le_refl _
  | kid hk _ ih =>
    have := size_le_sizeL hk
    rw [size_node]
    omega

theorem Desc.of_kid {m k : Tree} {p : String} {kids : List Tree} (hk : k ∈ kids) (h : Desc m k) :
    Desc m (.node p kids) :=
  Desc.kid hk h

theorem Desc.node_inv {m : Tree} {p : String} {kids : List Tree} (h : Desc m (.node p kids)) :
    m = .node p kids ∨ ∃ k ∈ kids, Desc m k := by
  cases h with
  | refl => exact Or.inl rfl
  | kid hk h => exact Or.inr ⟨_, hk, h⟩

theorem Desc.leaf_inv {m : Tree} {t : Tok} (h : Desc m (.leaf t)) : m = .leaf t := by
  cases h
  rfl

/-! ## Braced blocks -/

/-- `bracedBlocks`'s step. -/
def bbStep (st : Option (List Tree) × List (List Tree)) (k : Tree) : Option (List Tree) × List (List Tree) :=
  match st, k with
  | (none, acc), .leaf t => if t.text == "{" then (some [], acc) else (none, acc)
  | (some cur, acc), .leaf t => if t.text == "}" then (none, acc ++ [cur]) else (some cur, acc)
  | (some cur, acc), n => (some (cur ++ [n]), acc)
  | (none, acc), _ => (none, acc)

theorem bracedBlocks_fold (kids : List Tree) : bracedBlocks kids = (kids.foldl bbStep (none, [])).2 := rfl

/-- The blocks `bracedBlocks` reads from a list of children, the block open
so far being `cur` where one is open. -/
def bbFrom : Option (List Tree) → List Tree → List (List Tree)
  | _, [] => []
  | none, .leaf t :: ks => if t.text == "{" then bbFrom (some []) ks else bbFrom none ks
  | none, .node _ _ :: ks => bbFrom none ks
  | some cur, .leaf t :: ks => if t.text == "}" then cur :: bbFrom none ks else bbFrom (some cur) ks
  | some cur, .node p kids :: ks => bbFrom (some (cur ++ [.node p kids])) ks

theorem fold_bbFrom : ∀ (ks : List Tree) (st : Option (List Tree)) (acc : List (List Tree)),
    (ks.foldl bbStep (st, acc)).2 = acc ++ bbFrom st ks
  | [], st, acc => by cases st <;> simp [bbFrom]
  | .leaf t :: ks, none, acc => by
    rw [List.foldl_cons]
    by_cases h : (t.text == "{") = true
    · have e : bbStep (none, acc) (.leaf t) = (some [], acc) := by simp [bbStep, h]
      rw [e, fold_bbFrom ks (some []) acc]
      simp [bbFrom, h]
    · have e : bbStep (none, acc) (.leaf t) = (none, acc) := by simp [bbStep, h]
      rw [e, fold_bbFrom ks none acc]
      simp [bbFrom, h]
  | .node p kids :: ks, none, acc => by
    rw [List.foldl_cons]
    have e : bbStep (none, acc) (.node p kids) = (none, acc) := rfl
    rw [e, fold_bbFrom ks none acc]
    simp [bbFrom]
  | .leaf t :: ks, some cur, acc => by
    rw [List.foldl_cons]
    by_cases h : (t.text == "}") = true
    · have e : bbStep (some cur, acc) (.leaf t) = (none, acc ++ [cur]) := by simp [bbStep, h]
      rw [e, fold_bbFrom ks none (acc ++ [cur])]
      simp [bbFrom, h]
    · have e : bbStep (some cur, acc) (.leaf t) = (some cur, acc) := by simp [bbStep, h]
      rw [e, fold_bbFrom ks (some cur) acc]
      simp [bbFrom, h]
  | .node p kids :: ks, some cur, acc => by
    rw [List.foldl_cons]
    have e : bbStep (some cur, acc) (.node p kids) = (some (cur ++ [.node p kids]), acc) := rfl
    rw [e, fold_bbFrom ks _ acc]
    simp [bbFrom]

theorem bracedBlocks_eq (kids : List Tree) : bracedBlocks kids = bbFrom none kids := by
  rw [bracedBlocks_fold, fold_bbFrom]
  simp

/-- A list whose leaves open no block. -/
def NoOpen (A : List Tree) : Prop := ∀ k ∈ A, ∀ t, k = .leaf t → t.text ≠ "{"

theorem bbFrom_skip : ∀ (A rest : List Tree), NoOpen A → bbFrom none (A ++ rest) = bbFrom none rest
  | [], _, _ => rfl
  | .leaf t :: A, rest, h => by
    have ht : ¬ (t.text == "{") = true := by
      have := h (.leaf t) (by simp) t rfl
      simpa using this
    rw [List.cons_append]
    simp only [bbFrom, ht]
    simp only [if_false, Bool.false_eq_true]
    exact bbFrom_skip A rest (fun k hk => h k (by simp [hk]))
  | .node p ks :: A, rest, h => by
    rw [List.cons_append]
    simp only [bbFrom]
    exact bbFrom_skip A rest (fun k hk => h k (by simp [hk]))

/-- A list of nodes. -/
def Nodes (S : List Tree) : Prop := ∀ k ∈ S, ∃ p ks, k = .node p ks

theorem bbFrom_nodes : ∀ (S rest cur : List Tree), Nodes S →
    bbFrom (some cur) (S ++ rest) = bbFrom (some (cur ++ S)) rest
  | [], rest, cur, _ => by simp
  | k :: S, rest, cur, h => by
    obtain ⟨p, ks, rfl⟩ := h k (by simp)
    rw [List.cons_append]
    simp only [bbFrom]
    rw [bbFrom_nodes S rest _ (fun k hk => h k (by simp [hk]))]
    simp

theorem bbFrom_block (o c : Tok) (S rest : List Tree) (ho : o.text = "{") (hc : c.text = "}") (hS : Nodes S) :
    bbFrom none (.leaf o :: (S ++ .leaf c :: rest)) = S :: bbFrom none rest := by
  have e1 : bbFrom none (.leaf o :: (S ++ .leaf c :: rest)) = bbFrom (some []) (S ++ .leaf c :: rest) := by
    simp [bbFrom, ho]
  rw [e1, bbFrom_nodes S _ [] hS]
  simp [bbFrom, hc]

theorem mem_bbFrom : ∀ (st : Option (List Tree)) (ks : List Tree) (b : List Tree), b ∈ bbFrom st ks →
    ∀ x ∈ b, x ∈ ks ∨ (∃ cur, st = some cur ∧ x ∈ cur)
  | _, [], b, hb => by simp [bbFrom] at hb
  | none, .leaf t :: ks, b, hb => by
    intro x hx
    simp only [bbFrom] at hb
    split at hb
    · rcases mem_bbFrom (some []) ks b hb x hx with h | ⟨cur, hc, h⟩
      · exact Or.inl (by simp [h])
      · cases hc; cases h
    · rcases mem_bbFrom none ks b hb x hx with h | ⟨cur, hc, _⟩
      · exact Or.inl (by simp [h])
      · cases hc
  | none, .node p kids :: ks, b, hb => by
    intro x hx
    simp only [bbFrom] at hb
    rcases mem_bbFrom none ks b hb x hx with h | ⟨cur, hc, _⟩
    · exact Or.inl (by simp [h])
    · cases hc
  | some cur, .leaf t :: ks, b, hb => by
    intro x hx
    simp only [bbFrom] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr ⟨b, rfl, hx⟩
      · rcases mem_bbFrom none ks b hb x hx with h | ⟨cur', hc, _⟩
        · exact Or.inl (by simp [h])
        · cases hc
    · rcases mem_bbFrom (some cur) ks b hb x hx with h | ⟨cur', hc, h⟩
      · exact Or.inl (by simp [h])
      · cases hc; exact Or.inr ⟨cur, rfl, h⟩
  | some cur, .node p kids :: ks, b, hb => by
    intro x hx
    simp only [bbFrom] at hb
    rcases mem_bbFrom (some (cur ++ [.node p kids])) ks b hb x hx with h | ⟨cur', hc, h⟩
    · exact Or.inl (by simp [h])
    · cases hc
      rcases List.mem_append.mp h with h | h
      · exact Or.inr ⟨cur, rfl, h⟩
      · exact Or.inl (by simp at h; simp [h])

theorem mem_bracedBlocks {kids b : List Tree} (hb : b ∈ bracedBlocks kids) {x : Tree} (hx : x ∈ b) :
    x ∈ kids := by
  rw [bracedBlocks_eq] at hb
  rcases mem_bbFrom none kids b hb x hx with h | ⟨cur, hc, _⟩
  · exact h
  · cases hc

/-! ## Sums of deliveries -/

/-- The sum of a function over a list of trees, as `deliveries` adds its
children's. -/
def fsum (f : Tree → Nat) (l : List Tree) : Nat := (l.map f).foldl (· + ·) 0

theorem foldl_add_start : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons]
    have h1 := foldl_add_start xs (a + x)
    have h2 := foldl_add_start xs (0 + x)
    omega

theorem fsum_nil (f : Tree → Nat) : fsum f [] = 0 := by simp [fsum]

theorem fsum_cons (f : Tree → Nat) (x : Tree) (l : List Tree) : fsum f (x :: l) = f x + fsum f l := by
  simp only [fsum, List.map_cons, List.foldl_cons]
  have := foldl_add_start (l.map f) (0 + f x)
  omega

theorem fsum_append (f : Tree → Nat) (a b : List Tree) : fsum f (a ++ b) = fsum f a + fsum f b := by
  induction a with
  | nil => simp [fsum_nil]
  | cons x xs ih =>
    rw [List.cons_append, fsum_cons, fsum_cons, ih]
    omega

theorem fsum_pos (f : Tree → Nat) (l : List Tree) : 0 < fsum f l ↔ ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [fsum_nil]
  | cons x xs ih =>
    rw [fsum_cons]
    constructor
    · intro h
      by_cases hx : 0 < f x
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨y, hy, hpos⟩ := ih.mp (by omega)
        exact ⟨y, by simp [hy], hpos⟩
    · rintro ⟨y, hy, hpos⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := ih.mpr ⟨y, hy, hpos⟩
        omega

/-! ## The functions at a node of each production -/

/-- A node's `stmt` decides each fuelled path list at it. -/
theorem stmtPaths_stmt_eq {f : Nat} {L : List (Option String)} {n n' : Tree} (h : n.stmt = n'.stmt) :
    stmtPaths f L n = stmtPaths f L n' := by
  cases f with
  | zero => simp [stmtPaths]
  | succ f => simp only [stmtPaths, h]

/-- A node's `stmt` decides whether it completes. -/
theorem completes_stmt_eq {g : Nat} {n n' : Tree} (h : n.stmt = n'.stmt) : completes g n = completes g n' := by
  cases g with
  | zero => simp [completes]
  | succ g => simp only [completes, h]

theorem stmt_wrap (y : Tree) : (Tree.node "stmt" [y]).stmt = y := rfl

theorem deliveries_wrap (g : Nat) (y : Tree) : deliveries (g + 1) (.node "stmt" [y]) = deliveries g y := by
  simp [deliveries]

theorem breaksTo_wrap (lbl : Option String) (g : Nat) (N : List (Option String)) (y : Tree) :
    breaksTo lbl (g + 1) N (.node "stmt" [y]) = breaksTo lbl g N y := by
  simp [breaksTo]

theorem deliveries_leaf (g : Nat) (t : Tok) : deliveries g (.leaf t) = 0 := by
  cases g <;> simp [deliveries]

theorem breaksTo_leaf (lbl : Option String) (g : Nat) (N : List (Option String)) (t : Tok) :
    breaksTo lbl g N (.leaf t) = false := by
  cases g <;> simp [breaksTo]

/-- `deliveries` at a node that is neither a delivery nor a value form. -/
theorem deliveries_other {p : String} (hg : p ≠ "give_stmt") (hm : p ≠ "value_match") (hi : p ≠ "value_if")
    (g : Nat) (kids : List Tree) : deliveries (g + 1) (.node p kids) = fsum (deliveries g) kids := by
  simp [deliveries, fsum, hg, hm, hi]

theorem deliveries_give (g : Nat) (kids : List Tree) : deliveries (g + 1) (.node "give_stmt" kids) = 1 := by
  simp [deliveries]

theorem deliveries_value_if (g : Nat) (kids : List Tree) : deliveries (g + 1) (.node "value_if" kids) = 0 := by
  simp [deliveries]

theorem deliveries_value_match (g : Nat) (kids : List Tree) :
    deliveries (g + 1) (.node "value_match" kids) = 0 := by
  simp [deliveries]

/-- `breaksTo` at a node that is neither a break nor a loop. -/
theorem breaksTo_other {p : String} (hb : p ≠ "break_stmt") (hl : p ≠ "loop_stmt") (hf : p ≠ "for_stmt")
    (lbl : Option String) (g : Nat) (N : List (Option String)) (kids : List Tree) :
    breaksTo lbl (g + 1) N (.node p kids) = kids.any (breaksTo lbl g N) := by
  simp [breaksTo, hb, hl, hf]

theorem breaksTo_loop (lbl : Option String) (g : Nat) (N : List (Option String)) (kids : List Tree) :
    breaksTo lbl (g + 1) N (.node "loop_stmt" kids) = kids.any (breaksTo lbl g (labelOf kids :: N)) := by
  simp [breaksTo]

theorem breaksTo_for (lbl : Option String) (g : Nat) (N : List (Option String)) (kids : List Tree) :
    breaksTo lbl (g + 1) N (.node "for_stmt" kids) = kids.any (breaksTo lbl g (labelOf kids :: N)) := by
  simp [breaksTo]

theorem breaksTo_break (lbl : Option String) (g : Nat) (N : List (Option String)) (kids : List Tree) :
    breaksTo lbl (g + 1) N (.node "break_stmt" kids) =
      (match labelOf kids with
       | none => N.isEmpty
       | some l => lbl == some l && !N.contains (some l)) := by
  first | rfl | (simp only [breaksTo]; rfl) | simp [breaksTo]

/-- What a block's last statement says of the block: `completes`'s `block`. -/
def blk (g : Nat) (b : List Tree) : Bool :=
  match b.getLast? with
  | none => false
  | some l => completes g l

theorem completes_give (g : Nat) (kids : List Tree) : completes (g + 1) (.node "give_stmt" kids) = true := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_return (g : Nat) (kids : List Tree) : completes (g + 1) (.node "return_stmt" kids) = true := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_break (g : Nat) (kids : List Tree) : completes (g + 1) (.node "break_stmt" kids) = true := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_continue (g : Nat) (kids : List Tree) :
    completes (g + 1) (.node "continue_stmt" kids) = true := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_let (g : Nat) (kids : List Tree) : completes (g + 1) (.node "let_stmt" kids) = false := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_for (g : Nat) (kids : List Tree) : completes (g + 1) (.node "for_stmt" kids) = false := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_set (g : Nat) (kids : List Tree) : completes (g + 1) (.node "set_stmt" kids) = false := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_expr (g : Nat) (kids : List Tree) : completes (g + 1) (.node "expr_stmt" kids) = false := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_invariant (g : Nat) (kids : List Tree) :
    completes (g + 1) (.node "invariant_stmt" kids) = false := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_if (g : Nat) (kids : List Tree) : completes (g + 1) (.node "if_stmt" kids) =
    (match bracedBlocks kids, kids.find? (·.prod == "if_stmt") with
     | [thn, els], _ => blk g thn && blk g els
     | [thn], some c => blk g thn && completes g c
     | _, _ => false) := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod, blk]

theorem completes_match (g : Nat) (kids : List Tree) : completes (g + 1) (.node "match_stmt" kids) =
    (kids.filter (·.prod == "arm")).all (fun a => blk g ((bracedBlocks a.kids).headD [])) := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod, blk]

theorem completes_loop (g : Nat) (kids : List Tree) : completes (g + 1) (.node "loop_stmt" kids) =
    !(bracedBlocks kids).any (fun b => b.any (breaksTo (labelOf kids) g [])) := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod]

theorem completes_atomic (g : Nat) (kids : List Tree) : completes (g + 1) (.node "atomic_stmt" kids) =
    blk g ((bracedBlocks kids).headD []) := by
  first | rfl | simp [completes, Tree.stmt, Tree.prod, blk]

/-- What a loop makes of a path of its body. -/
def loopOut : Nat × PathEnd → Option (Nat × PathEnd) := fun (k, e) =>
  match e with
  | .delivers => some (k, PathEnd.delivers)
  | .leaves => some (k, .leaves)
  | .breakTo 0 => some (k, .through)
  | .breakTo (d + 1) => some (k, .breakTo d)
  | .continueTo 0 => none
  | .continueTo (d + 1) => some (k, .continueTo d)
  | .through => none

/-- What a binding makes of a path of its value form. -/
def letOut : Nat × PathEnd → Option (Nat × PathEnd) := fun (_, e) =>
  match e with
  | .delivers => some (0, PathEnd.through)
  | .through => none
  | e => some (0, e)

theorem stmtPaths_give (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "give_stmt" kids) = [(1, .delivers)] := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_return (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "return_stmt" kids) = [(0, .leaves)] := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_break (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "break_stmt" kids) =
      (match loopDepth (labelOf kids) L with
       | some d => [(0, .breakTo d)]
       | none => [(0, .leaves)]) := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_continue (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "continue_stmt" kids) =
      (match loopDepth (labelOf kids) L with
       | some d => [(0, .continueTo d)]
       | none => [(0, .leaves)]) := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_set (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "set_stmt" kids) = [(0, .through)] := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_expr (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "expr_stmt" kids) = [(0, .through)] := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_invariant (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "invariant_stmt" kids) = [(0, .through)] := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_if (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "if_stmt" kids) =
      (formBlocks (.node "if_stmt" kids)).flatMap (blockPaths f L) ++
        (if (formBlocks (.node "if_stmt" kids)).length ≥ 2 then [] else [(0, PathEnd.through)]) := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_match (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "match_stmt" kids) =
      (formBlocks (.node "match_stmt" kids)).flatMap (blockPaths f L) := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_atomic (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "atomic_stmt" kids) =
      (formBlocks (.node "atomic_stmt" kids)).flatMap (blockPaths f L) := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod]

theorem stmtPaths_loop (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "loop_stmt" kids) =
      ((formBlocks (.node "loop_stmt" kids)).flatMap (blockPaths f (labelOf kids :: L))).filterMap loopOut := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod, loopOut]

theorem stmtPaths_for (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "for_stmt" kids) =
      (0, .through) ::
        ((formBlocks (.node "for_stmt" kids)).flatMap (blockPaths f (labelOf kids :: L))).filterMap loopOut := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod, loopOut]

theorem stmtPaths_let (f : Nat) (L : List (Option String)) (kids : List Tree) :
    stmtPaths (f + 1) L (.node "let_stmt" kids) =
      (match valueForm? (.node "let_stmt" kids) with
       | some v => ((initBranches f v).flatMap (blockPaths f L)).filterMap letOut
       | none => [(0, .through)]) := by
  first | rfl | simp [stmtPaths, Tree.stmt, Tree.prod, letOut]

theorem formBlocks_if (kids : List Tree) : formBlocks (.node "if_stmt" kids) =
    (match kids.find? (fun k => k.prod == "if_stmt" || k.prod == "value_if") with
     | some c => bracedBlocks kids ++ [[c]]
     | none => bracedBlocks kids) := by
  first | rfl | simp [formBlocks, Tree.prod, Tree.kids]

theorem formBlocks_match (kids : List Tree) : formBlocks (.node "match_stmt" kids) =
    (kids.filter (·.prod == "arm")).map (fun a => (bracedBlocks a.kids).headD []) := by
  first | rfl | simp [formBlocks, Tree.prod, Tree.kids]

theorem formBlocks_loop (kids : List Tree) :
    formBlocks (.node "loop_stmt" kids) = [(bracedBlocks kids).headD []] := by
  first | rfl | simp [formBlocks, Tree.prod, Tree.kids]

theorem formBlocks_for (kids : List Tree) :
    formBlocks (.node "for_stmt" kids) = [(bracedBlocks kids).headD []] := by
  first | rfl | simp [formBlocks, Tree.prod, Tree.kids]

theorem formBlocks_atomic (kids : List Tree) :
    formBlocks (.node "atomic_stmt" kids) = [(bracedBlocks kids).headD []] := by
  first | rfl | simp [formBlocks, Tree.prod, Tree.kids]

theorem initBranches_value_if (f : Nat) (kids : List Tree) : initBranches (f + 1) (.node "value_if" kids) =
    (match kids.find? (·.prod == "value_if") with
     | some c => bracedBlocks kids ++ initBranches f c
     | none => bracedBlocks kids) := by
  first | rfl | simp [initBranches, Tree.prod, Tree.kids]

theorem initBranches_value_match (f : Nat) (kids : List Tree) :
    initBranches (f + 1) (.node "value_match" kids) =
      (kids.filter (·.prod == "arm")).map (fun a => (bracedBlocks a.kids).headD []) := by
  first | rfl | simp [initBranches, Tree.prod, Tree.kids]

theorem valueForm_let (kids : List Tree) : valueForm? (.node "let_stmt" kids) =
    kids.find? (fun k => k.prod == "value_if" || k.prod == "value_match") := by
  first | rfl | simp [valueForm?, Tree.prod, Tree.kids]

theorem blockPaths_nil (f : Nat) (L : List (Option String)) : blockPaths (f + 1) L [] = [(0, .through)] := by
  first | rfl | simp [blockPaths]

/-- A path of a block: a path of its first statement that ends otherwise
than at its end, or one that reaches its end continued by a path of the rest. -/
theorem mem_blockPaths_cons {f : Nat} {L : List (Option String)} {s : Tree} {rest : List Tree}
    {p : Nat × PathEnd} :
    p ∈ blockPaths (f + 1) L (s :: rest) ↔ ∃ q ∈ stmtPaths f L s,
      (q.2 = .through ∧ ∃ r ∈ blockPaths f L rest, p = (q.1 + r.1, r.2)) ∨ (q.2 ≠ .through ∧ p = q) := by
  have e : blockPaths (f + 1) L (s :: rest) = ((stmtPaths f L s).eraseDups.flatMap fun (q : Nat × PathEnd) =>
      if q.2 == .through then (blockPaths f L rest).map (fun r => (q.1 + r.1, r.2)) else [q]).eraseDups := by
    first | rfl | simp [blockPaths]
  rw [e]
  simp only [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, hp⟩
    refine ⟨q, hq, ?_⟩
    by_cases ht : q.2 = .through
    · left
      refine ⟨ht, ?_⟩
      have hc : (q.2 == PathEnd.through) = true := by simp [ht]
      rw [if_pos hc] at hp
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hp
      exact ⟨r, hr, he.symm⟩
    · right
      refine ⟨ht, ?_⟩
      have hc : ¬ (q.2 == PathEnd.through) = true := by simp [ht]
      rw [if_neg hc] at hp
      simpa using hp
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    rcases h with ⟨ht, r, hr, rfl⟩ | ⟨ht, rfl⟩
    · have hc : (q.2 == PathEnd.through) = true := by simp [ht]
      rw [if_pos hc]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    · have hc : ¬ (p.2 == PathEnd.through) = true := by simp [ht]
      rw [if_neg hc]
      simp

end DeliveryProof

end Kernel
