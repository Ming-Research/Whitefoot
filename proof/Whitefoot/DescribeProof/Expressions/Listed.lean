module

public import Whitefoot.DescribeProof.Formed
public import Whitefoot.RowActsStatements

/-!
# The trees of a statement that the reading types (part L8, #1998)

`ExpressionsTake` speaks of the expressions and places in `typedExprs`. What a
statement executes is there at its position: an expression, an atom, a call and
a place of its own, and the place a `match` dispatches on. An atomic
statement's guard is there at the position of its block's first statement. The
position must be one of the function's (`fnPositions`), which the source of
each of its edges is (`source_position`).

An expression over held values is there through the tree the source wrote for
it (`PartMove.written`), which `DescribeProof/RootTypes/Restored.lean` proves to
be the source's own.
-/

@[expose] public section


namespace Kernel.DescribeProof.Listed

/-! ## The nodes of a statement -/

/-- Whether a kid of a node is of another statement (`ownNodes`). -/
def nestedIn (p : String) (k : Tree) : Bool :=
  k.prod == "stmt" || ((p == "if_stmt" || p == "value_if") && (k.prod == "if_stmt" || k.prod == "value_if"))

/-- Whether a node is a proof clause, which is not executed (`ownNodes`). -/
def erased (executable : Bool) (p : String) : Bool :=
  executable && ["invariant_stmt", "header_invariant", "apart_clause", "proof_use"].contains p

theorem mem_own {ex : Bool} {n : Nat} {p : String} {kids : List Tree} {x : Tree} :
    x ∈ ownNodes ex (n + 1) (.node p kids) ↔
      erased ex p = false ∧ (x = .node p kids ∨ ∃ k ∈ kids, nestedIn p k = false ∧ x ∈ ownNodes ex n k) := by
  rw [ownNodes]
  change x ∈ (if erased ex p = true then [] else
    Tree.node p kids :: kids.flatMap fun k => if nestedIn p k = true then [] else ownNodes ex n k) ↔ _
  cases erased ex p with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.mem_flatMap, true_and]
    constructor
    · rintro (h | ⟨k, mem, h⟩)
      · exact .inl h
      · cases nested : nestedIn p k with
        | true => simp [nested] at h
        | false => exact .inr ⟨k, mem, nested, by simpa [nested] using h⟩
    · rintro (h | ⟨k, mem, nested, h⟩)
      · exact .inl h
      · exact .inr ⟨k, mem, by simpa [nested] using h⟩

theorem own_more {ex : Bool} : ∀ (n : Nat) {s x : Tree}, x ∈ ownNodes ex n s → x ∈ ownNodes ex (n + 1) s
  | 0, s, x, h => by simp [ownNodes] at h
  | n + 1, .leaf t, x, h => by simpa [ownNodes] using h
  | n + 1, .node p kids, x, h => by
    obtain ⟨live, h⟩ := mem_own.1 h
    refine mem_own.2 ⟨live, ?_⟩
    rcases h with h | ⟨k, mem, nested, h⟩
    · exact .inl h
    · exact .inr ⟨k, mem, nested, own_more n h⟩

theorem own_le {ex : Bool} {n : Nat} {s x : Tree} (h : x ∈ ownNodes ex n s) : ∀ {m : Nat}, n ≤ m →
    x ∈ ownNodes ex m s := by
  intro m le
  induction le with
  | refl => exact h
  | step _ ih => exact own_more _ ih

/-- A node of a statement's node is the statement's. -/
theorem own_trans {ex : Bool} : ∀ (n m : Nat) {s c x : Tree}, c ∈ ownNodes ex n s → x ∈ ownNodes ex m c →
    x ∈ ownNodes ex (n + m) s
  | 0, m, s, c, x, h, _ => by simp [ownNodes] at h
  | n + 1, m, .leaf t, c, x, h, hx => by
    simp only [ownNodes, List.mem_singleton] at h
    subst h
    exact own_le hx (by omega)
  | n + 1, m, .node p kids, c, x, h, hx => by
    obtain ⟨live, h⟩ := mem_own.1 h
    rcases h with h | ⟨k, mem, nested, h⟩
    · subst h
      exact own_le hx (by omega)
    · rw [show n + 1 + m = (n + m) + 1 by omega]
      exact mem_own.2 ⟨live, .inr ⟨k, mem, nested, own_trans n m h hx⟩⟩

theorem own_self {ex : Bool} {n : Nat} {s : Tree} (live : erased ex s.prod = false) : s ∈ ownNodes ex (n + 1) s := by
  cases s with
  | leaf t => simp [ownNodes]
  | node p kids => exact mem_own.2 ⟨live, .inl rfl⟩

theorem own_kid {ex : Bool} {n : Nat} {s c x : Tree} (mem : c ∈ s.kids) (live : erased ex s.prod = false)
    (nested : nestedIn s.prod c = false) (h : x ∈ ownNodes ex n c) : x ∈ ownNodes ex (n + 1) s := by
  cases s with
  | leaf t => simp [Tree.kids] at mem
  | node p kids => exact mem_own.2 ⟨live, .inr ⟨c, mem, nested, h⟩⟩

/-- The fuel `typedTrees` takes is enough for a node near the top. -/
theorem own_near {n : Nat} {s x : Tree} (h : x ∈ ownNodes true n s) (le : n ≤ 128) :
    x ∈ ownNodes true ((s.tokens.length + 1) * 128) s :=
  own_le h (by omega)

/-! ## The trees typed for a statement -/

theorem trees_expr {s e : Tree} (h : e ∈ ownNodes true ((s.tokens.length + 1) * 128) s) (is : e.prod = "expr") :
    e ∈ typedTrees s := by
  apply source_typed
  simp only [sourceTrees, statementParts, List.mem_append]
  exact .inl (.inl (.inl (.inl (List.mem_filter.2 ⟨h, by simp [is]⟩))))

theorem trees_atom {s a : Tree} (h : a ∈ ownNodes true ((s.tokens.length + 1) * 128) s)
    (is : a.prod = "atom" ∨ a.prod = "call") : atomExpr a ∈ typedTrees s := by
  apply source_typed
  simp only [sourceTrees, statementParts, List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨h, by rcases is with is | is <;> simp [is]⟩, rfl⟩))))

theorem trees_place {s p : Tree} (h : p ∈ ownNodes true ((s.tokens.length + 1) * 128) s) (is : p.prod = "place") :
    placeExpr p ∈ typedTrees s := by
  apply source_typed
  simp only [sourceTrees, statementParts, List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨h, by simp [is]⟩, rfl⟩)))

/-- The place a scrutinee names is a node of it. -/
theorem through_own {c p : Tree} (is : c.prod = "expr") (named : scrutineeThrough? c = some p)
    (place : p.prod = "place") : p ∈ ownNodes true 4 c := by
  have self : ∀ n, p ∈ ownNodes true (n + 1) p := fun n => own_self (by simp [erased, place])
  have inner : ∀ q, q = "atom" ∨ q = "borrow_expr" → nestedIn q p = false := by
    rintro q (rfl | rfl) <;> simp [nestedIn, place]
  unfold scrutineeThrough? at named
  split at named
  · rename_i amp q kids
    simp only [Option.some.injEq] at named
    subst named
    refine own_kid (c := .node "atom" [.node "borrow_expr" [amp, q]]) (by rw [kids]; simp) (by simp [erased, is])
      (by simp [nestedIn, Tree.prod]) ?_
    refine own_kid (c := .node "borrow_expr" [amp, q]) (by simp [Tree.kids]) (by simp [erased, Tree.prod])
      (by simp [nestedIn, Tree.prod]) ?_
    exact own_kid (c := q) (by simp [Tree.kids]) (by simp [erased, Tree.prod]) (inner _ (.inr rfl)) (self 0)
  · rename_i q _ kids
    split at named
    · simp only [Option.some.injEq] at named
      subst named
      refine own_kid (c := .node "atom" [q]) (by rw [kids]; simp) (by simp [erased, is])
        (by simp [nestedIn, Tree.prod]) ?_
      exact own_kid (c := q) (by simp [Tree.kids]) (by simp [erased, Tree.prod]) (inner _ (.inl rfl)) (self 1)
    · cases named
  · cases named

/-- What a `match` dispatches on is typed with its statement: the scrutinee
`c`, or the place it names. -/
theorem trees_dispatched {s c : Tree} (h : c ∈ ownNodes true 64 s) (is : c.prod = "expr")
    (place : ∀ p, scrutineeThrough? c = some p → p.prod = "place") : dispatchedExpr c ∈ typedTrees s := by
  unfold dispatchedExpr
  split
  · rename_i p named
    exact trees_place (own_near (own_trans 64 4 h (through_own is named (place p named))) (by omega)) (place p named)
  · exact trees_expr (own_near h (by omega)) is

/-! ## Their positions -/

section Positions

variable {f : SourceFn} {pos : SPos} {s0 : Tree}

/-- A tree typed for a statement up to its guard is typed at its position. -/
theorem typed_at (here : pos ∈ fnPositions f) (stands : stmtAt f.body pos = some s0) {e : Tree}
    (h : e ∈ typedTrees (beforeGuard s0)) : (pos, e) ∈ typedExprs f := by
  unfold typedExprs statementsOf
  refine List.mem_flatMap.2 ⟨(pos, s0), List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩
  exact List.mem_append_left _ (List.mem_map.2 ⟨e, h, rfl⟩)

/-- A guard is typed in its block. -/
theorem guard_typed (here : pos ∈ fnPositions f) (stands : stmtAt f.body pos = some s0) {g : Tree}
    (guard : atomicGuard? s0 = some g) (is : g.prod = "expr") : (pos ++ [0, 0], g) ∈ typedExprs f := by
  unfold typedExprs statementsOf
  refine List.mem_flatMap.2 ⟨(pos, s0), List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩, ?_⟩
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨g, by simp [guard], List.mem_map.2 ⟨g, ?_, rfl⟩⟩)
  exact trees_expr (own_near (own_self (n := 0) (by simp [erased, is])) (by omega)) is

/-- A statement with no guard is all of it before one. -/
theorem no_guard (node : s0.stmt.prod ≠ "") (none_ : ∀ k ∈ s0.stmt.kids, k.isLeafOf "when" = false) :
    beforeGuard s0 = s0.stmt := by
  have whole : ∀ l : List Tree, (∀ k ∈ l, k.isLeafOf "when" = false) →
      l.takeWhile (fun k => !k.isLeafOf "when") = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons k rest ih =>
      intro each
      rw [List.takeWhile_cons, each k List.mem_cons_self, ih fun x hx => each x (List.mem_cons_of_mem _ hx)]
      rfl
  unfold beforeGuard
  rw [whole _ none_]
  cases h : s0.stmt with
  | leaf t => rw [h] at node; exact absurd rfl node
  | node p kids => rfl

end Positions

/-- The source of an edge of a function is at one of its positions. -/
theorem source_position {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {e : SymEdge σ} (h : e ∈ (Formed.fnPoints f).flatMap (symEdgesOf prm sp src f)) : e.src.pos ∈ fnPositions f := by
  obtain ⟨pt, mem, he⟩ := List.mem_flatMap.1 h
  have same : e.src = pt := ((Formed.symEdges_fine (f := f) (pt := pt) prm sp src).2.1 e he).1
  obtain ⟨pos, here, at'⟩ := List.mem_flatMap.1 mem
  obtain ⟨phase, _, rfl⟩ := List.mem_map.1 at'
  rw [same]
  exact here

end Kernel.DescribeProof.Listed
