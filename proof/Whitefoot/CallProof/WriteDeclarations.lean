module

public import Whitefoot.CallProof.WriteCalls
public import Whitefoot.CallProof.WriteDefinitions

/-! # The defining entry of a declaration whose value has any form [PAR-1, GIVE-1]

A `let` whose value is an expression, a conditional or a match has one
defining entry for its binding. The binders of a result list, of a
destructuring and of a propagation have an unresolved write instead
(`TreeWrite.unplaced`). -/

@[expose] public section


namespace Kernel.CallProof

/-- The nodes whose footprint declares the binding of their statement. -/
inductive DeclaringNode : Tree → Prop
  | initializer {kids : List Tree}
      (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write]) :
      DeclaringNode (.node "ordinary_let_rhs" kids)
  | valueIf (kids : List Tree) : DeclaringNode (.node "value_if" kids)
  | valueMatch (kids : List Tree) : DeclaringNode (.node "value_match" kids)

variable {c : MemberCtx} {p : SPos} {entry : Bool}

theorem DeclaringNode.lists {t : Tree} {a : FootAccess SitePlace} {fuel : Nat} (node : DeclaringNode t)
    (listed : a ∈ c.declares p .write) : a ∈ c.treeAccesses p (fuel + 1) entry t := by
  cases node with
  | @initializer kids kind =>
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "ordinary_let_rhs" = false from rfl, String.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, kind]
    refine List.mem_append_left _ ?_
    show a ∈ [AccessKind.write].flatMap (c.declares p)
    exact List.mem_flatMap.mpr ⟨AccessKind.write, List.mem_singleton.mpr rfl, listed⟩
  | valueIf kids =>
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "value_if" = false from rfl, String.reduceBEq, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ listed
  | valueMatch kids =>
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "value_match" = false from rfl, String.reduceBEq, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ listed))

/-- The statement declares `name` outside the member through a node which
its footprint visits. -/
structure DeclarationSyntax (ctx : MemberCtx) (pos : SPos) (stmt : Tree) (name : String) : Prop where
  node : ∃ (leaf : Tree) (depth : Nat), Evaluated ctx pos leaf depth stmt ∧
    depth < (stmt.tokens.length + 1) * 128 ∧ DeclaringNode leaf
  bound : name ∈ declaredBy ctx.f pos
  outer : ctx.inner.contains name = false

theorem DeclarationSyntax.in_view {before after : List SPos} {stmt : Tree} {name : String}
    (source : DeclarationSyntax c p stmt name)
    (positions : c.member.positions c.f = before ++ p :: after) (lookup : c.stmt? p = some stmt) :
    ∃ u ∈ c.view.accesses, u.own = false ∧ u.defines = true ∧ u.use.writes = true ∧
      u.place = some (declaredKey c p name) := by
  obtain ⟨leaf, depth, path, bound, node⟩ := source.node
  obtain ⟨i, at_⟩ := List.getElem?_of_mem source.bound
  obtain ⟨u, raw, own, flag, mode, place⟩ := declared_key_at at_ source.outer
  obtain ⟨n, eq⟩ : ∃ n, (stmt.tokens.length + 1) * 128 = n + 1 + depth :=
    ⟨(stmt.tokens.length + 1) * 128 - depth - 1, by omega⟩
  have listed : u ∈ c.plainAccesses p stmt := by
    unfold MemberCtx.plainAccesses
    rw [eq]
    exact path.mem (node.lists (List.mem_of_getElem? raw))
  obtain ⟨_, hit⟩ := List.getElem?_of_mem listed
  obtain ⟨v, seen, same, owner, defines, writes⟩ := statement_entry_at positions lookup hit
  exact ⟨v, List.mem_of_getElem? seen, owner.trans own, defines.trans flag, writes.trans mode, same.trans place⟩

/-- The statement which binds an expression's value has this source. -/
theorem let_declaration {name : String} {x y z : Tok} {kids : List Tree}
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : name ∈ declaredBy c.f p) (outer : c.inner.contains name = false) :
    DeclarationSyntax c p (.node "let_stmt" [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) name := by
  refine ⟨⟨_, 1, .child (k := .node "ordinary_let_rhs" kids) ?_ rfl .here, by omega, .initializer kind⟩, bound, outer⟩
  show Tree.node "ordinary_let_rhs" kids ∈ [Tree.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]
  simp

#print axioms DeclarationSyntax.in_view

end Kernel.CallProof
