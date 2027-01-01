module

public import Whitefoot.ReadProgram.CallIdentity

/-! # The first callee token through rewriting -/

@[expose] public section

namespace Kernel.ReadRecords

open DeliveryProof Ebnf

/-- A package name may precede the member. In all other alternatives
the first token is a direct child of the callee. -/
theorem callee_first {ks : List Tree} (h : Good (.node "callee" ks)) :
    ∃ t rest, ks = .leaf t :: rest ∨ ∃ more, ks = .node "pack_use" (.leaf t :: more) :: rest := by
  have s := h.rhs (q := "callee") rfl (e := .alt [.term .opname,
    .seq [.term .ident, .opt (.seq [k "::", r "callee_path"])],
    .seq [.alt [k "pkg", k "std"], k "::", r "callee_path"],
    .seq [r "pack_use", .opt (.seq [k "::", .alt [.term .ident, .term .typeid]])]]) (by decide +kernel)
  change Shapes _ ks at s
  obtain ⟨x, hx, hs⟩ := inv_alt s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl, _⟩ := inv_term hs
    exact ⟨t, [], .inl rfl⟩
  · obtain ⟨t, rest, rfl, _, _⟩ := seq_term hs
    exact ⟨t, rest, .inl rfl⟩
  · obtain ⟨a, b, rfl, ha, _⟩ := inv_seqCons hs
    obtain ⟨y, hy, term⟩ := inv_alt ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> obtain ⟨t, rfl, _⟩ := inv_term term <;> exact ⟨t, b, .inl rfl⟩
  · obtain ⟨ls, rest, rfl, _⟩ := seq_ref hs
    have mem : Tree.node "pack_use" ls ∈ (Tree.node "callee" (.node "pack_use" ls :: rest)).kids :=
      List.mem_cons_self
    have good := h.kid mem (by change "pack_use" ≠ ""; decide)
    have pack := good.rhs (q := "pack_use") rfl (e := .seq [.term .typeid, .opt (r "targs")])
      (by decide +kernel)
    change Shapes _ ls at pack
    obtain ⟨t, more, rfl, _, _⟩ := seq_term pack
    exact ⟨t, rest, .inr ⟨more, rfl⟩⟩

end Kernel.ReadRecords

namespace Kernel.ReadProgram

private theorem leaf_span (e : Setting) (t : Tok) :
    ∃ u, (leafOut e t).toks = [u] ∧ u.start = t.start ∧ u.stop = t.stop := by
  unfold leafOut
  split
  · split <;> exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩

private theorem pack_start (e : Setting) (a : Around) (fuel : Nat) (t : Tok) (more : List Tree) :
    ∃ u tail, (rewrite e fuel a (.node "pack_use" (.leaf t :: more))).toks = u :: tail ∧
      u.start = t.start := by
  cases fuel with
  | zero => exact ⟨t, _, rfl, rfl⟩
  | succ fuel =>
    obtain ⟨u, eq, start, _⟩ := leaf_span e t
    refine ⟨u, ?_⟩
    simp [rewrite, Out.join, eq, start]

/-- The ordinary rewrite of a prelude callee preserves its start even
if type arguments in the rest of the name change length. -/
theorem callee_start {ks : List Tree} (good : ReadRecords.Good (.node "callee" ks))
    (e : Setting) (a : Around) (fuel : Nat) :
    ∃ t u tail, (Tree.node "callee" ks).tokens.head? = some t ∧
      (rewrite e fuel a (.node "callee" ks)).toks = u :: tail ∧ u.start = t.start := by
  obtain ⟨t, rest, rfl | ⟨more, rfl⟩⟩ := ReadRecords.callee_first good
  · cases fuel with
    | zero => exact ⟨t, t, _, rfl, rfl, rfl⟩
    | succ fuel =>
      obtain ⟨u, eq, start, _⟩ := leaf_span e t
      refine ⟨t, u, ?_⟩
      simp [rewrite, Out.join, eq, start, Tree.tokens, Tree.tokensList]
  · cases fuel with
    | zero => exact ⟨t, t, _, rfl, rfl, rfl⟩
    | succ fuel =>
      obtain ⟨u, tail, eq, start⟩ := pack_start e a fuel t more
      refine ⟨t, u, ?_⟩
      rw [rewrite]
      simp [clauseProductions, Out.join, eq, start, Tree.tokens, Tree.tokensList]

/-- A single installed name in place of a qualified callee has the
same first byte, even though its stop covers the complete path. -/
theorem instance_start {ks : List Tree} (good : ReadRecords.Good (.node "callee" ks))
    (name : String) :
    ∃ t u, (Tree.node "callee" ks).tokens.head? = some t ∧
      (inPlace (Tree.node "callee" ks).tokens [(.lower, name)]).toks = [u] ∧ u.start = t.start := by
  obtain ⟨t, rest, rfl | ⟨more, rfl⟩⟩ := ReadRecords.callee_first good <;>
    exact ⟨t, _, rfl, rfl, rfl⟩

end Kernel.ReadProgram
