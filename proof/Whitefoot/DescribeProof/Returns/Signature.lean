import Whitefoot.DescribeProof.Returns.Compared
import Whitefoot.StateCallsAgree
import Whitefoot.StateProof.Entry

/-!
# The comparison at a declaration and at the call

The entry signature records which parameters are ranges. The call's
signature omits that list. The comparison takes the projection from
the argument value and needs only the types of the entry nodes, so the
mode of a formal does not affect the result.
-/

namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {sig other : EntrySig σ}

private theorem shape_for (formed : sig.formed = true) (same : other.params = sig.params) :
    EntryShape σ other sig.params (entryRoots σ other) := by
  obtain ⟨pw, names, refs⟩ := params_apart formed
  rw [entryRoots_eq, same]
  exact entryShape other sig.params [] {} pw names (fun p hp => (refs p hp).2)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun f hf => by cases hf⟩

private theorem node_types (ps : List (String × σ.Ty × Bool)) (x : String) :
    let read := fun (ns : List (SNode σ)) => (ns.find? (·.name == x)).map (·.ty)
    read (ps.flatMap (paramNodes σ sig)) = read (ps.flatMap (paramNodes σ other)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, ty, ref⟩ := p
    cases ref <;> cases h : σ.referent ty <;>
      simp only [List.flatMap_cons, paramNodes, h, List.cons_append, List.nil_append, List.find?_cons]
    all_goals repeat' first | exact ih | rfl | split

private theorem map_groups {α β γ : Type} (xs : List α) (f g : α → β) (l r : β → Option γ)
    (same : ∀ x ∈ xs, l (f x) = r (g x)) :
    (xs.map f).mapM l = (xs.map g).mapM r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.mapM_cons, List.mapM_cons, same x List.mem_cons_self,
      ih fun y hy => same y (List.mem_cons_of_mem _ hy)]

/-- Compare only the carried clauses of reference parameters. In
particular, the declaration may list invariants of the result. -/
theorem comparison_signature (formed : sig.formed = true) (same : other.params = sig.params)
    (name : other.fn = sig.fn) (contract : other.contract = sig.contract)
    (carried : ∀ p ∈ sig.params, p.2.2 = true → ∀ k,
      (invariantPositions σ.toRelSetting other.ctx).filterMap (carriedAt σ p.1 k) =
        (invariantPositions σ.toRelSetting sig.ctx).filterMap (carriedAt σ p.1 k))
    (s : Store) (params : List (RootEntry σ.toRelSetting)) :
    comparisonParts σ other s params = comparisonParts σ sig s params := by
  have entry := entryRoots_shape formed
  have call := shape_for formed same
  have types : (entryRoots σ other).tyOf = (entryRoots σ sig).tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [call.nodes, entry.nodes]
    exact node_types _ x
  unfold comparisonParts
  dsimp only
  congr 1
  rw [call.known, entry.known]
  apply map_groups
  intro p hp
  obtain ⟨mem, ref⟩ := List.mem_filter.mp hp
  have clauses := carried p (List.mem_reverse.mp mem) ref
  have d : formalReads σ other p.1 = { formalReads σ sig p.1 with mode := other.ranges.lookup p.1 } := by
    have req : (formalReads σ other p.1).requirements = (formalReads σ sig p.1).requirements := by
      rw [formalReads_requirements, formalReads_requirements, contract]
      unfold clauseReads
      rw [clauses]
    have post : (formalReads σ other p.1).postconditions = (formalReads σ sig p.1).postconditions := by
      rw [formalReads_postconditions, formalReads_postconditions, contract]
      unfold clauseReads
      rw [clauses]
    generalize h : formalReads σ other p.1 = a at req post ⊢
    have base : a = { formalReads σ sig p.1 with
        mode := other.ranges.lookup p.1
        requirements := a.requirements
        postconditions := a.postconditions } := by
      rw [← h]
      simp only [formalReads, same, name, contract]
    rw [req, post] at base
    exact base
  dsimp only
  rw [d]
  simp only [frozenIndex, types]
  rfl

end Kernel.DescribeProof.Returns
