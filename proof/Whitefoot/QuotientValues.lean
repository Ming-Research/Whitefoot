module

public import Whitefoot.QuotientRows
public import Whitefoot.OperationFacts

/-! # Values of nested operation facts on a member path [OP-17]

The quotient of a remainder and the power of a right shift have no
stored names. Their clauses still state one value in the same frame. -/

@[expose] public section


namespace Kernel.QuotientProof

theorem checked_remainder_at {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .remChecked rowCheckedDiv ctx vs rt (okValue z))
    (ha : Argument a) (hb : Argument b)
    (left : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) a (tOpd 0))
    (right : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) b (tOpd 1))
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .remChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = some (v, "Ok") ∧ holdsRange _ fr c := by
  obtain ⟨source, eq, routed⟩ := checked_remainder_source occ ctx v a b mem bound
  have table := run.holds lay source
  rw [eq]
  exact ⟨routed, nested_holds (divisor := tOpd 1) (table z rfl) ha hb left.value right.value
    (quotient_value left right)⟩

theorem shifted_at {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .ishr rowIshr ctx vs rt z)
    (ha : Argument a) (hb : Argument b)
    (left : OperandAt fr lay (appEnv ctx.tys vs rt z) a (tOpd 0))
    (right : OperandAt fr lay (appEnv ctx.tys vs rt z) b (tOpd 1))
    (mem : (Stated.range c, route) ∈ (rowIshr.stepFacts .ishr ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = none ∧ holdsRange _ fr c := by
  obtain ⟨t, _, _, source, eq, routed⟩ := shifted_source occ ctx v a b mem bound
  have divisor := power_operand t right
  rw [eq]
  exact ⟨routed, shift_holds t (run.holds lay source) ha hb left.value divisor.value
    (quotient_value left divisor)⟩

#print axioms checked_remainder_at
#print axioms shifted_at

end Kernel.QuotientProof

namespace Kernel.QuotientProof

theorem division_at {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .div rowDiv ctx vs rt z)
    (ha : Argument a) (hb : Argument b) (fresh : v ≠ "%quotient bound")
    (left : OperandAt fr lay (appEnv ctx.tys vs rt z) a (tOpd 0))
    (right : OperandAt fr lay (appEnv ctx.tys vs rt z) b (tOpd 1))
    (result : evalVal _ fr (.name v) =
      evalVal _ (factFrame (Inventory.of []) [] lay (appEnv ctx.tys vs rt z)) tR)
    (mem : (Stated.range c, route) ∈ (rowDiv.stepFacts .div ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = none ∧ holdsRange _ fr c := by
  obtain ⟨source, eq, routed⟩ := division_source occ ctx v a b mem bound
  rw [eq]
  exact ⟨routed, division_holds (x := tOpd 0) (y := tOpd 1) (resultTerm := tR)
    (run.holds lay source) ha hb (.named fresh) left.value right.value result⟩

theorem remainder_at {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .rem rowRem ctx vs rt z)
    (ha : Argument a) (hb : Argument b)
    (left : OperandAt fr lay (appEnv ctx.tys vs rt z) a (tOpd 0))
    (right : OperandAt fr lay (appEnv ctx.tys vs rt z) b (tOpd 1))
    (mem : (Stated.range c, route) ∈ (rowRem.stepFacts .rem ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = none ∧ holdsRange _ fr c := by
  obtain ⟨source, eq, routed⟩ := remainder_source occ ctx v a b mem bound
  rw [eq]
  exact ⟨routed, nested_holds (divisor := tOpd 1) (run.holds lay source) ha hb
    left.value right.value (quotient_value left right)⟩

theorem checked_division_at {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts}
    {ctx : FactCtx} {vs : List Owned} {rt : Ty} {z : Owned} {a b : Term}
    {occ : Occurrence} {v : String} {c : RangeClause} {route : Option (String × String)}
    (run : Application .divChecked rowCheckedDiv ctx vs rt (okValue z))
    (ha : Argument a) (hb : Argument b) (fresh : v ≠ "%quotient bound")
    (left : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) a (tOpd 0))
    (right : OperandAt fr lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z) b (tOpd 1))
    (result : evalVal _ fr (.payload (.name v) "Ok" "value") =
      evalVal _ (factFrame (Inventory.of []) [] lay (okEnv (appEnv ctx.tys vs rt (okValue z)) z)) tR)
    (mem : (Stated.range c, route) ∈ (rowCheckedDiv.stepFacts .divChecked ctx).flatMap
      (resultClauses occ v [a, b] [] false)) (bound : c.binders ≠ []) :
    route = some (v, "Ok") ∧ holdsRange _ fr c := by
  obtain ⟨source, eq, routed⟩ := checked_division_source occ ctx v a b mem bound
  have table := run.holds lay source
  rw [eq]
  exact ⟨routed, division_holds (x := tOpd 0) (y := tOpd 1) (resultTerm := tR)
    (table z rfl) ha hb (.payload fresh) left.value right.value result⟩

#print axioms division_at
#print axioms remainder_at
#print axioms checked_division_at

end Kernel.QuotientProof
