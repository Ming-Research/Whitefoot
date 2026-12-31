module

public import Whitefoot.QuotientRows
public import Whitefoot.OpProof.Compose

/-! # Values of nested operation facts on a member path [OP-17]

An evaluation of a row reads the types of its operands. Thus the
intermediate shift needs type agreement as well as value agreement. -/

@[expose] public section


namespace Kernel.QuotientProof

variable {src : Source} {fr : RelFrame (siteRelSetting src)} {lay : Layouts} {env : FactEnv}
    {a b x y : Term}

/-- Compare a site's symbolic operand with the corresponding term of
the table application. Preserve absence as well as successful lookup. -/
structure OperandAt (fr : RelFrame (siteRelSetting src)) (lay : Layouts) (env : FactEnv)
    (a x : Term) : Prop where
  type : typeOf (siteRelSetting src) fr.tyOf a =
    (typeOf (factSetting (Inventory.of []) [] lay)
      (factFrame (Inventory.of []) [] lay env).tyOf x).map MT.owned
  value : evalVal (siteRelSetting src) fr a =
    evalVal _ (factFrame (Inventory.of []) [] lay env) x

private theorem binary_value (op : String) (left : OperandAt fr lay env a x)
    (right : OperandAt fr lay env b y) :
    evalVal _ fr (.row op [] (.cons a (.cons b .nil))) =
      evalVal _ (factFrame (Inventory.of []) [] lay env) (.row op [] (.cons x (.cons y .nil))) := by
  simp only [evalVal, typesOf, evalVals, left.type, right.type, left.value, right.value]
  let table := factFrame (Inventory.of []) [] lay env
  cases typeOf (factSetting (Inventory.of []) [] lay) table.tyOf x <;>
    cases typeOf (factSetting (Inventory.of []) [] lay) table.tyOf y <;>
    first | rfl | cases evalVal _ table x <;> cases evalVal _ table y <;> rfl

theorem quotient_value (left : OperandAt fr lay env a x) (right : OperandAt fr lay env b y) :
    evalVal _ fr (quotient a b) =
      evalVal _ (factFrame (Inventory.of []) [] lay env) (quotient x y) :=
  binary_value "/" left right

private theorem shift_type (inv : Inventory) (tys : List Ty) :
    opRowType inv [] "ishl" [] tys = opRowType (Inventory.of []) [] "ishl" [] tys := by
  simp only [opRowType, FactsExact.spell_ishl, Op.select?, rows_ishl]
  <;> rfl

theorem power_operand (t : IntTy) (right : OperandAt fr lay env b y) :
    OperandAt fr lay env (power t b) (power t y) := by
  have one : OperandAt fr lay env (tOne t) (tOne t) := ⟨rfl, rfl⟩
  refine ⟨?_, binary_value "ishl" one right⟩
  unfold power
  simp only [typeOf, typesOf, tOne, right.type]
  cases typeOf (factSetting (Inventory.of []) [] lay)
      (factFrame (Inventory.of []) [] lay env).tyOf y with
  | none => rfl
  | some ty =>
    exact congrArg (Option.map MT.owned)
      (shift_type (SiteTypes.read src).inv [.int t.bits t.signed, ty])

#print axioms power_operand
#print axioms quotient_value

end Kernel.QuotientProof

namespace Kernel.QuotientProof

/-- Local evidence for the exact occurrence after interval refinement.
Its arguments and result are those used by the scalar table. -/
structure Application (op : Op) (row : ScalarRow) (ctx : FactCtx) (vs : List Owned)
    (rt : Ty) (z : Owned) : Prop where
  selected : op.select? (Inventory.of []) [] ctx.targs ctx.tys = some (row, rt)
  admitted : ctx.Admits vs
  typed : OperandsTyped (Inventory.of []) ctx.tys vs
  evaluated : row.eval op ctx.targs vs = some z

theorem Application.holds {op : Op} {row : ScalarRow} {ctx : FactCtx} {vs : List Owned}
    {rt : Ty} {z : Owned} (run : Application op row ctx vs rt z) (lay : Layouts)
    {fact : ResultFact} (mem : fact ∈ row.stepFacts op ctx) :
    fact.Holds (Inventory.of []) [] lay (appEnv ctx.tys vs rt z) :=
  resultFactsSound _ _ _ _ _ _ lay ctx _ _ run.selected rfl rfl run.admitted run.typed run.evaluated fact mem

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
