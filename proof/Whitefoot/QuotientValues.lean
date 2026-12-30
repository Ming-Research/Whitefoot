import Whitefoot.QuotientRows
import Whitefoot.OpProof.Compose

/-! # Values of nested operation facts on a member path [OP-17]

An evaluation of a row reads the types of its operands. Thus the
intermediate shift needs type agreement as well as value agreement. -/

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
