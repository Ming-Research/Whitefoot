module

public import Lean
public meta import Lean
public import Whitefoot.Derive

@[expose] public section


section
open Lean Elab Term Meta

/-- The value of a term of type `Expr`, evaluated as native code. -/
meta unsafe def evalLitUnsafe (e : Expr) : MetaM Expr :=
  evalExpr Expr (mkConst ``Expr) e

@[implemented_by evalLitUnsafe]
meta def evalLit (_e : Expr) : MetaM Expr := throwError "not evaluated"

/-- The literal of the value of a term whose type has a `ToExpr` instance. -/
elab "lit% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let inst ← synthInstance (mkApp (mkConst ``ToExpr [Level.zero]) ty)
  evalLit (mkApp3 (mkConst ``ToExpr.toExpr [Level.zero]) ty inst e)

end

namespace Kernel

deriving instance Lean.ToExpr for Shape

end Kernel
