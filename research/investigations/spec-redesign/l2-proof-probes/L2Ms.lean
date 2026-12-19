import Lean

/-!
# Commands of the probes of item 504

`#ms tag in cmd` reports how long a command took, and `nats% t` is the
literal list of the value of `t : List Nat`, evaluated as it is elaborated.
-/

open Lean Elab Command Term Meta

/-- Elaborates a command and reports, as an error so that the summary of the
failed build shows it, how many milliseconds it took. -/
elab "#ms " tag:ident " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  let stop ← IO.monoMsNow
  logError m!"{tag.getId} took {stop - start} ms"

unsafe def evalNatsUnsafe (e : Expr) : MetaM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [levelZero]) (mkConst ``Nat)) e

@[implemented_by evalNatsUnsafe]
def evalNats (_e : Expr) : MetaM (List Nat) := throwError "not evaluated"

/-- The literal list of the value of a term of type `List Nat`. -/
elab "nats% " t:term : term => do
  let ty := mkApp (mkConst ``List [levelZero]) (mkConst ``Nat)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← evalNats e
  return toExpr v

unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [levelZero]) (mkConst ``String)) e

@[implemented_by evalStringsUnsafe]
def evalStrings (_e : Expr) : MetaM (List String) := throwError "not evaluated"

/-- The literal list of the value of a term of type `List String`. -/
elab "strs% " t:term : term => do
  let ty := mkApp (mkConst ``List [levelZero]) (mkConst ``String)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← evalStrings e
  return toExpr v
