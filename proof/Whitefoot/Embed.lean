import Lean

/-!
# Literal data computed as a file is elaborated

`nats% t` is the literal list of the value of a term `t : List Nat`, and
`strs% t` the literal list of the value of a term `t : List String`: the term
is evaluated as native code when the file is elaborated, and its value is
inserted in its place as a literal. The kernel then checks whatever a proof
needs of the literal, so the evaluation is trusted for nothing.

The declarations here are tools of elaboration, not part of the model: the
literals the elaborators insert are plain data and refer to none of them.
They are in the library `Whitefoot`, whose modules are precompiled, so that
the elaborators run as native code, and `StandardAxioms` checks them as it
checks every declaration of the library. A library of their own would change
`proof/lakefile.lean`, which names the kept Lake build directory a run of
the proofs restores (`.github/workflows/proof.yml`), so that the next run
would build every module from nothing.
-/

open Lean Elab Term Meta

/-- The value of a term of type `List Nat`, evaluated as native code. -/
unsafe def evalNatsUnsafe (e : Expr) : MetaM (List Nat) :=
  evalExpr (List Nat) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) e

@[implemented_by evalNatsUnsafe]
def evalNats (_e : Expr) : MetaM (List Nat) := throwError "not evaluated"

/-- The literal list of the value of a term of type `List Nat`. -/
elab "nats% " t:term : term => do
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← evalNats e
  return toExpr v

/-- The value of a term of type `List String`, evaluated as native code. -/
unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e

@[implemented_by evalStringsUnsafe]
def evalStrings (_e : Expr) : MetaM (List String) := throwError "not evaluated"

/-- The literal list of the value of a term of type `List String`. -/
elab "strs% " t:term : term => do
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← evalStrings e
  return toExpr v
