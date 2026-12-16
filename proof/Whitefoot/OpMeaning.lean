import Whitefoot.OpTable
import Whitefoot.Judgments
import Whitefoot.Prelude.Maps

/-!
# What a result fact means (OP-17)

A result fact is a relation of chapter 10 about the result r and the operand
values [REL-1], so it means what part L7's evaluation gives it (`evalRel`),
in a setting whose operation rows are the table's own (`factSetting`) and a
frame whose roots are the operands, the result and, for a window row, the
windows before and after the step.
-/

namespace Kernel

/-- A numeric type a relation names in a row's type arguments. -/
def primNamed (x : String) : Option Ty :=
  (NumTy.all.map NumTy.ty).find? fun t => tyName t == x

/-- The opaque type with a retained-storage measure [TYPE-12]. -/
def keySetTy : Ty := Ty.prelude "KeySet"

/-- A measure has the same value in an expression and in a contract.
The two measures of a key set have no corresponding window layout. -/
def measureValue (lay : Layouts) (t : Ty) (m : String) (w : Owned) : Option Int :=
  match lay t with
  | some L => L.measure w m
  | none => if Ty.beq t keySetTy then Prelude.KeySet.measure w m else none

/-- The setting a row's facts are read in: L3's types, the operation table's
rows at a NaN rule, and the measures of windows and key sets. It
has no references, no named consts and no invariants, which no fact reads. -/
def factSetting (inv : Inventory) (ctx : List Bound) (n : NanRule) (lay : Layouts) : RelSetting where
  Ty := Ty
  sameTy := Ty.beq
  named := primNamed
  int := Ty.int
  isInteger t :=
    match t with
    | .int .. => true
    | _ => false
  unsigned t :=
    match t with
    | .int _ false => true
    | _ => false
  isEquality := decideEq inv ctx
  variants t := (inv.declOf t).map fun d => d.variants.map (·.name)
  field _ _ := none
  payloadField _ _ _ := none
  accessible _ _ := true
  referent _ := none
  element := elementType inv
  slot _ _ _ := none
  hasMeasure t m :=
    match lay t with
    | some L => m == "len" || m == "cap" || (m == "head" && L.head.isSome)
    | none => Ty.beq t keySetTy && (m == "len" || m == "bytes")
  measure := measureValue lay
  History := Unit
  refValid _ _ := true
  rowType := opRowType inv ctx
  rowTotal := opRowTotal ctx
  rowQuery := opRowQuery
  rowValue := opRowValue n
  constant _ := none
  Carried := Unit
  carries _ := []

/-- The values a fact reads, by name, each with its value and its type. -/
abbrev FactEnv := List (String × Owned × Ty)

/-- The frame of an environment: each name a root holding its value. -/
def factFrame (inv : Inventory) (ctx : List Bound) (n : NanRule) (lay : Layouts) (env : FactEnv) :
    RelFrame (factSetting inv ctx n lay) :=
  { entry := {}, now := {}, history := (),
    roots := env.map fun (x, v, t) => { name := x, root := .binding ([], 0) x, held := .owned v, ty := t } }

/-- The environment with r the payload of the `Ok` variant its result holds. -/
def okEnv (env : FactEnv) (z : Owned) : FactEnv :=
  let t : Ty :=
    match List.lookup "r" env with
    | some (_, .named _ (ok :: _) _) => ok
    | _ => .unit
  ("r", z, t) :: env.filter (·.1 != "r")

/-- Whether a relation holds in an environment. -/
def relHolds (inv : Inventory) (ctx : List Bound) (n : NanRule) (lay : Layouts) (env : FactEnv) (r : Rel) :
    Prop :=
  evalRel (factSetting inv ctx n lay) (factFrame inv ctx n lay env) r = some true

-- spec OP-17 c0e14bbdf09be2bc
-- spec OP-17 960567f852ff252e
-- spec OP-17 9df09baf5e3b3f59
-- spec OP-17 813fe054734e5ff0
-- spec OP-17 0ba4dc0190d3669f
/-- What a result fact says of an application, a relation about r and the
operand values [REL-1] in one of four forms: a fact written plainly holds of
every application; a fact after "when C" is published only when C held at
the step, so it holds once published; a fact after "when G" holds where G
holds, the derivation judging G wherever it reads the clause; a family holds
at every j, the derivation instantiating it at each j a literal of its
problem compares the fact's value with [DER-1]. A fact on the edge that
selects `Ok` holds of its payload. -/
def ResultFact.Holds (inv : Inventory) (ctx : List Bound) (n : NanRule) (lay : Layouts) :
    ResultFact → FactEnv → Prop
  | .plain r, env => relHolds inv ctx n lay env r
  | .whenC c f, env => c = true → ResultFact.Holds inv ctx n lay f env
  | .whenG g f, env => relHolds inv ctx n lay env g → ResultFact.Holds inv ctx n lay f env
  | .family f, env => ∀ j, ResultFact.Holds inv ctx n lay (f j) env
  | .onOk f, env =>
    ∀ z, (List.lookup "r" env).map (·.1) = some (okValue z) → ResultFact.Holds inv ctx n lay f (okEnv env z)

/-- The environment of an application of a value row: each operand named a,
b and c in order, with its value and type, and r its result. -/
def appEnv (tys : List Ty) (vs : List Owned) (rt : Ty) (r : Owned) : FactEnv :=
  ("r", r, rt) :: ((List.range vs.length).zip (vs.zip tys)).map fun (i, v, t) => (opdName i, v, t)

/-- The operand names of a window row's operands, in order. -/
def WinOp.names : WinOp → List String
  | .placeBack | .placeFront => ["w", "v"]
  | .takeBack | .takeFront | .clear | .freeEmpty => ["w"]
  | .insertAt => ["w", "i", "v"]
  | .removeAt => ["w", "i"]
  | .append => ["dst", "src"]
  | .splitOff => ["src", "i", "dst"]
  | .grow | .growPaged => ["w", "c"]

/-- The environment of an application of a window row: each operand by its
name, a cell's content standing for the cell, and each window the row leaves
after the step under its name primed. -/
def winEnv (row : WindowRow) (tys : List Ty) (vs : List Owned) (res : WinResult) : FactEnv :=
  let content := fun (t : Ty) (v : Owned) =>
    if row.boxed then ((boxContent t).getD t, (unbox v).getD v) else (t, v)
  let before := ((row.op.names.zip (vs.zip tys))).map fun (x, v, t) =>
    let (t', v') := content t v
    (x, v', t')
  let windowsLeft := (row.op.names.zip tys).filter fun (_, t) =>
    (shapeOf t).isSome || (boxContent t).isSome
  let after := (windowsLeft.zip res.windows).map fun ((x, t), v) =>
    let (t', v') := content t v
    (x ++ "'", v', t')
  before ++ after

end Kernel
