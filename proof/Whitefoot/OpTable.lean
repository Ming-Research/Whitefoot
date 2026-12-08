import Whitefoot.OpRowsFloat
import Whitefoot.OpWindows
import Whitefoot.RelMeaning
import Whitefoot.Step

/-!
# The operation table (OP-17)

The table's data rows in order, each family's rows, applying a family to
operand values, and what the table gives the rest of the model: the
operation rows of the relation language's interface (`RelSetting`'s
`rowType`, `rowTotal`, `rowQuery` and `rowValue`, part L7), a step that
applies a family for the construct table's rows (part L2), and the families
an overlapped run reduces by (`Family`, part L1).
-/

namespace Kernel

-- spec OP-17 807ad4b45c7e3fc7
/-- The data rows from `+` to `cvt.nearest`, in the table's order. With
`windowRows` they are the complete inventory of operations. -/
def scalarRows : List ScalarRow :=
  [rowAdd, rowSub, rowMul, rowDiv, rowRem, rowIneg, rowIabs, rowIshl, rowIshr,
   rowAddWrap, rowSubWrap, rowMulWrap, rowInegWrap, rowIabsWrap, rowIshlWrap, rowIshrWrap,
   rowDefined2, rowDefined1, rowDefinedShift, rowChecked3, rowCheckedDiv, rowChecked1,
   rowAddSat, rowSubSat, rowMulSat, rowImin, rowImax, rowImulhi, rowIand, rowIor, rowIxor,
   rowInot, rowIrot, rowIpopcount, rowIclz, rowIctz, rowIbswap, rowEq, rowOrder,
   rowReinterpretInt, rowReinterpretFloat, rowFArith, rowFsqrt, rowFfma, rowFneg, rowFabs,
   rowFcopysign, rowFminmax, rowFround, rowFrem, rowFcmp, rowFne, rowFconst, rowBool2, rowBnot,
   rowCvtSame, rowCvtIntInt, rowCvtIntFloat, rowCvtFloatInt, rowCvtF32F64, rowCvtF64F32,
   rowCvtChecked, rowCvtDefined, rowCvtWrap, rowCvtNearest]

/-- The data rows from `place_back` to `free_empty`, in the table's order. -/
def windowRows : List WindowRow :=
  [winPlaceBack, winTakeBack, winInsertAt, winRemoveAt, winAppend, winSplitOff, winGrow,
   winGrowPaged, winPlaceFront, winTakeFront, winClear, winFreeEmpty]

/-- A family's rows, in the table's order: one for most families, six for
`cvt` and two for `reinterpret`. -/
def Op.rows (o : Op) : List ScalarRow := scalarRows.filter (·.ops.contains o)

/-- A window family's row. -/
def WinOp.row (w : WinOp) : Option WindowRow := windowRows.find? (·.op == w)

/-- Whether a family is a domain query [OP-17]. -/
def Op.isQuery : Op → Bool
  | .addDefined | .subDefined | .mulDefined | .divDefined | .remDefined
  | .inegDefined | .iabsDefined | .ishlDefined | .ishrDefined | .cvtDefined => true
  | _ => false

/-- The row of a family that the written type arguments and the operand types
select, with its Result type: the first of its rows whose Operand types cell
they meet. -/
def Op.select? (inv : Inventory) (ctx : List Bound) (o : Op) (targs tys : List Ty) :
    Option (ScalarRow × Ty) :=
  o.rows.findSome? fun row => (row.admits inv ctx o targs tys).map (row, ·)

-- spec OP-17 63f0fb5d26fd7bdf
/-- A family applied to operand values: the row whose Operand types the values
have, applied with no test of its domain, so that outside the Domain there is
no value and a step that applies it is not defined (`Op.step`): no runtime
test, trap or fallback is added. -/
def Op.apply (n : NanRule) (o : Op) (targs : List Ty) (vs : List Owned) : Option Owned :=
  match o.rows.find? (fun row => (row.decode o targs vs).isSome) with
  | some row => row.eval n o targs vs
  | none => none

/-- Whether the Domain of a family's row holds at operand values: the row whose
Operand types the values have, and `none` where no row takes them. -/
def Op.domainAt (o : Op) (targs : List Ty) (vs : List Owned) : Option Bool :=
  match o.rows.find? (fun row => (row.decode o targs vs).isSome) with
  | some row => row.domainAt o targs vs
  | none => none

/-- Whether a family is a checked row [OP-17]. -/
def Op.isChecked : Op → Bool
  | .addChecked | .subChecked | .mulChecked | .divChecked | .remChecked
  | .inegChecked | .iabsChecked | .cvtChecked => true
  | _ => false

/-- Whether a value is the `Err` variant of the prelude's `Result`. -/
def isErrValue : Owned → Bool
  | .agg false 1 (.full _ .nil) => true
  | _ => false

/-- A step of a construct table row that applies a family to the values its
accesses gave and goes on from the result: where the row's Domain does not
hold at them, the step is not defined (`Row.outside`). The construct table's
rows (part L2) take this. -/
def Op.step {P : Type} (n : NanRule) (o : Op) (targs : List Ty) (vs : List Owned) (k : Owned → Row P) :
    Row P :=
  match o.apply n targs vs with
  | some v => k v
  | none => .outside s!"the domain of {o.spelling}'s row does not hold at its operands"

/-! ## What the table gives the relation language (L7) -/

/-- A value a relation reads as a value of a type: an integer, which a
relation reads as its mathematical value alone, takes the type's width and
signedness. -/
def valAt : Ty → Val → Option Owned
  | .int b s, .int z => some (.int b s z)
  | _, .other v => some v
  | _, _ => none

/-- `RelSetting.rowType`: a row's Result type at its written type arguments
and its operand types, when a row of the family a spelling names admits
them. -/
def opRowType (inv : Inventory) (ctx : List Bound) (r : String) (targs tys : List Ty) : Option Ty :=
  match OpFamily.ofSpelling? r with
  | some (.op o) => (o.select? inv ctx targs tys).map (·.2)
  | _ => none

-- spec OP-17 7f72a885b5ed60d0
/-- Whether a family's Domain is always at its written type arguments, under
the bounds of the type parameters in scope: the Domain of the row they
select, and for a conversion whose endpoints include a type parameter, always
exactly when it is always at every pair the parameters' bounds admit. -/
def Op.totalAt (ctx : List Bound) (o : Op) (targs : List Ty) : Bool :=
  match o, targs with
  | .cvt, [ts, td] =>
    let ps := convPairs ctx ts td
    !ps.isEmpty && ps.all fun (s, d) => cvtAlways s d
  | _, _ =>
    match o.rows.find? (·.selects ctx o targs) with
    | some row => row.always o targs
    | none => false

/-- `RelSetting.rowTotal`: whether the Domain of the row the type arguments
select is always, under the bounds of the type parameters in scope. -/
def opRowTotal (ctx : List Bound) (r : String) (targs : List Ty) : Bool :=
  match OpFamily.ofSpelling? r with
  | some (.op o) => o.totalAt ctx targs
  | _ => false

/-- `RelSetting.rowQuery`: whether a spelling names a domain query. -/
def opRowQuery (r : String) : Bool :=
  match OpFamily.ofSpelling? r with
  | some (.op o) => o.isQuery
  | _ => false

/-- `RelSetting.rowValue`: a row's Result value at its type arguments, its
operand types and its operand values, where its Domain admits them. -/
def opRowValue (n : NanRule) (r : String) (targs tys : List Ty) (vs : List Val) : Option Val :=
  match OpFamily.ofSpelling? r with
  | some (.op o) =>
    if tys.length == vs.length then
      match (tys.zip vs).mapM fun (t, v) => valAt t v with
      | some os => (o.apply n targs os).map Val.ofOwned
      | none => none
    else none
  | _ => none

/-! ## Accumulation (PAR-4, part L12) -/

/-- The family an overlapped run reduces a cell of type `t` by, through a
family whose row takes `t` as both operands and result and has an
accumulation identity at `t`: the identity, and the row's value as the
combination. Such a row is total (`AccumulationIdentityLaws`), so the
combination never meets its Domain; the first operand stands where the
values are not of `t`. -/
def Family.ofRow (inv : Inventory) (o : Op) (t : Ty) : Option Family :=
  match o.select? inv [] [] [t, t] with
  | some (row, rt) =>
    if rt == t then
      (row.identity o t).map fun e =>
        Family.op e fun x y => (row.eval NanRule.canonical o [] [x, y]).getD x
    else none
  | none => none

end Kernel
