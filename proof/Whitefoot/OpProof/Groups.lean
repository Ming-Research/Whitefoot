module

public import Whitefoot.OpProof.Common

/-!
# `ResultFactsSound` in three groups of rows

`ResultFactsSound` is split into the exact integer rows, the other integer
rows and the rows of `OpRowsFloat.lean`. `FactsExact.lean` and
`FactsOther.lean` prove the groups, and `Compose.lean` discharges the hull
premises and uses `rowFactsSound_of_groups` to cover the whole table.
`RowFactsSound`, `ResultFactsSound` at one row's facts cell, is in
`Common.lean`; `Singles.lean` proves the facts at operands of one value for
every row at once.
-/

@[expose] public section


namespace Kernel

/-- `ResultFactsSound` at each of a list of rows. -/
def ResultFactsSoundOn (rows : List ScalarRow) : Prop := ∀ row ∈ rows, RowFactsSound row

/-- The exact integer rows, with their domain queries and checked rows. -/
def exactRows : List ScalarRow :=
  [rowAdd, rowSub, rowMul, rowDiv, rowRem, rowIneg, rowIabs, rowIshl, rowIshr,
   rowDefined2, rowDefined1, rowDefinedShift, rowChecked3, rowCheckedDiv, rowChecked1]

/-- The other integer rows: wrapping, saturating, bitwise, rotating, counting
and ordering. -/
def intOtherRows : List ScalarRow :=
  [rowAddWrap, rowSubWrap, rowMulWrap, rowInegWrap, rowIabsWrap, rowIshlWrap, rowIshrWrap,
   rowAddSat, rowSubSat, rowMulSat, rowImin, rowImax, rowImulhi, rowIand, rowIor, rowIxor,
   rowInot, rowIrot, rowIpopcount, rowIclz, rowIctz, rowIbswap, rowOrder]

/-- The rows of `OpRowsFloat.lean`: value equality, reinterpretation, the
float and Boolean rows and the conversions. -/
def restRows : List ScalarRow :=
  [rowEq, rowReinterpretInt, rowReinterpretFloat, rowFArith, rowFsqrt, rowFfma, rowFneg, rowFabs,
   rowFcopysign, rowFminmax, rowFround, rowFrem, rowFcmp, rowFne, rowFconst, rowBool2, rowBnot,
   rowCvtSame, rowCvtIntInt, rowCvtIntFloat, rowCvtFloatInt, rowCvtF32F64, rowCvtF64F32,
   rowCvtChecked, rowCvtDefined, rowCvtWrap, rowCvtNearest]

/-- `ResultFactsSound` at the exact integer rows. -/
def ResultFactsSoundExact : Prop := ResultFactsSoundOn exactRows

/-- `ResultFactsSound` at the other integer rows. -/
def ResultFactsSoundIntOther : Prop := ResultFactsSoundOn intOtherRows

/-- `ResultFactsSound` at the rows of `OpRowsFloat.lean`. -/
def ResultFactsSoundRest : Prop := ResultFactsSoundOn restRows

/-! ## The three groups cover the table -/

/-- Every row of the table is in one of the three groups. -/
theorem scalarRows_grouped :
    ∀ row ∈ scalarRows, row ∈ exactRows ∨ row ∈ intOtherRows ∨ row ∈ restRows := by
  intro row h
  simp only [scalarRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [exactRows, intOtherRows, restRows]

/-- The three groups together give `RowFactsSound` at every row. -/
theorem rowFactsSound_of_groups (hE : ResultFactsSoundExact) (hO : ResultFactsSoundIntOther)
    (hR : ResultFactsSoundRest) : ∀ row ∈ scalarRows, RowFactsSound row := by
  intro row hmem
  rcases scalarRows_grouped row hmem with h | h | h
  · exact hE row h
  · exact hO row h
  · exact hR row h

end Kernel
