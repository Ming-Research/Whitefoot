import Whitefoot.OpStatements

/-!
# `ResultFactsSound` in three groups of rows

`ResultFactsSound` split by the rows it speaks of, so that the exact integer
rows, the other integer rows and the rows of `OpRowsFloat.lean` are proved
in three files at once: items 857 and 858 prove the three statements here,
and `resultFactsSound_of_groups` gives `ResultFactsSound` from them.
`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs", names each group's item.
-/

namespace Kernel

/-- `ResultFactsSound` at one row: each Result fact the row publishes holds of
the application it publishes it for. -/
def RowFactsSound (row : ScalarRow) : Prop :=
  ∀ (inv : Inventory) (o : Op) (targs tys : List Ty) (rt : Ty) (n : NanRule)
    (lay : Layouts) (c : FactCtx) (vs : List Owned) (v : Owned),
    o.select? inv [] targs tys = some (row, rt) → c.tys = tys → c.targs = targs → c.Admits vs →
      OperandsTyped inv tys vs → row.eval n o targs vs = some v →
        ∀ f ∈ row.facts o c, f.Holds inv [] n lay (appEnv tys vs rt v)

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

/-! ## The row a family selects -/

/-- An element `List.findSome?` gives some value for is one of the list's. -/
theorem mem_of_findSome? {α β : Type} {f : α → Option β} {b : β} :
    ∀ (l : List α), l.findSome? f = some b → ∃ a, a ∈ l ∧ f a = some b
  | [], h => by simp at h
  | a :: l, h => by
    cases ha : f a with
    | none =>
      have h' : l.findSome? f = some b := by simpa [List.findSome?, ha] using h
      obtain ⟨a', hm, h''⟩ := mem_of_findSome? l h'
      exact ⟨a', List.mem_cons.mpr (Or.inr hm), h''⟩
    | some b' =>
      have hb : b' = b := by simpa [List.findSome?, ha] using h
      subst hb
      exact ⟨a, List.mem_cons.mpr (Or.inl rfl), ha⟩

/-- The row a family selects is a row of the table that names the family,
and its Operand types cell admits the operand types with that Result type. -/
theorem Op.select?_some {inv : Inventory} {ctx : List Bound} {o : Op} {targs tys : List Ty}
    {row : ScalarRow} {rt : Ty} (h : o.select? inv ctx targs tys = some (row, rt)) :
    row ∈ scalarRows ∧ row.ops.contains o = true ∧ row.admits inv ctx o targs tys = some rt := by
  unfold Op.select? at h
  obtain ⟨row', hmem, hrow⟩ := mem_of_findSome? _ h
  cases ha : row'.admits inv ctx o targs tys with
  | none => simp [ha] at hrow
  | some rt' =>
    simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl⟩ := hrow
    unfold Op.rows at hmem
    rw [List.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2, ha⟩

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

/-- The three groups together give `ResultFactsSound`. -/
theorem resultFactsSound_of_groups :
    ResultFactsSoundExact → ResultFactsSoundIntOther → ResultFactsSoundRest → ResultFactsSound := by
  intro hE hO hR inv o targs tys row rt n lay c vs v hs
  obtain ⟨hmem, _, _⟩ := Op.select?_some hs
  rcases scalarRows_grouped row hmem with h | h | h
  · exact hE row h inv o targs tys rt n lay c vs v hs
  · exact hO row h inv o targs tys rt n lay c vs v hs
  · exact hR row h inv o targs tys rt n lay c vs v hs

end Kernel
