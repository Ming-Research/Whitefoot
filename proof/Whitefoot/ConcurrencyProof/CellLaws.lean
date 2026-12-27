import Whitefoot.ConcurrencyProof.CellRuns
import Whitefoot.OpProof.AccumulateOperands
import Whitefoot.SiteCells

/-! # The operation a cell is accumulated by

A cell of a derived site is accumulated by a row of the operation table that has
an accumulation identity at its type (`CellBy.family?`). Where the reader's
operation is the table's, the row that a statement evaluates combines the cell's
values as the family does (`combines_table`), and the family is lawful there
(`family_lawful`). An integer or a `Bool` owns no allocation, so its release does
nothing where its walk is empty (`plain_value`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L5's laws for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

namespace Kernel
namespace Varied

open Accumulate

/-- The values of a cell's type. -/
def CellTy.Values (t : CellTy) : Owned → Prop := HasType (Inventory.of []) t.ty

theorem combines_table {row : String} {o : Op} {t : CellTy} {e : Owned} {comb : Owned → Owned → Owned}
    {eval : List Owned → Except String Owned} (spelled : OpFamily.ofSpelling? row = some (.op o))
    (family : (CellBy.op o t).family? = some (.op e comb)) (agrees : ∀ vs, eval vs = tableOperation row [] vs)
    (left : Bool) : Combines left eval comb (CellTy.Values t) := by
  have family : Family.ofRow (Inventory.of []) o t.ty = some (.op e comb) := family
  obtain ⟨e', comb', same, laws, value, typed⟩ := accumulating_apply family
  obtain ⟨rfl, rfl⟩ : e = e' ∧ comb = comb' := by
    injection same with one two
    exact ⟨one, two⟩
  constructor
  · intro u d v hu h
    rw [agrees] at h
    have h := (tableOperation_ok spelled).mp h
    cases left with
    | true => exact (typed u d v h).mp hu
    | false => exact (typed d u v h).mpr hu
  · intro u d hu hd
    rw [agrees]
    refine (tableOperation_ok spelled).mpr ?_
    cases left with
    | true => exact value u d hu hd
    | false => exact (value d u hd hu).trans (congrArg some (laws.2.2.2.1 d u hd hu))

theorem family_lawful {how : CellBy} {family : Family} (h : how.family? = some family) {t : CellTy}
    (at_ : ∀ o t', how = .op o t' → t' = t) : family.Lawful (CellTy.Values t) := by
  cases how with
  | mark v =>
    cases h
    exact True.intro
  | op o t' =>
    obtain rfl := at_ o t' rfl
    have h : Family.ofRow (Inventory.of []) o t'.ty = some family := h
    obtain ⟨e, comb, rfl, laws, _⟩ := accumulating_apply h
    exact laws

theorem plain_value {o : Op} {t : CellTy} {family : Family} (h : (CellBy.op o t).family? = some family)
    {walk : Owned → List ObjId} (quiet : ∀ v, CellTy.Values t v → walk v = []) :
    ∀ v, CellTy.Values t v → Plain walk v := fun v typed =>
  ⟨accumulated_plain (o := o) (fam := family) (own := []) (t := t.ty) h typed, quiet v typed⟩

end Varied
end Kernel
