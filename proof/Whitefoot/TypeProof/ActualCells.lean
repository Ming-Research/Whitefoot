module

public import Whitefoot.OpProof.Values
public import Whitefoot.OpProof.Windows
public import Whitefoot.TypeProof.Cells
public import Whitefoot.TypeProof.Segments
public import Whitefoot.TypeProof.Subscripts

/-! # The cells the machine is given

`actualCells` answers each question of `TypeCells` from the type property
table. Its owned parts are the table's `ownedStepTys`, in the same order: a
row whose release ends a handle owns no part, and the one enum whose tag
order differs from its written order, `Bool`, has no payload. -/

@[expose] public section


namespace Kernel
namespace L3.ActualCells

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
  {lengths : Owned → Option (List Nat)}

/-- A row releases a handle only where its value has no owned part. -/
def HandleRow (r : TypeRow) : Prop :=
  r.release = .handle → r.parts = .stateReached ∨ r.parts = .valueReached ∨ r.parts = .noStep

private theorem named_handle {r : TypeRow} (h : namedRow id cs = some r) : HandleRow r := by
  unfold namedRow at h
  split at h <;> (try split at h) <;> cases h <;> unfold HandleRow <;> decide

private theorem handle_row (inv : Inventory) (id : DeclId) (ts : List Ty) (cs : List CArg)
    (fs : List FnTy) : HandleRow (rowOf inv (.named id ts cs fs)) := by
  rw [rowOf]
  cases named : namedRow id cs with
  | some r => exact named_handle named
  | none =>
    cases inv.find? id with
    | none => show HandleRow Rows.struct_; unfold HandleRow; decide
    | some d =>
      show HandleRow (classRow d)
      unfold classRow
      split
      · unfold HandleRow; decide
      · split
        · unfold HandleRow; decide
        · split <;> unfold HandleRow <;> decide

/-- The payload fields in the order of a value's tag are the declared ones. -/
private theorem tagged_fields (program : ProgramInventory inv) {d : Decl} (found : inv.find? id = some d)
    (g : Field → Ty) :
    ((d.variantsByTag id).map fun v => v.fields.map g).flatten =
      (d.variants.flatMap (·.fields)).map g := by
  unfold Decl.variantsByTag
  split
  · obtain ⟨own, eq⟩ := program
    have bool : inv.find? (.prelude "Bool") =
        some { kind := .enum, variants := [{ name := "True" }, { name := "False" }] } := by
      unfold Inventory.find?
      rw [eq]
      rfl
    cases found.symm.trans bool
    rfl
  · rw [List.map_flatMap, List.flatMap_def]

private theorem cells (t : Ty) :
    ownedPartTypes (actualCells inv lengths) t =
      if rowHandle inv t ||
        (if (rowOf inv t).parts == .entriesReached then slotType inv t else none).isSome then []
      else fieldTypes inv t ++ (payloadTypes inv t).flatten ++ (slotType inv t).toList := rfl

private theorem owned_named (program : ProgramInventory inv) :
    ownedPartTypes (actualCells inv lengths) (.named id ts cs fs) =
      ownedStepTys inv (.named id ts cs fs) := by
  have handled := handle_row inv id ts cs fs
  unfold HandleRow at handled
  rw [cells]
  unfold rowHandle fieldTypes payloadTypes slotType elementType
  rw [ownedStepTys]
  unfold partsStepTys declFieldTys
  generalize (rowOf inv (.named id ts cs fs)).parts = parts at handled ⊢
  generalize (rowOf inv (.named id ts cs fs)).release = release at handled ⊢
  have find : inv.declOf (.named id ts cs fs) = inv.find? id := rfl
  rw [find]
  cases found : inv.find? id with
  | none =>
    cases parts <;> cases release <;>
      first
        | (cases ts <;> rfl)
        | exact absurd (handled rfl) (by simp)
  | some d =>
    let g := fun f : Field => f.ty.subst ts cs fs
    have fields : d.fields.map g ++ ((d.variantsByTag id).map fun v => v.fields.map g).flatten ++ [] =
        d.allFields.map g := by
      rw [tagged_fields program found g, List.append_nil, Decl.allFields, List.map_append]
    cases parts <;> cases release <;>
      first
        | exact fields
        | (cases ts <;> rfl)
        | exact absurd (handled rfl) (by simp)

/-- A type with no declaration has no part, unless it is a reference's run. -/
theorem owned_parts (program : ProgramInventory inv) {t : Ty} (stored : ∀ paged e, t ≠ .run paged e) :
    ownedPartTypes (actualCells inv lengths) t = ownedStepTys inv t := by
  cases t with
  | named => exact owned_named program
  | run paged e => exact (stored paged e rfl).elim
  | unit | param => rfl
  | int b s =>
    have row : ∃ r, rowOf inv (.int b s) = r ∧ r.parts = .noStep ∧ r.release = .no := by
      unfold rowOf
      split <;> first | exact ⟨_, rfl, rfl, rfl⟩ | contradiction
    rw [cells]
    unfold rowHandle fieldTypes payloadTypes slotType elementType
    obtain ⟨r, eq, parts, release⟩ := row
    rw [eq, parts, release] <;> rfl
  | float b =>
    have row : ∃ r, rowOf inv (.float b) = r ∧ r.parts = .noStep ∧ r.release = .no := by
      unfold rowOf
      split <;> first | exact ⟨_, rfl, rfl, rfl⟩ | contradiction
    rw [cells]
    unfold rowHandle fieldTypes payloadTypes slotType elementType
    obtain ⟨r, eq, parts, release⟩ := row
    rw [eq, parts, release] <;> rfl

/-- A page holds at least one element, whatever the element's stride. -/
theorem page_positive (pair : Nat × Nat) : 0 < pageLength (strideCeiling pair) := by
  have stride : 0 < strideCeiling pair := by unfold strideCeiling; omega
  by_cases small : strideCeiling pair ≤ 4096
  · have bound := (pageLengthBound _ stride small).2
    rcases Nat.eq_zero_or_pos (pageLength (strideCeiling pair)) with zero | positive
    · rw [zero] at bound
      omega
    · exact positive
  · have large : (strideCeiling pair == 0 || decide (4096 < strideCeiling pair)) = true := by
      simp
      omega
    unfold pageLength
    rw [ite_eq_left large]
    exact Nat.one_pos

end L3.ActualCells

theorem rowCellsLawful : RowCellsLawful := rowCellsLawful_of_bounds slotMapInjective extentBounds

/-- The cells of every inventory are lawful, whatever reads the lengths of
its segments: the premise `LawfulCells` of `RealizesProgram`. -/
theorem actualCells_lawful (inv : Inventory) (lengths : Owned → Option (List Nat)) :
    LawfulCells (L3.actualCells inv lengths) :=
  rowCellsLawful inv (L3.pageFor inv) lengths (L3.actualCells inv lengths)

/-- The cells the machine is given are the lawful ones of the table's rows,
over the run of segments that reads its own lengths back. -/
theorem actualCellsLawful : ActualCellsLawful := by
  refine ⟨L3.segmentOps, L3.segmentReadback_ops, fun inv regular => ?_⟩
  have same : L3.actualCells inv L3.segmentOps.lengths =
      L3.rowCells inv (L3.pageFor inv) L3.segmentOps.lengths (L3.actualCells inv L3.segmentOps.lengths) :=
    rfl
  refine ⟨same, ?_, fun t concrete => ?_, fun t e pair page elem layout => ?_⟩
  · rw [same]
    exact rowCellsLawful ..
  · refine L3.ActualCells.owned_parts regular.1.1 fun paged e eq => ?_
    subst t
    exact concrete.2.2.1 paged e (by simp [Ty.withArgs])
  · have size : (L3.actualCells inv L3.segmentOps.lengths).pageSize t =
        pageLength (strideCeiling pair) := by
      show (if (rowOf inv t).subscript.contains .page then L3.pageFor inv t else 0) = _
      rw [ite_eq_left page, L3.pageFor, elem]
      show (match layoutOf inv e with | some pair => pageLength (strideCeiling pair) | none => 0) = _
      rw [layout]
    exact ⟨size, by rw [size]; exact L3.ActualCells.page_positive pair⟩

end Kernel
