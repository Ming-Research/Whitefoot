module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
public import Whitefoot.DescribeProof.Returns.ConstructionRanges
public import Whitefoot.DescribeProof.Returns.RetainedAgreement
public import Whitefoot.Prelude.Supplied
public import Whitefoot.ReadProgram.StateInputs
public import Whitefoot.ReadRecords.InstanceNamesProof

/-! # The operation selected by a supplied application -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open Prelude WindowRecords StateProof StateProof.Extend

/-- Instance identifiers cannot select a machine window evaluator.
This also covers the entry name used by the unit reader. -/
theorem instance_outside {id : String} {i : Modules.Inst}
    (key : id = "main" ∨ id = ReadRecords.instanceName i) :
    windowRows.find? (·.op.spelling == id) = none := by
  have distinct : ∀ op : WinOp, id ≠ op.spelling := by
    intro op
    rcases key with rfl | rfl
    · cases op <;> decide
    · exact ReadRecords.instanceName_apart i (by cases op <;> decide +kernel)
  cases found : windowRows.find? (·.op.spelling == id) with
  | none => rfl
  | some row =>
    have hit : (row.op.spelling == id) = true := by
      have h := List.find?_some found
      exact h
    have same : row.op.spelling = id := beq_iff_eq.mp hit
    exact (distinct row.op same.symm).elim

/-- Invert the two branches of the reader's operationOf. The
reference test is necessary even when the spelling is in the table. -/
theorem operation_cases {tc : TypeCells Ty} {application : Application} {app : Specialization}
    {i : Modules.Inst} {op : String}
    (key : application.id = "main" ∨ application.id = ReadRecords.instanceName i)
    (read : ReadProgram.operationOf tc application app = some op) :
    (∃ row, windowRows.find? (·.op.spelling == op) = some row ∧
      referenceOrdinals app ≠ [] ∧ op = application.name) ∨
    (windowRows.find? (·.op.spelling == op) = none ∧ op = application.id ∧
      ∃ result run, app.fn.boundary.results.head? = some result ∧
        construction (P := Unit) tc application.name application.types application.consts result = some run) := by
  unfold ReadProgram.operationOf at read
  split at read
  · rename_i window
    have spelling := (Option.some.inj read).symm
    unfold ReadProgram.windowRow? at window
    change (if (referenceOrdinals app).isEmpty then none else
      windowRows.find? (·.op.spelling == application.name)).isSome = true at window
    split at window
    · contradiction
    · rename_i refs
      obtain ⟨row, found⟩ := Option.isSome_iff_exists.mp window
      exact .inl ⟨row, by rw [spelling]; exact found, fun empty => refs (by rw [empty]; rfl), spelling⟩
  · obtain ⟨run, lookup, eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨t, result, builds⟩ := Option.bind_eq_some_iff.mp lookup
    have same : op = application.id := eq.symm
    exact .inr ⟨by rw [same]; exact instance_outside key, same, t, run, result, builds⟩

/-- The declaration of an instance and its classification by the reader give
the operation both a caller and the machine use. The reader renames the
specialized function, preserving its boundary. -/
theorem supplied_operation {σ : StateSetting} {sig : EntrySig σ}
    {fn op : String} {application : Application} {i : Modules.Inst}
    {tc : TypeCells Ty} {inv : Inventory} {ctx : List Bound} {app original : Specialization}
    {toTy : MT → Option σ.Ty} {d : DeclaredFn σ}
    (key : application.id = "main" ∨ application.id = ReadRecords.instanceName i)
    (built : specializationOf application.name application.types application.consts inv ctx = some original)
    (boundary : app.fn.boundary = original.fn.boundary)
    (read : ReadProgram.operationOf tc application app = some op)
    (refs : σ.rowRefs fn = referenceOrdinals app)
    (declared : ({ app with fn := { app.fn with name := application.name } } : Specialization).declared
      σ toTy = some d)
    (signature : sig.params = (app.fn.boundary.params.zip d.ctx.params).map
      fun (p, x, t) => (x, t, p.mode != .owned))
    (ranges : sig.ranges = app.fn.boundary.params.filterMap constructionRangeBinding) :
    SuppliedOperation σ fn op sig := by
  have ordinals : signatureRefs (σ := σ) sig.params 0 = referenceOrdinals app :=
    declared_ordinals (app := { app with fn := { app.fn with name := application.name } }) declared signature
  refine ⟨ordinals.trans refs.symm, ?_⟩
  rcases operation_cases (app := app) (application := application) (tc := tc) key read with
    ⟨row, found, nonempty, _⟩ | ⟨outside, _, result, run, _, found⟩
  · exact .inl ⟨⟨row, found⟩, by rw [refs]; exact nonempty⟩
  · have same : referenceOrdinals app = referenceOrdinals original := by
      unfold referenceOrdinals
      rw [boundary]
    rw [boundary] at ranges
    exact .inr ⟨outside, construction_ranges built found (ordinals.trans same) ranges⟩

end Kernel.DescribeProof.Returns
