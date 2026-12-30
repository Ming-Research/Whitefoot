import Whitefoot.DescribeProof.Returns.ConstructionRanges
import Whitefoot.DescribeProof.Returns.PartialAgreement
import Whitefoot.Prelude.Supplied
import Whitefoot.ReadRecords.InstanceNamesProof

/-! # The operation selected by a supplied application -/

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
    have same : row.op.spelling = id := beq_iff_eq.mp (List.find?_some found)
    exact (distinct row.op same.symm).elim

private def retainedRow (application : Application) (app : Specialization) : Option WindowRow :=
  if (referenceOrdinals app).isEmpty then none else windowRows.find? (·.op.spelling == application.name)

/-- The expression in ReadProgram.operationOf, with the reference
ordinals read directly from the specialized boundary. -/
def operationKey (tc : TypeCells Ty) (application : Application) (app : Specialization) : Option String :=
  if (retainedRow application app).isSome then some application.name else
    (app.fn.boundary.results.head?.bind (construction (P := Unit) tc application.name
      application.types application.consts)).map fun _ => application.id

/-- Invert the two branches of the reader's operationOf. The
reference test is necessary even when the spelling is in the table. -/
theorem operation_cases {tc : TypeCells Ty} {application : Application} {app : Specialization}
    {i : Modules.Inst} {op : String}
    (key : application.id = "main" ∨ application.id = ReadRecords.instanceName i)
    (read : operationKey tc application app = some op) :
    (∃ row, windowRows.find? (·.op.spelling == op) = some row ∧
      referenceOrdinals app ≠ [] ∧ op = application.name) ∨
    (windowRows.find? (·.op.spelling == op) = none ∧ op = application.id ∧
      ∃ result run, app.fn.boundary.results.head? = some result ∧
        construction (P := Unit) tc application.name application.types application.consts result = some run) := by
  unfold operationKey at read
  split at read
  · rename_i window
    have spelling := (Option.some.inj read).symm
    unfold retainedRow at window
    split at window
    · contradiction
    · rename_i refs
      obtain ⟨row, found⟩ := Option.isSome_iff_exists.mp window
      exact .inl ⟨row, by rw [spelling]; exact found, fun empty => refs (by rw [empty]; rfl), spelling⟩
  · obtain ⟨run, lookup, eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨t, result, builds⟩ := Option.bind_eq_some_iff.mp lookup
    have same : op = application.id := eq.symm
    exact .inr ⟨by rw [same]; exact instance_outside key, same, t, run, result, builds⟩

/-- Both cases use the declaration of the actual entry. The reader
renames the specialized function, preserving its boundary. Only a
retained row requests a complete machine evaluation. -/
theorem supplied_operation {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {next n : Machine SourcePt} {s : StrandId} {y under : Strand SourcePt} {f k : Frame SourcePt}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    {a b : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {op : String} {application : Application} {i : Modules.Inst}
    {tc : TypeCells Ty} {inv : Inventory} {ctx : List Bound} {app original : Specialization}
    {toTy : MT → Option (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    {related : WinOp → List ((R.setting src).Ty × Owned) → List ((R.setting src).Ty × Owned) → Prop}
    (actual : SuppliedRuns (R := R) src env start next s y f n s under k info.callee sig ty written)
    (selected : (R.setting src).rowOp info.callee = some op)
    (key : application.id = "main" ∨ application.id = ReadRecords.instanceName i)
    (built : specializationOf application.name application.types application.consts inv ctx = some original)
    (boundary : app.fn.boundary = original.fn.boundary)
    (read : operationKey tc application app = some op)
    (refs : (R.setting src).rowRefs info.callee = referenceOrdinals app)
    (declared : ({ app with fn := { app.fn with name := application.name } } : Specialization).declared
      (R.setting src) toTy = some d)
    (signature : sig.params = (app.fn.boundary.params.zip d.ctx.params).map
      fun (p, x, t) => (x, t, p.mode != .owned))
    (ranges : sig.ranges = app.fn.boundary.params.filterMap constructionRangeBinding)
    (entered : info.sig.params = sig.params)
    (stores : TableStores (R.setting src) a.store next.store params (R.enteredWith src sig next s f))
    (call : TableInputs (R.setting src) st info v a.store params)
    (values : WindowValues st info op v a.store)
    (laws : StateLaws (R.setting src)) (cover : CoversUnder (R.setting src) st a v)
    (records : RecordRows (R.setting src)) (law : WindowComparisonLaw (R.setting src) related)
    (complete : ∀ row, windowRows.find? (·.op.spelling == op) = some row →
      op = application.name → referenceOrdinals app ≠ [] →
      completeWindows (R.setting src) op next.store (R.enteredWith src sig next s f) = true)
    (bounds : application.name = "box_segments_filled" →
      ∀ j t, (j, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll (R.setting src) v st) = true →
      t.src.within (R.setting src) (v.place t.src.root)
        (t.src.projection.bind (contentIn (evalAll (R.setting src) v st)))
        (contentIn (evalAll (R.setting src) v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll (R.setting src) v st) t.before) = true) :
    rowAgrees (R.setting src) st info v a b params = true := by
  have ordinals := declared_ordinals (info := info)
    (app := { app with fn := { app.fn with name := application.name } }) declared signature entered
  rcases operation_cases (app := app) (application := application) (tc := tc) key read with
    ⟨row, found, nonempty, spelling⟩ | ⟨outside, _, result, run, _, found⟩
  · exact retained_agreement law selected found values stores (complete row found spelling nonempty)
      laws cover records (by rw [refs]; exact nonempty) (ordinals.trans refs.symm) call
  · have same : referenceOrdinals app = referenceOrdinals original := by
      unfold referenceOrdinals
      rw [boundary]
    rw [boundary] at ranges
    have modes := construction_ranges (info := info) built found entered (ordinals.trans same) ranges
    apply construction_agreement selected outside actual.meets (fun x t mem => (modes x t mem).2) stores call
    intro j t member
    obtain ⟨x, r, _, ref, _⟩ := tableTarget_spec (windows_targets member)
    have lookup := CallReads.lookup_of_mem (CallReads.nodup_right (CallReads.formed_of call.formed).keys) ref
    obtain ⟨e, he, name, _, refers, _⟩ := reference_entry call.formed call.args lookup
    have param : (x, e.ty) ∈ info.ctx.params := by
      rw [← call.args.1]
      exact List.mem_map.mpr ⟨e, he, Prod.ext name rfl⟩
    have reference : (x, e.ty, true) ∈ sig.params := by
      rw [← entered]
      unfold CallInfo.sig
      exact List.mem_map.mpr ⟨(x, e.ty), param, by simp [refers]⟩
    exact bounds (modes x e.ty reference).1 j t member

end Kernel.DescribeProof.Returns
