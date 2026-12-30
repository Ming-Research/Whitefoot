import Whitefoot.Prelude.LinkedSites

/-! # Window evaluation at the selected supplied entry -/

namespace Kernel.Prelude

private theorem no_object (op : WinOp) (walk : Owned → List ObjId) :
    objectOp op.spelling walk = none := by
  cases found : function? op.spelling with
  | none => simp [objectOp, found]
  | some f =>
    have name : f.name = op.spelling := by
      unfold function? at found
      exact beq_iff_eq.mp (List.find?_some found)
    simp only [objectOp, found, Option.bind_eq_bind, Option.bind_some, name]
    cases op <;> rfl

private theorem window_builder {tc : TypeCells Ty} {inputs : Inputs} {fn : Fn Ty RelClause}
    {types : List Ty} {consts : List CArg} {entry next : SourcePt} {d : Definition SourcePt}
    {row : WindowRow} (lookup : windowRows.find? (·.op.spelling == fn.name) = some row)
    (built : supply tc inputs fn types consts entry next = some d) :
    supplyWindow tc fn types row entry next = some d := by
  have name : row.op.spelling = fn.name := beq_iff_eq.mp (List.find?_some lookup)
  have absent : ∀ p, supplyObject tc fn p entry next = none := by
    intro p
    unfold supplyObject
    dsimp only
    rw [← name, no_object]
    cases row.op <;> rfl
  unfold supply at built
  split at built
  · dsimp only at built
    split at built
    · rename_i object
      split at object
      · rw [absent] at object
        cases object
      · cases object
    · rw [lookup] at built
      exact built
  · cases built

/-- A selected operation that retains the window enters through takeArgs.
A present result is required independently of the comparison of two
optional types in supplyWindow. -/
private theorem retained_first {tc : TypeCells Ty} {fn : Fn Ty RelClause} {types : List Ty}
    {entry next : SourcePt} {d : Definition SourcePt} {row : WindowRow}
    (built : supplyWindow tc fn types row entry next = some d)
    (one : fn.boundary.results.length = 1) (kept : row.consumes = false) :
    (row.admits (fn.boundary.params.map (·.type))).isSome = true ∧
      ∀ a, d.first a = takeArgs tc a fn.boundary.params fun hs =>
        window tc row (fn.boundary.params.map (·.type)) a hs next := by
  unfold supplyWindow at built
  dsimp only at built
  split at built
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    have eq := ok.1
    constructor
    · cases results : fn.boundary.results with
      | nil => simp [results] at one
      | cons t ts =>
        cases admits : row.admits (fn.boundary.params.map (·.type)) with
        | none => rw [admits, results] at eq; cases eq
        | some => rfl
    · simp only [kept, Bool.false_eq_true, ↓reduceIte] at built
      split at built <;> cases built <;> intro a <;> rfl
  · cases built

theorem LinkedSites.window_entry {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
    {apps : List Application} {i : Nat} {app : Application} {sel : Specialization} {row : WindowRow}
    (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {a : ActId} {reach : StrandReach} {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c (suppliedPt i) a) s [] = .ok t events ctl) :
    (row.admits (sel.fn.boundary.params.map (·.type))).isSome = true ∧
    ∃ hs es u vs ws reads out,
      ArgumentSteps (executionCells inv inputs) a reach s sel.fn.boundary.params hs es u ∧
      OperandReads reach u hs vs ws reads ∧
      row.eval Layouts.machine (sel.fn.boundary.params.map (·.type)) vs = some out ∧
      out.windows.length = ws.length ∧ WindowExit row out (resumePt i) ctl := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have one : sel.fn.boundary.results.length = 1 := by
    have count := (sourceDefinition_boundary linked hd).2
    change orig.fn.boundary.results.length = 1 at count
    rw [supply_declaration built] at count
    exact count
  obtain ⟨admits, first⟩ := retained_first (window_builder lookup built) one kept
  have dispatch : Code.rowAt c (suppliedPt i) a = orig.first a := by
    change linkedRow c.definitions c.sites.rowAt (suppliedPt i) a = _
    rw [linkedRow, suppliedRow?_entry, hd]
    rfl
  rw [dispatch, first] at ran
  obtain ⟨hs, es, u, args, body⟩ := takeArgs_ran ran
  obtain ⟨vs, ws, reads, out, got, evaluated, count, exit⟩ := window_evaluated body
  exact ⟨admits, hs, es, u, vs, ws, reads, out, args, got, evaluated, count, exit⟩

end Kernel.Prelude
