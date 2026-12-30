import Whitefoot.Prelude.LinkedSites

/-! # Input reports in linked definitions -/

namespace Kernel.Prelude

def UsesReport (n : String) : Prop :=
  n = "key_set_new" ∨ n = "key_set_bytes" ∨ n = "map_scan" ∨ n = "map_scan_within"

private theorem report_object {n : String} (name : UsesReport n) (walk : Owned → List ObjId) :
    objectOp n walk = none := by
  cases found : function? n with
  | none => simp [objectOp, found]
  | some f =>
    have eq : f.name = n := beq_iff_eq.mp (List.find?_some found)
    simp only [objectOp, found, Option.bind_eq_bind, Option.bind_some, eq]
    rcases name with rfl | rfl | rfl | rfl <;> rfl

private def reportRow (tc : TypeCells Ty) (inputs : Inputs) (fn : Fn Ty RelClause)
    (a : ActId) : Row SourcePt :=
  .consume (resultPlace a) fun report =>
    takeArgs tc a fn.boundary.params fun args => withReport inputs fn.name args report

variable {c : LinkedSites} {inv : Inventory} {inputs : Inputs}
  {apps : List Application} {i : Nat} {app : Application} {sel : Specialization}

/-- The original spelling selects the operation even when the instance
identifier used for both lookups differs from that spelling. -/
private theorem report_rows (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : UsesReport sel.fn.name) :
    suppliedRow? c.definitions (suppliedPt i) =
      some (app.id, fun a => .finish (.input (resultPlace a) (resumePt i))) ∧
    suppliedRow? c.definitions (resumePt i) =
      some (app.id, reportRow (executionCells inv inputs) inputs sel.fn) := by
  obtain ⟨orig, built, hd⟩ := linkDefinitions_selected linked index chosen
  have absent : ∀ p, supplyObject (executionCells inv inputs) sel.fn p (suppliedPt i) (resumePt i) = none := by
    intro p
    unfold supplyObject
    dsimp only
    rw [report_object name]
    rcases name with h | h | h | h <;> rw [h] <;> rfl
  have noWindow : windowRows.find? (·.op.spelling == sel.fn.name) = none := by
    rcases name with h | h | h | h <;> rw [h] <;> rfl
  have named : supplyNamed (executionCells inv inputs) inputs sel.fn (suppliedPt i) (resumePt i) =
      some orig := by
    unfold supply at built
    split at built
    · dsimp only at built
      split at built
      · rename_i object
        split at object
        · rw [absent] at object
          cases object
        · cases object
      · rw [noWindow] at built
        obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp built
        rcases name with h | h | h | h <;> rw [h] at result <;> exact result
    · cases built
  rw [suppliedRow?_entry, suppliedRow?_resume, hd]
  rcases name with h | h | h | h <;>
    simp only [supplyNamed, h] at named <;> cases named <;>
    unfold reportRow <;> rw [h] <;> exact ⟨rfl, rfl⟩

/-- No adjacency requirement between this row and the input instruction.
The report is the actual value consumed at the redirected receiver. -/
theorem LinkedSites.report_resume (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : UsesReport sel.fn.name)
    {a : ActId} {r : StrandReach} {s out : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (Code.rowAt c (resumePt i) a) s [] = .ok out events ctl) :
    let q := (resultPlace a).redirectBy r.redirect
    (∀ b, Code.rowAt c (suppliedPt i) b = .finish (.input (resultPlace b) (resumePt i))) ∧
    ∃ value report t hs es u, ctl = .ret [value] ∧ s.get? q = some report ∧ s.put q none = some t ∧
      ArgumentSteps (executionCells inv inputs) a r t sel.fn.boundary.params hs es u ∧
      execRow r (withReport inputs sel.fn.name hs report) u
        (.access { kind := .consume, place := q } none :: es) = .ok out events (.ret [value] : Control SourcePt) := by
  obtain ⟨first, resume⟩ := report_rows (c := c) linked index chosen name
  refine ⟨rowAt_supplied first, ?_⟩
  rw [rowAt_supplied resume] at ran
  obtain ⟨value, rfl⟩ := sourceResume_returns linked resume (a := a) ran
  simp only [reportRow, execRow] at ran
  split at ran
  · rename_i report t _ got put
    obtain ⟨hs, es, u, steps, body⟩ := takeArgs_ran ran
    exact ⟨value, report, t, hs, es, u, rfl, got, put, steps, body⟩
  · cases ran

end Kernel.Prelude
