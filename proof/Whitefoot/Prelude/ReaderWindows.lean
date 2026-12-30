import Whitefoot.Prelude.InstanceApplications
import Whitefoot.Prelude.LinkedWindows
import Whitefoot.DescribeStatements.Began

/-! # Window edits of the instance selected at a reader call -/

namespace Kernel.Reader
open Prelude ReadRecords

/-- Use the caller's concrete key to identify the specialization. Recover
the index and the entire definition table from the prepared code. The
operand events and edits come from the given running frame. -/
theorem execution_window {R : Reader} {src : SourceProgram} {inv : Inventory} {inputs : Inputs}
    {entry key : Modules.Inst} {keys : List Modules.Inst} {c : LinkedSites}
    (prepared : R.executionOf src inv entry keys inputs = some c)
    {caller : String} {token : Nat} {old target : CallTarget} {pt : SourcePt}
    (resolved : (R.params src).target caller token = some old)
    (supplied : old.kind = .supplied pt) (named : old.name = unitName entry key)
    (actual : c.sites.base.params.target caller token = some target)
    {app : Application} {sel : Specialization} {row : WindowRow}
    (decoded : Application.ofKey inv entry key = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {below : List (Frame SourcePt)} {t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (atEntry : f.point = pt) (ran : DescribeProof.RanRow c m s st f below t events ctl) :
    ∃ apps i, keys.mapM (Application.ofKey inv entry) = some apps ∧
      sourceDefinitions inv inputs apps = some c.definitions ∧
      apps[i]? = some app ∧ keys[i]? = some key ∧ pt = suppliedPt i ∧
      target = suppliedTarget (executionCells inv inputs) app i { sel.fn with name := app.id } ∧
      (row.admits (sel.fn.boundary.params.map (·.type))).isSome = true ∧
      ∃ hs es u vs ws reads out,
        ArgumentSteps (executionCells inv inputs) f.act st.reach m.store sel.fn.boundary.params hs es u ∧
        OperandReads st.reach u hs vs ws reads ∧
        row.eval Layouts.machine (sel.fn.boundary.params.map (·.type)) vs = some out ∧
        out.windows.length = ws.length ∧
        execRow st.reach (windowEdits (executionCells inv inputs) row
          (sel.fn.boundary.params.map (·.type)) f.act vs ws out (resumePt i)) u (([] ++ es) ++ reads) =
            .ok t events ctl ∧
        WindowExit (executionCells inv inputs) f.act (sel.fn.boundary.params.map (·.type)) row out
          (resumePt i) ctl := by
  obtain ⟨apps, i, other, spec, _, read, linked, index, keyAt, point, decode, selected, _, targetEq, _⟩ :=
    execution_selection prepared resolved supplied named actual
  have appEq := Option.some.inj (decode.symm.trans decoded)
  subst other
  have selEq := Option.some.inj (selected.symm.trans chosen)
  subst spec
  have result := ran.ran
  rw [atEntry, point] at result
  exact ⟨apps, i, read, linked, index, keyAt, point, targetEq,
    LinkedSites.window_entry (c := c) linked index chosen lookup kept result⟩

end Kernel.Reader
