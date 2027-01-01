module

public import Whitefoot.Prelude.InstanceApplications
public import Whitefoot.Prelude.LinkedWindows
public import Whitefoot.DescribeStatements.Began
public import Whitefoot.DescribeProof.TargetInstallation
public import Whitefoot.Prelude.StoredOperands

/-! # Window edits of the instance selected at a reader call -/

@[expose] public section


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

private theorem zipped_values {ps : List (BoundaryParam Ty)} {hs : List Held}
    {read : String → Option Held} (count : hs.length = ps.length)
    (present : ∀ x h, (x, h) ∈ (ps.map (·.name)).zip hs → read x = some h) :
    ps.map (fun p => read p.name) = hs.map some := by
  induction ps generalizing hs with
  | nil =>
    cases hs with
    | nil => rfl
    | cons => cases count
  | cons p ps ih =>
    cases hs with
    | nil => cases count
    | cons h hs =>
      simp only [List.map_cons, List.zip_cons_cons] at present
      rw [List.map_cons, List.map_cons, present p.name h (List.mem_cons_self ..)]
      exact congrArg (List.cons (some h)) (ih (Nat.succ.inj count)
        fun x v mem => present x v (List.mem_cons_of_mem _ mem))

/-- Connect the vector from TargetInstallation.call or start to the
ArgumentSteps of execution_window. The intervening store need agree
only on the actual parameter bindings, including any redirection.
The entry copies alone would not identify the values read by the row. -/
theorem window_arguments {tc : TypeCells Ty} {app : Application} {sel : Specialization}
    {i : Nat} {target : CallTarget} {sent hs : List Held} {act : ActId}
    {before installed s u : Store} {r : StrandReach} {es : List RowEvent}
    (selected : target = suppliedTarget tc app i { sel.fn with name := app.id })
    (count : sent.length = target.params.length)
    (bound : installed = bindArgs before act (TargetInstallation.bindings target sent))
    (distinct : ((TargetInstallation.bindings target sent).map Prod.fst).Nodup)
    (retained : ∀ p ∈ sel.fn.boundary.params,
      s.get? ((Place.binding act p.name).redirectBy r.redirect) =
        installed.get? (Place.binding act p.name))
    (apart : placesApart (sel.fn.boundary.params.map fun p =>
      (Place.binding act p.name).redirectBy r.redirect) = true)
    (taken : ArgumentSteps tc act r s sel.fn.boundary.params hs es u) :
    hs = sent := by
  have names : target.params.map Prod.fst = sel.fn.boundary.params.map (·.name) := by
    rw [selected]
    simp only [suppliedTarget, boundaryTarget, List.map_map, Function.comp_def]
  have len : sent.length = sel.fn.boundary.params.length := by
    have eq := congrArg List.length names
    simp only [List.length_map] at eq
    exact count.trans eq
  have read := ChapterInput.argument_reads taken apart
  apply (List.map_inj_right (f := some) (fun _ _ => Option.some.inj)).mp
  rw [← read.1]
  have agree : (sel.fn.boundary.params.map fun p =>
      s.get? ((Place.binding act p.name).redirectBy r.redirect)) =
      (sel.fn.boundary.params.map fun p => installed.get? (Place.binding act p.name)) :=
    List.map_inj_left.mpr retained
  rw [agree]
  apply zipped_values (read := fun x => installed.get? (Place.binding act x)) len
  intro x h mem
  rw [bound]
  change (bindArgs before act (TargetInstallation.bindings target sent)).root? (.binding act x) = _
  apply bindArgs_root distinct
  unfold TargetInstallation.bindings boundArgs
  rw [names]
  exact List.mem_append_left _ mem

end Kernel.Reader
