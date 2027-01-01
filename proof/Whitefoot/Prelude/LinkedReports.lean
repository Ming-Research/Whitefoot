module

public import Whitefoot.Prelude.LinkedSites

/-! # Input reports in linked definitions -/

@[expose] public section


namespace Kernel.Prelude

def UsesReport (n : String) : Prop :=
  n = "key_set_new" ∨ n = "key_set_bytes" ∨ n = "map_scan" ∨ n = "map_scan_within"

private theorem report_object {n : String} (name : UsesReport n) (walk : Owned → List ObjId) :
    objectOp n walk = none := by
  cases found : function? n with
  | none => simp [objectOp, found]
  | some f =>
    have hit := List.find?_some found
    have eq : f.name = n := beq_iff_eq.mp hit
    simp only [objectOp, found, Option.bind_eq_bind, Option.bind_some, eq]
    rcases name with rfl | rfl | rfl | rfl <;> rfl

def reportRow (tc : TypeCells Ty) (inputs : Inputs) (fn : Fn Ty RelClause)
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

/-- The instruction can be identified even on a prefix that has
not reached the continuation. -/
theorem LinkedSites.report_entry (linked : sourceDefinitions inv inputs apps = some c.definitions)
    (index : apps[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts inv = some sel)
    (name : UsesReport sel.fn.name) (a : ActId) :
    Code.rowAt c (suppliedPt i) a = .finish (.input (resultPlace a) (resumePt i)) :=
  rowAt_supplied (c := c) (report_rows (c := c) linked index chosen name).1 a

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

section
variable {P : Type} {r : StrandReach} {s out : Store} {acc events : List RowEvent} {ctl : Control P}

private theorem nat_ran {h : Held} {k : Nat → Row P}
    (ran : execRow r (natArg h k) s acc = .ok out events ctl) :
    ∃ n : Int, h = .owned (.int 64 false n) ∧ 0 ≤ n ∧ n.toNat < 2^64 ∧
      execRow r (k n.toNat) s acc = .ok out events ctl := by
  unfold natArg at ran
  split at ran
  · rename_i n
    split at ran
    · rename_i valid
      exact ⟨n, rfl, valid.1, valid.2, ran⟩
    · cases ran
  · cases ran

/-- Recover both quantities independently. The input supplies retained
bytes and the caller supplies capacity. No edit follows the parameter. -/
theorem key_set_new_result {cap report : Held}
    (ran : execRow r (withReport inputs "key_set_new" [cap] report) s acc = .ok out events ctl) :
    ∃ capacity bytes : Int, cap = .owned (.int 64 false capacity) ∧
      report = .owned (.int 64 false bytes) ∧
      0 ≤ capacity ∧ capacity.toNat < 2^64 ∧ 0 ≤ bytes ∧ bytes.toNat < 2^64 ∧
      ctl = .ret [KeySet.owned { capacity := capacity.toNat, bytes := bytes.toNat }] ∧
      out = s ∧ events = acc := by
  simp only [withReport] at ran
  obtain ⟨capacity, capEq, lo, hi, rest⟩ := nat_ran ran
  obtain ⟨bytes, reportEq, lo', hi', done⟩ := nat_ran rest
  simp only [ret, execRow] at done
  cases done
  exact ⟨capacity, bytes, capEq, reportEq, lo, hi, lo', hi', rfl, rfl, rfl⟩

/-- The extent passes to the scan independently of the cursor. Its
mathematical endpoint may be 2^64, so only the cursor uses natArg. -/
theorem scan_report_ran {map cursor keys report : Held} {limit : Option Nat}
    (ran : execRow r (scan inputs map cursor keys limit report) s acc = .ok out events ctl) :
    ∃ width extent start, report = .owned (.int width false extent) ∧
      cursor = .owned (.int 64 false start) ∧ 0 ≤ start ∧ start.toNat < 2^64 ∧
      execRow r (Row.mapScan inputs.maps map keys start.toNat extent.toNat limit
        (scanResult limit.isSome)) s acc = .ok out events ctl := by
  unfold scan at ran
  split at ran
  · obtain ⟨start, eq, lo, hi, scanned⟩ := nat_ran ran
    exact ⟨_, _, start, rfl, eq, lo, hi, scanned⟩
  · cases ran

end
end Kernel.Prelude
