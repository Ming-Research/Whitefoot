module

public import Whitefoot.ReadProgram.WindowInstallation
public import Whitefoot.CallProof.AccessCauses

/-! # The access and window boundary on the caller's prepared execution -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude StrandLocal FrameSlot Reader

/-- Use the reachability proof for the actual entry start throughout.
An idle prefix may contain steps by other strands. -/
theorem firstWindowAccess {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {r : Parallel} {formal : String → Nat → Option String}
    {start : EntryStart} {formed : start.Formed}
    (library : R.library src = r.library formal)
    (prepared : R.codeFor src env.inputs = some c)
    {i : Nat} {app : Application} {sel : Specialization} {row : WindowRow}
    (index : (r.outer.apps.map Prod.fst)[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts r.built.parts.inv = some sel)
    (lookup : windowRows.find? (·.op.spelling == sel.fn.name) = some row)
    (kept : row.consumes = false)
    {target : CallTarget} {sent : List Held} {before : Store}
    {m last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {prior later : List (Machine SourcePt)} {Z : Root → Prop}
    (selected : target = suppliedTarget (executionCells r.built.parts.inv env.inputs)
      app i { sel.fn with name := app.id })
    (count : sent.length = target.params.length)
    (bound : m.store = bindArgs before f.act (TargetInstallation.bindings target sent))
    (distinct : ((TargetInstallation.bindings target sent).map Prod.fst).Nodup)
    (idle : BeforeDispatch c env s st m prior last later)
    (localArgs : ∀ p ∈ sel.fn.boundary.params,
      st.reached (Place.binding f.act p.name) = Place.binding f.act p.name)
    (roots : ∀ p ∈ sel.fn.boundary.params, Z (.binding f.act p.name))
    (keep : ∀ a b earlier source,
      (m :: prior) <:+ (a :: earlier) → (b :: a :: earlier) <:+ (last :: later) →
      stepAt c env a source = some b → a.strand? s = some st →
      source ≠ .strand s → source ≠ .host s → SameOn Z a.store b.store)
    {out : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (point : f.point = suppliedPt i)
    (mode : ∀ p h, (p, h) ∈ sel.fn.boundary.params.zip sent → operandMode p h)
    {g : Frame SourcePt} {below : List (Frame SourcePt)} {after : Machine SourcePt}
    (ran : DescribeProof.RanRow (R.startedFor src env start formed prepared)
      last s st f (g :: below) out events ctl)
    (reach : Reaches (R.startedFor src env start formed prepared) env
      (Machine.start (R.startedFor src env start formed prepared)) last)
    (step : stepBy (R.startedFor src env start formed prepared) env last s = some after)
    (same : f.origin = g.origin)
    {k : Nat} {a : _root_.Kernel.Access} (here : (RowEvent.accesses events)[k]? = some a) :
    let code := R.startedFor src env start formed prepared
    Code.windowEntry code (resumePt i) g.point = none ∧
    (stepAccesses last after)[k]? = some (s, (rowStamp code last out st f (g :: below) ctl).access a) ∧
    ∃ b, (stepEvents last after)[events.length]? =
      some { strand := s, origin := last.originOf s, kind := .window b } ∧
      b.operation = some row.op ∧ b.operands = physicalOperands st sent ∧
      b.direct = (!c.indirect g.point) ∧ b.caller = g.act := by
  intro code
  obtain ⟨_, apart, es, u, taken, words, edit, vs, writes, result, v, fs, gs, body⟩ :=
    firstWindow (start := start) (formed := formed) library prepared index chosen lookup kept
      selected count bound distinct idle localArgs roots keep point ran.ran
  have linked : sourceDefinitions r.built.parts.inv env.inputs (r.outer.apps.map Prod.fst) =
      some c.definitions := by
    have h := (Reader.execution_parts prepared).1
    rw [library] at h
    exact h
  have table : windowRows.all (fun r => r.consumes || !(r.op == .freeEmpty)) = true := by decide +kernel
  have notFree := List.all_eq_true.mp table row (List.mem_of_find?_eq_some lookup)
  simp only [kept, Bool.false_or, Bool.not_eq_true'] at notFree
  obtain ⟨dispatch, resume⟩ := LinkedSites.window_operation (c := c) linked index chosen lookup g.point
  rw [← point] at dispatch
  have args := operand_order (st := st) (s := last.store) (act := f.act) notFree
    (ChapterInput.argument_reads taken apart).1 mode (by
      intro p mem
      rw [localArgs p mem]
      rfl)
  obtain ⟨_, strand, found, _, owes, running, _⟩ := ran.ready
  have strandEq := Option.some.inj (found.symm.trans ran.found)
  subst strand
  have executed : StepUses.Ran code last st f (g :: below) out events ctl :=
    ⟨owes, running, ran.frames, ran.ran⟩
  have exit : (∃ vs, ctl = .ret vs) ∨ ∃ names releases next, ctl = .scopeExit names releases next := by
    have finish := body.exit
    unfold WindowExit at finish
    split at finish
    · obtain ⟨_, _, done⟩ := finish
      exact .inr ⟨_, _, _, done⟩
    · exact .inl ⟨_, finish⟩
  exact ⟨resume, CallProof.row_operation_at reach step ran.found executed same exit dispatch args here⟩

#print axioms firstWindowAccess

end Kernel.ReadProgram.Parallel
