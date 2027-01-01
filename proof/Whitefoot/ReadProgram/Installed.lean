module

public import Whitefoot.ReadProgram.Started
public import Whitefoot.DescribeProof.OrdinaryFrames
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.EntryReturnStatements

/-! # The installation and current row on one prepared execution -/

@[expose] public section

namespace Kernel.Reader
open Prelude DescribeProof PrefixInduction

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {c : LinkedSites} {issued installed current : Machine SourcePt}
  {past priorMachines : List (Machine SourcePt)} {s t : StrandId}
  {f g : Frame SourcePt}

/-- Index the actual execution, keeping the predecessor of the installation.
The current cut may still be the first machine after the issuing step. -/
theorem preparedInterval (formed : start.Formed)
    (prepared : R.codeFor src env.inputs = some c)
    (ex : ExecutionFrom c env (R.startOf src start) (current :: priorMachines))
    (cut : (installed :: issued :: past) <:+ current :: priorMachines)
    (entry : Ready installed s f) (now : Ready current t g) (same : f.act = g.act) :
    let code := R.startedFor src env start formed prepared
    ∃ history j x y,
      RunTo code env history priorMachines.length ∧ j < priorMachines.length ∧
      history j = issued ∧ prior history j = past ∧
      history (j + 1) = installed ∧ history priorMachines.length = current ∧
      prior history priorMachines.length = priorMachines ∧
      RunningFrame code env (history (j + 1)) s x f ∧
      RunningFrame code env (history priorMachines.length) t y g ∧
      FrameSlot.Same (installed :: issued :: past) (current :: priorMachines) s t x y f g := by
  let code := R.startedFor src env start formed prepared
  have actualRun : Execution code env (current :: priorMachines) := by
    apply (executionFrom_started (c := code) _).mp
    change ExecutionFrom c env (startWith c start) _
    rw [(execution_parts prepared).2.2.2.1]
    exact ex
  obtain ⟨history, run, last, tail⟩ := indexed actualRun
  have within : (installed :: issued :: past) <:+
      history priorMachines.length :: prior history priorMachines.length := by
    rw [last, tail]
    exact cut
  obtain ⟨i, le, atEntry, before⟩ := SelectedPrefix.suffix within
  cases i with
  | zero => cases before
  | succ j =>
    rw [prior] at before
    obtain ⟨atIssue, earlier⟩ := List.cons.inj before
    obtain ⟨live, x, found, _, idle, mode, top⟩ := entry
    obtain ⟨live', y, look, _, empty, mode', stack⟩ := now
    refine ⟨history, j, x, y, run, le, atIssue.symm, earlier.symm, atEntry.symm, last, tail, ?_, ?_, ?_⟩
    · rw [← atEntry]
      exact ⟨newest_reached (execution_suffix _ _ _ actualRun cut), live, found, idle, mode, top⟩
    · rw [last]
      exact ⟨newest_reached actualRun, live', look, empty, mode', stack⟩
    · exact (FrameSlot.ordinary actualRun cut found idle top look empty stack).mpr same.symm

/-- A call or start executes the refreshed site row, including in members.
Keep the store and events of this row, without replay on bare sites. -/
theorem preparedIssue (prepared : R.codeFor src env.inputs = some c)
    {pt entry : SourcePt} {act : ActId} {reach : StrandReach} {store out : Store}
    {events : List RowEvent} {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt c pt act) store [] = .ok out events ctl)
    (enters : EntryRows.Entering ctl entry args) :
    suppliedRow? c.definitions pt = none ∧
    execRow reach (Code.rowAt c.sites pt act) store [] = .ok out events ctl := by
  rcases c.rowAt_cases pt act with ⟨absent, row⟩ | ⟨name, row, found, _⟩
  · rw [row] at ran
    exact ⟨absent, ran⟩
  · change execRow reach (linkedRow c.definitions c.sites.rowAt pt act) store [] = _ at ran
    rcases linkedRow_control (execution_parts prepared).1 found ran with ⟨v, rfl⟩ | ⟨own, _⟩
    · rcases enters with ⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
    · rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact False.elim own

#print axioms preparedInterval
#print axioms preparedIssue

end Kernel.Reader

namespace Kernel.SiteCode

/-- The saved return selects a written occurrence even when the member
folds a successor outside its region back to its own exit. -/
theorem tokenAtReturn {c : SiteCode} {saved q : SourcePt} {fn : SourceFn}
    {pos : SPos} {raw e callee : Tree} {ks : List Tree} {tok : Tok}
    {target : CallTarget} {entry : SourcePt} {i : Nat}
    (lookup : c.base.source.fn? saved.fn = some fn)
    (placed : stmtAt fn.body pos = some raw)
    (expr : (e, i) ∈ (rowExprs raw.stmt).zipIdx)
    (kids : e.kids = [.node "call" ks])
    (called : ks.find? (·.prod == "callee") = some callee)
    (head : callee.tokens.head? = some tok)
    (selected : c.base.params.target fn.name tok.start = some target)
    (library : target.kind = .supplied entry)
    (resume : c.suppliedResume fn pos raw.stmt (rowExprs raw.stmt).length i = some q)
    (point : (match saved.inside with | none => q | some w => w.next q) = saved) :
    tok.start ∈ c.returnTokens saved := by
  unfold returnTokens
  rw [lookup]
  refine List.mem_flatMap.mpr ⟨pos, mem_bodyPositions placed, ?_⟩
  refine List.mem_flatMap.mpr ⟨raw, by simp [placed], ?_⟩
  refine List.mem_filterMap.mpr ⟨(e, i), expr, ?_⟩
  simp [kids, called, head, selected, library, resume, point, guard]

#print axioms tokenAtReturn

end Kernel.SiteCode
