module

public import Whitefoot.ReadProgram.Started
public import Whitefoot.DescribeProof.OrdinaryFrames
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.EntryReturnStatements
public import Whitefoot.DescribeStatements.Began
public import Whitefoot.SuppliedSites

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

/-- The start wrapper changes the initial arguments only. Both forms
of installation retain the same row, bound store and trace test. -/
theorem began_started {code : Started LinkedSites} :
    Began code issued installed s f ↔ Began code.code issued installed s f := by
  constructor <;> intro began <;> cases began with
  | call row stored valid =>
    exact .call ⟨row.ready, row.found, row.frames, row.ran⟩ stored valid
  | start row stored valid =>
    exact .start ⟨row.ready, row.found, row.frames, row.ran⟩ stored valid

/-- Keep the actual call or start, including binding and reference
validity, at the step immediately before the running entry. -/
theorem preparedInstallation (formed : start.Formed)
    (prepared : R.codeFor src env.inputs = some c)
    (ex : ExecutionFrom c env (R.startOf src start) (current :: priorMachines))
    (cut : (installed :: issued :: past) <:+ current :: priorMachines)
    {issuer : StrandId} (step : stepBy c env issued issuer = some installed)
    (began : DescribeProof.Began c issued installed s f)
    (entry : Ready installed s f) (now : Ready current t g) (same : f.act = g.act) :
    let code := R.startedFor src env start formed prepared
    ∃ history j x y,
      RunTo code env history priorMachines.length ∧ j < priorMachines.length ∧
      history j = issued ∧ prior history j = past ∧
      history (j + 1) = installed ∧ history priorMachines.length = current ∧
      prior history priorMachines.length = priorMachines ∧
      stepBy code env (history j) issuer = some (history (j + 1)) ∧
      DescribeProof.Began code (history j) (history (j + 1)) s f ∧
      RunningFrame code env (history (j + 1)) s x f ∧
      RunningFrame code env (history priorMachines.length) t y g ∧
      FrameSlot.Same (installed :: issued :: past) (current :: priorMachines) s t x y f g := by
  obtain ⟨history, j, x, y, run, lt, atIssue, before, atEntry, last, tail, first, currentFrame, interval⟩ :=
    preparedInterval formed prepared ex cut entry now same
  refine ⟨history, j, x, y, run, lt, atIssue, before, atEntry, last, tail, ?_, ?_,
    first, currentFrame, interval⟩
  · rw [atIssue, atEntry, stepBy_started]
    exact step
  · rw [atIssue, atEntry]
    exact (began_started (code := R.startedFor src env start formed prepared)).mpr began

#print axioms began_started
#print axioms preparedInstallation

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

/-- Inverting the refreshed target recovers the written lookup. The
release walk belongs to this execution, so only name and entry are
transported to the static target. -/
theorem originalTarget (prepared : R.codeFor src env.inputs = some c)
    {caller : String} {offset : Nat} {target : CallTarget} {entry : SourcePt}
    (actual : c.sites.base.params.target caller offset = some target)
    (kind : target.kind = .supplied entry) :
    ∃ old, (R.params src).target caller offset = some old ∧
      old.kind = .supplied entry ∧ target.name = old.name ∧
      (c.layout (R.layout src)).entry old.name = some entry ∧
      (c.layout (R.layout src)).supplied entry = some old.name := by
  have refreshed := actual
  rw [(execution_parts prepared).2.2.2.2] at refreshed
  obtain ⟨old, lookup, _⟩ := Option.bind_eq_some_iff.mp refreshed
  cases k : old.kind with
  | host fn writes ends =>
    have eq := Option.some.inj ((execution_host prepared lookup k).symm.trans actual)
    subst target
    rw [k] at kind
    cases kind
  | supplied pt =>
    obtain ⟨_, _, _, _, _, _, _, named, same, _, _, _, atEntry, marked, _⟩ :=
      execution_entry prepared lookup k actual
    have eq : pt = entry := TargetKind.supplied.inj (k.symm.trans (same.symm.trans kind))
    rw [eq] at k atEntry marked
    exact ⟨old, lookup, k, named, atEntry, marked⟩

#print axioms originalTarget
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
  simp [kids, called, head, selected, library, resume, guard]
  cases inside : saved.inside <;> rw [inside] at point <;> rw [ite_eq_left point] <;> rfl

open DescribeProof

private theorem giveExpr {s e : Tree} (call : RowCall s e) (give : s.prod = "give_stmt") :
    rowExprs s = [e] := by
  cases call with
  | given _ expr => simp [rowExprs, give, expr]
  | tested other => rcases other with other | other | other | other <;> simp [give] at other
  | tuple other | value other | bound other | passed other | assigned other | returned other
  | alone other => simp [give] at other

/-- A first-phase give has exactly one expression. Its saved point is
local even when two branches have the same following statement. -/
theorem giveToken {c : SiteCode} {prm : RowParams} {p entry : SourcePt} {offset : Nat} {path : List String}
    {fn : SourceFn} {raw : Tree} {target : CallTarget}
    (token : EntryCalls.AtToken prm c.base.source p offset path)
    (lookup : c.base.source.fn? p.fn = some fn) (placed : stmtAt fn.body p.pos = some raw)
    (give : raw.stmt.prod = "give_stmt") (phase : p.phase = 0)
    (selected : c.base.params.target p.fn offset = some target)
    (library : target.kind = .supplied entry) :
    offset ∈ c.returnTokens { fn := p.fn, pos := p.pos, phase := 1 } := by
  obtain ⟨f, s, e, ks, callee, tok, found, stmt, atRow, kids, called, head, rfl, _⟩ := token
  have eq : f = fn := Option.some.inj (found.symm.trans lookup)
  subst f
  have eq : s = raw := Option.some.inj (stmt.symm.trans placed)
  subst s
  have named : fn.name = p.fn := by
    unfold Source.fn? at lookup
    have hit := List.find?_some lookup
    exact eq_of_beq hit
  have one : rowExprs raw.stmt = [e] := by
    rcases atRow with ⟨side, row, call⟩ | ⟨_, _, _, stage, _⟩
    · rcases row with ⟨_, _, rfl⟩ | ⟨after, _⟩
      · exact giveExpr call give
      · simp [phase, afterPartMove] at after
    · simp [listStage?, give] at stage
  refine tokenAtReturn (i := 0) (q := { fn := p.fn, pos := p.pos, phase := 1 })
    lookup placed ?_ kids called head ?_ library ?_ rfl
  · rw [one]; exact List.mem_cons_self
  · rw [named]; exact selected
  · simp [suppliedResume, give, named]

#print axioms giveToken
#print axioms tokenAtReturn

end Kernel.SiteCode

namespace Kernel.Reader
open Prelude

/-- The concrete call target and the saved point identify a token in the
unrefreshed source. The issue may be a member of a parallel site. -/
theorem preparedToken {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    (prepared : R.codeFor src env.inputs = some c)
    {saved q : SourcePt} {fn : SourceFn} {pos : SPos} {raw e callee : Tree}
    {ks : List Tree} {tok : Tok} {target : CallTarget} {entry : SourcePt} {i : Nat}
    (lookup : c.sites.base.source.fn? saved.fn = some fn)
    (placed : stmtAt fn.body pos = some raw)
    (expr : (e, i) ∈ (rowExprs raw.stmt).zipIdx)
    (kids : e.kids = [.node "call" ks])
    (called : ks.find? (·.prod == "callee") = some callee)
    (head : callee.tokens.head? = some tok)
    (actual : c.sites.base.params.target fn.name tok.start = some target)
    (kind : target.kind = .supplied entry)
    (resume : (R.code src).suppliedResume fn pos raw.stmt (rowExprs raw.stmt).length i = some q)
    (point : (match saved.inside with | none => q | some w => w.next q) = saved) :
    tok.start ∈ (R.code src).returnTokens saved := by
  obtain ⟨old, selected, library, _⟩ := originalTarget prepared actual kind
  rw [(execution_parts prepared).2.1] at lookup
  exact SiteCode.tokenAtReturn (c := R.code src) lookup placed expr kids called head selected library resume point

#print axioms preparedToken

end Kernel.Reader
