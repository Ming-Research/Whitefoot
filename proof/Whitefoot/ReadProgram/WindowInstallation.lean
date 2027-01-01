module

public import Whitefoot.ReadProgram.Issue
public import Whitefoot.Prelude.ReaderWindows
public import Whitefoot.CallProof.FrameMoves

/-! # The ordered arguments installed on a prepared call edge -/

@[expose] public section

namespace Kernel.Reader
open Prelude

/-- Decoding the same ordered table gives the very same executable code. -/
theorem executionOf_codeFor {R : Reader} {src : SourceProgram} {inputs : Inputs}
    {entry : Modules.Inst} {keys : List Modules.Inst}
    (decoded : keys.mapM (Application.ofKey (R.library src).inventory entry) =
      some (R.library src).applications) :
    R.executionOf src (R.library src).inventory entry keys inputs = R.codeFor src inputs := by
  unfold executionOf
  rw [decoded]
  rfl

end Kernel.Reader

namespace Kernel.BeginsAt

/-- Freshness singles out the activation installed by this call. The
caller can itself be a member. The store is the one after evaluating
the operands, including their effects. -/
theorem callBindings {C : Type} [Code C SourcePt] {c : C} {env : Env}
    {m n : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {act : ActId} {out : Store} {events : List RowEvent} {entry next : SourcePt}
    {args : List (String × Held)} {dests : List Place}
    (begins : BeginsAt c env m s st f n act)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.call entry args dests next)) :
    act = (f.origin, (m.counts f.origin).acts) ∧ n.store = bindArgs out act args := by
  obtain ⟨_, _, found, empty, mode, fs, stack⟩ := begins.running
  obtain ⟨z, e, control, done⟩ :=
    ReplaySteps.rowNextOfPlain begins.step found empty mode stack ran rfl
  have stored : n.store = bindArgs out (f.origin, (m.counts f.origin).acts) args := by
    rw [done]
    change z.store = _
    rw [call_store control, ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_counts] <;> rfl
  obtain ⟨y, mem, h, frame, eq⟩ := begins.begun
  rw [done] at mem
  change y ∈ z.strands at mem
  rw [Strands.call_strands control, ReplaySteps.rowMachine_strands, ReplaySteps.rowMachine_counts] at mem
  rcases CallProof.out_set mem with rfl | old
  · have present : st ∈ m.strands := List.mem_of_find?_eq_some found
    rcases List.mem_cons.mp frame with rfl | tail
    · exact ⟨eq.symm, by rw [← eq]; exact stored⟩
    rcases List.mem_cons.mp tail with rfl | rest
    · exact (begins.fresh st present f (by rw [stack]; exact List.mem_cons_self) eq).elim
    · exact (begins.fresh st present h (by rw [stack]; exact List.mem_cons_of_mem _ rest) eq).elim
  · exact (begins.fresh y old h frame eq).elim

#print axioms callBindings

end Kernel.BeginsAt

namespace Kernel.ReadProgram.Parallel
open Prelude DescribeProof

private theorem pairs (xs : List (String × Held)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The static token may come from either an ordinary or a relocated
member call. Use its binding proof on the actual refreshed target. -/
theorem installedCall {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    {start : EntryStart} {formed : start.Formed}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src env.inputs = some c)
    {m n : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {act : ActId} {out : Store} {events : List RowEvent} {entry next : SourcePt}
    {args : List (String × Held)} {dests : List Place}
    (begins : BeginsAt (R.startedFor src env start formed prepared) env m s st f n act)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.call entry args dests next))
    {caller : String} {off : Nat} {old : CallTarget}
    (lookup : (R.params src).target caller off = some old) (kind : old.kind = .supplied entry)
    (binds : old.Binds args) :
    ∃ (target : CallTarget) (sent : List Held) (i : Nat) (app : Application) (sel : Specialization) (orig : Definition SourcePt),
      c.sites.base.params.target caller off = some target ∧
      sent.length = target.params.length ∧ args = TargetInstallation.bindings target sent ∧
      n.store = bindArgs out act (TargetInstallation.bindings target sent) ∧
      entry = suppliedPt i ∧ (r.outer.apps.map Prod.fst)[i]? = some app ∧ old.name = app.id ∧
      specializationOf app.name app.types app.consts r.built.parts.inv = some sel ∧
      supply (executionCells r.built.parts.inv env.inputs) env.inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some (orig : Definition SourcePt) ∧
      target = suppliedTarget (executionCells r.built.parts.inv env.inputs) app i { sel.fn with name := app.id } ∧
      Code.rowAt (R.startedFor src env start formed prepared) entry act = orig.first act := by
  have present := targetPresent read library params prepared caller off
  rw [lookup] at present
  obtain ⟨target, actual⟩ := Option.isSome_iff_exists.mp present
  have code : R.executionCode src r.built.parts.inv (r.outer.apps.map Prod.fst) env.inputs = some c := by
    unfold Reader.codeFor at prepared
    rw [library] at prepared
    exact prepared
  obtain ⟨i, app, sel, orig, point, idx, named, _, same, chosen, made, selected, _, _, row⟩ :=
    Reader.execution_entry code lookup kind actual
  obtain ⟨t, hit, _, _, _, transfer⟩ :=
    issueBindings read library params prepared actual (same.trans kind)
  cases Option.some.inj (hit.symm.trans lookup)
  obtain ⟨_, xs, pass, bound⟩ := (transfer args).mpr binds
  have names := EntryRows.passArgs_names _ _ _ pass
  have order : args = TargetInstallation.bindings target (xs.map Prod.snd) := by
    unfold TargetInstallation.bindings
    rw [← names, pairs]
    exact bound
  refine ⟨target, xs.map Prod.snd, i, app, sel, orig, actual, ?_, order, ?_, point, idx,
    named, chosen, made, selected, row act⟩
  · simpa only [List.length_map] using congrArg List.length names
  · rw [← order]
    exact (begins.callBindings ran).2

#print axioms installedCall

end Kernel.ReadProgram.Parallel
