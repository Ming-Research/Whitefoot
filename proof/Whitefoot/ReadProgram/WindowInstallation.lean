module

public import Whitefoot.ReadProgram.Issue
public import Whitefoot.DescribeProof.WindowInterval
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

private theorem passedModes {ps : List (BoundaryParam Ty)} {vs : List Held}
    {xs : List (String × Held)}
    (pass : passArgs (ps.map fun p => (p.name, p.mode)) vs = .ok xs) :
    ∀ p h, (p, h) ∈ ps.zip (xs.map Prod.snd) → Reader.operandMode p h := by
  induction ps generalizing vs xs with
  | nil => simp
  | cons p ps ih =>
    cases vs with
    | nil => cases pass
    | cons h hs =>
      rw [List.map_cons, passArgs] at pass
      split at pass
      · cases pass
      · rename_i tail rest
        cases mode : p.mode <;> rw [mode] at pass <;> cases h <;> cases pass
        all_goals
          intro q v mem
          rcases List.mem_cons.mp mem with eq | later
          · cases eq
            unfold Reader.operandMode
            rw [mode] <;> rfl
          · exact ih rest q v later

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
      Code.rowAt (R.startedFor src env start formed prepared) entry act = orig.first act ∧
      ∀ p h, (p, h) ∈ sel.fn.boundary.params.zip sent → Reader.operandMode p h := by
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
    named, chosen, made, selected, row act, ?_⟩
  · simpa only [List.length_map] using congrArg List.length names
  · rw [← order]
    exact (begins.callBindings ran).2
  · rw [selected] at pass
    exact passedModes (ps := sel.fn.boundary.params) pass

/-- Recover the token and all bindings from the ordinary caller's
actual call. A relocated member can instead supply its token to
installedCall and use bindings_distinct with the same declaration. -/
theorem installedOrdinary {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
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
    (accepts : R.Accepts src) (reads : R.Reads src) (agree : DeclarationsAgree R src)
    (caller : f.point.caller = none) (outside : ¬ R.InSource src entry)
    {state : State (R.setting src)} (atCall : R.stateAt src (SPt.of f.point) = some state) :
    ∃ (off : Nat) (path : List String) (old : CallTarget), EntryCalls.AtToken (R.params src) (R.source src) f.point off path ∧
      (R.params src).target f.point.fn off = some old ∧ old.kind = .supplied entry ∧
    ∃ (target : CallTarget) (sent : List Held) (i : Nat) (app : Application) (sel : Specialization) (orig : Definition SourcePt),
      c.sites.base.params.target f.point.fn off = some target ∧
      sent.length = target.params.length ∧ args = TargetInstallation.bindings target sent ∧
      ((TargetInstallation.bindings target sent).map Prod.fst).Nodup ∧
      n.store = bindArgs out act (TargetInstallation.bindings target sent) ∧
      entry = suppliedPt i ∧ (r.outer.apps.map Prod.fst)[i]? = some app ∧ old.name = app.id ∧
      specializationOf app.name app.types app.consts r.built.parts.inv = some sel ∧
      supply (executionCells r.built.parts.inv env.inputs) env.inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some (orig : Definition SourcePt) ∧
      target = suppliedTarget (executionCells r.built.parts.inv env.inputs) app i { sel.fn with name := app.id } ∧
      Code.rowAt (R.startedFor src env start formed prepared) entry act = orig.first act ∧
      ∀ p h, (p, h) ∈ sel.fn.boundary.params.zip sent → Reader.operandMode p h := by
  obtain ⟨off, path, old, token, lookup, kind, binds⟩ :=
    issuedToken read library params prepared accepts reads caller outside atCall ran
      (.inl ⟨dests, next, rfl⟩)
  obtain ⟨target, sent, i, app, sel, orig, actual, count, order, rest⟩ :=
    installedCall read library params prepared begins ran lookup kind binds
  have distinct := EntryRows.bindings_distinct agree lookup binds
  rw [order] at distinct
  exact ⟨off, path, old, token, lookup, kind, target, sent, i, app, sel, orig, actual,
    count, order, distinct, rest⟩

#print axioms installedOrdinary
#print axioms installedCall

end Kernel.ReadProgram.Parallel

namespace Kernel.ReadProgram.Parallel
open Prelude StrandLocal FrameSlot

/-- At the first dispatch read the very vector installed by the caller.
Only the binding roots need isolation. In particular this conclusion
does not equate the contents of referenced windows across the prefix. -/
theorem firstWindow {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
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
    (ran : execRow st.reach (Code.rowAt (R.startedFor src env start formed prepared) f.point f.act)
      last.store [] = .ok out events ctl) :
    (∀ p ∈ sel.fn.boundary.params, last.store.get? (st.reached (Place.binding f.act p.name)) =
      m.store.get? (Place.binding f.act p.name)) ∧
    placesApart (sel.fn.boundary.params.map fun p => st.reached (Place.binding f.act p.name)) = true ∧
    ∃ es u, ArgumentSteps (executionCells r.built.parts.inv env.inputs) f.act st.reach last.store
      sel.fn.boundary.params sent es u ∧
      ∃ words edit vs writes result v fs gs,
        WindowRun (executionCells r.built.parts.inv env.inputs) row (sel.fn.boundary.params.map (·.type))
          f.act sent (resumePt i) st.reach u ([] ++ es) out events ctl words edit vs writes result v fs gs := by
  have linked : sourceDefinitions r.built.parts.inv env.inputs (r.outer.apps.map Prod.fst) =
      some c.definitions := by
    have h := (Reader.execution_parts prepared).1
    rw [library] at h
    exact h
  change execRow st.reach (Code.rowAt c f.point f.act) last.store [] = _ at ran
  rw [point] at ran
  obtain ⟨_, hs, es, u, taken, body⟩ :=
    LinkedSites.window_entry (c := c) linked index chosen lookup kept ran
  have same := idle.sameOn (List.suffix_refl _) keep
  have retained : ∀ p ∈ sel.fn.boundary.params, last.store.get? (st.reached (Place.binding f.act p.name)) =
      m.store.get? (Place.binding f.act p.name) := by
    intro p mem
    rw [localArgs p mem]
    exact same.get? [] (roots p mem)
  have apart := Reader.installedApart (sel := sel) (f := f) (st := st) selected count distinct localArgs
  have eq := Reader.window_arguments (sel := sel) selected count bound distinct retained apart taken
  subst hs
  exact ⟨retained, apart, es, u, taken, body⟩

#print axioms firstWindow

end Kernel.ReadProgram.Parallel
