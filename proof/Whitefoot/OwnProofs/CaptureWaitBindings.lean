module

public import Whitefoot.OwnProofs.CaptureWaitTurns
public import Whitefoot.OwnProofs.CaptureOther
public import Whitefoot.OwnProofs.ExitControlSame

/-! # Bindings from the entering row at the last guard observation -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {y : Strand P} {n : Machine P}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}

theorem Paused.enter_store (wait : Paused d p y)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) : n.store = d.store := by
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  have result := d.result
  rw [d.starts] at result
  obtain ⟨u, e, control, rfl⟩ := ReplaySteps.rowNextOf step d.running.2.2.1
    d.running.2.2.2.1 d.running.2.2.2.2.1 stack result
  change u.store = d.store
  refine Eq.trans ?_ (ReplaySteps.rowMachine_store d.m d.st.id d.store d.events)
  cases wait.mode with
  | all ctl _ => rw [ctl] at control; exact ControlSame.join_store control
  | one ctl _ _ _ _ => rw [ctl] at control; exact ControlSame.joinOne_store control
  | guard ctl _ => rw [ctl] at control; exact ControlSame.atomicBegin_store control

/-- No agreement after the guard is needed. The strand's own retries
leave the store alone, and intervening turns cannot edit this activation.
In particular this does not freeze the contents of a shared object. -/
theorem WaitingOn.bindings (history : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1))) (name : String) :
    (ms i).store.root? (.binding d.f.act name) = d.store.root? (.binding d.f.act name) := by
  induction history with
  | enter _ _ step _ wait => rw [wait.enter_store step]
  | @other j x prior away step _ ih =>
    obtain ⟨lt, _, _, look, wait⟩ := prior.current
    obtain ⟨reach, arrival, live, goes⟩ := past j lt (Nat.lt_succ_self _)
    obtain ⟨f, rest, frames, act, _, _⟩ := wait.stack
    have mem : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
    have eq := other_binding reach arrival live step goes look mem away name
    rw [act] at eq
    exact eq.trans (ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi))
  | retry prior _ step found wait ih =>
    obtain ⟨_, _, _, look, paused⟩ := prior.current
    obtain ⟨z, hit, result⟩ := paused.turn look step
    have eq := Option.some.inj (hit.symm.trans found)
    subst z
    rcases result with ⟨_, _, store⟩ | ⟨run, _⟩
    · rw [store]
      exact ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi)
    · cases wait.mode with
      | all _ mode | one _ _ _ _ mode | guard _ mode => rw [run] at mode; contradiction

theorem Paused.types (wait : Paused d p y) (s : Store) :
    d.R.rootTy y.frames s = d.R.rootTy d.st.frames s := by
  obtain ⟨f, rest, frames, act, point, stack⟩ := wait.stack
  rw [frames, stack]
  have pos : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
  rw [SharesKept.rootTy_top (R := d.R) act d.point pos]

/-- Follow an older witness at the waiting input, keeping its original
target map. This applies equally to join waits and guard observations. -/
theorem WaitingOn.older {h : Holder Ty} {G : TargetMap} {w : RowSelection Ty}
    (history : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (mem : h ∈ d.input.holders) (valid : h.invalid = none)
    (wit : w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G d.store
      (d.R.rootTy d.st.frames d.store) d.b h) :
    w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G (ms i).store
      (d.R.rootTy y.frames (ms i).store) d.b h := by
  induction history with
  | enter _ _ step _ wait =>
    rw [wait.enter_store step, wait.types]
    exact wit
  | @other j x prior away step _ ih =>
    obtain ⟨lt, _, _, look, wait⟩ := prior.current
    obtain ⟨reach, arrival, live, goes⟩ := past j lt (Nat.lt_succ_self _)
    obtain ⟨f, rest, frames, act, point, _⟩ := wait.stack
    have top : f ∈ x.frames := by rw [frames]; exact List.mem_cons_self
    have pos : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
    have good := RowEdit.prefix_good (d := d.toRowRun) List.nil_prefix
    rw [show (d.captures []).input = d.input from (d.capturePositions []).2.2.1] at good
    have old := ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi)
    rw [← act] at old ⊢
    exact other_selection reach arrival live step goes look top away pos d.body d.state
      good.holders mem valid old
  | retry prior _ step found wait ih =>
    obtain ⟨_, _, _, look, paused⟩ := prior.current
    obtain ⟨z, hit, result⟩ := paused.turn look step
    have eq := Option.some.inj (hit.symm.trans found)
    subst z
    rcases result with ⟨_, frames, store⟩ | ⟨run, _⟩
    · rw [frames, store]
      exact ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi)
    · cases wait.mode with
      | all _ mode | one _ _ _ _ mode | guard _ mode => rw [run] at mode; contradiction

/-- The part of the stack below the wait stays in place. Its paths
already crossed the accesses of the entering row. -/
theorem WaitingOn.caller_paths {rest : List (Frame P)} {g : Frame P} {fn k : Nat}
    {b : Body Ty} {a : AState Ty} {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (history : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (stack : d.st.frames = d.f :: rest) (mem : g ∈ rest)
    (pos : d.R.nodeOf g.point = some (fn, k)) (body : d.R.prog[fn]? = some b)
    (state : d.R.stateAt fn k = some a)
    (out : Paths entry d.R.tc (d.R.val d.m g) d.store (d.R.rootTy d.st.frames d.store) g.act G b a) :
    Paths entry d.R.tc (d.R.val d.m g) (ms i).store (d.R.rootTy y.frames (ms i).store) g.act G b a := by
  induction history with
  | enter _ _ step _ wait =>
    rw [wait.enter_store step, wait.types]
    exact out
  | @other j x prior away step _ ih =>
    obtain ⟨lt, _, _, look, wait⟩ := prior.current
    obtain ⟨reach, arrival, live, goes⟩ := past j lt (Nat.lt_succ_self _)
    obtain ⟨f, tail, frames, _, _, old⟩ := wait.stack
    have eq := (List.cons.inj (old.symm.trans stack)).2
    subst tail
    have member : g ∈ x.frames := by rw [frames]; exact List.mem_cons_of_mem _ mem
    have previous := ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi)
    refine ⟨previous.good, ?_⟩
    intro h hm valid
    obtain ⟨w, wit, tr⟩ := previous.selected h hm valid
    exact ⟨w, other_selection reach arrival live step goes look member away pos body state
      previous.good.holders hm valid wit, tr⟩
  | retry prior _ step found wait ih =>
    obtain ⟨_, _, _, look, paused⟩ := prior.current
    obtain ⟨z, hit, result⟩ := paused.turn look step
    have eq := Option.some.inj (hit.symm.trans found)
    subst z
    rcases result with ⟨_, frames, store⟩ | ⟨run, _⟩
    · rw [frames, store]
      exact ih fun k lo hi => past k lo (Nat.lt_succ_of_lt hi)
    · cases wait.mode with
      | all _ mode | one _ _ _ _ mode | guard _ mode => rw [run] at mode; contradiction

theorem Paused.acquisition {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {z : Strand P} (wait : Paused d p y) (look : (ms i).strand? d.strand = some y)
    (mode : y.mode = .atomic o hd seen p)
    (step : stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run) :
    (ms (i+1)).store = (ms i).store ∧
      d.R.rootTy z.frames (ms (i+1)).store = d.R.rootTy y.frames (ms i).store := by
  have stored : (ms (i+1)).store = (ms i).store := by
    obtain ⟨u, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨live, ⟨x, hit, going⟩, more⟩ := stepStrand_next_shape taken
    have same := Option.some.inj (look.symm.trans hit)
    subst x
    rw [eq]
    exact StackOrder.atomic_store (u := u) live look going more wait.empty mode taken
  refine ⟨stored, ?_⟩
  obtain ⟨w, hit, result⟩ := wait.turn look step
  have eq := Option.some.inj (hit.symm.trans found)
  subst w
  rcases result with ⟨again, _, _⟩ | ⟨_, f, rest, frames, moved, _, _⟩
  · cases again.mode with
    | all _ h | one _ _ _ _ h | guard _ h => rw [run] at h; contradiction
  · obtain ⟨g, tail, stack, _, point, _⟩ := wait.stack
    have equal := (List.cons.inj (frames.symm.trans stack)).1
    subst g
    have here : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
    obtain ⟨k, dest, _⟩ := wait.edge
    rw [stored, moved]
    unfold SeqRun.rootTy
    rw [stackRootTy_point here dest, frames]

/-- Recover the same whole-state reference at acquisition. Its declared
type comes from the last waiting machine, before taking the step. -/
theorem WaitingOn.acquired {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {name : String} {obj : ObjId} {z : Strand P}
    (history : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (mode : y.mode = .atomic o hd seen p)
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (binder : name ∈ d.b.atomicBinders)
    (saved : d.store.root? (.binding d.f.act name) = some (.ref ⟨.state obj, []⟩)) :
    (ms (i+1)).store.root? (.binding d.f.act name) = some (.ref ⟨.state obj, []⟩) ∧
      ∃ t, d.b.decl? name = some (t, .ref) ∧
        d.R.rootTy z.frames (ms (i+1)).store (.state obj) = some t := by
  obtain ⟨_, _, _, look, wait⟩ := history.current
  have bound := (history.bindings past name).trans saved
  rw [turn] at step
  obtain ⟨stored, types⟩ := wait.acquisition look mode step found run
  obtain ⟨f, rest, frames, act, point, _⟩ := wait.stack
  rw [types, stored]
  refine ⟨bound, ?_⟩
  have here : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
  rw [← act] at bound
  exact StepShares.binder_type reach (List.mem_of_find?_eq_some look) frames here d.body binder bound

/-- The incoming choice for a statement binder has only one possible
location. Its object comes from the actual row record. No equality of
reference values is used to identify paths of older holders. -/
theorem WaitingOn.atomic_delivery {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {x : String} {place : RPlace Ty} {guard : AtomicHead Ty} {z : Strand P}
    {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    {chosen : Holder Ty → Option (RowSelection Ty)}
    (wait : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (mode : y.mode = .atomic o hd seen p)
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (only : d.node.evs = [.atomicBegin x place guard])
    (original : Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store)) :
    Delivery d entry G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store) := by
  refine ⟨original.good, ?_⟩
  intro h mem valid
  obtain ⟨w, pick, tr, wit⟩ := original.pick h mem valid
  refine ⟨w, pick, tr, ?_⟩
  have member : h ∈ (evStep d.context d.input (.atomicBegin x place guard)).1.holders := by
    rw [d.leaves, only] at mem
    exact mem
  by_cases named : h.name ∈ (Ev.atomicBegin x place guard).begun
  · obtain ⟨obj, _, bound⟩ := (RowBegins.begin_waits (d := d.toRowContext.toInput) only).2 h.name named
    have binder := RowShares.binder_mem (d := d.toRowRun) only named
    obtain ⟨stored, t, decl, ty⟩ := wait.acquired past reach mode turn step found run binder bound
    have targets := (RowBegins.begin_holder d.context d.input x place guard).1 h member named
    have loc := wit.1.2.2.1
    rw [targets] at loc
    have held := Option.some.inj (wit.1.1.symm.trans bound)
    have places := wit.1.2.1
    rw [held] at places
    have same : w = ⟨.ref ⟨.state obj, []⟩, [⟨.state obj, []⟩], .path ⟨.state h.name, []⟩⟩ := by
      have ts : w.targets = [⟨.state obj, []⟩] := Option.some.inj places.symm
      have path := List.mem_singleton.mp loc
      cases w with
      | mk v qs l =>
        change v = _ at held
        change qs = _ at ts
        change l = _ at path
        rw [held, ts, path]
    rw [same]
    exact RowBegins.begin_witness targets stored decl ty
  · rcases AState.mem_bindStates.mp member with ⟨was, _⟩ | ⟨y, hy, rfl⟩
    · have old := wait.older past was valid wit
      obtain ⟨_, _, _, look, paused⟩ := wait.current
      rw [turn] at step
      obtain ⟨stored, types⟩ := paused.acquisition look mode step found run
      rw [types, stored]
      exact old
    · exact (named (List.mem_map.mpr ⟨y, hy, rfl⟩)).elim

end Kernel.CaptureArrival
