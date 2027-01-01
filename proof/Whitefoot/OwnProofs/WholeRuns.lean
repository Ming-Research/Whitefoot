module

public import Whitefoot.OwnProofs.Aliasing
public import Whitefoot.OwnProofs.CountedRuns
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.HandlesAtEnd
public import Whitefoot.OwnProofs.MemberFacts
public import Whitefoot.OwnProofs.OccupiedReleases
public import Whitefoot.OwnProofs.RetainedRoutes
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.RangeLength
public import Whitefoot.OwnProofs.Resolution
public import Whitefoot.LaunchViewsProof
public import Whitefoot.Unlaunched
public import Whitefoot.WalkRealizes

/-!
# The statements of part L4 about the machine's own runs

The invariants are proved over a run that gives its own steps (`SeqRun`,
`Runs.lean`). Here an execution of the machine is such a run (`Realized.run`),
and where it launches no parallel group, what is asked of the execution holds of
the run (`Realized.MemberFree`). `MemberConclusions.lean` reads an execution with
members run in order as a run too, and gives the statements of
`OwnStatements.lean` and `StopStatements.lean` of both.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

@[expose] public section


namespace Kernel

namespace Realized

section
variable {C P Ty : Type} [Code C P]

/-- The execution as a run whose steps are the machine's. -/
def run (R : Realized C P Ty) : SeqRun C P Ty :=
  { R with order := .machine, idle := fun _ => false, moving := fun _ => false, Goes := fun m src m' => stepAt R.code R.env m src = some m' }

theorem run_passes {R : Realized C P Ty} {a b : Machine P} : R.run.Passes a b ↔ Reaches R.code R.env a b := by
  constructor
  · intro path
    change StepPath R.run.Goes a b at path
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first _ ih => exact .step _ _ _ src first ih
  · intro path
    show StepPath R.run.Goes a b
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first _ ih => exact .step _ _ _ src first ih

theorem run_passesAbove {R : Realized C P Ty} {s : StrandId} {d : Nat} {a b : Machine P} :
    R.run.PassesAbove s d a b ↔ ReachesAbove R.code R.env s d a b := by
  constructor
  · intro path
    change PathAbove R.run.Goes s d a b at path
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first deep _ ih => exact .step _ _ _ src first deep ih
  · intro path
    show PathAbove R.run.Goes s d a b
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first deep _ ih => exact .step _ _ _ src first deep ih

/-- A path above a depth is one of the execution's. -/
theorem _root_.Kernel.ReachesAbove.reaches {c : C} {env : Env} {s : StrandId} {d : Nat} {a b : Machine P}
    (path : ReachesAbove c env s d a b) : Reaches c env a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src first _ _ ih => exact .step _ _ _ src first ih

/-- Each machine of an execution is one of its own. -/
theorem run_calm {R : Realized C P Ty} {m : Machine P} : R.run.Calm m := fun _ _ _ _ _ => rfl

theorem run_at {R : Realized C P Ty} {m : Machine P} :
    R.run.At m ↔ Reaches R.code R.env (Machine.start R.code) m :=
  ⟨fun h => run_passes.mp h.2, fun h => ⟨⟨⟨⟨fun _ _ _ lt _ => lt⟩, ⟨fun _ _ no => (by cases no), fun _ no => (by cases no), rfl,
      fun _ no => (by cases no)⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ same _ _ _ _ _ _ => same⟩, fun _ _ => ⟨⟨fun _ _ => rfl, .inl run_calm⟩, fun _ _ goes => .honest goes⟩⟩, run_passes.mpr h⟩⟩

private theorem at_eq (R : Realized C P Ty) : R.run.At = Reaches R.code R.env (Machine.start R.code) :=
  funext fun _ => propext run_at

private theorem passes_eq (R : Realized C P Ty) : R.run.Passes = Reaches R.code R.env :=
  funext fun _ => funext fun _ => propext run_passes

theorem run_running {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} :
    R.run.Running m s st f ↔ RunningFrame R.code R.env m s st f :=
  and_congr ((and_iff_left ⟨rfl, run_calm⟩).trans run_at) Iff.rfl

private theorem running_eq (R : Realized C P Ty) : R.run.Running = RunningFrame R.code R.env :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext run_running

variable {R : Realized C P Ty} {m : Machine P}

theorem run_strictlyBefore {u : Machine P} : R.run.StrictlyBefore m u ↔ Kernel.StrictlyBefore R.code R.env m u := by
  unfold SeqRun.StrictlyBefore
  rw [at_eq, passes_eq]
  exact Iff.rfl

theorem run_passedBy {now : Prop} {u : Machine P} :
    R.run.PassedBy now m u ↔ Kernel.PassedBy R.code R.env now m u :=
  or_congr run_strictlyBefore Iff.rfl

theorem run_crossed {u v : Machine P} {src : StepSource} :
    R.run.Crossed m u src v ↔ Kernel.Crossed R.code R.env m u src v := by
  unfold SeqRun.Crossed
  rw [at_eq, passes_eq]
  exact Iff.rfl

theorem run_createdAs {o : ObjId} {t : Ty} :
    R.run.CreatedAs m o t ↔ Kernel.CreatedAs R.code R.env R.prog R.nodeOf m o t := by
  unfold SeqRun.CreatedAs
  rw [running_eq, passes_eq]
  exact Iff.rfl

end

/-! ## Executions without members

Where no group is launched, no frame is a member's: each statement is read in
its frame's own activation, and what chapter 7 asks of the execution is asked of
its run. -/

/-- The execution launches no parallel group, and each of its frames is read in
its own activation. -/
structure MemberFree {C P Ty : Type} [Code C P] [PointReading P] (R : Realized C P Ty) : Prop where
  acts : ∀ m : Machine P, Reaches R.code R.env (Machine.start R.code) m → ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.readAct = f.act
  launches : LaunchesNone R.code R.env

theorem noLaunch_of {C P : Type} [Code C P] {c : C} {env : Env} (never : LaunchesNone c env) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : m.launches = [] := by
  refine (reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => Reaches c env (Machine.start c) m ∧ m.launches = []) ⟨.refl _, rfl⟩ ?_ reach).2
  intro m m' src _ ⟨reach, none_⟩ step
  refine ⟨reach.tail step, ?_⟩
  rcases LaunchViews.stepAt_launches step with ⟨same, _⟩ | ⟨st, f, members, cells, next, rfl, site, _⟩
  · rw [same, none_]
  · obtain ⟨found, due, mode, frames, store, evs, ran⟩ := site
    obtain ⟨_, _, taken⟩ := stepBy_next (show stepBy c env m st.id = some m' from step)
    exact (never m st.id st f ⟨reach, (stepStrand_next_shape taken).1, found, due, mode, frames⟩ _ _ _ _ _ ran).elim

/-- Such an execution takes no permission. -/
theorem noneTaken_of_launchesNone {C P : Type} [Code C P] {c : C} {env : Env} (never : LaunchesNone c env)
    {m : Machine P} (reach : Reaches c env (Machine.start c) m) : NoneTaken m := by
  intro x mem
  obtain ⟨pt, there⟩ := LaunchViews.members_recorded reach x mem
  rw [noLaunch_of never reach] at there
  cases there

/-- A true walk whose test at each machine includes `envFree` meets no launch,
which reads the implementation's choice, under any environment. -/
theorem launchesNone_of_walk {C P α : Type} [Code C P] {c : C} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (walked : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (free : ∀ x, node x = true → envFree c x = true) (env : Env) : LaunchesNone c env := by
  intro m s st f ⟨reach, live, found, pending, mode, rest, frames⟩ store evs ms cells next ran
  have quiet := readsEnv_free (free m (walk_live_node walked free (reaches_unordered reach) live)) s
  have goes : st.completed = false := by
    cases done : st.completed with
    | false => rfl
    | true =>
      have none_ := (StrandOrigins.everyone reach s st found).done done
      rw [frames] at none_
      cases none_
  simp [readsEnv, live, found, goes, mode, pending, rowReadsEnv, frames, ran, Control.readsEnv] at quiet

/-- Such a walk of a code whose points each read their frame's own activation
gives that no frame of the execution is a member's. -/
theorem memberFree_of_walk {C P Ty α : Type} [Code C P] [PointReading P] {R : Realized C P Ty}
    {node : Machine P → Bool} {carry : α → Machine P → α} {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (walked : walk R.code ({} : Env).unordered node carry leaf n a (Machine.start R.code) = true)
    (free : ∀ x, node x = true → envFree R.code x = true)
    (own : ∀ m, Reaches R.code R.env (Machine.start R.code) m → ∀ st ∈ m.strands, ∀ f ∈ st.frames, f.readAct = f.act) :
    R.MemberFree :=
  ⟨own, launchesNone_of_walk walked free R.env⟩

namespace MemberFree

section
variable {P Ty : Type} [PointReading P]

theorem own_frame {f : Frame P} (own : f.readAct = f.act) : ({ f with act := f.readAct } : Frame P) = f := by
  rw [own]

theorem ends_apart {n : NodeMap P Ty} {f below : Frame P} {row : Row P}
    (ends : MemberControl.ends n f below row = true) : f.act ≠ f.readAct := by
  unfold MemberControl.ends at ends
  split at ends
  · simp only [MemberControl.resumes, Bool.and_eq_true, bne_iff_ne] at ends
    exact ends.1.1.2
  · cases ends

theorem seen_own {b : Body Ty} {fn k : Nat} {n : NodeMap P Ty} {f : Frame P} {rest : List (Frame P)}
    {node : Node Ty} {res seen : RowResult P} (own : f.readAct = f.act)
    (quiet : ∀ store evs ms cells next, res ≠ .ok store evs (.overlap ms cells next))
    (saw : seenResult b fn n f rest k node res = some seen) : seen = res := by
  cases res with
  | stuck => exact (Option.some.inj saw).symm
  | ok store evs ctl =>
    have read : MemberControl.read store b fn n f rest k node ctl = some ctl := by
      cases ctl with
      | overlap ms cells next => exact (quiet _ _ _ _ _ rfl).elim
      | _ => simp [MemberControl.read, own]
    simp only [seenResult, read, Option.map_some, Option.some.injEq] at saw
    exact saw.symm

omit [PointReading P] in
theorem stateNode_of {n : NodeMap P Ty} {pt : P} {x : Nat × Nat} (at_ : n pt = some x) : n.stateNode pt = some x := by
  unfold NodeMap.stateNode
  rw [at_]
  rfl

omit [PointReading P] in
theorem delivered_own [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty} {n : NodeMap P Ty} {m : Machine P}
    {st : Strand P} (fit : deliveredStateFit tc prog n.stateNode m st = true) :
    deliveredStateFit tc prog n m st = true := by
  unfold deliveredStateFit at fit ⊢
  split
  · rename_i o x more f rest pending frames
    rw [pending, frames] at fit
    cases at_ : n f.point with
    | none => rfl
    | some p =>
      dsimp only at fit ⊢
      rw [stateNode_of at_] at fit
      exact fit
  · rfl

end

variable {C P Ty : Type} [Code C P] [PointReading P] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P}

theorem noneTaken (free : R.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) m) : NoneTaken m :=
  noneTaken_of_launchesNone free.launches reach

theorem at_ (free : R.MemberFree) (here : R.run.At m) : OrderedAt R.code R.env m :=
  ⟨run_at.mp here, free.noneTaken (run_at.mp here)⟩

theorem ordered (free : R.MemberFree) (running : R.run.Running m s st f) : OrderedFrame R.code R.env m s st f :=
  ⟨run_running.mp running, free.noneTaken (run_running.mp running).1⟩

theorem stack (free : R.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) m)
    (found : m.strand? s = some st) : ∀ g ∈ st.frames, g.readAct = g.act :=
  free.acts m reach st (List.mem_of_find?_eq_some found)

theorem own (free : R.MemberFree) (running : R.run.Running m s st f) : f.readAct = f.act := by
  have on := run_running.mp running
  obtain ⟨rest, frames⟩ := on.2.2.2.2.2
  exact free.stack on.1 on.2.2.1 f (by rw [frames]; exact List.mem_cons_self)

theorem frames (free : R.MemberFree) (running : R.run.Running m s st f) :
    readFrames R.nodeOf st.frames = st.frames :=
  readFrames_plain _ (free.stack (run_running.mp running).1 (run_running.mp running).2.2.1)

end MemberFree

section
variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

theorem run_capturesKeptOn (free : R.MemberFree) {m' : Machine P} {src : StepSource}
    (kept : CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf R.val m m' src) : R.run.capturesKeptOn m m' src := by
  intro t t' st st' g g' here run goes found mem found' same
  have reach := run_at.mp here
  have goes : stepAt R.code R.env m src = some m' := goes
  have reach' := reach.tail goes
  have own := free.stack reach found
  have own' := free.stack reach' found'
  have all := fun mem' : g' ∈ st'.frames =>
    kept t t' st st' g g' reach (free.noneTaken reach') run goes found (by rw [speakers_plain own]; exact mem)
      found' (by rw [own' g' mem', own g mem, same])
  rw [speakers_plain own, speakers_plain own', readFrames_plain R.nodeOf own'] at all
  refine ⟨fun rest top => .inr fun fn j b a at_ body state => ?_, fun rest g0 rest' top top' below fn j b a at_ body state => ?_,
    fun g0 rest g1 rest' top below top' below' => ?_⟩
  · have mem' : g' ∈ st'.frames := by rw [top]; exact List.mem_cons_self
    have both := (all mem').1 rest top fn j b a (MemberFree.stateNode_of at_) body state
    rw [own' g' mem'] at both
    exact both
  · have mem' : g' ∈ st'.frames := by rw [top']; exact List.mem_cons_of_mem _ below
    have both := (all mem').2.1 rest g0 rest' top top' below fn j b a (MemberFree.stateNode_of at_) body state
    rw [own' g' mem'] at both
    exact both
  · have mem' : g' ∈ st'.frames := by rw [top']; exact List.mem_cons_of_mem _ below'
    exact (all mem').2.2 g0 rest g1 rest' top below top' below'

omit [DecidableEq Ty] in
/-- What the relation says of the objects a row creates. -/
theorem run_creationsWalkAt (free : R.MemberFree) (walks : CreationsWalkAt R.code R.env R.tc R.prog R.nodeOf m) :
    R.run.creationsWalkAt m :=
  fun s st f store evs k w v d n running ran => walks s st f store evs k w v d n (free.ordered running) ran

omit [DecidableEq Ty] in
theorem run_hostValuesFitAt (free : R.MemberFree)
    (host : HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m) : R.run.hostValuesFitAt m := by
  intro s st f store evs ctl fn j b node running active ran at_ body atBody
  have fit := host s st f store evs ctl fn j b node (free.ordered running) active ran at_ body atBody
  rw [MemberFree.own_frame (free.own running)] at fit
  exact fit

theorem run_rowsRealizeAt (free : R.MemberFree)
    (rows : RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m) : R.run.rowsRealizeAt m := by
  intro s st f running
  have on := free.ordered running
  have own := free.own running
  obtain ⟨rest, frames⟩ := on.1.2.2.2.2.2
  have named := (rows.1 on.2 s st f rest on.1 frames).1.2
  rcases RowsRealizeAt.turn rows on frames with ⟨fn, j, at_, ok, joins, grounds⟩ | ⟨below, tail, _, ends⟩
  · refine ⟨fn, j, at_, ?_, joins, by rw [frames]; exact named, fun p q yes => ?_⟩
    · unfold frameRealizes frameRealizesAt at ok
      obtain ⟨here, found, ok⟩ := (Option.any_eq_true _ _).mp ok
      obtain ⟨seen, saw, acts⟩ := (Option.any_eq_true _ _).mp ok
      have same := MemberFree.seen_own own (free.launches m s st f on.1) saw
      rw [← frames, free.frames running, own, same] at acts
      unfold stepRealizes
      rw [show nodeAt? R.run.tc R.run.prog R.run.pr fn j = some here from found]
      exact acts
    · obtain ⟨b, body, ground⟩ := grounds p q yes
      rw [own] at ground
      exact ⟨b, body, ground⟩
  · exact (MemberFree.ends_apart ends own.symm).elim

/-- What realization says of one machine and what is taken there. -/
theorem run_realizesAt (free : R.MemberFree)
    (rows : RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (walks : CreationsWalkAt R.code R.env R.tc R.prog R.nodeOf m)
    (host : HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val m) : R.run.RealizesAt m :=
  ⟨run_rowsRealizeAt free rows, run_creationsWalkAt free walks, run_hostValuesFitAt free host⟩

/-- Realization of some machines and steps, read over the run. A prefix is
enough: nothing is asked of a machine outside them. -/
theorem run_realizesOn (free : R.MemberFree) {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (real : RealizesOn on over R.code R.env R.tc R.pr R.prog R.nodeOf R.val) : R.run.RealizesOn on over := by
  obtain ⟨a, b, c, d, e, f, g, i, k, ⟨entry, _⟩, start, rows, ⟨walks, host⟩, kept, lawful⟩ := real
  exact ⟨a, b, c, d, e, f, g, i, k, entry, start, fun m at_ => run_rowsRealizeAt free (rows m at_),
    ⟨fun m at_ => run_creationsWalkAt free (walks m at_), fun m at_ => run_hostValuesFitAt free (host m at_)⟩,
    fun m m' src at_ => run_capturesKeptOn free (kept m m' src at_), lawful⟩

theorem run_realizes (free : R.MemberFree) (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    R.run.realizes :=
  run_realizesOn free real

omit [DecidableEq Ty] in
theorem run_provesHoldsAt (free : R.MemberFree) (holds : ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val m) :
    R.run.provesHoldsAt m := by
  intro s st f fn j running at_ v keys q yes
  have here := holds s st f fn j (free.ordered running).1 at_ v keys q yes
  rw [free.own running] at here
  exact here

omit [DecidableEq Ty] in
theorem run_provesHolds (free : R.MemberFree) (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val) :
    R.run.provesHolds :=
  fun m s st f fn j running =>
    run_provesHoldsAt free (holds m (free.ordered running).2) s st f fn j running

theorem run_statesFit (free : R.MemberFree) (fit : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m) :
    R.run.StatesFitAt m where
  guardFit live _ := fit.guardFit live
  openFit s st f fn j running at_ := by
    have here := fit.openFit s st f fn j (run_running.mp running) at_
    rw [free.own running] at here
    exact here
  closeFit live _ st mem := MemberFree.delivered_own (fit.closeFit live st mem)

omit [DecidableEq Ty] in
theorem run_frozenFit (free : R.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) m)
    (fit : FrozenContentsFit R.code R.env R.tc R.prog R.nodeOf m) : R.run.FrozenFitAt m := by
  constructor
  · intro _ s st look
    have atStart := fit.1 s st look
    rw [readFrames_plain _ (free.stack reach look)] at atStart
    exact atStart
  · intro s st f running n u cut
    have atCut := fit.2 s st f (run_running.mp running) n u cut
    rw [free.frames running] at atCut
    exact atCut

theorem run_frozen (free : R.MemberFree) (fit : FrozenValuesFit R) : R.run.FrozenValuesFit :=
  fun m reach => run_frozenFit free (run_at.mp reach) (fit m (free.at_ reach))

theorem run_machineFacts (free : R.MemberFree) (reach : Reaches R.code R.env (Machine.start R.code) m)
    (facts : MachineFacts R.code R.env R.tc R.pr R.prog R.nodeOf m) : R.run.MachineFacts m where
  statementsLive := facts.statementsLive
  outsideState s st f fn j running at_ := by
    have here := facts.outsideState s st f fn j (run_running.mp running) at_
    rw [free.own running, free.frames running] at here
    exact here
  frozen := run_frozenFit free reach facts.frozen
  handles := facts.handles
  rowHandles s st f running := facts.rowHandles s st f (run_running.mp running)
  contents := {
    run_statesFit free facts.contents.toStatesFit with
    beginType := fun live _ st mem f after os begins o ho => by
      have here := facts.contents.beginType live st mem f after os begins o ho
      refine ⟨here.1, fun t made => ?_⟩
      have typed := here.2 t (run_createdAs.mp made)
      obtain ⟨_, _, ⟨rest, frames⟩, _⟩ := InOrder.beginCapture_some begins
      have own := free.acts m reach st mem
      rw [readFrames_plain _ own, MemberFree.own_frame (own f (by rw [frames]; exact List.mem_cons_self))] at typed
      exact typed }
  words _ live st mem q o t get address := by
    refine facts.words live st mem q o t get ?_
    dsimp only
    rw [readFrames_plain _ (free.acts m reach st mem)]
    exact address
  namesAlike s st f fn j running at_ := by
    have here := facts.namesAlike s st f fn j (run_running.mp running) at_
    rw [free.own running] at here
    exact here

theorem run_premises (free : R.MemberFree) (given : R.premises m) : R.run.premises m := by
  obtain ⟨real, holds, ⟨reach, _⟩, record, race, constants, facts⟩ := given
  exact ⟨(run_realizesOn free real).mono (fun _ => run_passedBy.mp) (fun _ _ _ => run_crossed.mp),
    fun u at_ s st f fn j running =>
      run_provesHoldsAt free (holds u (run_passedBy.mp at_) (free.ordered running).2) s st f fn j running,
    run_at.mpr reach, record, race, constants,
    fun m₀ here path => run_machineFacts free (run_at.mp here) (facts m₀ (run_at.mp here) (run_passes.mp path))⟩

theorem run_runs (free : R.MemberFree) {st : Strand P} {f : Frame P} {fn j : Nat} (runs : R.runs m st f fn j) :
    R.run.runs m st f fn j :=
  ⟨run_premises free runs.1, runs.2.1.imp fun _ => run_running.mpr, runs.2.2⟩

theorem run_rowsKeepHandles (free : R.MemberFree) (keeps : RowsKeepHandles R) : R.run.RowsKeepHandles := by
  intro m s st f store evs ctl running ran
  have both := keeps m s st f store evs ctl (free.ordered running) ran
  rw [free.own running] at both
  exact both

theorem run_rowsKeepHandleTypes (free : R.MemberFree) (keeps : RowsKeepHandleTypes R) : R.run.RowsKeepHandleTypes :=
  fun m s st f fn j c a node store evs ctl running at_ inBody ran =>
    keeps m s st f fn j c a node store evs ctl (free.ordered running) at_ inBody ran

omit [DecidableEq Ty] in
theorem run_prefixHandleOrigins (free : R.MemberFree) (keeps : ∀ m, PrefixHandleOrigins R m) :
    R.run.PrefixHandleOrigins := by
  intro m s st f run n u cut q o t head
  have origins := keeps m s st f (run_running.mp run) n u cut q o t
  simp only [free.frames run] at origins
  exact origins head

omit [DecidableEq Ty] in
theorem run_hostValues (free : R.MemberFree) (quiet : HostValuesHoldNoHandle R) : R.run.HostValuesHoldNoHandle :=
  fun m s st f store evs ctl running ran => quiet m s st f store evs ctl (free.ordered running) ran

theorem run_exits (free : R.MemberFree) (walks : ExitsWalkTheirType R) : R.run.ExitsWalkTheirType :=
  fun m s st f fn j b node a store evs ctl rel running => walks m s st f fn j b node a store evs ctl rel (free.ordered running)

omit [DecidableEq Ty] in
theorem run_starts (free : R.MemberFree) (walks : StartsWalkTheirType R) : R.run.StartsWalkTheirType :=
  fun m s st f store evs ctl running => walks m s st f store evs ctl (free.ordered running)

theorem run_attempts (free : R.MemberFree) (attempts : RowsAttemptTheirNode R) : R.run.RowsAttemptTheirNode := by
  intro m s st f fn j c a node running at_ inBody
  have ok := (attempts m s st f fn j c a node (free.ordered running) at_ inBody).1
  rw [free.own running, free.frames running] at ok
  exact ok

theorem run_headers (free : R.MemberFree) (headers : HeadersMatchTheirStatements R) :
    R.run.HeadersMatchTheirStatements := by
  intro m s st f callers o hd seen next fn j c a node here _ live found pending mode due alone frames at_ inBody
  have both := headers m s st f callers o hd seen next fn j c a node (free.at_ here) live found pending mode due alone
    frames at_ inBody
  have own := free.stack (run_at.mp here) found
  rw [readFrames_plain _ own, own f (by rw [frames]; exact List.mem_cons_self)] at both
  exact both

theorem run_stateContents (free : R.MemberFree) (fit : StateContentsFit R) : R.run.StateContentsFit :=
  fun m here => run_statesFit free (fit m (free.at_ here))

end
end Realized

open Realized

/-! ## The statements of chapter 7 over a run

Each follows from the agreement of the frames, which `returnAgrees` closes. -/

namespace SeqRun

theorem consumedNotReused : ConsumedNotReused := consumedNotReused_of_framesAgree framesAgree

theorem headerSummaryCovers : HeaderSummaryCovers := headerSummaryCovers_of_framesAgree framesAgree

theorem noHoleObserved : NoHoleObserved := noHoleObserved_of_framesAgree framesAgree firstEventReady

theorem releaseFixedPerEdge : ReleaseFixedPerEdge :=
  releaseFixedPerEdge_of_parts distinctReleases (occupiedReleases_of_framesAgree framesAgree)

theorem releasedExactlyOnce : ReleasedExactlyOnce := fun _ _ _ _ _ R m =>
  releasedExactlyOnce_of_obligations SeqRun.machinesWellFormed
    (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
    edgeKeepsAgreement R (allAgree_of_agreeing returnAgrees R) m

theorem resolveAgreesWithConcretize : ResolveAgreesWithConcretize :=
  resolveAgreesWithConcretize_of_framesAgree framesAgree

theorem staticValidityIsRefValid : StaticValidityIsRefValid :=
  staticValidityIsRefValid_of_framesAgree framesAgree

theorem validReferenceExists : ValidReferenceExists := validReferenceExists_of_framesAgree framesAgree

end SeqRun

/-! ## The machines a member-free execution reaches -/

section
variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty}

/-- `SeqRun.reached_of_realizes` at the machines an execution without members
reaches. -/
theorem reached_of_realizes (free : R.MemberFree) (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) :
    R.run.Reached m ∧ BeginsUnheld R.run m ∧ R.run.AgreedRun m ∧ HandlesCountedIn m :=
  SeqRun.reached_of_realizes (R := R.run) (run_realizes free real) (run_provesHolds free holds) constants
    (run_rowsKeepHandles free keeps) (run_hostValues free bare) (run_exits free exits) (run_starts free starts) waiting
    (run_stateContents free contents) (run_frozen free frozen) (run_rowsKeepHandleTypes free rows) plain m (run_at.mpr reach)

/-- Conditional composition using the general frozen-content obligation. -/
theorem premises_of_frozen_contents (fit : FrozenContentsFitOfRealization)
    (free : R.MemberFree) (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (origins : ∀ m, PrefixHandleOrigins R m)
    (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) :
    R.run.Reached m ∧ BeginsUnheld R.run m ∧ R.run.AgreedRun m ∧ HandlesCountedIn m :=
  reached_of_realizes free real holds constants keeps bare exits starts waiting contents
    (fit C P Ty R real holds constants keeps bare exits starts waiting contents rows origins plain) rows plain m reach

end

end Kernel
