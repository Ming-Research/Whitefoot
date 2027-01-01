module

public import Whitefoot.ConcurrencyProof.HandleLeaves
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.OwnProofs.Anchors
public import Whitefoot.OwnProofs.HostPlaces
public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.OwnProofs.SharesKept

/-!
# A step keeps the frozen values handles name [SHARE-1, EXEC-2]

A frozen value is written once, at the creation of its object, and leaves the
store with the release its end of life queues. No row writes one, and no
control does: the places a call returns to, those a host call names and the
one a creation, a share or an input fills are in no frozen value. An object
some stored handle names is live and counts that handle
(`MachineFacts.handles`), so no step ends its life or releases its root. So
each step, and the host's production of an outcome, leaves each frozen value a
stored handle names as it was (`handles_step`, `handles_production`),
whichever strand steps and whichever holds the handle.
-/

@[expose] public section


namespace Kernel
namespace FrozenSteps

open ExitFacts Strands ControlSame OpenStates
open StoreSame (Spares)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ : Machine P} {s : StrandId}
  {st y : Strand P} {f g : Frame P} {callers : List (Frame P)} {e : List Effect} {o : ObjId}

/-! ## The places that are written in no frozen value -/

/-- The places a host call names are at no constant and in no frozen value. -/
theorem named_ordinary {d : RowDone C P Ty} {dest : Place} {writes : List Place}
    (h : HostPlaces.HostCall d dest writes) {q : Place} (mem : q ∈ dest :: writes) : q.root.immutableB = false := by
  rcases h.source mem with ⟨e, he, cat, z, hz, cover⟩ | ⟨x, root, _⟩ | ⟨o, root, _⟩
  · rw [immutable_covers cover]
    exact d.toRowContext.entry_ordinary he cat hz
  · rw [root]
    rfl
  · rw [root]
    rfl

theorem call_ordinary {store : Store} {evs : List RowEvent} {name : String} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {n : P} (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.host name args waits dest writes n)) :
    ∀ q ∈ dest :: writes, q.root.immutableB = false :=
  HostPlaces.with_call (Q := fun _ _ _ _ _ => ∀ q ∈ dest :: writes, q.root.immutableB = false)
    (fun _ _ h _ mem => named_ordinary h mem) reach run running stack res

/-- They are in none while the strand waits for the host. -/
theorem waiting_ordinary (reach : R.Reached m) (run : R.AgreedRun m) (hy : y ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {produced : Option Held} (mode : y.mode = .host k dest writes next produced) :
    ∀ q ∈ dest :: writes, q.root.immutableB = false := by
  refine OtherRoots.waiting
    (Q := fun _ x => ∀ k dest writes next produced, x.mode = .host k dest writes next produced →
      ∀ q ∈ dest :: writes, q.root.immutableB = false) ?_ ?_ ?_ reach run y hy ⟨_, _, _, _, _, mode⟩
    k dest writes next produced mode
  · intro m m₁ s st f callers store evs name args dest writes next here now _ _ made _ k' dest' writes' next' p' eq
    have same : (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) =
        .host k' dest' writes' next' p' := eq
    cases same
    exact call_ordinary here now made.running made.frames made.row
  · intro _ _ _ _ _ _ _ _ _ old
    exact old
  · intro m m' x k d ws n _ _ _ _ mode old k' d' ws' n' p mode'
    cases (show (Mode.host k d ws n (some (R.env.inputs.hostOutcome x.origin k)) : Mode P) = .host k' d' ws' n' p
      from mode')
    exact old k d ws n none mode

theorem named_unfrozen {d : RowDone C P Ty} {dest : Place} {writes : List Place}
    (h : HostPlaces.HostCall d dest writes) {q : Place} (mem : q ∈ dest :: writes) : q.root.isFrozen = false :=
  Root.unfrozen_of_mutable (named_ordinary h mem)

theorem call_unfrozen {store : Store} {evs : List RowEvent} {name : String} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {n : P} (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.host name args waits dest writes n)) :
    ∀ q ∈ dest :: writes, q.root.isFrozen = false :=
  fun q mem => Root.unfrozen_of_mutable (call_ordinary reach run running stack res q mem)

theorem waiting_unfrozen (reach : R.Reached m) (run : R.AgreedRun m) (hy : y ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {produced : Option Held} (mode : y.mode = .host k dest writes next produced) :
    ∀ q ∈ dest :: writes, q.root.isFrozen = false :=
  fun q mem => Root.unfrozen_of_mutable (waiting_ordinary reach run hy mode q mem)

/-- The places a frame above the first of its strand returns to are in no
frozen value. -/
theorem dests_unfrozen (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: g :: callers) : ∀ q ∈ f.dests, q.root.isFrozen = false := by
  intro q hq
  obtain ⟨_, _, _, _, _, _, position⟩ :=
    pending_of_suspended (g :: callers) [] f (running_agrees run running stack).2 [] f g callers rfl q hq
  exact pending_unfrozen position

/-- The places a row's control returns to are in no frozen value. -/
theorem row_dests_unfrozen {store : Store} {evs : List RowEvent} {ctl : Control P} (reach : R.Reached m)
    (run : R.AgreedRun m) (running : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) : ∀ q ∈ ctl.pendingDest, q.root.isFrozen = false := by
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := running_agrees run running stack
  obtain ⟨node, _, o, atNode, _, out⟩ := ExitOthers.row_node reach running res point body
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o, store, events := evs
      ctl, reached := reach, running, point, body, atNode, state
      out, result := res, agrees, shared := SeqRun.shares_of_running run.share running point body state
      history := run }
  exact fun q hq => d.pendingUnfrozen hq

/-! ## The object of a stored handle -/

/-- The object `o` of machine `m` lives and counts a handle. -/
def Lives (m : Machine P) (o : ObjId) : Prop := ∃ ob, m.obj? o = some ob ∧ ob.live = true ∧ ob.handles ≠ 0

theorem lives {p : Place} (reach : R.Reached m) (live : m.ended = none) (held : HandleIn m.store p o) : Lives m o := by
  obtain ⟨v, get, has⟩ := held
  obtain ⟨_, _, leaf⟩ := HandleLeaves.below get has
  obtain ⟨h, mem, named⟩ := List.mem_flatMap.mp leaf.held
  exact reach.known.handles live h mem o named

omit [DecidableEq Ty] in
/-- Such an object owes no end of life. -/
theorem Lives.owes_none (h : Lives m o) (path : R.At m) (mem : y ∈ m.strands)
    {recv : Option Place} : Pending.endOfLife o recv ∉ y.pending := by
  intro owed
  obtain ⟨ob, found, _, some_⟩ := h
  obtain ⟨ob', found', zero, _⟩ :=
    path.wellFormed.2.2.2.2.2.2 y mem o recv owed
  rw [found] at found'
  obtain rfl := Option.some.inj found'
  exact some_ zero

/-! ## One step -/

/-- A handle a row's store holds is one the store before it held, so its object
lives. -/
theorem row_lives (reach : R.Reached m) (run : R.Running m s st f) {store : Store}
    {evs : List RowEvent} {ctl : Control P} (res : R.result m st f = .ok store evs ctl) {p : Place} {x : ObjId}
    (held : HandleIn store p x) : FrozenSteps.Lives m x := by
  obtain ⟨v, get, has⟩ := held
  obtain ⟨_, _, leaf⟩ := HandleLeaves.below get has
  obtain ⟨h, mem, named⟩ := List.mem_flatMap.mp leaf.held
  have row := reach.known.rowHandles s st f run
  unfold rowHandlesHeld at row
  unfold Realized.result at res
  rw [res] at row
  obtain ⟨e, he, has⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row h mem) x named)
  exact reach.known.handles run.2.1 e he x (by simpa using has)

/-- A row and the control after it leave the frozen value of an object there
is. -/
theorem control_frozen {env : Env} (reach : R.Reached m) (run : R.AgreedRun m) (known : ∃ ob, m.obj? o = some ob)
    (running : R.Running m s st f) (hfr : st.frames = f :: callers) {store : Store}
    {evs : List RowEvent} {ctl : Control P} (res : R.result m st f = .ok store evs ctl) {M : Machine P}
    {accs : List Access} {eff : List Effect} (counts : ∀ o, M.counts o = m.counts o) (red : st.redirect = [])
    (hss : applyControl env M { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl accs eff =
      .next m₂ e) : RootKept.Same (.frozen o) M.store m₂.store := by
  obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach running res
  have own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, Spares M.store (.frozen o) q := by
    intro sends q hq
    obtain ⟨x, rfl⟩ := dest_own reach running res sends q hq
    exact .other fun root => by cases root
  have away : ∀ {q : Place}, q.root.isFrozen = false → Spares M.store (.frozen o) q := fun nf =>
    .other fun root => by rw [root] at nf; cases nf
  cases ctl with
  | goto n => exact .of_eq (goto_store hss)
  | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
  | join n => exact .of_eq (join_store hss)
  | joinOne dest n => exact .of_eq (joinOne_store hss)
  | atomicBegin o hd n => exact .of_eq (atomicBegin_store hss)
  | atomicEnd n => exact .of_eq (atomicEnd_store hss)
  | call entry args dests resume => exact call_same hss fun x root => by cases root
  | start entry args dest n walk => exact start_same hss fun x root => by cases root
  | ret rs =>
    cases callers with
    | nil =>
      have last : applyControl env M { st with frames := [f], steps := st.steps + 1 } { f with dests := [] } []
          (.ret rs) accs eff = .next m₂ e := by
        first
          | exact hss
          | simpa only [applyControl, List.isEmpty_nil, ↓reduceIte] using hss
      exact ret_same last red (fun x root => by cases root) fun _ h => (by cases h)
    | cons g rest =>
      exact ret_same hss red (fun x root => by cases root) fun p hp => away (dests_unfrozen run running hfr p hp)
  | share o dest n => exact share_ctl_same hss red (own rfl dest List.mem_cons_self)
  | close handle dest n =>
    obtain ⟨x, place, _⟩ := rf.closes _ _ _ rfl
    exact close_ctl_same hss red (.other fun root => by rw [place] at root; cases root)
  | create kind w v dest n =>
    refine create_ctl_same hss ?_ red (own rfl dest List.mem_cons_self)
    intro same
    cases kind with
    | shared => cases same
    | word => cases same
    | frozen =>
      obtain rfl := Root.frozen.inj same
      obtain ⟨ob, found⟩ := known
      have low := reach.2.2.1.safe.bound _ _ (Machine.mem_of_obj? found)
      rw [← counts] at low
      exact Nat.lt_irrefl _ low
  | input dest n => exact input_ctl_same hss red (own rfl dest List.mem_cons_self)
  | host name args waits d ws n =>
    exact host_ctl_same hss red fun q hq => away (call_unfrozen reach run running hfr res q hq)
  | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
  | tail entry args rel => exact ControlSame.tail_same hss fun x root => by cases root
  | overlap => exact False.elim rf.edge

/-- The control after a row leaves each frozen value there is. -/
theorem control_values {env : Env} (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (hfr : st.frames = f :: callers) {store : Store}
    {evs : List RowEvent} {ctl : Control P} (res : R.result m st f = .ok store evs ctl) {M : Machine P}
    {accs : List Access} {eff : List Effect} (counts : ∀ o, M.counts o = m.counts o) (red : st.redirect = [])
    (stored : M.store = store)
    (hss : applyControl env M { st with frames := f :: callers, steps := st.steps + 1 } f callers ctl accs eff =
      .next m₂ e) : Anchors.ValuesKept store m₂.store := by
  intro x v root held
  obtain ⟨p, atPlace⟩ := held
  obtain ⟨ob, found, _⟩ := row_lives reach running res atPlace
  have same : m₂.store.root? (.frozen x) = M.store.root? (.frozen x) :=
    control_frozen reach run ⟨ob, found⟩ running hfr res counts red hss
  rw [same, stored]
  exact root

/-- A step leaves the frozen value of a live object as it was. -/
theorem step_frozen (reach : R.Reached m) (run : R.AgreedRun m) (hss : stepStrand R.code R.env m s = .next m₂ e)
    (living : Lives m o) : RootKept.Same (.frozen o) m.store m₂.store := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have red : st.redirect = [] := shape.redirect
  have away : ∀ {t : Store} {q : Place}, q.root.isFrozen = false → Spares t (.frozen o) q := fun nf =>
    .other fun root => by rw [root] at nf; cases nf
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    have origin := pendingHeadOrigin C P Ty R m s st p rest reach hend hs hp
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        show RootKept.Same (.frozen o) m.store m₃.store
        refine StoreSame.release_same hr (.other fun root => ?_)
        rcases origin with ⟨kind, i, rfl⟩ | ⟨f, callers, stack, x, bound, _⟩ | ⟨a, none, own, rfl, _⟩ |
          ⟨a, x, _, own, bound, _⟩
        · cases kind with
          | shared => cases root
          | word => cases root
          | frozen =>
            obtain rfl := Root.frozen.inj root
            obtain ⟨ob, found, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
              (⟨ObjKind.root .frozen i, []⟩ : Place) walk .frozen i (by rw [hp]; exact List.mem_cons_self) rfl
            obtain ⟨ob', found', alive, _⟩ := living
            rw [found] at found'
            obtain rfl := Option.some.inj found'
            rw [dead] at alive
            cases alive
        · rw [bound] at root
          cases root
        · cases root
        · rw [bound] at root
          cases root
    | endOfLife i recv =>
      have due : ExitFacts.lifeReceiver R st.frames recv rest := origin
      cases hr : endOfLife m st.id i recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        show RootKept.Same (.frozen o) m.store m₃.store
        refine StoreSame.endOfLife_same hr fun d to => ?_
        subst to
        obtain ⟨f, callers, x, stack, rfl⟩ := due.root
        refine ⟨fun root => (by cases root), fun root => ?_, fun root => (by cases root), fun root => (by cases root)⟩
        obtain rfl := Root.frozen.inj root
        exact living.owes_none reach.2.2.1 mem (by rw [hp]; exact List.mem_cons_self)
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
        exact RootKept.dropActivation_same _ _ fun x root => by cases root
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, i, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have res : R.result m st f = .ok store evs ctl := hex
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access) (eff : List Effect),
              (∀ o, M1.counts o = m.counts o) ∧ M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          have row : RootKept.Same (.frozen o) m.store store :=
            RowEdit.frozen_root (SharesKept.row_frozen reach run running hfr res) o
          refine row.trans ?_
          rw [← hM1t]
          exact control_frozen reach run (living.imp fun _ held => held.1) running hfr res hM1c red hss
    · obtain ⟨fn, j, b, node, hn1, hb, _, ⟨k, hn2, _⟩, results, _⟩ := hjoin
      refine Hold.joining_same hend hs hcomp hexh hp hmode red ?_ (fun _ _ x root => by cases root) hss
      intro i hi x hx hxi d hd
      refine .other fun root => ?_
      have hsa : strandAt m.strands i = some x := by
        rw [← hxi]
        exact strand?_of_nodup shapes.1 hx
      rcases results with ⟨_, none_⟩ | ⟨name, i0, z, _, hids, hz, hres⟩
      · have hn := none_ i hi
        rw [hsa] at hn
        simp [hd] at hn
      · obtain rfl : i = i0 := by
          rw [hids] at hi
          exact List.mem_singleton.mp hi
        obtain rfl := Option.some.inj (hsa.symm.trans hz)
        rw [hres] at hd
        rw [← Option.some.inj hd] at root
        cases root
    · exact .of_eq (StackOrder.atomic_store hend hs hcomp hexh hp hmode hss)
    · exact resume_same hend hs hcomp hexh hp hmode red hss
        (away (waiting_unfrozen reach run mem hmode dest List.mem_cons_self))

/-- A step leaves each frozen value a stored handle names as it was. -/
theorem handles_step (reach : R.Reached m) (run : R.AgreedRun m) (hss : stepStrand R.code R.env m s = .next m₂ e) :
    HandlesKept m.store m₂.store := fun _ _ held =>
  step_frozen reach run hss (lives reach (stepStrand_next_shape hss).1 held)

/-- The same of the machine the step is committed to. -/
theorem handles_by {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m)
    (step : stepBy R.code R.env m s = some m') : HandlesKept m.store m'.store := by
  obtain ⟨n, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
  have kept : HandlesKept m.store n.store := handles_step reach run taken
  exact kept

/-- The host's production of an outcome leaves each frozen value as it was. -/
theorem production_frozen {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m)
    (step : stepAt R.code R.env m (.host s) = some m') (x : ObjId) :
    m'.store.root? (.frozen x) = m.store.root? (.frozen x) := by
  obtain ⟨st, k, dest, writes, next, _, hs, mem, _, _, mode, _⟩ := HostCalls.produced_strands step
  have red : st.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  refine production_same step hs mode red fun q hq => .other fun root => ?_
  have nf := waiting_unfrozen reach run mem mode q (List.mem_cons_of_mem _ hq)
  rw [root] at nf
  cases nf

theorem handles_production {m' : Machine P} (reach : R.Reached m) (run : R.AgreedRun m)
    (step : stepAt R.code R.env m (.host s) = some m') : HandlesKept m.store m'.store :=
  .of_all (production_frozen reach run step)

end FrozenSteps
end Kernel
