import Whitefoot.OwnProofs.HostSites
import Whitefoot.OwnProofs.RowAgrees

/-!
# A host call that does not wait (#1876)

Such a call completes in its own step: the host's values and its outcome are
written where the row ended, and the frame goes on along the node's edge. The
writes keep every frame of the strand at the state the calling node leaves
(`now_level`), so the edge takes the calling frame on (`now_agrees`,
`now_shares`), and the states the strand holds keep their shape (`now_fits`).
A call that waits writes nothing, and `waiting_fits` gives the same of it with
the place of its outcome open. The storage of the entry's caller keeps its types
in the same way (`call_lent`).
-/

namespace Kernel
namespace HostSites

open HostPlaces HostWrites RowKept WaitingWrites WaitingKept
open Realized (StackStatesFit HeaderFit OpenFit CallerFit)
open OpenStates (FitsAs)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a call left ready takes the host's values: the machine after them
agrees with every frame but at the place of the outcome, which takes it. -/
theorem Ready.produced {R : Realized C P Ty} {T : Frames P Ty} {u : Store} {dest : Place} {writes : List Place}
    {gives : List Held} {outcome : Held} (ready : Ready R T u dest writes gives outcome) {m₀ N N' : Machine P}
    (reach : R.Reached m₀) (S : T.Static R) {s : StrandId} {hs : List ObjId}
    (ok : writePairs N s hs (writes.zip gives) = .ok N') (store : N.store = u) (at' : Level R T N [dest]) :
    ∃ td v, outcome = .owned v ∧ fitsTy R.tc td v = true ∧ Level R T N' [dest] ∧ Lands R T N'.store dest td := by
  subst store
  obtain ⟨td, v, out, fit, lands, ps, _, given, each, apart, aside⟩ := ready.last
  obtain ⟨level, lands⟩ := write_pairs reach S ps _ given at' each apart aside lands ok
  exact ⟨td, v, out, fit, level, lands⟩

theorem open_strand {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (h : R.StepFrom m s st m') : st.completed = false := by
  obtain ⟨_, _, hu⟩ := stepBy_next h.2.2.2.1
  obtain ⟨x, found, live⟩ := (stepStrand_next_shape hu).2.1
  obtain rfl := Option.some.inj (h.2.2.1.symm.trans found)
  exact live

/-- What holds of the row of every step holds of a strand's step that runs one. -/
theorem of_row {Goal : Realized C P Ty → Machine P → Prop} {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run) (hfr : st.frames = f :: callers)
    (hres : R.result m st f = .ok store evs ctl) (plain : ∀ n, ctl ≠ .goto n)
    (use : ∀ d : RowDone C P Ty, d.R.StepFrom d.m d.strand d.st m' → d.st.frames = d.f :: callers →
      d.R.SuspendedAgree d.m d.st.frames [] d.f callers → d.ctl = ctl → Goal d.R d.m) : Goal R m := by
  obtain ⟨run, both⟩ := StackNext.before h hp hm hfr
  obtain ⟨fn, j, b, a, point, body, state, agrees⟩ := both.1
  obtain ⟨node, a', o, atNode, ordinary, state', out⟩ := ExitOthers.row_node h.1 run hres plain point body
  exact use (StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o, store, events := evs, ctl
      reached := h.1, running := run, point, body, atNode, ordinary, state, out, result := hres
      agrees, shared := Realized.shares_of_running h.2.2.2.2.1 run point body state
      history := h.2.2.2.2.2.1 })
    h hfr both.2 rfl

variable {d : RowDone C P Ty} {callers : List (Frame P)} {m' : Machine P} {name : String} {args : List Owned}
  {waits : Bool} {dest : Place} {writes : List Place} {n : P}

theorem static_row (stack : d.st.frames = d.f :: callers) : (rowFrames d callers).Static d.R :=
  ⟨stack_order stack, ⟨d.fn, d.j, d.point, d.body⟩,
    StepShares.output_paths d (d.output_after.trans (Joins.passEvents_fst _ _ _).symm)⟩

/-- The strand after a call that does not wait. -/
abbrev wentOn (d : RowDone C P Ty) (callers : List (Frame P)) (n : P) : Strand P :=
  { d.st with steps := d.st.steps + 1, frames := { d.f with point := n } :: callers }

section Now
variable (from_ : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
  (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (ctl : d.ctl = .host name args false dest writes n)
include from_ stack below ctl

/-- The step of a call that does not wait. -/
theorem now_level : ∃ (N : Machine P) (e : List Effect), Level d.R (rowFrames d callers) N [] ∧
    N.strands = d.m.strands ∧ m' = commit (N.setStrand (wentOn d callers n)) e := by
  obtain ⟨h⟩ := host_call d ctl
  have ready := ready_row stack below h (open_strand from_)
  have level := level_row stack below h
  have res := d.ran
  rw [ctl] at res
  have straight : d.st.redirect = [] := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom from_ d.running.2.2.2.1 d.running.2.2.2.2.1 stack res
  have still : ∀ p : Place, ({ d.st with steps := d.st.steps + 1, frames := d.f :: callers } : Strand P).reached p
      = p := Strand.reached_nil straight
  have all : writes.map ({ d.st with steps := d.st.steps + 1, frames := d.f :: callers } : Strand P).reached
      = writes := (List.map_congr_left fun p _ => still p).trans (List.map_id _)
  simp only [applyControl, still, all, Machine.afterRow_counts, Bool.false_eq_true, ↓reduceIte] at control
  split at control
  · cases control
  rename_i N₁ wrote
  split at control
  case h_2 => cases control
  rename_i N₂ last
  cases control
  obtain ⟨td, v, out, fit, level, lands⟩ := ready.produced d.reached (static_row stack) wrote
    ((Machine.emit_store _ _ _).trans (Machine.afterRow_store _ _ _ _))
    (by
      refine Level.emit ?_ _ trivial
      exact Level.still level rfl level.record (fun _ => rfl) fun _ ok => ok)
  rw [out] at last
  refine ⟨N₂, _, write_outcome d.reached (static_row stack) level lands fit last, ?_, eq⟩
  exact (lifecycleWrite_strands last).trans ((writePairs_strands wrote).trans
    ((Machine.emit_strands _ _ _).trans (Machine.afterRow_strands _ _ _ _)))

theorem now_agrees : d.R.AllAgree m' := by
  obtain ⟨N, e, level, strands, eq⟩ := now_level from_ stack below ctl
  have goes := RowControl.control_edge d
  rw [ctl] at goes
  have found := RowControl.acting_found from_ eq strands rfl
  have stored : m'.store = N.store := by rw [eq]; rfl
  have traced : m'.trace = N.trace := by rw [eq]; rfl
  refine RowControl.allAgree_of_others otherStrandsAgree from_ found (fun _ => ?_)
    (fun _ t x old new => RowControl.none_started from_ eq strands rfl t x old new)
  have idle : (wentOn d callers n).awaited = [] := Strand.awaited_run d.running.2.2.2.2.1
  have owes : (wentOn d callers n).pending = [] := d.running.2.2.2.1
  rw [idle, owes]
  refine RowControl.advance d from_ stack (cs := d.f.children) goes.2 found rfl ?_ ?_
  · rw [stored, traced, stack]
    exact level.top
  · rw [stack]
    have low : (d.R.valuedAt d.m).SuspendedAgree N (d.f :: callers) [] d.f callers := level.low
    refine ConsumeKeeps.suspendedAgree_valid (m := d.m) (x := N) stored (fun r ok => ?_) callers [] d.f low
    rw [traced]
    exact ok

theorem now_shares : d.R.AllShare m' := by
  obtain ⟨N, e, level, strands, eq⟩ := now_level from_ stack below ctl
  have goes := RowControl.control_edge d
  rw [ctl] at goes
  obtain ⟨k, next, edge⟩ := goes.2
  have stored : m'.store = N.store := by rw [eq]; rfl
  have id : d.st.id = d.strand := ExitOthers.strand_id d.running.2.2.1
  have replaced : m'.strands = Strands.setL d.m.strands (wentOn d callers n) := by
    rw [eq, ← strands]
    rfl
  have own := SharesKept.own_strand from_ replaced id
  have wf : rangesWellFormed m'.store = true := by
    rw [stored]
    exact level.rests.ranges
  have here : (rowFrames d callers).At d.R d.f d.b d.output := .inl ⟨rfl, rfl, rfl⟩
  refine SharesKept.allShare_step from_ replaced id wf (fun t o ne ho busy r reads => ?_) ?_
  · exact (OtherStrands.same_of_quiet (src := .strand d.strand) d.reached.2.2.1 from_.2.2.2.1
      (OtherStrands.step_quiet from_ d.running.2.2.2.1 ne ho busy)).root r reads
  · obtain ⟨G, shared⟩ := level.rests.shares
    refine SharesKept.moved_lands (G := G) from_ stack own (f' := { d.f with point := n }) rfl rfl d.point d.body
      d.atNode d.out next (RowControl.edge_cases edge) wf (fun y hy valid _ => ?_) ?_ ?_ fun g mem => ?_
    · rw [stored, stack]
      exact SharesKept.holder_of_frame shared hy valid
    · rw [stored]
      exact shared.2.2
    · exact SharesKept.Idle.prepared (by
        rw [stored]
        exact SharesKept.Idle.of_empty (level.rests.facts _ _ _ here).unprepared)
    · rw [stored, stack]
      exact level.rests.keeps g mem

end Now

/-! ## The states the strand holds -/

/-- The states the strand holds fit the calling frame where it goes on as they
fit it at the call, and the strand is read-only as it was. -/
theorem moved_fit (stack : d.st.frames = d.f :: callers) (ctl : d.ctl = .host name args waits dest writes n) {u : Store}
    {types : ObjId → Ty → Prop} {holes : List Place}
    (fits : StackStatesFit d.R types u (d.f :: callers) d.st.holding holes) :
    StackStatesFit d.R types u ({ d.f with point := n } :: callers) d.st.holding holes ∧
      HeaderFit d.R ({ d.f with point := n } :: callers) d.st.readOnly := by
  obtain ⟨fn, j, b, node, facts⟩ := Hold.row_facts d.reached d.running d.ran
  have goes := facts.edge
  rw [ctl] at goes
  obtain ⟨plain, k, next, edge⟩ := goes
  have back := OpenStates.openIn_back (f' := { d.f with point := n }) facts.point next facts.body
    (Hold.lab_edge (Hold.hold_inv d.reached) (strand d) stack facts plain edge)
  have header := (d.history.fits d.st (strand d)).2
  rw [stack] at header
  exact ⟨OpenStates.statesFit_head (f := d.f) rfl back fits, OpenStates.headerFit_head back header⟩

/-- The states the other strands hold are as they were. -/
theorem others_hold {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} (from_ : R.StepFrom m s st m')
    (owes : st.pending = []) : ∀ y ∈ m.strands, y.id ≠ st.id →
      ∀ o ∈ y.holding, RootKept.Same (.state o) m.store m'.store := by
  intro y hy ne o ho
  have id : st.id = s := ExitOthers.strand_id from_.2.2.1
  rw [id] at ne
  have busy : y.frames ≠ [] := by
    intro none_
    have holds := (Hold.hold_inv from_.1).sh y hy
    rw [none_] at holds
    have empty : y.holding = [] := holds
    rw [empty] at ho
    cases ho
  exact (OtherStrands.same_of_quiet (src := .strand s) from_.1.2.2.1 from_.2.2.2.1
    (OtherStrands.step_quiet from_ owes ne (OtherRoots.strand_of from_.1 hy) busy)).root (.state o) ho

theorem others_fit (from_ : d.R.StepFrom d.m d.strand d.st m') : ∀ y ∈ d.m.strands, y.id ≠ d.st.id →
    ∀ o ∈ y.holding, RootKept.Same (.state o) d.m.store m'.store :=
  others_hold from_ d.running.2.2.2.1

theorem now_fits (from_ : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (ctl : d.ctl = .host name args false dest writes n) :
    FitsAs d.R (d.R.StateNamed d.m) m' := by
  obtain ⟨N, e, level, strands, eq⟩ := now_level from_ stack below ctl
  have stored : m'.store = N.store := by rw [eq]; rfl
  have replaced : m'.strands = Strands.setL d.m.strands (wentOn d callers n) := by
    rw [eq, ← strands]
    rfl
  refine OpenStates.set_fit_one (st := d.st) d.history.fits replaced rfl (Strand.awaited_run d.running.2.2.2.2.1)
    (others_fit from_) ?_
  rw [stored]
  exact moved_fit stack ctl level.fits

theorem waiting_fits (from_ : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .host name args true dest writes n) : FitsAs d.R (d.R.StateNamed d.m) m' := by
  have res := d.ran
  rw [ctl] at res
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom from_ d.running.2.2.2.1 d.running.2.2.2.2.1 stack res
  simp only [applyControl, ↓reduceIte] at control
  split at control
  · cases control
  cases control
  have stored : m'.store = d.store := by
    rw [eq]
    exact (Machine.emit_store _ _ _).trans (Machine.afterRow_store d.m d.strand d.store d.events)
  have fits := OpenStates.row_fit d.reached d.history d.history.fits d.running stack d.ran
  rw [ctl, stack] at fits
  refine OpenStates.set_awaiting (extra := []) (st := d.st) d.history.fits (st' :=
    { wentOn d callers n with mode := .host (d.m.counts d.f.origin).hostCalls dest writes n none }) ?_ rfl
    (fun _ no => nomatch no) (others_fit from_) ?_
  · rw [eq, List.append_nil]
    show Strands.setL (Machine.emit _ _ _).strands _ = _
    rw [Machine.emit_strands, Strands.setCounts_strands, Machine.afterRow_strands]
    simp only [Machine.afterRow_counts]
  · rw [stored]
    exact moved_fit stack ctl fits

/-- A host call keeps the shape of the states strands hold. -/
theorem call_fits {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} (from_ : R.StepFrom m s st m')
    (run : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.host name args waits dest writes n)) :
    FitsAs R (R.StateNamed m) m' := by
  refine of_row (Goal := fun R m => FitsAs R (R.StateNamed m) m') from_ run.2.2.2.1 run.2.2.2.2.1 stack res (fun _ e => by cases e)
    fun d h frames below ctl => ?_
  cases waits with
  | true => exact waiting_fits h frames ctl
  | false => exact now_fits h frames below ctl

/-! ## The storage of the entry's caller -/

/-- The bindings of the entry's caller are as they were where the strand that
steps is not the entry's. -/
theorem others_lent {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} (from_ : R.StepFrom m s st m')
    (owes : st.pending = []) : ∀ y ∈ m.strands, y.id ≠ st.id → y.frames ≠ [] → y.id = [] → ∀ x t,
      R.nodeOf.callerTy (callerRoot x) = some t → RootKept.Same (callerRoot x) m.store m'.store := by
  intro y hy ne busy root x _ _
  rw [ExitOthers.strand_id from_.2.2.1] at ne
  exact (OtherStrands.same_of_quiet (src := .strand s) from_.1.2.2.1 from_.2.2.2.1
    (OtherStrands.step_quiet from_ owes ne (OtherRoots.strand_of from_.1 hy) busy)).root (callerRoot x) root.symm

theorem now_lent (from_ : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (ctl : d.ctl = .host name args false dest writes n) :
    CallerFit d.R m' := by
  obtain ⟨N, e, level, strands, eq⟩ := now_level from_ stack below ctl
  have stored : m'.store = N.store := by rw [eq]; rfl
  have replaced : m'.strands = Strands.setL d.m.strands (wentOn d callers n) := by
    rw [eq, ← strands]
    rfl
  exact ReturnPlaces.set_kept_one (st := d.st) (ReturnPlaces.callerFit d.reached d.history) replaced rfl
    (Strand.awaited_run d.running.2.2.2.2.1) (others_lent from_ d.running.2.2.2.1)
    (ReturnPlaces.callerKept_head (f := d.f) (f' := { d.f with point := n }) rfl (level.lends stored fun h => h))

theorem waiting_lent (from_ : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (ctl : d.ctl = .host name args true dest writes n) :
    CallerFit d.R m' := by
  obtain ⟨h⟩ := host_call d ctl
  have level := level_row stack below h
  have res := d.ran
  rw [ctl] at res
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom from_ d.running.2.2.2.1 d.running.2.2.2.2.1 stack res
  simp only [applyControl, ↓reduceIte] at control
  split at control
  · cases control
  cases control
  have stored : m'.store = (RowControl.rowMachine d).store := by
    rw [eq]
    exact Machine.emit_store _ _ _
  refine ReturnPlaces.set_lent_one (st := d.st) (ReturnPlaces.callerFit d.reached d.history) (st' :=
    { wentOn d callers n with mode := .host (d.m.counts d.f.origin).hostCalls dest writes n none }) ?_ rfl
    (others_lent from_ d.running.2.2.2.1)
    (ReturnPlaces.callerKept_head (f := d.f) (f' := { d.f with point := n }) rfl (level.lends stored fun h => h))
  rw [eq]
  show Strands.setL (Machine.emit _ _ _).strands _ = _
  rw [Machine.emit_strands, Strands.setCounts_strands, Machine.afterRow_strands]
  simp only [Machine.afterRow_counts]

/-- A host call keeps the storage of the entry's caller. -/
theorem call_lent {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {store : Store} {evs : List RowEvent} (from_ : R.StepFrom m s st m')
    (run : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs (.host name args waits dest writes n)) : CallerFit R m' := by
  refine of_row (Goal := fun R _ => CallerFit R m') from_ run.2.2.2.1 run.2.2.2.2.1 stack res (fun _ e => by cases e)
    fun d h frames below ctl => ?_
  cases waits with
  | true => exact waiting_lent h frames below ctl
  | false => exact now_lent h frames below ctl

end HostSites
end Kernel
