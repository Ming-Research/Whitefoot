module

public import Whitefoot.OwnProofs.OwedRetire
public import Whitefoot.OwnProofs.QuietSteps
public import Whitefoot.OwnProofs.WaitingCreate

/-!
# A step keeps what the other strands read (#1514)

A strand's frames read bindings of their own strand's activations, named
constants and the states the strand holds (`StrandLocal.Readable`). A step of
another strand writes bindings of its own activations, states it holds and
the state of an object it creates, and begins and ends no activation of a
strand that has a frame. So each event the step adds is apart from what the
frames read (`Quiet`), and with `frameWrites` and `frameRecords` the store at
those roots and the strand's own record are as they were before the step.
The one fact the invariant states of the whole store, that each range
reference holds distinct slots of its base, is kept as well: the row keeps it,
every value written after the row is an owned one, and a call passes ranges
formed from the store its row leaves.

No such step ends a reference to the whole state of an object either
(`SparesStates`), whichever strand holds the object: a row moves a value from
an own-mode binding alone, and only bindings leave scope. A waiting atomic
statement's binding is such a reference (`WaitingValid.lean`).

`OtherStrandsAgree.lean` concludes the other strands' agreement.
-/

@[expose] public section


namespace Kernel

namespace OtherStrands

open StrandLocal

variable {P : Type}

section
variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s t : StrandId} {st other : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- A root that is no constant, that a frame of strand `s` reaches and whose
state the strand holds is nothing another strand reads. -/
private theorem reached_unread (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (ne : t ≠ s) (hother : m.strand? t = some other) (own : R.order.home f.act.1 = s) {r : Root}
    (within : ExitFacts.accessible R.order f.act r) (held : ExitFacts.stateHeld st.holding r) :
    (∀ c, r ≠ .constant c) → ¬ Readable R.order.home t other.holding r := by
  intro plain
  cases r with
  | binding b x => exact OwedRetire.own_unread (within.1.trans own) ne
  | constant c => exact (plain c rfl).elim
  | state o => exact (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother o held
  | _ => exact id

/-- What a row's control writes, binds and ends is nothing another strand reads. -/
private theorem unread (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (ne : t ≠ s)
    (hother : m.strand? t = some other)
    (homes : ∀ entry args dest n walk, ctl = .start entry args dest n walk →
      R.order.home (f.origin ++ [(m.counts f.origin).started]) = f.origin ++ [(m.counts f.origin).started]) :
    Quiet.Unread (Readable R.order.home t other.holding) (m.afterRow st.id store evs) f callers ctl := by
  obtain ⟨_, passed, given, handed, _⟩ := row_keeps hfrom run frames res
  obtain ⟨reach, agree, found, _⟩ := hfrom
  have live := run.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have sid : st.id = s := ExitOthers.strand_id found
  have head : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have ids : ∀ g ∈ st.frames, R.order.home g.act.1 = s := fun g hg =>
    (ExitHistory.frame_ids reach live mem g hg).trans sid
  have origin : R.order.home f.origin = s := (StackOrder.frameOrigin reach mem f head).trans (ids f head)
  have own : ∀ g ∈ st.frames, ∀ x, ¬ Readable R.order.home t other.holding (.binding g.act x) :=
    fun g hg _ => OwedRetire.own_unread (ids g hg) ne
  have matched : (∃ (c : Ctx Ty) (fn : Nat) (input : AState Ty) (node : Node Ty),
      controlMatches c fn R.prog R.nodeOf (R.val m f) input node.evs store f.act ctl = true) ∨
      R.SuppliedRow m st f := by
    rcases running_cases reach.1 run with ⟨fn, j, _, hz⟩ | library
    · have exec := res
      unfold Realized.result at exec
      rw [exec] at hz
      obtain ⟨c, input, node, _, acts, _⟩ := stepRealizes_ok hz
      simp only [stepActs, Bool.and_eq_true] at acts
      exact .inl ⟨c, fn, input, node, acts.2⟩
    · exact .inr library
  refine ⟨?_, admitted_control reach.1 run res⟩
  constructor
  · exact fun _ _ => own f head
  · exact fun _ _ _ _ x _ => own f head x
  · intro _
    exact OwedRetire.own_unread (a := (f.origin, _)) origin ne
  · intro entry args dest n walk starts x named
    rw [Machine.afterRow_counts] at named
    have child : f.origin ++ [(m.counts f.origin).started] = t := (homes _ _ _ _ _ starts).symm.trans named
    have below := reach.2.2.1.inv.ids other memT
    rw [ExitOthers.strand_id hother, ← child] at below
    exact Nat.lt_irrefl _ (below f.origin (m.counts f.origin).started (List.prefix_refl _))
  · intro kind named
    rw [Machine.afterRow_counts] at named
    cases kind with
    | shared => exact Hold.unheld reach hother f.origin named
    | _ => exact named
  · rintro kind w v d n rfl
    obtain ⟨x, rfl⟩ := WaitingCreate.destination_own reach run res
    exact own f head x
  · rintro o d n rfl
    rcases matched with ⟨_, _, _, _, matched⟩ | library
    · obtain ⟨x, _, _, rfl⟩ := share_own matched
      exact own f head x
    · exact (Bool.false_ne_true (library.control res)).elim
  · rintro handle d n rfl
    rcases matched with ⟨_, _, _, _, matched⟩ | library
    · obtain ⟨_, y, _, eq, _⟩ := controlMatches_close matched
      exact ⟨y, eq, own f head y⟩
    · obtain ⟨⟨y, eq⟩, _⟩ := library.closed res
      exact ⟨y, eq, own f head y⟩
  · intro _ _ waits d hd plain
    cases callers with
    | nil => exact (waits rfl).elim
    | cons g rest =>
      have stack := agree.2 live s st found
      rw [Strand.awaited_run run.2.2.2.2.1, frames] at stack
      obtain ⟨_, _, _, waiting, _⟩ := stack
      obtain ⟨_, _, _, _, _, _, position⟩ := waiting.ready d hd
      rcases typedAt_stack_root (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1 with
        ⟨k, hk, x, root⟩ | ⟨c, root⟩ | ⟨o, root⟩ | ⟨x, root⟩
      · rw [root]
        exact own k (by rw [frames]; exact List.mem_cons_of_mem _ hk) x
      · exact (plain c root).elim
      · have held := (stateRootsHeld C P Ty R m s st reach live found f head).1 d hd
        rw [root] at held ⊢
        exact (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother o held
      · have near := (StackOrder.destsBelow reach mem f head d hd).1
        rw [root] at near ⊢
        exact OwedRetire.own_unread (near.1.trans (ids f head)) ne
  · exact passed
  · exact given
  · exact handed
  · rintro d n rfl
    rcases matched with ⟨_, _, _, _, matched⟩ | library
    · obtain ⟨x, _, _, rfl, _⟩ := controlMatches_input matched
      exact own f head x
    · obtain ⟨x, rfl⟩ := library.dests res d (by simp [Control.pendingDest])
      exact own f head x
  · rintro name args waits d ws n rfl q hq
    exact reached_unread reach live found ne hother (ids f head) (StackOrder.hostPlaces reach run res q hq)
      (StateHeld.host_held atomicStackHolds reach run frames res q hq)

/-- The row of a step, its records and the store it leaves. -/
private theorem row_quiet (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (ne : t ≠ s)
    (hother : m.strand? t = some other) :
    Quiet (Readable R.order.home t other.holding) m (m.afterRow st.id store evs) := by
  obtain ⟨reach, agree, found, _⟩ := id hfrom
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have stack := agree.2 run.2.1 s st found
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, frames] at stack
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := stack
  rw [← frames] at agrees
  have fid : R.order.home f.act.1 = s :=
    (ExitHistory.frame_ids reach run.2.1 mem f (by rw [frames]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).within
  have outside := ExitSeparate.exit_writes_apart reach run res ⟨fn, j, b, a, point, body, state, agrees⟩ fid within
    ne ((atomicStackHolds C P Ty R m s st reach run.2.1 found).2.2 t other ne hother)
  have exec : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl := res
  obtain ⟨sameStore, records⟩ := ExitSeparate.row_apart exec outside
  exact row_apart hfrom run frames res sameStore.act records

/-- The strands a join ends have completed and hold no frame, so a strand that
has one reads no binding of them. -/
private theorem joined_unread (reach : R.Reached m) (found : m.strand? s = some st)
    {ids : List StrandId} {next : P} {n : Machine P} {e : List Effect} (mode : st.mode = .joining ids [] next)
    {g : Frame P} (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next)
    (pending : st.pending = []) (hother : m.strand? t = some other) (busy : other.frames ≠ [])
    (step : stepStrand R.code R.env m s = .next n e) :
    ∀ i ∈ ids, ∀ x, ¬ Readable R.order.home t other.holding (.binding (i, 0) x) := by
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have done := Hold.joining_done live found going supplied pending mode step
  intro i hi x named
  have eq : i = t := (joins.home reach.2.2.1 i hi).symm.trans named
  subst eq
  have waits := List.find?_eq_none.mp (show ids.find? _ = none from done) i hi
  simp only [hother] at waits
  have completed : other.completed = true := by simpa using waits
  exact busy ((shape.2.2 other (List.mem_of_find?_eq_some hother)).done completed)

/-- A step of a strand that owes nothing. -/
theorem step_quiet (hfrom : R.StepFrom m s st m') (pending : st.pending = []) (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    Quiet (Readable R.order.home t other.holding) m m' := by
  obtain ⟨reach, _, found, stepped, _⟩ := id hfrom
  obtain ⟨_, _, step, _⟩ := ConsumeKeeps.stepBy_commit stepped
  have live := (stepStrand_next_shape step).1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  refine step_apart hfrom pending
    (fun f callers store evs ctl run frames res homes => ⟨row_quiet hfrom run frames res ne hother,
      unread hfrom run frames res ne hother homes⟩)
    ⟨fun b x same => OwedRetire.own_unread same ne,
      (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother⟩
    (fun g rest ids next frames mode n e step => by
      have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
      rcases shape.mode with md | ⟨g, rest, ids, next, _, md, joins⟩ | ⟨_, _, _, _, _, _, _, md, _⟩ |
        ⟨_, _, _, _, _, _, _, md⟩ <;> rw [mode] at md <;> cases md
      exact joined_unread reach found mode joins pending hother busy step)
    fun k dest writes next produced mode => ?_
  obtain ⟨g, _, frames, within⟩ := StackOrder.waitingPlaces reach mem mode
  have own : R.order.home g.act.1 = s :=
    (ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  exact reached_unread reach live found ne hother own (within dest List.mem_cons_self)
    (StateHeld.waiting_held atomicStackHolds reach mem mode dest List.mem_cons_self)

/-- The host's production of the outcome strand `s` waits for. -/
theorem production_quiet (reach : R.Reached m) (record : m.record = true)
    (step : stepAt R.code R.env m (.host s) = some m') (ne : t ≠ s) (hother : m.strand? t = some other) :
    Quiet (Readable R.order.home t other.holding) m m' := by
  obtain ⟨st, k, dest, writes, next, n, live, found, going, mode, produced, rfl⟩ := Strands.stepAt_host step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  obtain ⟨u, written, rfl⟩ := HostCalls.produce_step produced
  obtain ⟨vals, _⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
  obtain ⟨g, rest, frames, within⟩ := StackOrder.waitingPlaces reach mem mode
  have own : R.order.home g.act.1 = s :=
    (ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  have whole : Quiet (Readable R.order.home t other.holding) m u := by
    refine Quiet.pairs ((Quiet.refl record).emit s _
      (Quiet.plain_one (plain_kind (by simp) (by simp) (by simp)))) written (fun z hz => ?_) fun z hz => ?_
    · exact Quiet.owned_of_plain ((HostCalls.host_pairs (at' := st.reached) vals).2 z hz)
    · obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip (a := z.1) (b := z.2) hz).1
      rw [← eq, Strand.reached_nil shape.redirect]
      exact reached_unread reach live found ne hother own (within p (List.mem_cons_of_mem _ hp))
        (StateHeld.waiting_held atomicStackHolds reach mem mode p (List.mem_cons_of_mem _ hp))
  exact (whole.marked.installed
    { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) }).same rfl rfl rfl

/-- What a step's events and activations leave alone holds what it held, where
the step changes the store under its footprint alone. -/
theorem same_of_quiet {Z : Root → Prop}
    (writes : ∀ q, m'.store.get? q ≠ m.store.get? q → InFootprint m m' q) (quiet : Quiet Z m m') :
    SameOn Z m.store m'.store := by
  refine ⟨fun r hr => ?_, fun b x hz => quiet.acts b x hz⟩
  apply Classical.byContradiction
  intro changed
  obtain ⟨new, after, apart⟩ := quiet.events
  have events : stepEvents m m' = new := by
    unfold stepEvents
    rw [after]
    simp
  rcases writes ⟨r, []⟩ changed with
    ⟨e, he, a, kind, writes, meets⟩ | ⟨b, x, root, moved⟩
  · rw [events] at he
    have away := (apart e he).1.2.1 a kind (by simpa [Access.writes] using writes)
    have ne : a.place.root ≠ r := by
      rintro rfl
      exact away hr
    rw [ov_overlaps_of_root (y := ⟨r, []⟩) ne] at meets
    cases meets
  · have root : r = .binding b x := root
    subst root
    exact moved (quiet.acts b x hr).symm

omit [DecidableEq Ty] in
theorem _root_.Kernel.SeqRun.At.same_of_quiet {Z : Root → Prop} {src : StepSource} (h : R.At m)
    (step : stepAt R.code R.env m src = some m') (quiet : Quiet Z m m') : SameOn Z m.store m'.store :=
  OtherStrands.same_of_quiet (FrameStep.stepAt_rel h.inv step).store quiet

omit [DecidableEq Ty] in
/-- A shift is quiet at roots that hold no binding of the activation it may
begin or end, which is of the shift's strand and above the strand's frames. -/
theorem shift_quiet_of {Z : Root → Prop} (here : R.At m) (sh : R.Shift m s m')
    (own : ∀ t, sh.Changes t → ∀ x, ¬ Z (.binding t x)) : Quiet Z m m' := by
  have start : Quiet Z m m := .refl here.inv.record
  have record : m'.record = m.record := sh.same.2.2.1
  rcases sh.begun with ⟨store, trace⟩ | ⟨args, _, refs, home, above, _, store, trace⟩ |
      ⟨home, above, gone, store, trace⟩
  · exact start.same record store trace
  · have own := own _ ⟨home, above, .inl rfl⟩
    refine ((start.emit s _ (bind_kind own)).bound sh.next args own fun z hz r => ?_).same ?_ ?_ trace
    · exact (refs z hz).ranged r
    · exact record.trans (Machine.emit_record m s _).symm
    · show m'.store = bindArgs (m.emit s _).store sh.next args
      rw [Machine.emit_store]
      exact store
  · refine (start.retired s sh.last (own _ ⟨home, above, .inr ⟨rfl, gone⟩⟩)).same ?_ ?_ trace
    · exact record.trans (Machine.emit_record m s _).symm
    · rw [Machine.dropActivation_store, Machine.emit_store]
      exact store

omit [DecidableEq Ty] in
/-- A shift is quiet for the strands it does not move. -/
theorem shift_quiet (here : R.At m) (sh : R.Shift m s m') (ne : t ≠ s) (holding : List ObjId) :
    Quiet (Readable R.order.home t holding) m m' :=
  shift_quiet_of here sh fun _ changes _ read => ne (read.symm.trans changes.1)

omit [DecidableEq Ty] in
/-- A shift leaves the roots another strand can read as they were. -/
theorem shift_reads (here : R.At m) (sh : R.Shift m s m') (ne : t ≠ s) (holding : List ObjId) :
    SameOn (Readable R.order.home t holding) m.store m'.store :=
  same_of_quiet ((SeqRun.Steps.shift sh).rel here.inv).store (shift_quiet here sh ne holding)

/-- The root of a release a strand owes is none another strand can read: a
binding of an activation of its own, or the root of an object whose life has
ended, which no strand holds. -/
theorem release_unread (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st) (ne : t ≠ s)
    (hother : m.strand? t = some other) {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (due : st.pending = .release p walk :: tail) : ¬ Readable R.order.home t other.holding p.root := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have origin := pendingHeadOrigin C P Ty R m s st _ tail reach live found due
  rcases origin with ⟨k, o, rfl⟩ | ⟨f, callers, frames, x, root, _⟩ | ⟨a, _, own, rfl, _⟩ | ⟨a, x, _, own, root, _⟩
  · cases k with
    | frozen => exact id
    | word => exact id
    | shared =>
      intro held
      obtain ⟨b, here, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
        (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [due]; exact List.mem_cons_self) rfl
      obtain ⟨b', here', alive⟩ :=
        reach.statementsLive other (List.mem_of_find?_eq_some hother) o (Or.inl held)
      obtain rfl := Option.some.inj (here.symm.trans here')
      rw [dead] at alive
      cases alive
  · rw [root]
    exact OwedRetire.own_unread
      ((ExitHistory.frame_ids reach live mem f (by rw [frames]; exact List.mem_cons_self)).trans
        (ExitOthers.strand_id found)) ne
  · exact OwedRetire.own_unread own ne
  · rw [root]
    exact OwedRetire.own_unread own ne

/-- A step of a strand, one it owes included, leaves every root another strand
with a frame can read as it was. What a step owes writes no store, or consumes
a binding of an activation of its own strand, or the root of an object whose
life has ended, which no strand holds. -/
theorem other_reads_kept (hfrom : R.StepFrom m s st m') (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    SameOn (Readable R.order.home t other.holding) m.store m'.store := by
  obtain ⟨reach, _, found, step, _⟩ := id hfrom
  by_cases pending : st.pending = []
  · exact reach.2.2.1.same_of_quiet (src := .strand s) step (step_quiet hfrom pending ne hother busy)
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  cases due : st.pending with
  | nil => exact absurd due pending
  | cons head tail =>
    have origin := pendingHeadOrigin C P Ty R m s st head tail reach live found due
    cases head with
    | endOfLife o receiver =>
      have from_ : ExitFacts.lifeReceiver R st.frames receiver tail := origin
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      have store : m'.store = m₁.store := by rw [after]; rfl
      have strands : m'.strands =
          Strands.setL m.strands { st with steps := st.steps + 1, pending := pend ++ tail } := by
        rw [after, ← endOfLife_strands ends]
        rfl
      have sid : st.id = s := ExitOthers.strand_id found
      rw [store]
      refine ⟨fun r hr => StoreSame.endOfLife_same ends fun d to => ?_,
        fun b n _ => by rw [StoreSame.endOfLife_acts ends]⟩
      subst to
      obtain ⟨f, callers, x, frames, rfl⟩ := from_.root
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        exact ConsumeKeeps.life_unheld hfrom.next_live ends (by rw [after]; rfl) strands
          (fun same => (ne ((ExitOthers.strand_id hother).symm.trans (same.trans sid))).elim)
          (List.mem_of_find?_eq_some hother) hr
      · rintro rfl
        exact hr
      · rintro rfl
        exact hr
      · rintro rfl
        exact OwedRetire.own_unread
          ((ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) f
            (by rw [frames]; exact List.mem_cons_self)).trans sid) ne hr
    | release p walk =>
      have unread := release_unread reach live found ne hother due
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, put, extends', _⟩ := ConsumeKeeps.release_shape released
      have kept := ConsumeKeeps.Released.of_put put
      have eq : m'.store = store := by
        rw [after]
        exact extends'.store
      rw [eq]
      refine ⟨fun r hr => kept.root r ?_, fun b n _ => by rw [kept.acts]⟩
      rintro rfl
      exact unread hr
    | drop a =>
      obtain ⟨_, own, _⟩ := origin
      obtain ⟨X, e, _, _, _, after⟩ := OwedRetire.drop_step_shape step found due
      have eq : m'.store = m.store.dropActivation a := by
        rw [after]
        show ((m.emit s (activationEnd m a)).dropActivation a).store = _
        rw [Machine.dropActivation_store, Machine.emit_store]
      rw [eq]
      refine ⟨fun r hr => RootKept.dropActivation_same m.store a ?_, fun b n hb => ?_⟩
      · rintro x rfl
        exact OwedRetire.own_unread own ne hr
      · have apart : b ≠ a := by
          rintro rfl
          exact OwedRetire.own_unread own ne hb
        show b ∈ m.store.acts.filter (· != a) ↔ _
        simp [apart]

/-- Nor does such a step add an event that puts a reference into one of these
roots, or that ends a reference through one of them. -/
theorem other_events_apart (hfrom : R.StepFrom m s st m') (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable R.order.home t other.holding) e := by
  obtain ⟨reach, _, found, step, _⟩ := id hfrom
  by_cases pending : st.pending = []
  · obtain ⟨new, trace, apart⟩ := (step_quiet hfrom pending ne hother busy).events
    exact ⟨new, trace, fun e he => (apart e he).1⟩
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  have sid : st.id = s := ExitOthers.strand_id found
  refine owed_apart hfrom pending (fun p walk tail due => release_unread reach live found ne hother due)
    (fun a tail due x => ?_) (fun o recv tail due k => ?_) fun f callers frames x => ?_
  · obtain ⟨_, own, _⟩ := pendingHeadOrigin C P Ty R m s st _ tail reach live found due
    exact OwedRetire.own_unread own ne
  · cases k with
    | frozen => exact id
    | word => exact id
    | shared =>
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      exact ConsumeKeeps.life_unheld hfrom.next_live ends (by rw [after]; rfl)
        (st' := { st with steps := st.steps + 1, pending := pend ++ tail })
        (by rw [after, ← endOfLife_strands ends]; rfl)
        (fun same => (ne ((ExitOthers.strand_id hother).symm.trans (same.trans sid))).elim)
        (List.mem_of_find?_eq_some hother)
  · exact OwedRetire.own_unread
      ((ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) f
        (by rw [frames]; exact List.mem_cons_self)).trans sid) ne

end

end OtherStrands

end Kernel
