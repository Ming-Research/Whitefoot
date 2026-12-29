import Whitefoot.OwnProofs.OwedRetire
import Whitefoot.OwnProofs.QuietSteps
import Whitefoot.OwnProofs.WaitingCreate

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

namespace Kernel

namespace OtherStrands

open StrandLocal

variable {P : Type}

section
variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s t : StrandId} {st other : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- A root that is no constant, that a frame of strand `s` reaches and whose
state the strand holds is nothing another strand reads. -/
private theorem reached_unread (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (ne : t ≠ s) (hother : m.strand? t = some other) (own : f.act.1 = s) {r : Root}
    (within : ExitFacts.accessible f.act r) (held : ExitFacts.stateHeld st.holding r) :
    (∀ c, r ≠ .constant c) → ¬ Readable t other.holding r := by
  intro plain
  cases r with
  | binding b x => exact OwedRetire.own_unread (within.1.trans own) ne
  | constant c => exact (plain c rfl).elim
  | state o => exact (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother o held
  | _ => exact id

/-- What a row's control writes, binds and ends is nothing another strand reads. -/
private theorem unread (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (ne : t ≠ s)
    (hother : m.strand? t = some other) :
    Quiet.Unread (Readable t other.holding) (m.afterRow st.id store evs) f callers ctl := by
  obtain ⟨_, passed, given, handed, _⟩ := row_keeps hfrom run frames res
  obtain ⟨reach, agree, found, _⟩ := hfrom
  have live := run.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have sid : st.id = s := ExitOthers.strand_id found
  have head : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have ids : ∀ g ∈ st.frames, g.act.1 = s := fun g hg => (ExitHistory.frame_ids reach live mem g hg).trans sid
  have origin : f.origin = s := (StackOrder.frameOrigin reach mem f head).trans (ids f head)
  have own : ∀ g ∈ st.frames, ∀ x, ¬ Readable t other.holding (.binding g.act x) :=
    fun g hg _ => OwedRetire.own_unread (ids g hg) ne
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, input, node, hat, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  constructor
  · exact fun _ _ => own f head
  · exact fun _ _ _ _ x _ => own f head x
  · intro _
    exact OwedRetire.own_unread (a := (f.origin, _)) origin ne
  · intro x named
    rw [Machine.afterRow_counts] at named
    have child : f.origin ++ [(m.counts f.origin).started] = t := named
    have below := (FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)).ids other memT
    rw [ExitOthers.strand_id hother, ← child] at below
    exact Nat.lt_irrefl _ (below f.origin (m.counts f.origin).started (List.prefix_refl _))
  · intro kind named
    rw [Machine.afterRow_counts] at named
    cases kind with
    | shared => exact Hold.unheld reach hother f.origin named
    | _ => exact named
  · rintro kind w v d n rfl
    obtain ⟨x, _, _, _, rfl, _⟩ := WaitingCreate.destination reach run res
    exact own f head x
  · rintro o d n rfl
    obtain ⟨x, _, _, rfl⟩ := share_own matched
    exact own f head x
  · rintro handle d n rfl
    obtain ⟨_, y, _, eq, _⟩ := controlMatches_close matched
    exact ⟨y, eq, own f head y⟩
  · intro _ _ waits d hd plain
    cases callers with
    | nil => exact (waits rfl).elim
    | cons g rest =>
      have stack := agree.2 live s st found
      rw [Strand.awaited_run run.2.2.2.2.1, frames] at stack
      obtain ⟨_, _, _, waiting, _⟩ := stack
      obtain ⟨_, _, _, _, _, _, _, position⟩ := waiting.ready d hd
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
    obtain ⟨x, _, _, rfl, _⟩ := controlMatches_input matched
    exact own f head x
  · rintro name args waits d ws n rfl q hq
    exact reached_unread reach live found ne hother (ids f head) (StackOrder.hostPlaces reach run res q hq)
      (StateHeld.host_held atomicStackHolds reach run frames res q hq)

/-- The row of a step, its records and the store it leaves. -/
private theorem row_quiet (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (ne : t ≠ s)
    (hother : m.strand? t = some other) :
    Quiet (Readable t other.holding) m (m.afterRow st.id store evs) := by
  obtain ⟨reach, agree, found, _⟩ := id hfrom
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have stack := agree.2 run.2.1 s st found
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, frames] at stack
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := stack
  rw [← frames] at agrees
  have fid : f.act.1 = s :=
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
    (pending : st.pending = []) (hother : m.strand? t = some other) (busy : other.frames ≠ [])
    (step : stepStrand R.code R.env m s = .next n e) :
    ∀ i ∈ ids, ∀ x, ¬ Readable t other.holding (.binding (i, 0) x) := by
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
  have done := Hold.joining_done live found going supplied pending mode step
  intro i hi x named
  have eq : i = t := named
  subst eq
  have waits := List.find?_eq_none.mp (show ids.find? _ = none from done) i hi
  simp only [hother] at waits
  have completed : other.completed = true := by simpa using waits
  exact busy ((shape.2.2 other (List.mem_of_find?_eq_some hother)).done completed)

/-- A step of a strand that owes nothing. -/
theorem step_quiet (hfrom : R.StepFrom m s st m') (pending : st.pending = []) (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    Quiet (Readable t other.holding) m m' := by
  obtain ⟨reach, _, found, stepped, _⟩ := id hfrom
  obtain ⟨_, _, step, _⟩ := ConsumeKeeps.stepBy_commit stepped
  have live := (stepStrand_next_shape step).1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  refine step_apart hfrom pending
    (fun f callers store evs ctl run frames res => ⟨row_quiet hfrom run frames res ne hother,
      unread hfrom run frames res ne hother⟩)
    ⟨fun b x same => OwedRetire.own_unread same ne,
      (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother⟩
    (fun g rest ids next frames mode n e step => joined_unread reach found mode pending hother busy step)
    fun k dest writes next produced mode => ?_
  obtain ⟨g, _, frames, within⟩ := StackOrder.waitingPlaces reach mem mode
  have own : g.act.1 = s :=
    (ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  exact reached_unread reach live found ne hother own (within dest List.mem_cons_self)
    (StateHeld.waiting_held atomicStackHolds reach mem mode dest List.mem_cons_self)

/-- The host's production of the outcome strand `s` waits for. -/
theorem production_quiet (reach : R.Reached m) (record : m.record = true)
    (step : stepAt R.code R.env m (.host s) = some m') (ne : t ≠ s) (hother : m.strand? t = some other) :
    Quiet (Readable t other.holding) m m' := by
  obtain ⟨st, k, dest, writes, next, n, live, found, going, mode, produced, rfl⟩ := Strands.stepAt_host step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  obtain ⟨u, written, rfl⟩ := HostCalls.produce_step produced
  obtain ⟨vals, _⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
  obtain ⟨g, rest, frames, within⟩ := StackOrder.waitingPlaces reach mem mode
  have own : g.act.1 = s :=
    (ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  have whole : Quiet (Readable t other.holding) m u := by
    refine Quiet.pairs ((Quiet.refl record).emit s _
      (Quiet.plain_one (plain_kind (by simp) (by simp) (by simp)))) written (fun z hz => ?_) fun z hz => ?_
    · exact Quiet.owned_of_plain ((HostCalls.host_pairs (at' := st.reached) vals).2 z hz)
    · obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip (a := z.1) (b := z.2) hz).1
      rw [← eq, Strand.reached_nil shape.redirect]
      exact reached_unread reach live found ne hother own (within p (List.mem_cons_of_mem _ hp))
        (StateHeld.waiting_held atomicStackHolds reach mem mode p (List.mem_cons_of_mem _ hp))
  exact (whole.marked.installed
    { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) }).same rfl rfl rfl

/-- The roots a step's events and activations leave alone hold what they held. -/
theorem same_of_quiet {c : C} {env : Env} {Z : Root → Prop} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m') (quiet : Quiet Z m m') :
    SameOn Z m.store m'.store := by
  refine ⟨fun r hr => ?_, fun b x hz => quiet.acts b x hz⟩
  apply Classical.byContradiction
  intro changed
  obtain ⟨new, after, apart⟩ := quiet.events
  have events : stepEvents m m' = new := by
    unfold stepEvents
    rw [after]
    simp
  rcases frameWrites C P c env m m' src ⟨r, []⟩ reach step changed with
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

/-- The root of a release a strand owes is none another strand can read: a
binding of an activation of its own, or the root of an object whose life has
ended, which no strand holds. -/
theorem release_unread (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st) (ne : t ≠ s)
    (hother : m.strand? t = some other) {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (due : st.pending = .release p walk :: tail) : ¬ Readable t other.holding p.root := by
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
    SameOn (Readable t other.holding) m.store m'.store := by
  obtain ⟨reach, _, found, step, _⟩ := id hfrom
  by_cases pending : st.pending = []
  · exact same_of_quiet (src := .strand s) reach.2.2.1 step (step_quiet hfrom pending ne hother busy)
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
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable t other.holding) e := by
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
      cases receiver with
      | none =>
        obtain ⟨new, trace, kinds⟩ := (ConsumeKeeps.endOfLife_shape ends).1.trace record
        exact ⟨new, by rw [after]; exact trace, fun e he =>
          OwedRetire.evApart_of_harmless (d := .word o) (.inl (kinds e he)) id⟩
      | some d =>
        -- the delivery consumes the root of the ended object and writes a binding of its own strand
        have from_ : ExitFacts.lifeReceiver R st.frames (some d) tail := origin
        obtain ⟨f, callers, x, frames, rfl⟩ := from_.root
        obtain ⟨ob, _, _, _, strands, _, traced⟩ := ConsumeKeeps.life_shape ends
        obtain ⟨evs, a, grows, kinds⟩ := traced record
        have sid : st.id = s := ExitOthers.strand_id found
        have own : f.act.1 = s :=
          (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) f
            (by rw [frames]; exact List.mem_cons_self)).trans sid
        have unheld : ¬ Readable t other.holding (ob.kind.root o) := by
          cases ob.kind with
          | frozen => exact id
          | word => exact id
          | shared =>
            exact ConsumeKeeps.life_unheld hfrom.next_live ends (by rw [after]; rfl)
              (st' := { st with steps := st.steps + 1, pending := pend ++ tail }) (by rw [after, ← strands]; rfl)
              (fun same => (ne ((ExitOthers.strand_id hother).symm.trans (same.trans sid))).elim)
              (List.mem_of_find?_eq_some hother)
        refine ⟨evs ++ [⟨s, .access { kind := .write, place := Place.binding f.act x }, a, false⟩], ?_, fun e he => ?_⟩
        · rw [show m'.trace = m₁.trace by rw [after]; rfl, grows]
          apply Array.ext'
          simp
        rcases List.mem_append.mp he with he | he
        · have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
          rw [kinds] at kind
          simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
          refine OwedRetire.evApart_of_harmless (d := ob.kind.root o) ?_ unheld
          rcases kind with kind | kind
          · exact .inl (by rw [kind]; trivial)
          · exact .inr (by rw [kind]; exact ⟨rfl, rfl, rfl⟩)
        · rw [List.mem_singleton.mp he]
          refine ⟨fun _ _ _ e => (by cases e), fun w e _ => ?_, fun _ e => (by cases e), fun _ e => (by cases e)⟩
          have e : EvKind.access { kind := .write, place := Place.binding f.act x } = .access w := e
          cases e
          exact OwedRetire.own_unread own ne
    | release p walk =>
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, _, extends', _⟩ := ConsumeKeeps.release_shape released
      obtain ⟨new, trace, kinds⟩ := extends'.trace record
      exact ⟨new, by rw [after]; exact trace, fun e he =>
        OwedRetire.evApart_of_harmless (d := p.root) (kinds e he) (release_unread reach live found ne hother due)⟩
    | drop a =>
      obtain ⟨_, own, _⟩ := origin
      obtain ⟨X, e, _, _, _, after⟩ := OwedRetire.drop_step_shape step found due
      obtain ⟨new, trace, kinds⟩ := ExitSeparate.emit_new m s (activationEnd m a) record
      refine ⟨new, by rw [after]; exact trace, fun x hx => ?_⟩
      obtain ⟨roots, eq, mine⟩ := OwedRetire.activationEnd_own (kinds x hx)
      refine ExitOthers.evApart_scopeEnd eq fun r hr => ?_
      obtain ⟨n, rfl⟩ := mine r hr
      exact OwedRetire.own_unread own ne

end

end OtherStrands

end Kernel
