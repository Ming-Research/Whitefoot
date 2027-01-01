module

public import Whitefoot.OwnProofs.CallerShaped
public import Whitefoot.OwnProofs.EntryKeySets
public import Whitefoot.OwnProofs.FrozenSteps
public import Whitefoot.OwnProofs.QuietSteps
public import Whitefoot.OwnProofs.SharesKept

/-!
# The frozen values the frames name, across a step [SHARE-1, REF-2]

Each frozen value a frame names is one a stored handle names: through the
handle a valid reference records, or through the one an argument was passed
with (`argument_held`, `named_held`). A step keeps those values
(`FrozenSteps.handles_by`) and records no event at one of them
(`step_events`), so the frames of a strand that steps nowhere keep where their
references into frozen values lead (`still_of`). The release of a frozen
object's root is made where no handle names it, so no frame reads it
(`frozen_unheld`).
-/

@[expose] public section


namespace Kernel
namespace FrozenFrames

open StrandLocal SharesKept OtherStrands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s t : StrandId}
  {st y : Strand P} {f g : Frame P} {callers : List (Frame P)}

/-! ## What the frames name is held -/

/-- The names under which any frame of a machine holds references. -/
theorem frame_names (reach : R.Reached m) (live : m.ended = none) (mem : y ∈ m.strands) (hg : g ∈ y.frames)
    {fn j : Nat} {b : Body Ty} (point : R.nodeOf g.point = some (fn, j)) (body : R.prog[fn]? = some b) :
    ReferenceNames.Names m.store g.act b := by
  have ready := FrameSteps.ready (ReferenceNames.nameTracking R) reach live mem
  have resumed : ∀ {K : Machine P → Prop} {f0 : Frame P} {rest : List (Frame P)} {next : P} {fn' j' k : Nat} {h : List ObjId},
      y.frames = f0 :: rest → R.nodeOf f0.point = some (fn', j') → R.nodeOf next = some (fn', k) →
      FrameSteps.Stack (ReferenceNames.nameTracking (K := K) R) m.store m.trace h y.id
        (FrameSteps.resume next y.frames) →
      ReferenceNames.Names m.store g.act b := by
    intro K f0 rest next fn' j' k h frames at_ nextAt stack
    rw [frames] at stack hg
    rcases List.mem_cons.mp hg with rfl | below
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans point))
      obtain ⟨_, names⟩ := stack.mem { g with point := next } List.mem_cons_self
      exact (show ReferenceNames.NamesAt R m.store { g with point := next } from names) _ _ b nextAt body
    · obtain ⟨_, names⟩ := stack.mem g (List.mem_cons_of_mem _ below)
      exact (show ReferenceNames.NamesAt R m.store g from names) fn j b point body
  have plain : ∀ {K : Machine P → Prop} {h : List ObjId},
      FrameSteps.Stack (ReferenceNames.nameTracking (K := K) R) m.store m.trace h y.id y.frames →
      ReferenceNames.Names m.store g.act b := by
    intro K h stack
    obtain ⟨_, names⟩ := stack.mem g hg
    exact (show ReferenceNames.NamesAt R m.store g from names) fn j b point body
  rcases ((reached_strands reach.1 reach.2.2.1).2.2 y mem).mode with
    mode | ⟨f0, rest, ids, next, frames, mode, joins⟩ | ⟨f0, rest, o, hd, seen, next, frames, mode, _, waits⟩ |
    ⟨f0, rest, k, dest, writes, produced, frames, mode⟩
  · simp only [FrameSteps.Ready, mode] at ready
    exact plain ready
  · obtain ⟨_, _, _, _, at_, _, _, ⟨_, nextAt, _⟩, _⟩ := joins
    simp only [FrameSteps.Ready, mode] at ready
    exact resumed frames at_ nextAt ready.2.1
  · obtain ⟨_, _, _, _, at_, _, _, ⟨_, nextAt, _⟩, _⟩ := waits
    simp only [FrameSteps.Ready, mode] at ready
    exact resumed frames at_ nextAt ready.2.1
  · simp only [FrameSteps.Ready, mode] at ready
    exact plain ready.2

/-- A reference a frame was passed is live. -/
theorem argument_live (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : y ∈ m.strands)
    (hg : g ∈ y.frames) {name : String} {e : Held} (root : m.store.root? (.binding g.act (entryName name)) = some e)
    {ts : List Place} (targets : e.targets = some ts) : selectorRootsLive R.lent m.store e = true := by
  obtain ⟨fn, j, b, _, _, point, body, _, _⟩ := run.share live y.id y (OtherRoots.strand_of reach mem) g hg
  obtain ⟨r, sel⟩ := ReferenceNames.selects_some targets
  have passed : EntryKeys.Passed R m.store g e := by
    refine ⟨fn, j, b, point, body, ?_⟩
    rcases frame_names reach live mem hg point body (entryName name) r ⟨e, ts, root, targets, .inl sel⟩ with
      ⟨t, decl⟩ | ⟨p, hp, eq⟩
    · have names : namesFormed R.prog = true := by
        obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
        exact names
      have source := Creation.declared_name names body decl
      rw [Creation.entry_machine] at source
      cases source
    · exact ⟨p, hp, by rw [← eq]; exact root⟩
  exact (EntryKeys.keysHeld reach run y mem).sound hg passed

/-- A frozen value an argument of a frame names is one a stored handle names. -/
theorem argument_held (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (mem : y ∈ m.strands)
    (hg : g ∈ y.frames) {name : String} {e : Held} (root : m.store.root? (.binding g.act (entryName name)) = some e)
    {q : Place} (hq : q ∈ e.named) (inside : q.root.isFrozen = true) : Handled m.store q.root := by
  have targets : ∃ ts, e.targets = some ts := by
    cases e with
    | owned v => cases hq
    | ref | range => exact ⟨_, rfl⟩
  obtain ⟨ts, targets⟩ := targets
  have sound := argument_live reach run live mem hg root targets
  cases eq : q.root with
  | frozen o =>
    obtain ⟨p, held⟩ := Anchors.object_held (lentKept reach run).lentIn sound hq eq
    exact ⟨o, p, rfl, held⟩
  | _ => rw [eq] at inside; cases inside

private theorem suspended_agrees {frames : List (Frame P)} : ∀ {rest : List (Frame P)} {holes : List Place}
    {above : Frame P}, R.SuspendedAgree m frames holes above rest → g ∈ rest →
      ∃ holes releasing, R.FrameAgreesAt m frames g holes releasing
  | [], _, _, _, mem => by cases mem
  | _ :: _, _, _, stack, mem => by
    obtain ⟨here, _, _, below⟩ := stack
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, here⟩
    · exact suspended_agrees below mem

/-- Each frame of a strand agrees, at the places it lacks. -/
theorem frame_agrees (agree : R.AllAgree m) (live : m.ended = none) (found : m.strand? t = some y)
    (hg : g ∈ y.frames) : ∃ holes releasing, R.FrameAgreesAt m y.frames g holes releasing := by
  have stack := agree.2 live t y found
  generalize y.awaited = holes at stack
  cases frames : y.frames with
  | nil => rw [frames] at hg; cases hg
  | cons f rest =>
    rw [frames] at stack hg
    obtain ⟨first, below⟩ := stack
    rcases List.mem_cons.mp hg with rfl | mem
    · exact ⟨_, _, first⟩
    · exact suspended_agrees below mem

/-- So is one a valid reference of a frame names. -/
theorem named_held (caller : Anchors.LentIn R.lent m.store) (agree : R.AllAgree m) (live : m.ended = none) (found : m.strand? t = some y) (hg : g ∈ y.frames)
    {r : Root} (named : Named R m.store g r) (inside : r.isFrozen = true) : Handled m.store r := by
  obtain ⟨x, held, ts, root, targets, sel, fn, j, b, a, point, body, state, z, hz, valid, rfl⟩ := named
  obtain ⟨holes, releasing, fn', j', b', a', point', body', state', agrees⟩ := frame_agrees agree live found hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point'.symm.trans point))
  obtain rfl := Option.some.inj (body'.symm.trans body)
  obtain rfl := Option.some.inj (state'.symm.trans state)
  have sound := StrandLocal.live_of_agrees agrees hz valid root
  have place : ∃ q ∈ held.named, q.root = r := by
    unfold Held.named
    rcases sel with (⟨q, mem, eq⟩ | ⟨q, base, eq⟩) | ⟨q, mem, eq⟩
    · exact ⟨q, by simp [targets, mem], eq⟩
    · refine ⟨q.toPlace, ?_, eq⟩
      cases held with
      | owned | ref => cases base
      | range w es ks =>
        obtain rfl : w = q := Option.some.inj base
        simp [Held.basePlace, Held.base]
    · exact ⟨q, by simp [mem], eq⟩
  obtain ⟨q, mem, rfl⟩ := place
  cases eq : q.root with
  | frozen o =>
    obtain ⟨p, kept⟩ := Anchors.object_held caller sound mem eq
    exact ⟨o, p, rfl, kept⟩
  | _ => rw [eq] at inside; cases inside

/-- A store that keeps the frozen values handles name keeps those the frames'
arguments name. -/
theorem kept_of (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) {u : Store}
    (handles : HandlesKept m.store u) :
    ∀ t y, m.strand? t = some y → ∀ g ∈ y.frames, FrozenBindings.FrozenKept m.store u g.act := by
  intro t y found g hg
  refine ⟨handles, fun name e root q hq inside => ?_⟩
  obtain ⟨o, p, eq, held⟩ := argument_held reach run live (List.mem_of_find?_eq_some found) hg root hq inside
  rw [eq]
  exact handles p o held

/-- A step keeps them. -/
theorem step_kept (hfrom : R.StepFrom m s st m') :
    ∀ t y, m.strand? t = some y → ∀ g ∈ y.frames, FrozenBindings.FrozenKept m.store m'.store g.act := by
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  exact kept_of hfrom.1 hfrom.2.2.2.2.2.1 (stepStrand_next_shape next).1
    (FrozenSteps.handles_by hfrom.1 hfrom.2.2.2.2.2.1 hfrom.2.2.2.1)

/-- The object of a frozen value an argument names after a row lives. -/
theorem row_argument (reach : R.Reached m) (agreed : R.AgreedRun m) (run : R.Running m s st f)
    {store : Store} {evs : List RowEvent} {ctl : Control P} (res : R.result m st f = .ok store evs ctl)
    (hg : g ∈ st.frames) {name : String} {e : Held} (root : store.root? (.binding g.act (entryName name)) = some e)
    {q : Place} (hq : q ∈ e.named) (inside : q.root.isFrozen = true) :
    ∃ o, q.root = .frozen o ∧ FrozenSteps.Lives m o := by
  have targets : ∃ ts, e.targets = some ts := by
    cases e with
    | owned v => cases hq
    | ref | range => exact ⟨_, rfl⟩
  obtain ⟨ts, targets⟩ := targets
  have before := CallScope.EntriesFrom.row reach run res g.act name e ts root targets
  obtain ⟨o, p, eq, held⟩ :=
    argument_held reach agreed run.2.1 (List.mem_of_find?_eq_some run.2.2.1) hg before hq inside
  exact ⟨o, eq, FrozenSteps.lives reach run.2.1 held⟩

/-- The control after a row keeps what the frames of its strand name of frozen
values in the store the row left. -/
theorem control_kept (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
    (hfr : st.frames = f :: callers) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (res : R.result m st f = .ok store evs ctl) (hg : g ∈ st.frames) :
    FrozenBindings.FrozenKept store m'.store g.act := by
  have reach := hfrom.1
  have agreed := hfrom.2.2.2.2.2.1
  obtain ⟨_, _, next, eq⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  have other : ∀ x, FrozenSteps.Lives m x → m'.store.root? (.frozen x) = store.root? (.frozen x) := by
    intro x lives
    have whole : m'.store.root? (.frozen x) = m.store.root? (.frozen x) := by
      have kept := FrozenSteps.step_frozen reach agreed next lives
      rw [eq]
      exact kept
    exact whole.trans (RowEdit.frozen_root (row_frozen reach agreed run hfr res) x).symm
  refine ⟨fun p x held => other x (FrozenSteps.row_lives reach run res held), fun name e root q hq inside => ?_⟩
  obtain ⟨x, eq, lives⟩ := row_argument reach agreed run res hg root hq inside
  rw [eq]
  exact other x lives

/-! ## No event of a step is at one of them -/

omit [Code C P] [DecidableEq Ty] in
private theorem no_binding {u : Store} {a : ActId} {x : String} : ¬ Handled u (.binding a x) :=
  fun ⟨_, _, eq, _⟩ => nomatch eq

omit [Code C P] [DecidableEq Ty] in
private theorem unfrozen_not {u : Store} {r : Root} (nf : r.isFrozen = false) : ¬ Handled u r := by
  rintro ⟨_, _, rfl, _⟩
  cases nf

/-- A row records no event at a frozen value a handle names, nor does the
control after it. -/
theorem row_events (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
    (frames : st.frames = f :: callers) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (res : R.result m st f = .ok store evs ctl) :
    Quiet (Handled m.store) m (m.afterRow st.id store evs) ∧
      Quiet.Unread (Handled m.store) (m.afterRow st.id store evs) f callers ctl := by
  obtain ⟨reach, _, _, _, _, history, _⟩ := id hfrom
  have live := run.2.1
  obtain ⟨_, passed, given, handed, _⟩ := row_keeps hfrom run frames res
  have exec : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl := res
  have writes : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → ¬ Handled m.store a.place.root := by
    intro a mem kind
    have adm := row_admitted exec a mem kind
    refine unfrozen_not ?_
    cases eq : a.place.root with
    | frozen o => simp [Access.admitted, eq, kind] at adm
    | _ => rfl
  obtain ⟨_, records⟩ := ExitSeparate.row_apart exec writes
  refine ⟨OtherStrands.row_apart hfrom run frames res (fun _ _ named => (no_binding named).elim) records, ?_⟩
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have shown := res
  unfold Realized.result at shown
  rw [shown] at hz
  obtain ⟨c, input, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, _, _, inside, rfl⟩ := nodeAt?_some hat
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  constructor
  · exact fun _ _ _ => no_binding
  · exact fun _ _ _ _ _ _ => no_binding
  · exact fun _ => no_binding
  · exact fun _ _ _ _ _ _ _ => no_binding
  · rintro kind ⟨o, p, eq, held⟩
    cases kind with
    | shared => cases eq
    | word => cases eq
    | frozen =>
      obtain rfl := Root.frozen.inj eq
      obtain ⟨ob, found, _⟩ := FrozenSteps.lives reach live held
      have low := reach.2.2.1.safe.bound _ _ (Machine.mem_of_obj? found)
      rw [Machine.afterRow_counts] at low
      exact Nat.lt_irrefl _ low
  · rintro kind w v d n rfl
    obtain ⟨⟨x, _, _, _, rfl⟩, _⟩ := Creation.next_of_create inside matched
    exact no_binding
  · rintro o d n rfl
    obtain ⟨x, _, _, rfl⟩ := share_own matched
    exact no_binding
  · rintro handle d n rfl
    obtain ⟨_, y, _, eq, _⟩ := controlMatches_close matched
    exact ⟨y, eq, no_binding⟩
  · intro _ _ waits d hd _
    cases callers with
    | nil => exact (waits rfl).elim
    | cons g rest => exact unfrozen_not (FrozenSteps.dests_unfrozen history run frames d hd)
  · exact passed
  · exact given
  · exact handed
  · rintro d n rfl
    obtain ⟨x, _, _, rfl, _⟩ := controlMatches_input matched
    exact no_binding
  · rintro name args waits d ws n rfl q hq _
    exact unfrozen_not (FrozenSteps.call_unfrozen reach history run frames res q hq)

/-- The object of a release a strand owes first has ended, so no handle names
it. -/
theorem released_unhandled (reach : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) {o : ObjId}
    {walk : Owned → List ObjId} {tail : List Pending} (due : st.pending = .release ⟨.frozen o, []⟩ walk :: tail) :
    ¬ Handled m.store (.frozen o) := by
  rintro ⟨o', p, eq, held⟩
  obtain rfl := Root.frozen.inj eq
  obtain ⟨ob, found, alive, _⟩ := FrozenSteps.lives reach live held
  obtain ⟨ob', found', dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
    (⟨ObjKind.root .frozen o, []⟩ : Place) walk .frozen o (by rw [due]; exact List.mem_cons_self) rfl
  rw [found] at found'
  obtain rfl := Option.some.inj found'
  rw [dead] at alive
  cases alive

/-- A step records no event at a frozen value a handle names. -/
theorem step_events (hfrom : R.StepFrom m s st m') :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e := by
  obtain ⟨reach, _, found, step, _, history, _⟩ := id hfrom
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  by_cases pending : st.pending = []
  · have quiet : Quiet (Handled m.store) m m' :=
      step_apart hfrom pending (fun f callers store evs ctl run frames res _ => row_events hfrom run frames res)
        ⟨fun _ _ _ => no_binding, fun o _ => unfrozen_not rfl⟩ (fun _ _ _ _ _ _ _ _ _ _ _ _ => no_binding)
        fun k dest writes next produced mode _ =>
          unfrozen_not (FrozenSteps.waiting_unfrozen reach history mem mode dest List.mem_cons_self)
    obtain ⟨new, trace, apart⟩ := quiet.events
    exact ⟨new, trace, fun e he => (apart e he).1⟩
  · refine owed_apart hfrom pending (fun p walk tail due => ?_) (fun _ _ _ _ => no_binding)
      (fun o recv tail due k => ?_) fun _ _ _ _ => no_binding
    · rcases pendingHeadOrigin C P Ty R m s st _ tail reach live found due with
        ⟨k, o, rfl⟩ | ⟨f, callers, frames, x, root, _⟩ | ⟨a, _, own, rfl, _⟩ | ⟨a, x, _, own, root, _⟩
      · cases k with
        | frozen => exact released_unhandled reach live mem due
        | word => exact unfrozen_not rfl
        | shared => exact unfrozen_not rfl
      · rw [root]
        exact no_binding
      · exact no_binding
      · rw [root]
        exact no_binding
    · rintro ⟨o', p, eq, held⟩
      cases k with
      | shared => cases eq
      | word => cases eq
      | frozen =>
        obtain rfl := Root.frozen.inj eq
        exact (FrozenSteps.lives reach live held).owes_none reach.2.2.1 mem (by rw [due]; exact List.mem_cons_self)

/-- Nor does the host's production of an outcome. -/
theorem production_events (reach : R.Reached m) (run : R.AgreedRun m) (record : m.record = true)
    (step : stepAt R.code R.env m (.host s) = some m') :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e := by
  obtain ⟨st, k, dest, writes, next, n, live, found, going, mode, produced, rfl⟩ := Strands.stepAt_host step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  obtain ⟨u, written, rfl⟩ := HostCalls.produce_step produced
  obtain ⟨vals, _⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
  have whole : Quiet (Handled m.store) m u := by
    refine Quiet.pairs ((Quiet.refl record).emit s _
      (Quiet.plain_one (plain_kind (by simp) (by simp) (by simp)))) written (fun z hz => ?_) fun z hz => ?_
    · exact Quiet.owned_of_plain ((HostCalls.host_pairs (at' := st.reached) vals).2 z hz)
    · obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip (a := z.1) (b := z.2) hz).1
      rw [← eq, Strand.reached_nil shape.redirect]
      exact fun _ => unfrozen_not
        (FrozenSteps.waiting_unfrozen reach run mem mode p (List.mem_cons_of_mem _ hp))
  obtain ⟨new, trace, apart⟩ := ((whole.marked.installed
    { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) }).same
      rfl rfl rfl).events
  exact ⟨new, trace, fun e he => (apart e he).1⟩

/-! ## A stack whose roots stay -/

/-- A stack keeps where its references into frozen values lead where the store
keeps its bindings, the other roots its references name and the frozen values
handles name. -/
theorem still_named (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (found : m.strand? t = some y)
    (bindings : ∀ g ∈ y.frames, ∀ n, m'.store.root? (.binding g.act n) = m.store.root? (.binding g.act n))
    (same : ∀ g ∈ y.frames, ∀ r, r.isFrozen = false → Named R m.store g r → m'.store.root? r = m.store.root? r)
    (handles : HandlesKept m.store m'.store)
    (events : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e) :
    StrandLocal.FrozenStill R (R.val m) m m' y.frames := by
  have kept := kept_of reach run live handles t y found
  refine ⟨(lentKept reach run).lentIn, kept, fun g hg => ?_, events⟩
  exact Keeps.lands (frames := y.frames) (frames' := y.frames) reach (ranges_at live run.agree found hg)
    (.of_same (bindings g hg)) (kept g hg) (same g hg)
    (fun r _ _ => congrFun (rootTy_same bindings) r) (run.share live t y found g hg)

/-- The same where the store keeps what the strand reads. -/
theorem still_of (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) (found : m.strand? t = some y)
    (same : ∀ r, Readable R.order.home t y.holding r → m'.store.root? r = m.store.root? r) (handles : HandlesKept m.store m'.store)
    (events : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Handled m.store) e) :
    StrandLocal.FrozenStill R (R.val m) m m' y.frames := by
  have ids : ∀ g ∈ y.frames, R.order.home g.act.1 = t := fun g hg =>
    (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) g hg).trans (ExitOthers.strand_id found)
  refine still_named reach run live found (fun g hg _ => same _ (ids g hg)) (fun g hg r nf named => ?_) handles events
  obtain ⟨reached, held⟩ := named_at reach live found hg named
  exact same r (StrandLocal.readable_of_accessible (ids g hg) r nf reached held)

/-- The same of a step of any strand. -/
theorem still_step (hfrom : R.StepFrom m s st m') (found : m.strand? t = some y)
    (same : ∀ r, Readable R.order.home t y.holding r → m'.store.root? r = m.store.root? r) :
    StrandLocal.FrozenStill R (R.val m) m m' y.frames := by
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit hfrom.2.2.2.1
  exact still_of hfrom.1 hfrom.2.2.2.2.2.1 (stepStrand_next_shape next).1 found same
    (FrozenSteps.handles_by hfrom.1 hfrom.2.2.2.2.2.1 hfrom.2.2.2.1) (step_events hfrom)

/-! ## The release of a frozen object's root -/

/-- No frame returns to a place of a frozen value: the first frame of a strand
returns to none, and the places of another were checked at its call. -/
theorem all_dests_unfrozen (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none)
    (found : m.strand? t = some y) (hg : g ∈ y.frames) : ∀ q ∈ g.dests, q.root.isFrozen = false := by
  intro q hq
  have stack := run.agree.2 live t y found
  obtain ⟨younger, older, split⟩ := List.append_of_mem hg
  cases older with
  | nil =>
    have last := (ReturnPlaces.callerFit reach run y (List.mem_of_find?_eq_some found)).bottom g (by rw [split]; simp)
    rw [last] at hq
    cases hq
  | cons h rest =>
    cases frames : y.frames with
    | nil => rw [frames] at hg; cases hg
    | cons top callers =>
      rw [frames] at stack split
      obtain ⟨_, _, _, _, _, _, position⟩ :=
        OpenStates.pending_of_suspended callers _ top stack.2 younger g h rest split q hq
      exact pending_unfrozen position

theorem awaited_unfrozen (reach : R.Reached m) (run : R.AgreedRun m) (mem : y ∈ m.strands) :
    ∀ q ∈ y.awaited, q.root.isFrozen = false := by
  intro q hq
  unfold Strand.awaited at hq
  split at hq
  · rename_i mode
    rw [List.mem_singleton.mp hq]
    exact FrozenSteps.waiting_unfrozen reach run mem mode _ List.mem_cons_self
  · cases hq

/-- No frame reads the root of a frozen object no handle names. -/
theorem unhandled_unheld (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none) {o : ObjId}
    (none_ : ¬ Handled m.store (.frozen o)) : ConsumeKeeps.RootUnheld R m s (.frozen o) := by
  have avoids : ∀ {e : Held}, (∀ q ∈ e.named, q.root ≠ .frozen o) → ConsumeKeeps.HeldAvoids (.frozen o) e := by
    intro e apart
    refine ConsumeKeeps.heldAvoids_of_rootsOf (Q := fun r => r ≠ .frozen o) (fun _ ne => ne) fun ts targets => ?_
    refine ⟨fun q hq => apart q (by unfold Held.named; simp [targets, hq]), fun q hq => ?_⟩
    unfold Held.named at apart
    cases e with
    | owned => cases targets
    | ref p ks =>
      exact apart q (by simpa [RefSupport.places, Held.support, Held.selectors, Held.base] using .inr hq)
    | range b es ks =>
      refine apart q ?_
      have hq : q ∈ [b.toPlace] ++ ks := by
        simpa [RefSupport.places, Held.support, Held.selectors, Held.base] using hq
      rw [List.append_assoc]
      exact List.mem_append_right _ (by simpa [Held.basePlace, Held.base, Held.selectors] using hq)
  constructor
  · intro t y hy g hg
    have mem := List.mem_of_find?_eq_some hy
    refine ConsumeKeeps.frameUnread_of_origins (fun _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ h => nomatch h)
      (fun fn j b a point body state x ty par row held root => avoids fun q hq eq => ?_)
      (fun fn j b a point body state h hh valid held root => avoids fun q hq eq => ?_)
      (fun fn j b a point body state =>
        (((exitStackOrigins C P Ty R m t y reach live hy).2.2 g hg) fn j b a point body state).2)
    · exact none_ (eq ▸ argument_held reach run live mem hg root hq (by rw [eq]; rfl))
    · obtain ⟨_, _, fn', j', b', a', point', body', state', agrees⟩ := frame_agrees run.agree live hy hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point'.symm.trans point))
      obtain rfl := Option.some.inj (body'.symm.trans body)
      obtain rfl := Option.some.inj (state'.symm.trans state)
      obtain ⟨p, kept⟩ := Anchors.object_held (lentKept reach run).lentIn (StrandLocal.live_of_agrees agrees hh valid root) hq eq
      exact none_ ⟨o, p, rfl, kept⟩
  · intro t y hy g hg q hq eq
    have nf := all_dests_unfrozen reach run live hy hg q hq
    rw [eq] at nf
    cases nf
  · intro t y hy q hq eq
    have nf := awaited_unfrozen reach run (List.mem_of_find?_eq_some hy) q hq
    rw [eq] at nf
    cases nf
  · intro _ _ _ _ _ _ h
    cases h

/-- Forwarding an entry reference to a descendant keeps the original
caller handle. Even at a nested crossing, a handle names the final object,
so it cannot be the root due for release. -/
theorem external_forward {b : Body Ty} {start : EntryStart} {x : String} {ty : Ty}
    {e : Held} {p r : Place} {i o : ObjId}
    (keys : EntryKeys.ExternalKeys R b start m.store y.frames)
    (hg : g ∈ y.frames) (passed : EntryKeys.Passed R m.store g e)
    (param : (x, ty, BindMode.ref) ∈ b.params) (arg : (x, e) ∈ start.args)
    (read : b.inRow x = true) (named : p ∈ e.named) (root : p.root = .frozen i)
    (path : p.covers r = true ∨ EnteredFrom m.store p r) (dest : r.root = .frozen o)
    (reach : R.Reached m) (live : m.ended = none) :
    (∃ q k, EntryAnchors.ProtectedBy b start x m.store q k r) ∧
    FrozenSteps.Lives m o ∧ ∀ u ∈ m.strands, ∀ walk tail,
      u.pending ≠ .release ⟨.frozen o, []⟩ walk :: tail := by
  obtain ⟨q, k, src⟩ := (keys.anchored g hg e passed).2 x ty param arg read p named i root
  have next := src.forward path
  obtain ⟨a, held⟩ := next.live.held dest
  exact ⟨⟨q, k, next⟩, FrozenSteps.lives reach live held,
    fun _ mem _ _ due => released_unhandled reach live mem due ⟨o, a, rfl, held⟩⟩

/-- No frame reads the root of a frozen object whose release a strand owes
first. -/
theorem frozen_unheld (reach : R.Reached m) (run : R.AgreedRun m) (live : m.ended = none)
    (found : m.strand? s = some st) {o : ObjId} {walk : Owned → List ObjId} {tail : List Pending}
    (due : st.pending = .release ⟨.frozen o, []⟩ walk :: tail) : ConsumeKeeps.RootUnheld R m s (.frozen o) :=
  unhandled_unheld reach run live (released_unhandled reach live (List.mem_of_find?_eq_some found) due)

/-- No handle names an object whose end of life a strand owes. -/
theorem owed_unhandled (reach : R.Reached m) (live : m.ended = none) (mem : st ∈ m.strands) {o : ObjId}
    {recv : Option Place} (due : .endOfLife o recv ∈ st.pending) : ¬ Handled m.store (.frozen o) := by
  rintro ⟨o', p, eq, held⟩
  obtain rfl := Root.frozen.inj eq
  exact (FrozenSteps.lives reach live held).owes_none reach.2.2.1 mem due

end FrozenFrames
end Kernel
