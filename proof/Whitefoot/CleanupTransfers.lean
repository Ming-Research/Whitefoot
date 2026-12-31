module

public import Whitefoot.ConcurrencyLemmas

/-!
# The cleanup of an object, whichever strand does it

The strand that ends the last handle of an object owes the object's cleanup:
its end of life, the release of what its root holds and the ends of the
handles that release brings [EXEC-2, EXEC-6]. Two ends of one object's
handles taken in the other order leave the cleanup to the other strand, so
the machines they reach are not `Machine.Alike`. Of a frozen or one-word
object no strand can tell which of them did the cleanup or when, since no
strand reaches the object any more and the cleanup ends no handle of a shared
object (`FrozenHoldsNoShared`).

`Machine.drain` finishes all such cleanup at once, `Machine.AlikeButCleanup`
compares two machines without regard to which strand did it, and
`drainedStep` is a step followed by a drain. `CleanupTransfers` states how
steps and drained steps answer each other, that two drained steps exchange
where two steps do or where only the ends of an object's handles relate them,
and that a step which may pass another stays available beside it.
`drainedExchanges_of` gives from it the hypotheses of
`Confluence.Exchanges` (`Rearrange.lean`), so that a path of drained steps is
rearranged as a path of steps is.

A drained machine need not be one the machine reaches: where one release ends
the last handles of a shared and then of a frozen object, the strand cleans up
the shared one first, and draining cleans up the frozen one alone.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-! ## Draining -/

/-- The machine after the first owed cleanup of a frozen or one-word object
in the queue of strand `st`, taken where it stands in the queue: what it
brings stands in its place. `none` where the strand owes none or that one is
not defined. -/
def Machine.cleanFirst (m : Machine P) (st : Strand P) : Option (Machine P) :=
  let before := st.pending.takeWhile fun p => !m.cleanupEntry p
  match st.pending.drop before.length with
  | [] => none
  | p :: after =>
    match pendingStep m { st with pending := after } p with
    | .next m' _ =>
      (m'.strand? st.id).map fun st' => m'.setStrand { st' with pending := before ++ st'.pending }
    | _ => none

/-- `cleanFirst` of the first strand that owes such a cleanup; `none` where
no strand does. -/
def Machine.cleanOne (m : Machine P) : Option (Machine P) :=
  (m.strands.find? fun st => st.pending.any m.cleanupEntry).bind m.cleanFirst

/-- `cleanOne`, up to `n` times. -/
def Machine.drainFor : Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m =>
    match m.cleanOne with
    | some m' => m'.drainFor n
    | none => m

/-- The machine with every owed cleanup of a frozen or one-word object done,
the ones it brings among them, wherever each stands in a strand's queue. The
rest of each queue stays in its order: the cleanup of a shared object, a
binding's release and the drop of an activation are the strand's own steps.
An object has one end of life and one release of its root, which bounds the
number of steps. -/
def Machine.drain (m : Machine P) : Machine P := m.drainFor (2 * m.objects.length)

/-- The machine lists no root, activation, object or strand twice, as no
machine an execution reaches does (`distinct_of_reaches`,
`ConcurrencyProof/CleanupMachines.lean`). `Machine.AlikeButCleanup` compares
the first entry of each name, and a step may read a further one: an atomic
statement's point asks every listed strand whether it holds the object, and
the end of an activation names every listed binding
(`Fixtures/DrainedSteps.lean`). -/
structure Machine.Distinct (m : Machine P) : Prop where
  roots : (m.store.roots.map (·.1)).Nodup
  acts : m.store.acts.Nodup
  objects : (m.objects.map (·.1)).Nodup
  strands : (m.strands.map (·.id)).Nodup

/-! ## Comparing without regard to who cleaned up -/

/-- One strand's events in order as `split` reads them: the strand's own, and
the kinds of the events of the cleanup of frozen and one-word objects. Such a
cleanup is an end of life, and then, as the strand's next events, the release
of the object's root: its consumption, the allocations freed and the ends of
the handles it held. `owed` is the object whose end of life came last, with
whether its root was consumed. No other step of a strand begins with a free or
the end of a handle. -/
def Machine.splitCleanup (m : Machine P) : Option (ObjId × Bool) → List Event → List Event × List EvKind
  | _, [] => ([], [])
  | owed, e :: es =>
    let next : Option (Option (ObjId × Bool)) :=
      match owed, e.kind with
      | _, .endOfLife o _ => if m.unshared o then some (some (o, false)) else none
      | some (o, false), .access a =>
        if a.kind == .consume && m.cleanupObject? a.place == some o then some (some (o, true)) else none
      | some (o, true), .free _ => some (some (o, true))
      | some (o, true), .handleEnd _ => some (some (o, true))
      | _, _ => none
    match next with
    | some owed' =>
      let r := m.splitCleanup owed' es
      (r.1, e.kind :: r.2)
    | none =>
      let r := m.splitCleanup none es
      (e :: r.1, r.2)

/-- The events of strand `s` but those of the cleanup of frozen and one-word
objects, its window records left out (`unrecorded`). -/
def Machine.ownEvents (m : Machine P) (s : StrandId) : List Event :=
  (m.splitCleanup none (Kernel.unrecorded (strandEvents m.trace s))).1

/-- The kinds of the events of the cleanup of frozen and one-word objects, of
every strand. -/
def Machine.cleanupEvents (m : Machine P) : List EvKind :=
  ((m.trace.toList.map (·.strand)).eraseDups).flatMap fun s =>
    (m.splitCleanup none (Kernel.unrecorded (strandEvents m.trace s))).2

/-- A strand's record without its count of steps and the window changes it
carries to a return. -/
def Strand.untimed (st : Strand P) : Strand P := { st with steps := 0, windows := [] }

/-- Two machines hold the same state (`Machine.Alike`) but for the cleanup of
frozen and one-word objects: which strand's step, of which origin, made each
of its events, where they stand among a strand's events, and how many steps
each strand took. The events themselves are the same. The record of launches
(`Machine.launches`) and the window records are left out, as in
`Machine.Alike`. -/
structure Machine.AlikeButCleanup (m n : Machine P) : Prop where
  store : SameStore m.store n.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  strands : ∀ s, (m.strand? s).map Strand.untimed = (n.strand? s).map Strand.untimed
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  events : ∀ s, EventsAlike (m.ownEvents s) (n.ownEvents s)
  cleanups : ∀ k, m.cleanupEvents.count k = n.cleanupEvents.count k

theorem Machine.AlikeButCleanup.refl (m : Machine P) : Machine.AlikeButCleanup m m :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun _ => EventsAlike.refl _, fun _ => rfl⟩

theorem Machine.AlikeButCleanup.trans {m n k : Machine P} (h₁ : Machine.AlikeButCleanup m n)
    (h₂ : Machine.AlikeButCleanup n k) : Machine.AlikeButCleanup m k :=
  ⟨fun r => (h₁.store r).trans (h₂.store r), fun a => (h₁.acts a).trans (h₂.acts a),
    fun r => (h₁.bindingEnds r).trans (h₂.bindingEnds r),
    fun o => (h₁.objects o).trans (h₂.objects o), fun o => (h₁.walks o).trans (h₂.walks o),
    fun s => (h₁.strands s).trans (h₂.strands s), fun o => (h₁.counts o).trans (h₂.counts o),
    fun x => (h₁.members x).trans (h₂.members x), h₁.record.trans h₂.record, h₁.ended.trans h₂.ended,
    h₁.shared.trans h₂.shared, h₁.hostDone.trans h₂.hostDone, h₁.ends.trans h₂.ends,
    fun s => (h₁.events s).trans (h₂.events s), fun k => (h₁.cleanups k).trans (h₂.cleanups k)⟩

/-! ## Drained steps and their labels -/

/-- The shared objects whose last handle the step from `m` to `m'` ended, as
its events list them. -/
def lastSharedEnds (m m' : Machine P) : List ObjId :=
  (stepEvents m m').filterMap fun e =>
    match e.kind with
    | .handleEnd o =>
      if (m'.obj? o).any (fun ob => ob.kind == .shared && ob.handles == 0) then some o else none
    | _ => none

/-- What a drained step shows of itself: what the step shows, without the
cleanup the drain adds, and the shared objects whose last handle it ended. -/
structure DrainedLabel extends StepLabel where
  lastShared : List ObjId

/-- The label of source `s`'s step from `m` to `m'` as a drained step. -/
def drainedLabelOf (m m' : Machine P) (s : StepSource) : DrainedLabel :=
  { toStepLabel := stepLabelOf m m' s, lastShared := lastSharedEnds m m' }

/-- Two drained steps' labels alike. -/
def DrainedLabel.Alike (x y : DrainedLabel) : Prop :=
  x.toStepLabel.Alike y.toStepLabel ∧ x.lastShared = y.lastShared

/-- An event that uses an object only by adding a handle to it or ending
one. -/
def EvKind.countsHandles : EvKind → Bool
  | .share _ | .atomicBegin _ | .handleEnd _ | .close _ => true
  | _ => false

/-- An event that begins or ends an object's life. -/
def EvKind.boundsLife : EvKind → Bool
  | .create _ | .endOfLife _ _ => true
  | _ => false

/-- Two events of steps that use one object do not depend on each other for
it: one only adds or ends a handle, and neither begins or ends the object's
life. Whether an end is the last is no part of an event: `DrainedLabel` says
it of a shared object, and of a frozen or one-word object nothing depends on
it. -/
def EvKind.useApart (e e' : EvKind) : Bool :=
  (e.countsHandles || e'.countsHandles) && !e.boundsLife && !e'.boundsLife

/-- What two drained steps show of the places and objects they use where they
do not depend on each other for them: the sources concern different strands;
no two accesses overlap with a write or a consumption; of any two of their
events that use one object one only adds or ends a handle
(`EvKind.useApart`), and neither step ended the last handle of that object if
it is shared; and where one claims a word, the other accesses no part of it. -/
def DrainedLabel.Apart (x y : DrainedLabel) : Prop :=
  x.source.concerns ≠ y.source.concerns ∧
  (∀ e ∈ x.events, ∀ e' ∈ y.events, ∀ (a b : Access),
    e.kind = .access a → e'.kind = .access b → a.overlaps b = true → a.writes = false ∧ b.writes = false) ∧
  (∀ e ∈ x.events, ∀ e' ∈ y.events, ∀ (o : ObjId) (b b' : Bool),
    e.kind.objectUse = some (o, b) → e'.kind.objectUse = some (o, b') →
    e.kind.useApart e'.kind = true ∧ o ∉ x.lastShared ∧ o ∉ y.lastShared) ∧
  ∀ e ∈ x.events, ∀ e' ∈ y.events, ∀ (a b : Access) (w : ObjId),
    e.kind = .access a → e'.kind = .access b → a.place.root = .word w → b.place.root = .word w →
      a.claim = false ∧ b.claim = false

/-- Two drained steps that may be taken in the other order. As
`StepLabel.Independent`, but steps that use one object may be so related
where one of any two of their events that use it only adds or ends a handle
(`EvKind.useApart`) and neither step ended the last handle of a shared
one. -/
def DrainedLabel.MayExchange (x y : DrainedLabel) : Prop :=
  x.Apart y ∧ y.Spares x.toStepLabel ∧ x.Spares y.toStepLabel

theorem Event.Alike.countsHandles {e e' : Event} (h : e.Alike e') :
    e.kind.countsHandles = e'.kind.countsHandles := by
  have clear : ∀ k : EvKind, k.clear.countsHandles = k.countsHandles := fun k => by cases k <;> rfl
  rcases h with same | ⟨rs, rs', h, h', _⟩
  · rw [← clear e.kind, ← clear e'.kind]
    exact congrArg (fun x : Event => x.kind.countsHandles) same.symm
  · rw [h, h']
    rfl

theorem Event.Alike.boundsLife {e e' : Event} (h : e.Alike e') : e.kind.boundsLife = e'.kind.boundsLife := by
  have clear : ∀ k : EvKind, k.clear.boundsLife = k.boundsLife := fun k => by cases k <;> rfl
  rcases h with same | ⟨rs, rs', h, h', _⟩
  · rw [← clear e.kind, ← clear e'.kind]
    exact congrArg (fun x : Event => x.kind.boundsLife) same.symm
  · rw [h, h']
    rfl

theorem DrainedLabel.MayExchange.congr {x x' y y' : DrainedLabel} (hx : x.Alike x') (hy : y.Alike y')
    (h : x.MayExchange y) : x'.MayExchange y' := by
  obtain ⟨⟨hs, ha, ho, hw⟩, hyx, hxy⟩ := h
  refine ⟨⟨by rw [← hx.1.1, ← hy.1.1]; exact hs, ?_, ?_, ?_⟩, hyx.congr hx.1 hy.1, hxy.congr hy.1 hx.1⟩
  · intro e' he' f' hf' a b ka kb
    obtain ⟨e, he, ale⟩ := hx.1.2.1.mem he' (congrArg EvKind.records ka)
    obtain ⟨f, hf, alf⟩ := hy.1.2.1.mem hf' (congrArg EvKind.records kb)
    obtain ⟨_, ka⟩ := ale.access ka
    obtain ⟨_, kb⟩ := alf.access kb
    have out := ha e he f hf _ _ ka kb
    exact out
  · intro e' he' f' hf' o b b' ub ub'
    obtain ⟨e, he, ale⟩ := hx.1.2.1.mem he' (EvKind.records_of_use ub)
    obtain ⟨f, hf, alf⟩ := hy.1.2.1.mem hf' (EvKind.records_of_use ub')
    have apart := ho e he f hf o b b' (ale.objectUse.trans ub) (alf.objectUse.trans ub')
    rw [EvKind.useApart, ← ale.countsHandles, ← alf.countsHandles, ← ale.boundsLife, ← alf.boundsLife, ← hx.2, ← hy.2]
    exact apart
  · intro e' he' f' hf' a b w ka kb
    obtain ⟨e, he, ale⟩ := hx.1.2.1.mem he' (congrArg EvKind.records ka)
    obtain ⟨f, hf, alf⟩ := hy.1.2.1.mem hf' (congrArg EvKind.records kb)
    obtain ⟨_, ka⟩ := ale.access ka
    obtain ⟨_, kb⟩ := alf.access kb
    have out := hw e he f hf _ _ w ka kb
    exact out

/-- The label without the event that ends the execution, which uses no place,
no object and no binding. -/
def DrainedLabel.beforeEnd (y : DrainedLabel) : DrainedLabel :=
  { y with events := y.events.filter fun e => !e.ending }

/-- Drained step `y`, which may end the execution, does not otherwise depend
on `x`: `MayExchange` but for the end. -/
def DrainedLabel.MayPass (x y : DrainedLabel) : Prop := x.MayExchange y.beforeEnd

theorem DrainedLabel.mayExchange_iff {x y : DrainedLabel} :
    x.MayExchange y ↔ x.MayPass y ∧ ∀ e ∈ y.events, e.ending = false := by
  have same : (∀ e ∈ y.events, e.ending = false) → y.beforeEnd = y := by
    intro h
    have e : y.events.filter (fun e => !e.ending) = y.events :=
      List.filter_eq_self.mpr fun e he => by simp [h e he]
    unfold beforeEnd
    rw [e]
  constructor
  · intro h
    have ends : ∀ e ∈ y.events, e.ending = false := fun e he => (h.2.1.2 e he).2.2.1
    exact ⟨by unfold MayPass; rw [same ends]; exact h, ends⟩
  · rintro ⟨h, ends⟩
    unfold MayPass at h
    rwa [same ends] at h

theorem EventsAlike.beforeEnd {l l' : List Event} (h : EventsAlike l l') :
    EventsAlike (l.filter fun e => !e.ending) (l'.filter fun e => !e.ending) := by
  have clear : ∀ e : Event, (!e.clear.ending) = !e.ending := fun e => by rw [Event.ending_clear]
  have key : ∀ e : Event, (!e.key.ending) = !e.ending := by
    rintro ⟨_, k, _, _⟩
    cases k <;> rfl
  rw [eventsAlike_iff, shapes_filter (fun e => !e.ending) clear key, shapes_filter (fun e => !e.ending) clear key,
    eventsAlike_iff.mp h]

theorem DrainedLabel.MayPass.congr {x x' y y' : DrainedLabel} (hx : x.Alike x') (hy : y.Alike y')
    (h : x.MayPass y) : x'.MayPass y' :=
  MayExchange.congr hx (y := y.beforeEnd) (y' := y'.beforeEnd)
    ⟨⟨hy.1.1, hy.1.2.1.beforeEnd, hy.1.2.2⟩, hy.2⟩ h

open Classical in
/-- A step under the environment with every order open, of the label's
source and with a label alike the one given; then a drain. The step may end
the execution, but the host's termination is none: the host may terminate
after a host effect and not before it, so a termination does not stay
available as other steps do (`DrainedStepsPass`), and the rearrangement is of
executions the host has not terminated (`TakenFaithful`). -/
noncomputable def drainedStep [Code C P] (c : C) (env : Env) (d : Machine P) (l : DrainedLabel) :
    Option (Machine P) :=
  if l.source = .terminate then none
  else match stepAt c env.unordered d l.source with
    | some d' => if (drainedLabelOf d d' l.source).Alike l then some d'.drain else none
    | none => none

theorem drainedStep_some [Code C P] {c : C} {env : Env} {d n : Machine P} {l : DrainedLabel} :
    drainedStep c env d l = some n ↔
      l.source ≠ .terminate ∧ ∃ d', stepAt c env.unordered d l.source = some d' ∧
        (drainedLabelOf d d' l.source).Alike l ∧ d'.drain = n := by
  unfold drainedStep
  by_cases t : l.source = .terminate
  · simp [t]
  · rw [ite_eq_right t]
    cases h : stepAt c env.unordered d l.source with
    | none => simp
    | some d' =>
      by_cases q : (drainedLabelOf d d' l.source).Alike l
      · simp [q, t]
      · simp [q]

/-! ## The local statements -/

/-- Whether strand `s`'s next step at `m` is part of the cleanup of a frozen
or one-word object. -/
def Machine.cleansNext (m : Machine P) (s : StrandId) : Bool :=
  match m.strand? s with
  | some st => !st.completed && st.pending.head?.any m.cleanupEntry
  | none => false

/-- `cleansNext` of a source: the host's steps clean up nothing. -/
def Machine.sourceCleans (m : Machine P) : StepSource → Bool
  | .strand s => m.cleansNext s
  | _ => false

/-- What the count of an object's handles rests on, at every machine an
execution in any order of effects reaches: the count of a live object is the
number of handles held; each step's places are sourced, so that a strand that
takes a further handle of an object holds one; and every handle the store
holds names a live object. -/
structure HandlePremises [Code C P] (c : C) (env : Env) : Prop where
  counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m
  sourced : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → RowsStayLocalIn c env.unordered m
  stored : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → StoredHandlesLive m

/-- What the statements below take of the code under one choice of sites, each
of every machine an execution in any order of effects reaches: no race; each
live object's handles counted and each step's places sourced, as
`StepsFaithful` has them, so that a strand that takes a further handle of an
object holds one; no shared handle in a frozen or one-word object; and that
the cleanup of such an object ends exactly the handles its value holds, which
the walk of its type gives [STOR-3], wherever the cleanup stands in a queue.
So a cleanup step a strand owes is defined (`CleanupPremises.defined`,
`ConcurrencyProof/CleanupSteps.lean`). The premises of the pieces give these
premises (`cleanupPremises_of`, `ConcurrencyProof/Reorder.lean`). -/
structure CleanupPremises [Code C P] (c : C) (env : Env) : Prop where
  raceFree : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → ¬ Race m.trace
  counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m
  sourced : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → RowsStayLocalIn c env.unordered m
  noShared : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → FrozenHoldsNoShared m
  owned : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → CleanupOwned m

theorem CleanupPremises.handles [Code C P] {c : C} {env : Env} (h : CleanupPremises (P := P) c env) :
    HandlePremises (P := P) c env :=
  ⟨h.counted, h.sourced, fun m reach => (h.owned m reach).live⟩

/-- An execution with every order open each step of which is a cleanup step
of a frozen or one-word object by a strand `who` admits. -/
inductive CleanupReaches [Code C P] (c : C) (env : Env) (who : StrandId → Prop) :
    Machine P → Machine P → Prop where
  | refl (m : Machine P) : CleanupReaches c env who m m
  | step (m m' m'' : Machine P) (s : StrandId) :
      who s → m.cleansNext s = true → stepAt c env.unordered m (.strand s) = some m' →
      CleanupReaches c env who m' m'' → CleanupReaches c env who m m''

theorem CleanupReaches.reaches [Code C P] {c : C} {env : Env} {who : StrandId → Prop} {m n : Machine P}
    (h : CleanupReaches c env who m n) : Reaches c env.unordered m n := by
  induction h with
  | refl m => exact Reaches.refl m
  | step m m' m'' s _ _ hs _ ih => exact Reaches.step m m' m'' (.strand s) hs ih

theorem reaches_append [Code C P] {c : C} {env : Env} {m n k : Machine P} (h : Reaches c env m n) :
    Reaches c env n k → Reaches c env m k := by
  induction h with
  | refl _ => exact id
  | step m m' m'' s hs _ ih => exact fun h' => Reaches.step m m' k s hs (ih h')

/-- `m₁` has `m`'s history, and the same strands have completed. -/
def Machine.QuietTo (m m₁ : Machine P) : Prop :=
  history m₁.trace = history m.trace ∧
    ∀ s, (m₁.strand? s).map (·.completed) = (m.strand? s).map (·.completed)

/-- A machine that lists no name twice and is equivalent to the drained form
of one that an execution with every order open reaches. -/
def Drained [Code C P] (c : C) (env : Env) (d : Machine P) : Prop :=
  d.Distinct ∧ ∃ m, Reaches c env.unordered (Machine.start c) m ∧ Machine.AlikeButCleanup m.drain d

/-- *Expansion.* A drained step from the drained form of a machine is
answered by steps of the machine: the cleanup at the head of the stepping
strand's queue, which shows nothing, and then the step itself. The machine
after the drained step lists no name twice either. -/
def CleanupExpands : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m d d' : Machine P) (l : DrainedLabel),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m → d.Distinct →
    Machine.AlikeButCleanup m.drain d → drainedStep c env d l = some d' →
    d'.Distinct ∧
    ∃ m₁ m₂, CleanupReaches c env (· = l.source.concerns) m m₁ ∧ m.QuietTo m₁ ∧
      stepAt c env.unordered m₁ l.source = some m₂ ∧
      (drainedLabelOf m₁ m₂ l.source).Alike l ∧ Machine.AlikeButCleanup m₂.drain d'

/-- *Finishing.* Where the drained form of a machine owes nothing, cleanup
steps bring the machine to one that owes nothing and is equivalent to it. -/
def CleanupFinishes : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m → m.ended = none →
    m.drain.OwesNothing →
    ∃ m₁, CleanupReaches c env (fun _ => True) m m₁ ∧ m.QuietTo m₁ ∧ m₁.OwesNothing ∧
      Machine.AlikeButCleanup m.drain m₁

/-- *Projection.* A cleanup step leaves the drained form of the machine as it
was. Any other step but the host's termination gives, drained, what the
drained step gives from the drained form, also where it ends the
execution. -/
def CleanupProjects : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m →
    stepAt c env.unordered m s = some m' →
    (m.sourceCleans s = true → Machine.AlikeButCleanup m.drain m'.drain) ∧
    (m.sourceCleans s = false → s ≠ .terminate →
      ∃ d', drainedStep c env m.drain (drainedLabelOf m m' s) = some d' ∧ Machine.AlikeButCleanup m'.drain d')

/-- *Equivalence.* Drained steps respect `Machine.AlikeButCleanup`, and the
machine a drained step gives lists no name twice. -/
def DrainedStepsRespect : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (d e d' : Machine P) (l : DrainedLabel),
    CleanupPremises c env → Drained c env d → Drained c env e → Machine.AlikeButCleanup d e →
    drainedStep c env d l = some d' →
    ∃ e', drainedStep c env e l = some e' ∧ e'.Distinct ∧ Machine.AlikeButCleanup d' e'

/-- *Exchange.* Two adjacent drained steps whose labels allow it are taken in
the other order, to an equivalent machine. -/
def DrainedStepsExchange : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (d d₁ d₂ : Machine P) (a b : DrainedLabel),
    CleanupPremises c env → Drained c env d → a.MayExchange b →
    drainedStep c env d a = some d₁ → drainedStep c env d₁ b = some d₂ →
    ∃ d₁' d₂', drainedStep c env d b = some d₁' ∧ drainedStep c env d₁' a = some d₂' ∧
      Machine.AlikeButCleanup d₂ d₂'

/-- How often a step ended a handle of object `o`. -/
def DrainedLabel.endsOf (x : DrainedLabel) (o : ObjId) : Nat := x.events.countP (·.kind == .handleEnd o)

/-- Of each shared object whose handles two steps of `d` both end, the two
leave one. Neither end is then the last, whichever step is taken first. -/
def Machine.LeavesShared (d : Machine P) (x y : DrainedLabel) : Prop :=
  ∀ o ob, d.obj? o = some ob → ob.kind = .shared → 0 < x.endsOf o → 0 < y.endsOf o →
    x.endsOf o + y.endsOf o < ob.handles

/-- *Passing.* A drained step that `a` may pass stays available before and
after `a`, with a label alike its own and the same end. Taken after `a`, it is
taken before it. Taken where `a` is, it is taken after `a` too, where the
host's termination has come at none of the places of the order of host effects
that the two steps take, as in `StepsExchangeDiamond`, and the two leave a
handle of each shared object whose handles both end. Without the last, each
of two ends is not the last where both may be taken, and the one taken second
is. -/
def DrainedStepsPass : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (d d₁ : Machine P) (a b : DrainedLabel),
    CleanupPremises c env → Drained c env d → drainedStep c env d a = some d₁ → a.MayPass b →
    (∀ d₂, drainedStep c env d₁ b = some d₂ → ∃ e, drainedStep c env d b = some e ∧ e.ended = d₂.ended) ∧
    (∀ e, drainedStep c env d b = some e →
      (∀ i, i < (a.events.filter Event.host).length + (b.events.filter Event.host).length →
        terminatesBy env (d.hostDone + i) = false) →
      d.LeavesShared a b → ∃ d₂, drainedStep c env d₁ b = some d₂ ∧ d₂.ended = e.ended)

/-- The cleanup of a frozen or one-word object may move between strands: the
six local statements above. -/
def CleanupTransfers : Prop :=
  CleanupExpands ∧ CleanupFinishes ∧ CleanupProjects ∧ DrainedStepsRespect ∧ DrainedStepsExchange ∧
    DrainedStepsPass

/-- `CleanupTransfers` gives the hypotheses of the rearrangement
(`Confluence.Exchanges`) for drained steps. -/
theorem drainedExchanges_of (h : CleanupTransfers) [Code C P] (c : C) (env : Env)
    (hp : CleanupPremises c env) :
    Confluence.Exchanges (drainedStep c env) Machine.AlikeButCleanup (Drained c env) DrainedLabel.MayExchange := {
  refl := Machine.AlikeButCleanup.refl
  trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  bisim := fun d e d' l g g' he hs => by
    obtain ⟨e', step, _, alike⟩ := h.2.2.2.1 C P c env d e d' l hp g g' he hs
    exact ⟨e', step, alike⟩
  goodStep := fun d d' l ⟨distinct, m, hr, he⟩ hs => by
    obtain ⟨distinct', m₁, m₂, hc, _, hs', _, he'⟩ := h.1 C P c env m d d' l hp hr distinct he hs
    exact ⟨distinct', m₂, (reaches_append hr hc.reaches).tail hs', he'⟩
  exchange := fun d d₁ d₂ a b g hx h₁ h₂ => h.2.2.2.2.1 C P c env d d₁ d₂ a b hp g hx h₁ h₂ }

end Kernel
