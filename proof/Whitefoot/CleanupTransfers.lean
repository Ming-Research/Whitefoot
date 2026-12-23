import Whitefoot.ConcurrencyLemmas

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
steps and drained steps answer each other and that two drained steps exchange
where two steps do or where only the ends of an object's handles relate them.
`drainedExchanges_of` gives from it the hypotheses of
`Confluence.Exchanges` (`Rearrange.lean`), so that a path of drained steps is
rearranged as a path of steps is.

A drained machine need not be one the machine reaches: where one release ends
the last handles of a shared and then of a frozen object, the strand cleans up
the shared one first, and draining cleans up the frozen one alone.
-/

namespace Kernel

variable {C P : Type}

/-! ## Draining -/

/-- Whether `o` is a frozen or one-word object. -/
def Machine.unshared (m : Machine P) (o : ObjId) : Bool := (m.obj? o).any (·.kind != .shared)

/-- Whether a step a strand owes is part of the cleanup of a frozen or
one-word object: its end of life, or the release of its root after it. -/
def Machine.cleanupEntry (m : Machine P) : Pending → Bool
  | .endOfLife o _ => m.unshared o
  | .release p _ => (m.cleanupObject? p).any m.unshared
  | .drop _ => false

/-- The machine after the first owed cleanup of a frozen or one-word object
in the queue of the first strand that owes one, taken where it stands in the
queue: what it brings stands in its place. `none` where no strand owes one or
that one is not defined. -/
def Machine.cleanOne (m : Machine P) : Option (Machine P) :=
  match m.strands.find? fun st => st.pending.any m.cleanupEntry with
  | none => none
  | some st =>
    let before := st.pending.takeWhile fun p => !m.cleanupEntry p
    match st.pending.drop before.length with
    | [] => none
    | p :: after =>
      match pendingStep m { st with pending := after } p with
      | .next m' _ =>
        (m'.strand? st.id).map fun st' => m'.setStrand { st' with pending := before ++ st'.pending }
      | _ => none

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
objects. -/
def Machine.ownEvents (m : Machine P) (s : StrandId) : List Event :=
  (m.splitCleanup none (strandEvents m.trace s)).1

/-- The kinds of the events of the cleanup of frozen and one-word objects, of
every strand. -/
def Machine.cleanupEvents (m : Machine P) : List EvKind :=
  ((m.trace.toList.map (·.strand)).eraseDups).flatMap fun s =>
    (m.splitCleanup none (strandEvents m.trace s)).2

/-- A strand's record without its count of steps. -/
def Strand.untimed (st : Strand P) : Strand P := { st with steps := 0 }

/-- Two machines hold the same state (`Machine.Alike`) but for the cleanup of
frozen and one-word objects: which strand's step, of which origin, made each
of its events, where they stand among a strand's events, and how many steps
each strand took. The events themselves are the same. -/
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

/-- Two drained steps that may be taken in the other order. As
`StepLabel.Independent`, but steps that use one object may be so related
where one of any two of their events that use it only adds or ends a handle
(`EvKind.useApart`) and neither step ended the last handle of a shared
one. -/
def DrainedLabel.MayExchange (x y : DrainedLabel) : Prop :=
  x.source.concerns ≠ y.source.concerns ∧
  (∀ e ∈ x.events.map Event.key, ∀ e' ∈ y.events.map Event.key, ∀ (a b : Access),
    e.kind = .access a → e'.kind = .access b → a.overlaps b = true → a.writes = false ∧ b.writes = false) ∧
  (∀ e ∈ x.events.map Event.key,
    e.kind ≠ .start y.source.concerns ∧ e.kind ≠ .join y.source.concerns ∧ e.ending = false) ∧
  (∀ e ∈ y.events.map Event.key,
    e.kind ≠ .start x.source.concerns ∧ e.kind ≠ .join x.source.concerns ∧ e.ending = false) ∧
  (∀ e ∈ x.events.map Event.key, ∀ e' ∈ y.events.map Event.key, ∀ (o : ObjId) (b b' : Bool),
    e.kind.objectUse = some (o, b) → e'.kind.objectUse = some (o, b') →
    e.kind.useApart e'.kind = true ∧ o ∉ x.lastShared ∧ o ∉ y.lastShared) ∧
  (x.testsGuard = true → ∀ e ∈ y.events.map Event.key, ∀ a, e.kind = .access a → a.claim = false) ∧
  (y.testsGuard = true → ∀ e ∈ x.events.map Event.key, ∀ a, e.kind = .access a → a.claim = false)

open Classical in
/-- A step under the environment with every order open, of the label's
source, that does not end the execution and whose label is alike the one
given; then a drain. -/
noncomputable def drainedStep [Code C P] (c : C) (env : Env) (d : Machine P) (l : DrainedLabel) :
    Option (Machine P) :=
  match stepAt c env.unordered d l.source with
  | some d' => if d'.ended = none ∧ (drainedLabelOf d d' l.source).Alike l then some d'.drain else none
  | none => none

theorem drainedStep_some [Code C P] {c : C} {env : Env} {d n : Machine P} {l : DrainedLabel} :
    drainedStep c env d l = some n ↔
      ∃ d', stepAt c env.unordered d l.source = some d' ∧ d'.ended = none ∧
        (drainedLabelOf d d' l.source).Alike l ∧ d'.drain = n := by
  cases h : stepAt c env.unordered d l.source with
  | none => simp [drainedStep, h]
  | some d' =>
    simp only [drainedStep, h]
    split
    · rename_i q
      constructor
      · intro e
        cases e
        exact ⟨d', rfl, q.1, q.2, rfl⟩
      · rintro ⟨x, e, _, _, hn⟩
        cases e
        rw [hn]
    · rename_i q
      constructor
      · intro e
        cases e
      · rintro ⟨x, e, he, hl, _⟩
        cases e
        exact absurd ⟨he, hl⟩ q

/-! ## The local statements -/

/-- Whether strand `s`'s next step at `m` is part of the cleanup of a frozen
or one-word object. -/
def Machine.cleansNext (m : Machine P) (s : StrandId) : Bool :=
  match m.strand? s with
  | some st => st.pending.head?.any m.cleanupEntry
  | none => false

/-- `cleansNext` of a source: the host's steps clean up nothing. -/
def Machine.sourceCleans (m : Machine P) : StepSource → Bool
  | .strand s => m.cleansNext s
  | _ => false

/-- What the statements below take of the code under one choice of sites, each
of every machine an execution in any order of effects reaches: no race; each
live object's handles counted and each step's places sourced, as
`StepsFaithful` has them, so that a strand that takes a further handle of an
object holds one; no shared handle in a frozen or one-word object; and that a
cleanup step a strand owes is defined, which the walk of the object's type
gives, ending exactly the handles its value holds [STOR-3]. -/
structure CleanupPremises [Code C P] (c : C) (env : Env) : Prop where
  raceFree : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → ¬ Race m.trace
  counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m
  sourced : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → RowsStayLocalIn c env.unordered m
  noShared : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → FrozenHoldsNoShared m
  defined : ∀ (m : Machine P) (s : StrandId), Reaches c env.unordered (Machine.start c) m → m.ended = none →
    m.cleansNext s = true → ∃ m', stepAt c env.unordered m (.strand s) = some m'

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

/-- No strand owes a step. -/
def Machine.OwesNothing (m : Machine P) : Prop := ∀ st ∈ m.strands, st.pending = []

/-- A machine equivalent to the drained form of one that has not ended and
that an execution with every order open reaches. -/
def Drained [Code C P] (c : C) (env : Env) (d : Machine P) : Prop :=
  ∃ m, Reaches c env.unordered (Machine.start c) m ∧ m.ended = none ∧ Machine.AlikeButCleanup m.drain d

/-- *Expansion.* A drained step from the drained form of a machine is
answered by steps of the machine: the cleanup at the head of the stepping
strand's queue, which shows nothing, and then the step itself. -/
def CleanupExpands : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m d d' : Machine P) (l : DrainedLabel),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m → m.ended = none →
    Machine.AlikeButCleanup m.drain d → drainedStep c env d l = some d' →
    ∃ m₁ m₂, CleanupReaches c env (· = l.source.concerns) m m₁ ∧ m.QuietTo m₁ ∧
      stepAt c env.unordered m₁ l.source = some m₂ ∧ m₂.ended = none ∧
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
was. Any other step gives, drained, what the drained step gives from the
drained form; one that ends the execution is taken from the drained form too,
with the same end and events. -/
def CleanupProjects : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m → m.ended = none →
    stepAt c env.unordered m s = some m' →
    (m.sourceCleans s = true → Machine.AlikeButCleanup m.drain m'.drain) ∧
    (m.sourceCleans s = false → m'.ended = none →
      ∃ d', drainedStep c env m.drain (drainedLabelOf m m' s) = some d' ∧ Machine.AlikeButCleanup m'.drain d') ∧
    (m'.ended ≠ none →
      ∃ d', stepAt c env.unordered m.drain s = some d' ∧ d'.ended = m'.ended ∧
        EventsAlike (stepEvents m.drain d') (stepEvents m m'))

/-- *Equivalence.* Drained steps respect `Machine.AlikeButCleanup`. -/
def DrainedStepsRespect : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (d e d' : Machine P) (l : DrainedLabel),
    CleanupPremises c env → Drained c env d → Drained c env e → Machine.AlikeButCleanup d e →
    drainedStep c env d l = some d' →
    ∃ e', drainedStep c env e l = some e' ∧ Machine.AlikeButCleanup d' e'

/-- *Exchange.* Two adjacent drained steps whose labels allow it are taken in
the other order, to an equivalent machine. -/
def DrainedStepsExchange : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (d d₁ d₂ : Machine P) (a b : DrainedLabel),
    CleanupPremises c env → Drained c env d → a.MayExchange b →
    drainedStep c env d a = some d₁ → drainedStep c env d₁ b = some d₂ →
    ∃ d₁' d₂', drainedStep c env d b = some d₁' ∧ drainedStep c env d₁' a = some d₂' ∧
      Machine.AlikeButCleanup d₂ d₂'

/-- The cleanup of a frozen or one-word object may move between strands: the
five local statements above. -/
def CleanupTransfers : Prop :=
  CleanupExpands ∧ CleanupFinishes ∧ CleanupProjects ∧ DrainedStepsRespect ∧ DrainedStepsExchange

/-- `CleanupTransfers` gives the hypotheses of the rearrangement
(`Confluence.Exchanges`) for drained steps. -/
theorem drainedExchanges_of (h : CleanupTransfers) [Code C P] (c : C) (env : Env)
    (hp : CleanupPremises c env) :
    Confluence.Exchanges (drainedStep c env) Machine.AlikeButCleanup (Drained c env) DrainedLabel.MayExchange := {
  refl := Machine.AlikeButCleanup.refl
  trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  bisim := fun d e d' l g g' he hs => h.2.2.2.1 C P c env d e d' l hp g g' he hs
  goodStep := fun d d' l ⟨m, hr, hend, he⟩ hs => by
    obtain ⟨m₁, m₂, hc, _, hs', hend', _, he'⟩ := h.1 C P c env m d d' l hp hr hend he hs
    exact ⟨m₂, (reaches_append hr hc.reaches).tail hs', hend', he'⟩
  exchange := fun d d₁ d₂ a b g hx h₁ h₂ => h.2.2.2.2 C P c env d d₁ d₂ a b hp g hx h₁ h₂ }

end Kernel
