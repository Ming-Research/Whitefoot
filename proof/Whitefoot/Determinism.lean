import Whitefoot.Statements
import Whitefoot.Confluence

/-!
# What `InputsDetermineContexts` rests on

The determinism statement of part L1 follows from local properties of the
machine's steps by the argument of `Confluence.lean`, which knows nothing of
the machine. This file instantiates that argument: a state is a machine; a
label is a source, a strand or one of the host's steps (`StepSource`); a step is
a step of that source that the inputs allow, that leaves the execution not
ended and after which the orders of the inputs still cover the machine
(`innerStep`); a step that ends the execution is one that ends it within the
orders (`endStep`); the events of a label are a strand's own
(`sourceEvents`), the host's steps being compared through the external
history; two machines are equivalent when
they hold the same state whatever the order of their lists (`Machine.Same`);
and a machine is good when an execution with every order open reaches it from
the start of code no execution of which has a stuck strand or a race
(`Good`).

Each local property is a closed `Prop` that `theorems.txt` lists, and
`inputsDetermineContexts_of` proves that they give `InputsDetermineContexts`.
They name the machine only through `stepAt`, `Reaches`, `Machine.Same`,
`Good`, `strandEvents` and the two steps defined from `stepAt`, so a change
of the step function reaches this file only through those. The proof here
also reduces an execution that meets no exhaustion to one under a trusted
base that reports none (`reaches_noExhaustion`), which unfolds `stepStrand`
and `stepAt`.

The file also states `StepsAppendToTheTrace`, a fact of the model's trace
that `inputsDetermineContexts_of` does not rest on: the first concurrent
case's schedules read it (`FirstCaseSchedules.lean`).
-/

namespace Kernel

variable {C P : Type}

/-! ## The steps, the equivalence and the good machines -/

/-- The environment with a trusted base that reports no exhaustion; the
inputs and the choices at overlap sites stay. -/
def Env.noExhaustion (env : Env) : Env := { env with exhaust := Exhaust.never }

open Classical in
/-- A step of source `s` that the inputs allow, after which the execution has
not ended and the orders of the inputs still cover the machine. -/
noncomputable def innerStep [Code C P] (c : C) (env : Env) (m : Machine P) (s : StepSource) :
    Option (Machine P) :=
  match stepAt c env m s with
  | some n => if n.ended = none ∧ OrdersCover env n then some n else none
  | none => none

open Classical in
/-- A step of source `s` that the inputs allow, that ends the execution, and
after which the orders of the inputs still cover the machine. -/
noncomputable def endStep [Code C P] (c : C) (env : Env) (m : Machine P) (s : StepSource) :
    Option (Machine P) :=
  match stepAt c env m s with
  | some n => if n.ended ≠ none ∧ OrdersCover env n then some n else none
  | none => none

/-- Two machines hold the same state: the same roots with the same values, the
same activations, binding ends, objects and strands, the same counts of each origin and the
same members of overlap sites, whatever the order of their lists; the same
counts of ordered effects and the same end; and the same external history and
the same events of each strand. No step reads the order of those lists, and
none reads the trace to end an activation. -/
structure Machine.Same (m n : Machine P) : Prop where
  roots : ∀ x, x ∈ m.store.roots ↔ x ∈ n.store.roots
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  bindingEnds : ∀ r, r ∈ m.endedBindings ↔ r ∈ n.endedBindings
  objects : ∀ x, x ∈ m.objects ↔ x ∈ n.objects
  strands : ∀ st, st ∈ m.strands ↔ st ∈ n.strands
  origins : ∀ x, x ∈ m.origins ↔ x ∈ n.origins
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  external : history m.trace = history n.trace
  events : ∀ s, strandEvents m.trace s = strandEvents n.trace s

/-- The events of a source's own steps that the argument compares: a
strand's (`strandEvents`). The host's steps make only events whose source is
the host (`Event.byHost`): a production or a termination, which the external
history holds, so they are compared through `observable`; and the writes a
production makes through the call's arguments, whose values its event holds
and whose places the call fixes. -/
def sourceEvents (t : Array Event) : StepSource → List Event
  | .strand s => strandEvents t s
  | _ => []

/-- Whether a source has completed: a strand that has; the host never does. -/
def SourceCompleted (m : Machine P) : StepSource → Prop
  | .strand s => CompletedIn m s
  | _ => False

/-- A machine that an execution of the code with every order of the inputs
open reaches from the start, of code no execution of which has a stuck strand
or a race. -/
structure Good [Code C P] (c : C) (env : Env) (m : Machine P) : Prop where
  safe : SafeRuns c env
  reached : Reaches c env.unordered (Machine.start c) m

/-! ## The statements the proof rests on -/

/-- Every machine an execution reaches is well formed: no two strands share
an identity, no two entries of the store a root, and no two entries of the
counts an origin; each strand but the root context is one that an origin
started, a context's origin being its own strand and an overlap site's
member's its own, whether or not the site's permission is taken
(`Frame.origin`); each object is one that its identity's origin created, and
each activation that exists one that its identity's origin began; and an end
of life is owed only for an object that has no handle left and whose life
has not ended. That no two objects share an identity is `CreationFresh`. -/
def ReachableWellFormed : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m →
      (m.strands.map (·.id)).Nodup ∧ (m.store.roots.map (·.1)).Nodup ∧
      (m.origins.map (·.1)).Nodup ∧
      (∀ st ∈ m.strands, st.id = [] ∨
        ∃ o k, st.id = o ++ [k] ∧ k < (m.counts o).started) ∧
      (∀ (o : ObjId) (ob : Obj), (o, ob) ∈ m.objects → o.2 < (m.counts o.1).creations) ∧
      (∀ a ∈ m.store.acts, a.2 < (m.counts a.1).acts) ∧
      (∀ st ∈ m.strands, ∀ (o : ObjId) (r : Option Place), Pending.endOfLife o r ∈ st.pending →
        ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = true)

/-- Steps respect `Machine.Same`: a step of a source from a good machine is a
step of the same source from every good machine that holds the same state,
and the two machines after it hold the same state. -/
def SameRespectsSteps : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' n : Machine P) (a : StepSource),
    Good c env m → Good c env m' → Machine.Same m m' → stepAt c env m a = some n →
      ∃ n', stepAt c env m' a = some n' ∧ Machine.Same n n'

/-- A step adds events of its own strand only: a strand's step makes its
strand's events grow, every other strand's staying as they were, and a step
of the host changes no strand's. -/
def EventsStayWithTheirStrand : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n : Machine P) (a : StepSource) (b : StrandId),
    stepAt c env m a = some n →
      strandEvents m.trace b <+: strandEvents n.trace b ∧
        (StepSource.strand b ≠ a → strandEvents n.trace b = strandEvents m.trace b)

/-- Each step of an execution only appends events to the end of the trace:
the trace before the step is a prefix of the trace after it. -/
def StepsAppendToTheTrace : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n : Machine P) (s : StrandId),
    Reaches c env (Machine.start c) m → stepBy c env m s = some n →
      m.trace.toList <+: n.trace.toList

/-- A strand that has completed stays completed after every step, and a step
that ends the execution completes no strand. -/
def CompletedStays : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n : Machine P) (a : StepSource) (b : StrandId),
    stepAt c env m a = some n →
      (CompletedIn m b → CompletedIn n b) ∧
        (n.ended ≠ none → CompletedIn n b → CompletedIn m b)

/-- Two steps from a good machine that each end the execution within the
orders are steps of one source: each takes the same place of the order of
host effects, a place the host's termination takes from `termination` and no
strand's host effect then takes. -/
def OneEndInTurn : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m na nb : Machine P) (a b : StepSource),
    Good c env m → endStep c env m a = some na → endStep c env m b = some nb → a = b

/-- Where the orders cover the machine after a step from a good machine, they
cover it before: a step only adds to the counts of ordered effects. -/
def OrdersStayCovered : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n : Machine P) (s : StepSource),
    Good c env m → stepAt c env m s = some n → OrdersCover env n → OrdersCover env m

/-- A step the inputs allow is allowed, to the same machine, with every order
of the inputs left open. -/
def OpenOrdersAllowEveryStep : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n : Machine P) (s : StepSource),
    stepAt c env m s = some n → stepAt c env.unordered m s = some n

/-- Under a trusted base that reports no exhaustion, two steps of different
sources from a good machine, each allowed by the inputs, leaving the execution
not ended and within the orders, can be taken in either order, to machines
that hold the same state. -/
def StepsCommute : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m ma mb : Machine P) (a b : StepSource),
    env.exhaust = Exhaust.never → Good c env m → a ≠ b →
    innerStep c env m a = some ma → innerStep c env m b = some mb →
      ∃ mab mba, innerStep c env ma b = some mab ∧ innerStep c env mb a = some mba ∧
        Machine.Same mab mba

/-- Under a trusted base that reports no exhaustion, a step from a good
machine that ends the execution within the orders is, after a step of another
source that does not, still such a step, with the same observable behavior
and the same events of its source. -/
def EndIsKept : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n mb : Machine P) (a b : StepSource),
    env.exhaust = Exhaust.never → Good c env m → a ≠ b →
    endStep c env m a = some n → innerStep c env m b = some mb →
      ∃ n', endStep c env mb a = some n' ∧ observable n' = observable n ∧
        sourceEvents n'.trace a = sourceEvents n.trace a

/-! ## Facts of the definitions -/

theorem innerStep_some [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StepSource} :
    innerStep c env m s = some n ↔
      stepAt c env m s = some n ∧ n.ended = none ∧ OrdersCover env n := by
  cases h : stepAt c env m s with
  | none => simp [innerStep, h]
  | some n' =>
    simp only [innerStep, h]
    split
    · rename_i q
      constructor
      · intro e
        cases e
        exact ⟨rfl, q⟩
      · rintro ⟨e, _⟩
        cases e
        rfl
    · rename_i q
      constructor
      · intro e
        cases e
      · rintro ⟨e, q'⟩
        cases e
        exact absurd q' q

theorem endStep_some [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StepSource} :
    endStep c env m s = some n ↔
      stepAt c env m s = some n ∧ n.ended ≠ none ∧ OrdersCover env n := by
  cases h : stepAt c env m s with
  | none => simp [endStep, h]
  | some n' =>
    simp only [endStep, h]
    split
    · rename_i q
      constructor
      · intro e
        cases e
        exact ⟨rfl, q⟩
      · rintro ⟨e, _⟩
        cases e
        rfl
    · rename_i q
      constructor
      · intro e
        cases e
      · rintro ⟨e, q'⟩
        cases e
        exact absurd q' q

theorem innerStep_none_of [Code C P] {c : C} {env : Env} {m : Machine P} {s : StepSource}
    (h : stepAt c env m s = none) : innerStep c env m s = none := by
  simp [innerStep, h]

theorem endStep_none_of [Code C P] {c : C} {env : Env} {m : Machine P} {s : StepSource}
    (h : stepAt c env m s = none) : endStep c env m s = none := by
  simp [endStep, h]

theorem innerStep_of_endStep [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StepSource}
    (h : endStep c env m s = some n) : innerStep c env m s = none := by
  obtain ⟨hb, hend, _⟩ := endStep_some.mp h
  cases hi : innerStep c env m s with
  | none => rfl
  | some n' =>
    obtain ⟨hb', hend', _⟩ := innerStep_some.mp hi
    have e : n = n' := Option.some.inj (hb.symm.trans hb')
    subst e
    exact absurd hend' hend

theorem Machine.Same.refl (m : Machine P) : Machine.Same m m :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Machine.Same.symm {m n : Machine P} (h : Machine.Same m n) : Machine.Same n m :=
  ⟨fun x => (h.roots x).symm, fun a => (h.acts a).symm, fun x => (h.bindingEnds x).symm,
    fun x => (h.objects x).symm,
    fun st => (h.strands st).symm, fun x => (h.origins x).symm, fun x => (h.members x).symm,
    h.record.symm, h.ended.symm, h.shared.symm,
    h.hostDone.symm, h.ends.symm, h.external.symm, fun s => (h.events s).symm⟩

theorem Machine.Same.trans {m n k : Machine P} (h₁ : Machine.Same m n)
    (h₂ : Machine.Same n k) : Machine.Same m k :=
  ⟨fun x => (h₁.roots x).trans (h₂.roots x), fun a => (h₁.acts a).trans (h₂.acts a),
    fun x => (h₁.bindingEnds x).trans (h₂.bindingEnds x),
    fun x => (h₁.objects x).trans (h₂.objects x),
    fun st => (h₁.strands st).trans (h₂.strands st),
    fun x => (h₁.origins x).trans (h₂.origins x), fun x => (h₁.members x).trans (h₂.members x),
    h₁.record.trans h₂.record, h₁.ended.trans h₂.ended, h₁.shared.trans h₂.shared,
    h₁.hostDone.trans h₂.hostDone, h₁.ends.trans h₂.ends, h₁.external.trans h₂.external,
    fun s => (h₁.events s).trans (h₂.events s)⟩

theorem Machine.Same.sourceEvents_eq {m n : Machine P} (h : Machine.Same m n) :
    ∀ a, sourceEvents m.trace a = sourceEvents n.trace a
  | .strand s => h.events s
  | .host _ => rfl
  | .terminate => rfl

theorem Machine.Same.observable_eq {m n : Machine P} (h : Machine.Same m n) :
    observable m = observable n := by
  unfold observable
  rw [h.external, h.ended]

theorem Machine.Same.cover {env : Env} {m n : Machine P} (h : Machine.Same m n)
    (hc : OrdersCover env m) : OrdersCover env n := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, fun o ob hm => h4 o ob ((h.objects (o, ob)).mpr hm)⟩
  · rw [← h.shared]; exact h1
  · rw [← h.hostDone]; exact h2
  · rw [← h.ends]; exact h3

theorem Reaches.tail [Code C P] {c : C} {env : Env} {m m' m'' : Machine P} {s : StepSource}
    (r : Reaches c env m m') : stepAt c env m' s = some m'' → Reaches c env m m'' := by
  induction r with
  | refl m => intro h; exact Reaches.step m m'' m'' s h (Reaches.refl m'')
  | step m m₁ m₂ t h₁ _ ih => intro h; exact Reaches.step m m₁ m'' t h₁ (ih h)

theorem good_step (hOpen : OpenOrdersAllowEveryStep) [Code C P] {c : C} {env : Env}
    {m n : Machine P} {s : StepSource} (g : Good c env m) (h : stepAt c env m s = some n) :
    Good c env n :=
  ⟨g.safe, g.reached.tail (hOpen C P c env m n s h)⟩

/-! ## The facts of the step function the proof unfolds -/

/-- A strand a machine finds by its id has that id. -/
theorem Machine.strand?_id {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) :
    st.id = s := by
  have hf : m.strands.find? (·.id == s) = some st := h
  simpa using List.find?_some hf

theorem Strand.goto_id (st : Strand P) (pt : P) : (st.goto pt).id = st.id := by
  unfold Strand.goto
  split <;> rfl

theorem Machine.emit_counts (m : Machine P) (y : StrandId) (ks : List EvKind) (o : StrandId) :
    (m.emit y ks).counts o = m.counts o := by
  unfold Machine.emit
  split <;> rfl

/-- Emitting events does not end an execution. -/
theorem Machine.emit_ended (n : Machine P) (x : StrandId) (ks : List EvKind) :
    (n.emit x ks).ended = n.ended := by
  unfold Machine.emit
  split <;> rfl

theorem Machine.setCounts_ended (n : Machine P) (o : StrandId) (k : Counts) :
    (n.setCounts o k).ended = n.ended := rfl

theorem noteClaims_ended : ∀ (accs : List Access) (n : Machine P), (n.noteClaims accs).ended = n.ended
  | [], _ => rfl
  | a :: as, n => by
    have ih := noteClaims_ended as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem lifecycleWrite_ended {m m' : Machine P} {s : StrandId} {holding : List ObjId}
    {d : Place} {v : Held} (h : lifecycleWrite m s holding d v = .ok m') : m'.ended = m.ended := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    rw [Machine.emit_ended]
  · cases h

theorem create_ended {m m' : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId}
    {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {d : Place}
    (h : create m s holding o kind walk value d = .ok m') : m'.ended = m.ended := by
  simp only [create] at h
  rw [lifecycleWrite_ended h, Machine.emit_ended]

theorem Strand.reach_redirect (st : Strand P) : st.reach.redirect = st.redirect := by
  unfold Strand.reach
  split <;> rfl

theorem places_of_accesses {evs : List RowEvent} {a : Access} (h : a ∈ RowEvent.accesses evs) :
    a.place ∈ RowEvent.places evs := by
  unfold RowEvent.accesses at h
  obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp h
  unfold RowEvent.places
  apply List.mem_flatMap.mpr
  refine ⟨e, he, ?_⟩
  cases e with
  | access a' v =>
    simp only [Option.some.injEq] at hea
    subst hea
    simp
  | refBind _ _ _ => simp at hea

/-- What a root of a store holds is an entry of its list of roots. -/
theorem mem_roots_of_root? {s : Store} {r : Root} {v : Held} (h : s.root? r = some v) :
    (r, v) ∈ s.roots := by
  unfold Store.root? at h
  cases hf : s.roots.find? (·.1 == r) with
  | none =>
    rw [hf] at h
    cases h
  | some p =>
    rw [hf] at h
    have e : p.1 = r := by simpa using List.find?_some hf
    have ev : p.2 = v := by simpa using h
    rw [← e, ← ev]
    exact List.mem_of_find?_eq_some hf

theorem lifecycleWrite_counts {m n : Machine P} {y : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) (o : StrandId) : n.counts o = m.counts o := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    exact Machine.emit_counts _ _ _ _
  · cases ok

/-- A step of a strand is one of a strand that is there and has not
completed, of a machine whose execution has not ended and has met no
exhaustion. -/
theorem stepStrand_next_shape [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    {e : List Effect} (h : stepStrand c env m s = .next n e) :
    m.ended = none ∧ (∃ st, m.strand? s = some st ∧ st.completed = false) ∧
      m.exhausted env = false := by
  cases hend : m.ended with
  | some v => simp [stepStrand, hend] at h
  | none =>
    cases hs : m.strand? s with
    | none => simp [stepStrand, hend, hs] at h
    | some st =>
      cases hc : st.completed with
      | true => simp [stepStrand, hend, hs, hc] at h
      | false =>
        cases hx : m.exhausted env with
        | true => simp [stepStrand, hend, hs, hc, hx] at h
        | false => exact ⟨rfl, ⟨st, rfl, hc⟩, rfl⟩

theorem stepBy_next [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    (h : stepBy c env m s = some n) : ∃ n' e, stepStrand c env m s = .next n' e := by
  unfold stepBy at h
  cases hs : stepStrand c env m s with
  | next n' e => exact ⟨n', e, rfl⟩
  | stop x => simp [hs] at h
  | completed => simp [hs] at h
  | absent => simp [hs] at h

/-- Where the execution has met no exhaustion, the trusted base's exhaustion
changes no step. -/
theorem stepStrand_noExhaustion [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (hx : m.exhausted env = false) :
    stepStrand c env.noExhaustion m s = stepStrand c env m s := by
  have hx' : m.exhausted env.noExhaustion = false := by
    simp [Machine.exhausted, Env.noExhaustion, Exhaust.never]
  unfold stepStrand
  (rw [hx, hx']) <;> rfl

theorem stepBy_noExhaustion [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (hx : m.exhausted env = false) :
    stepBy c env.noExhaustion m s = stepBy c env m s := by
  unfold stepBy
  (rw [stepStrand_noExhaustion c env m s hx]) <;> rfl

/-- Where the execution has met no exhaustion, the trusted base's exhaustion
changes no step of a strand or of the host. -/
theorem stepAt_noExhaustion [Code C P] (c : C) (env : Env) (m : Machine P) (a : StepSource)
    (hx : m.exhausted env = false) :
    stepAt c env.noExhaustion m a = stepAt c env m a := by
  have hx' : m.exhausted env.noExhaustion = false := by
    simp [Machine.exhausted, Env.noExhaustion, Exhaust.never]
  have hm : m.hostMay env.noExhaustion = m.hostMay env := by
    simp only [Machine.hostMay, hx, hx']
  cases a with
  | strand s => exact stepBy_noExhaustion c env m s hx
  | host s =>
    show (if m.hostMay env.noExhaustion = true then produceStep env.noExhaustion m s else none) =
      (if m.hostMay env = true then produceStep env m s else none)
    rw [hm]
    rfl
  | terminate =>
    show (if m.hostMay env.noExhaustion = true then terminateStep env.noExhaustion m else none) =
      (if m.hostMay env = true then terminateStep env m else none)
    rw [hm]
    rfl

/-- A step of a strand or of the host is one of a machine that has met no
exhaustion. -/
theorem stepAt_unexhausted [Code C P] {c : C} {env : Env} {m n : Machine P} {a : StepSource}
    (h : stepAt c env m a = some n) : m.exhausted env = false := by
  cases a with
  | strand s =>
    have h' : stepBy c env m s = some n := h
    obtain ⟨_, _, hs⟩ := stepBy_next h'
    exact (stepStrand_next_shape hs).2.2
  | host s =>
    cases hx : m.exhausted env with
    | false => rfl
    | true => simp [stepAt, Machine.hostMay, hx] at h
  | terminate =>
    cases hx : m.exhausted env with
    | false => rfl
    | true => simp [stepAt, Machine.hostMay, hx] at h

theorem stepAt_noExhaustion_of [Code C P] {c : C} {env : Env} {m n : Machine P} {a : StepSource}
    (h : stepAt c env m a = some n) : stepAt c env.noExhaustion m a = some n := by
  rw [stepAt_noExhaustion c env m a (stepAt_unexhausted h)]
  exact h

/-- An execution takes the same steps under a trusted base that reports no
exhaustion: each step it took was of a machine that had met none. -/
theorem reaches_noExhaustion [Code C P] {c : C} {env : Env} {m m' : Machine P}
    (r : Reaches c env m m') : Reaches c env.noExhaustion m m' := by
  induction r with
  | refl m => exact Reaches.refl m
  | step m m₁ m₂ s h _ ih => exact Reaches.step m m₁ m₂ s (stepAt_noExhaustion_of h) ih

/-- A machine at which neither a strand nor the host takes a step and that
meets no exhaustion takes no step under a trusted base that reports none. -/
theorem final_noExhaustion [Code C P] {c : C} {env : Env} {m : Machine P}
    (f : Final c env m) (x : ¬ MeetsExhaustion env m) (a : StepSource) :
    stepAt c env.noExhaustion m a = none := by
  cases hend : m.ended with
  | some v => exact endedTakesNoStep C P c env.noExhaustion m a (by simp [hend])
  | none =>
    cases hx : m.exhausted env with
    | false =>
      rw [stepAt_noExhaustion c env m a hx]
      exact f a
    | true => exact (x ⟨hend, hx⟩).elim

theorem stepBy_completed [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (h : CompletedIn m s) : stepBy c env m s = none := by
  obtain ⟨st, hs, hc⟩ := h
  cases hend : m.ended with
  | some v => simp [stepBy, stepStrand, hend]
  | none => simp [stepBy, stepStrand, hend, hs, hc]

/-- A source that has completed takes no step. -/
theorem stepAt_completed [Code C P] (c : C) (env : Env) (m : Machine P) (a : StepSource)
    (h : SourceCompleted m a) : stepAt c env m a = none := by
  cases a with
  | strand s => exact stepBy_completed c env m s h
  | host _ => exact False.elim h
  | terminate => exact False.elim h

/-- A step adds events to its own source only. -/
theorem sourceEvents_step (hEvents : EventsStayWithTheirStrand) [Code C P] {c : C} {env : Env}
    {m n : Machine P} {a : StepSource} (h : stepAt c env m a = some n) :
    ∀ b, Confluence.Pre (sourceEvents m.trace b) (sourceEvents n.trace b) ∧
      (b ≠ a → sourceEvents n.trace b = sourceEvents m.trace b)
  | .strand t => hEvents C P c env m n a t h
  | .host _ => ⟨Confluence.Pre.refl _, fun _ => rfl⟩
  | .terminate => ⟨Confluence.Pre.refl _, fun _ => rfl⟩

/-- A source that has completed stays completed after every step, and a step
that ends the execution completes none. -/
theorem sourceCompleted_step (hCompleted : CompletedStays) [Code C P] {c : C} {env : Env}
    {m n : Machine P} {a : StepSource} (h : stepAt c env m a = some n) :
    ∀ b, (SourceCompleted m b → SourceCompleted n b) ∧
      (n.ended ≠ none → SourceCompleted n b → SourceCompleted m b)
  | .strand t => hCompleted C P c env m n a t h
  | .host _ => ⟨fun hc => False.elim hc, fun _ hc => False.elim hc⟩
  | .terminate => ⟨fun hc => False.elim hc, fun _ hc => False.elim hc⟩

/-! ## An execution as a path of steps and its finish -/

theorem reaches_from_ended [Code C P] {c : C} {env : Env} {m m' : Machine P}
    (r : Reaches c env m m') : m.ended.isSome = true → m' = m := by
  cases r with
  | refl => intro _; rfl
  | step _ m₁ _ s h _ =>
    intro he
    rw [endedTakesNoStep C P c env _ s he] at h
    cases h

theorem covered_along (hCovered : OrdersStayCovered) (hOpen : OpenOrdersAllowEveryStep)
    [Code C P] {c : C} {env : Env} {m m' : Machine P} (r : Reaches c env m m') :
    Good c env m → OrdersCover env m' → OrdersCover env m := by
  induction r with
  | refl m => intro _ hc; exact hc
  | step m m₁ m₂ s h _ ih =>
    intro g hc
    exact hCovered C P c env m m₁ s g h (ih (good_step hOpen g h) hc)

/-- An execution from a good machine to a machine the orders cover is a path
of steps that leave it not ended, and then either nothing or one step that
ends it. -/
theorem reaches_path (hCovered : OrdersStayCovered) (hOpen : OpenOrdersAllowEveryStep)
    [Code C P] {c : C} {env : Env} {m m' : Machine P} (r : Reaches c env m m') :
    Good c env m → OrdersCover env m' →
      ∃ w p, Confluence.Path (innerStep c env) m w p ∧
        (p = m' ∨ ∃ a, endStep c env p a = some m') := by
  induction r with
  | refl m => intro _ _; exact ⟨[], m, Confluence.Path.nil m, Or.inl rfl⟩
  | step m m₁ m₂ s h r ih =>
    intro g hc
    have g₁ : Good c env m₁ := good_step hOpen g h
    have hc₁ : OrdersCover env m₁ := covered_along hCovered hOpen r g₁ hc
    cases he : m₁.ended with
    | none =>
      obtain ⟨w, p, hp, hfin⟩ := ih g₁ hc
      exact ⟨s :: w, p, Confluence.Path.cons m m₁ p s w (innerStep_some.mpr ⟨h, he, hc₁⟩) hp,
        hfin⟩
    | some v =>
      have e : m₂ = m₁ := reaches_from_ended r (by simp [he])
      subst e
      exact ⟨[], m, Confluence.Path.nil m,
        Or.inr ⟨s, endStep_some.mpr ⟨h, by simp [he], hc₁⟩⟩⟩

theorem finish_of [Code C P] {c : C} {env : Env} {p m : Machine P}
    (h : p = m ∨ ∃ a, endStep c env p a = some m) (f : ∀ a, stepAt c env m a = none) :
    Confluence.Finish (innerStep c env) (endStep c env) p m := by
  unfold Confluence.Finish
  rcases h with e | ⟨a, h⟩
  · subst e
    exact Or.inr ⟨fun a => innerStep_none_of (f a), fun a => endStep_none_of (f a), rfl⟩
  · exact Or.inl ⟨a, h⟩

/-! ## The statement from the local properties -/

theorem commuting (hCommute : StepsCommute) (hSame : SameRespectsSteps)
    (hOpen : OpenOrdersAllowEveryStep) [Code C P] (c : C) (env : Env)
    (hx : env.exhaust = Exhaust.never) :
    Confluence.Commuting (innerStep c env) Machine.Same (Good c env) := {
  refl := Machine.Same.refl
  symm := fun _ _ h => h.symm
  trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  bisim := fun m m' n a g g' e h => by
    obtain ⟨hb, hend, hcov⟩ := innerStep_some.mp h
    obtain ⟨n', hb', e'⟩ := hSame C P c env m m' n a g g' e hb
    refine ⟨n', innerStep_some.mpr ⟨hb', ?_, e'.cover hcov⟩, e'⟩
    rw [← e'.ended]
    exact hend
  goodStep := fun _ _ _ g h => good_step hOpen g (innerStep_some.mp h).1
  diamond := fun m ma mb a b g hab ha hb => hCommute C P c env m ma mb a b hx g hab ha hb }

theorem ending (hKept : EndIsKept) (hSame : SameRespectsSteps)
    (hEvents : EventsStayWithTheirStrand) (hCompleted : CompletedStays)
    (hOneEnd : OneEndInTurn) [Code C P] (c : C) (env : Env)
    (hx : env.exhaust = Exhaust.never) :
    Confluence.Ending (innerStep c env) (endStep c env) Machine.Same (Good c env)
      (fun m a => sourceEvents m.trace a) observable (fun m a => SourceCompleted m a) := {
  exclusive := fun _ _ _ h => innerStep_of_endStep h
  oneEnd := fun m a b na nb g ha hb => hOneEnd C P c env m na nb a b g ha hb
  kept := fun m a b n mb g hab ha hb => hKept C P c env m n mb a b hx g hab ha hb
  haltEqv := fun m m' a n g g' e h => by
    obtain ⟨hb, hend, hcov⟩ := endStep_some.mp h
    obtain ⟨n', hb', e'⟩ := hSame C P c env m m' n a g g' e hb
    refine ⟨n', endStep_some.mpr ⟨hb', ?_, e'.cover hcov⟩, e'.observable_eq.symm,
      (e'.sourceEvents_eq a).symm⟩
    rw [← e'.ended]
    exact hend
  evEqv := fun _ _ a e => e.sourceEvents_eq a
  outEqv := fun _ _ e => e.observable_eq
  evStep := fun _ _ _ b h => sourceEvents_step hEvents (innerStep_some.mp h).1 b
  evHalt := fun _ _ _ b h hb => (sourceEvents_step hEvents (endStep_some.mp h).1 b).2 hb
  compStops := fun m a hc =>
    ⟨innerStep_none_of (stepAt_completed c env m a hc),
      endStep_none_of (stepAt_completed c env m a hc)⟩
  compStep := fun _ _ _ b h hc => (sourceCompleted_step hCompleted (innerStep_some.mp h).1 b).1 hc
  compHalt := fun _ _ _ b h hc =>
    (sourceCompleted_step hCompleted (endStep_some.mp h).1 b).2 (endStep_some.mp h).2.1 hc }

/-- `InputsDetermineContexts` holds where the local properties stated above
do: an execution that meets no exhaustion is one under a trusted base that
reports none, a path of steps that leave it not ended and then its finish,
and `Confluence.executionsAgree` compares two of them. -/
theorem inputsDetermineContexts_of (hCommute : StepsCommute) (hKept : EndIsKept)
    (hSame : SameRespectsSteps) (hEvents : EventsStayWithTheirStrand)
    (hCompleted : CompletedStays) (hOneEnd : OneEndInTurn) (hCovered : OrdersStayCovered)
    (hOpen : OpenOrdersAllowEveryStep) : InputsDetermineContexts := by
  intro C P _ c env m₁ m₂ hsafe r₁ r₂ f₁ f₂ c₁ c₂ x₁ x₂
  have g : Good c env.noExhaustion (Machine.start c) := ⟨hsafe, Reaches.refl _⟩
  obtain ⟨w₁, p₁, h₁, e₁⟩ := reaches_path hCovered hOpen (reaches_noExhaustion r₁) g c₁
  obtain ⟨w₂, p₂, h₂, e₂⟩ := reaches_path hCovered hOpen (reaches_noExhaustion r₂) g c₂
  obtain ⟨hout, hev⟩ := Confluence.executionsAgree
    (commuting hCommute hSame hOpen c env.noExhaustion rfl)
    (ending hKept hSame hEvents hCompleted hOneEnd c env.noExhaustion rfl) g h₁ h₂
    (finish_of e₁ (final_noExhaustion f₁ x₁)) (finish_of e₂ (final_noExhaustion f₂ x₂))
  exact ⟨fun s _ => hev (.strand s), hout⟩

end Kernel
