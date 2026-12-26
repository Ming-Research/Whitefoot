import Whitefoot.Concurrency
import Whitefoot.Confluence

/-!
# What `InputsDetermineContexts` rests on

The determinism statement of part L1 (`InputsDetermineContexts`) is stated
here, with its premise on what the strands of an execution may touch
(`StrandsKeepApart`). It follows from local properties of the
machine's steps by the argument of `Confluence.lean`, which knows nothing of
the machine. This file instantiates that argument: a state is a machine; a
label is a source, a strand or one of the host's steps (`StepSource`); a step is
a step of that source that the inputs allow, that leaves the execution not
ended and after which the orders of the inputs still cover the machine
(`innerStep`); a step that ends the execution is one that ends it within the
orders (`endStep`); the events of a label are a strand's own
(`sourceEvents`), the host's steps being compared through the external
history, and every event up to the order of the roots a scope's end names
(`Event.shape`); two machines are equivalent when
they hold the same state whatever the order of their lists (`Machine.Same`);
and a machine is good when an execution with every order open reaches it from
the start of code no execution of which has a stuck strand or a race
(`Good`).

Each local property is a closed `Prop`, and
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

/-! ## What a strand may touch -/

/-- No guard of the code names a one-word cell. A guard that names one and
tests false goes back to reading it once another strand claimed it, by a step
no input orders, so how often it reads the cell is fixed by no input.
SHARE-2 lets no guard reach one;
`siteCode_guardsNameNoWord` proves it for every `SiteCode`. -/
def GuardsNameNoWord [Code C P] (c : C) : Prop :=
  ∀ (pt : P) (act : ActId) (r : StrandReach) (s s' : Store) (accs : List RowEvent) (o : ObjId) (h : Atomic)
    (next : P),
    execRow r (Code.rowAt c pt act) s [] = .ok s' accs (.atomicBegin o h next) → h.words = []

/-- What keeps the strands of an execution apart where no access tells of
it: a started context is given only values [WAIT-3], a guard names no
one-word cell [SHARE-2], and each step of an execution in any order of the
inputs names only places its frame may name (`RowsStayLocalIn`); and at each
machine such an execution reaches the count of a live object is the number of
handles held (`HandlesCountedIn`), and every handle the store holds names a
live object (`StoredHandlesLive`), so that whether a step ends an object's
last handle is what the handles say. The machine
runs code of which these fail, which no accepted program is. The first two
are theorems of every `SiteCode` (`SourceRowsProof.lean`);
part L4 gives the others, and `StepsCommute` takes them where two strands use
one object. -/
structure StrandsKeepApart [Code C P] (c : C) (env : Env) : Prop where
  values : StartArgsAreValues c
  guards : GuardsNameNoWord c
  places : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → RowsStayLocalIn c env.unordered m
  counted : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → HandlesCountedIn m
  stored : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m → StoredHandlesLive m

/-- The environment in which the host never terminates the execution; the
rest of the inputs and the choices at overlap sites stay. -/
def Env.unterminated (env : Env) : Env := { env with inputs := { env.inputs with termination := none } }

/-! ## The statement -/

-- spec EXEC-7 be201504eebf0fb7
/-- EXEC-7, line 4: of code no execution of which, in any order of its inputs
and with no termination by the host, has a stuck strand or a race
(`SafeRuns`), two executions that receive the
same inputs in the same order, whose orders name every ordered effect each
took, under one trusted base, and neither of which meets resource
exhaustion, have the same observable behavior, and execute every context
alike: each context's steps in one are a prefix of its steps in the other,
and the same where the context completed in both, the roots a scope's end
names in any order (`Event.shape`): their order is the store's, which follows
the order two members of an overlap site write their starter's bindings in,
and no input fixes that. A prefix is all that holds
of a context that an end cuts short: how far it has got when another context
ends the execution is fixed by no input [EXEC-7, line 2; EXEC-8, line 2].

Each premise is needed, as the scripts of `Fixtures/Determinism.lean` show:
a step that is stuck in one interleaving leaves no event, so race freedom of
the two executions compared is not enough; an order of the inputs can keep a
racing step from ever executing, so safety is taken over every order; the
host's termination can keep one from ever executing too, since no strand's
host effect has a turn from then on, so safety is taken of the executions the
host does not terminate; and whether a trusted base reports exhaustion
depends on how far each strand has got, which is no input [SCOPE-3].

The machine also runs code that no source has, and `StrandsKeepApart` excludes
the part of it of which the statement is false (`Fixtures/Determinism.lean`,
section 8, shows a script for the first two). The executions compared may be
ones the host terminates. -/
def InputsDetermineContexts : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m₁ m₂ : Machine P),
    SafeRuns c env.unterminated → StrandsKeepApart c env.unterminated →
    Reaches c env (Machine.start c) m₁ → Reaches c env (Machine.start c) m₂ →
    Final c env m₁ → Final c env m₂ →
    OrdersCover env m₁ → OrdersCover env m₂ →
    ¬ MeetsExhaustion env m₁ → ¬ MeetsExhaustion env m₂ →
    (∀ s, IsContext m₁ s ∨ IsContext m₂ s →
      ((strandEvents m₁.trace s).map Event.shape <+: (strandEvents m₂.trace s).map Event.shape ∨
        (strandEvents m₂.trace s).map Event.shape <+: (strandEvents m₁.trace s).map Event.shape) ∧
      (CompletedIn m₁ s → CompletedIn m₂ s →
        (strandEvents m₁.trace s).map Event.shape = (strandEvents m₂.trace s).map Event.shape)) ∧
    observable m₁ = observable m₂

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

/-- Two machines hold the same state (`Machine.Alike`) and have the same
external history. -/
structure Machine.Same (m n : Machine P) : Prop extends Machine.Alike m n where
  external : history m.trace = history n.trace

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
open reaches from the start, of code no execution of which that the host does
not terminate has a stuck strand or a race. -/
structure Good [Code C P] (c : C) (env : Env) (m : Machine P) : Prop where
  safe : SafeRuns c env.unterminated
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
abbrev Machine.WellFormed {P : Type} (m : Machine P) : Prop :=
  (m.strands.map (·.id)).Nodup ∧ (m.store.roots.map (·.1)).Nodup ∧
  (m.origins.map (·.1)).Nodup ∧
  (∀ st ∈ m.strands, st.id = [] ∨
    ∃ o k, st.id = o ++ [k] ∧ k < (m.counts o).started) ∧
  (∀ (o : ObjId) (ob : Obj), (o, ob) ∈ m.objects → o.2 < (m.counts o.1).creations) ∧
  (∀ a ∈ m.store.acts, a.2 < (m.counts a.1).acts) ∧
  (∀ st ∈ m.strands, ∀ (o : ObjId) (r : Option Place), Pending.endOfLife o r ∈ st.pending →
    ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = true)

/-- Every machine an execution reaches is well formed (`Machine.WellFormed`). -/
def ReachableWellFormed : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m → m.WellFormed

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
sources from a good machine of code whose strands keep apart, each allowed by
the inputs, leaving the execution not ended and within the orders, can be
taken in either order, to machines that hold the same state. -/
def StepsCommute : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m ma mb : Machine P) (a b : StepSource),
    env.exhaust = Exhaust.never → StrandsKeepApart c env.unterminated → Good c env m → a ≠ b →
    innerStep c env m a = some ma → innerStep c env m b = some mb →
      ∃ mab mba, innerStep c env ma b = some mab ∧ innerStep c env mb a = some mba ∧
        Machine.Same mab mba

/-- Under a trusted base that reports no exhaustion, a step from a good
machine of code whose strands keep apart that ends the execution within the
orders is, after a step of another source that does not, still such a step,
with the same observable behavior and the same events of its source, the roots
a scope's end names in any order. -/
def EndIsKept : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n mb : Machine P) (a b : StepSource),
    env.exhaust = Exhaust.never → StrandsKeepApart c env.unterminated → Good c env m → a ≠ b →
    endStep c env m a = some n → innerStep c env m b = some mb →
      ∃ n', endStep c env mb a = some n' ∧ observable n' = observable n ∧
        (sourceEvents n'.trace a).map Event.shape = (sourceEvents n.trace a).map Event.shape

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

theorem Machine.Same.refl (m : Machine P) : Machine.Same m m := ⟨.refl m, rfl⟩

theorem Machine.Same.symm {m n : Machine P} (h : Machine.Same m n) : Machine.Same n m :=
  ⟨h.toAlike.symm, h.external.symm⟩

theorem Machine.Same.trans {m n k : Machine P} (h₁ : Machine.Same m n)
    (h₂ : Machine.Same n k) : Machine.Same m k :=
  ⟨h₁.toAlike.trans h₂.toAlike, h₁.external.trans h₂.external⟩

theorem Machine.Same.sourceEvents_eq {m n : Machine P} (h : Machine.Same m n) :
    ∀ a, (sourceEvents m.trace a).map Event.shape = (sourceEvents n.trace a).map Event.shape
  | .strand s => eventsAlike_iff.mp (h.events s)
  | .host _ => rfl
  | .terminate => rfl

theorem Machine.Same.observable_eq {m n : Machine P} (h : Machine.Same m n) :
    observable m = observable n := by
  unfold observable
  rw [h.external, h.ended]

/-- An object of a machine whose objects have distinct identities is the one
its identity gives. -/
theorem Machine.obj?_of_mem {m : Machine P} (nd : (m.objects.map (·.1)).Nodup) {o : ObjId} {ob : Obj}
    (hm : (o, ob) ∈ m.objects) : m.obj? o = some ob := by
  unfold Machine.obj?
  generalize m.objects = l at nd hm
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hm with e | hm
    · rw [← e]
      simp
    · have ne : (x.1 == o) = false := by
        cases hb : (x.1 == o) with
        | false => rfl
        | true => exact absurd (by rw [beq_iff_eq.mp hb]; exact List.mem_map_of_mem (f := (·.1)) hm) nd.1
      rw [List.find?_cons, ne]
      exact ih nd.2 hm

theorem Machine.mem_of_obj? {m : Machine P} {o : ObjId} {ob : Obj} (h : m.obj? o = some ob) :
    (o, ob) ∈ m.objects := by
  unfold Machine.obj? at h
  cases hf : m.objects.find? (·.1 == o) with
  | none => rw [hf] at h; cases h
  | some x =>
    rw [hf] at h
    cases h
    have e : x.1 = o := by simpa using List.find?_some hf
    subst e
    exact List.mem_of_find?_eq_some hf

/-- The orders that cover a machine cover one that holds the same state, whose
objects have distinct identities (`CreationFresh`). -/
theorem Machine.Same.cover {env : Env} {m n : Machine P} (h : Machine.Same m n)
    (nd : (n.objects.map (·.1)).Nodup) (hc : OrdersCover env m) : OrdersCover env n := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, fun o ob hm => h4 o ob (Machine.mem_of_obj?
    ((h.objects o).trans (Machine.obj?_of_mem nd hm)))⟩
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
    ∀ b, Confluence.Pre ((sourceEvents m.trace b).map Event.shape) ((sourceEvents n.trace b).map Event.shape) ∧
      (b ≠ a → (sourceEvents n.trace b).map Event.shape = (sourceEvents m.trace b).map Event.shape)
  | .strand t =>
    have ⟨⟨es, he⟩, hk⟩ := hEvents C P c env m n a t h
    ⟨⟨es.map Event.shape, by rw [← List.map_append]; exact congrArg _ he⟩, fun ne => congrArg _ (hk ne)⟩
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

theorem commuting (hCommute : StepsCommute) (hSame : SameRespectsSteps) (hFresh : CreationFresh)
    (hOpen : OpenOrdersAllowEveryStep) [Code C P] (c : C) (env : Env)
    (hx : env.exhaust = Exhaust.never) (keep : StrandsKeepApart c env.unterminated) :
    Confluence.Commuting (innerStep c env) Machine.Same (Good c env) := {
  refl := Machine.Same.refl
  symm := fun _ _ h => h.symm
  trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  bisim := fun m m' n a g g' e h => by
    obtain ⟨hb, hend, hcov⟩ := innerStep_some.mp h
    obtain ⟨n', hb', e'⟩ := hSame C P c env m m' n a g g' e hb
    have nd := hFresh C P c env.unordered n' (good_step hOpen g' hb').reached
    refine ⟨n', innerStep_some.mpr ⟨hb', ?_, e'.cover nd hcov⟩, e'⟩
    rw [← e'.ended]
    exact hend
  goodStep := fun _ _ _ g h => good_step hOpen g (innerStep_some.mp h).1
  diamond := fun m ma mb a b g hab ha hb => hCommute C P c env m ma mb a b hx keep g hab ha hb }

theorem ending (hKept : EndIsKept) (hSame : SameRespectsSteps)
    (hEvents : EventsStayWithTheirStrand) (hCompleted : CompletedStays)
    (hOneEnd : OneEndInTurn) (hFresh : CreationFresh) (hOpen : OpenOrdersAllowEveryStep) [Code C P] (c : C) (env : Env)
    (hx : env.exhaust = Exhaust.never) (keep : StrandsKeepApart c env.unterminated) :
    Confluence.Ending (innerStep c env) (endStep c env) Machine.Same (Good c env)
      (fun m a => (sourceEvents m.trace a).map Event.shape) observable (fun m a => SourceCompleted m a) := {
  exclusive := fun _ _ _ h => innerStep_of_endStep h
  oneEnd := fun m a b na nb g ha hb => hOneEnd C P c env m na nb a b g ha hb
  kept := fun m a b n mb g hab ha hb =>
    have ⟨n', ht, ho, he⟩ := hKept C P c env m n mb a b hx keep g hab ha hb
    ⟨n', ht, ho, he⟩
  haltEqv := fun m m' a n g g' e h => by
    obtain ⟨hb, hend, hcov⟩ := endStep_some.mp h
    obtain ⟨n', hb', e'⟩ := hSame C P c env m m' n a g g' e hb
    have nd := hFresh C P c env.unordered n' (good_step hOpen g' hb').reached
    refine ⟨n', endStep_some.mpr ⟨hb', ?_, e'.cover nd hcov⟩, e'.observable_eq.symm,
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
    (hFresh : CreationFresh) (hOpen : OpenOrdersAllowEveryStep) : InputsDetermineContexts := by
  intro C P _ c env m₁ m₂ hsafe keep r₁ r₂ f₁ f₂ c₁ c₂ x₁ x₂
  have g : Good c env.noExhaustion (Machine.start c) := ⟨hsafe, Reaches.refl _⟩
  have keep' : StrandsKeepApart c env.noExhaustion.unterminated :=
    ⟨keep.values, keep.guards, keep.places, keep.counted, keep.stored⟩
  obtain ⟨w₁, p₁, h₁, e₁⟩ := reaches_path hCovered hOpen (reaches_noExhaustion r₁) g c₁
  obtain ⟨w₂, p₂, h₂, e₂⟩ := reaches_path hCovered hOpen (reaches_noExhaustion r₂) g c₂
  obtain ⟨hout, hev⟩ := Confluence.executionsAgree
    (commuting hCommute hSame hFresh hOpen c env.noExhaustion rfl keep')
    (ending hKept hSame hEvents hCompleted hOneEnd hFresh hOpen c env.noExhaustion rfl keep') g h₁ h₂
    (finish_of e₁ (final_noExhaustion f₁ x₁)) (finish_of e₂ (final_noExhaustion f₂ x₂))
  exact ⟨fun s _ => hev (.strand s), hout⟩

end Kernel
