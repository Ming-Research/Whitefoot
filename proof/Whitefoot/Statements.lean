import Whitefoot.Alike

/-!
# The statements of part L1

The sentences of chapter 2 that state a consequence rather than a definition,
each written as a closed `Prop`. `lake exe theorems`
says which are proved.
-/

namespace Kernel

/-- The observable behavior of an execution: its external history and the
way it ends [EXEC-7]. -/
def observable {P : Type} (m : Machine P) : List Event × Option Held :=
  (history m.trace, m.ended)

-- spec EXEC-7 95f49dab2e4546a8
/-- Whether a behavior is one an implementation may show for the code: the
observable behavior, at some machine it reaches, of an execution under some
environment whose inputs chapter 2 admits. How the implementation steps, and
which steps it leaves out or repeats, is no part of it. -/
def ConformingBehavior {C P : Type} [Code C P] (admits : Env → Prop) (c : C)
    (seen : List Event × Option Held) : Prop :=
  ∃ (env : Env) (m : Machine P), admits env ∧ Reaches c env (Machine.start c) m ∧ observable m = seen

/-- EXEC-8, line 1: a strand that has not completed and takes no further step
is in exactly one of the four stops. The stops are the constructors of
`Stop`, so one at most holds; the statement is that one does. -/
def StopsPartition : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P),
    m.strand? s = some st → st.completed = false →
    (∀ m' e, stepStrand c env m s ≠ .next m' e) →
    ∃ x, stepStrand c env m s = .stop x

/-- EXEC-4: happens-before is a strict partial order on the events of a
trace. -/
def HappensBeforeStrict : Prop :=
  ∀ (t : Array Event) (i j k : Nat),
    ¬ HappensBefore t i i ∧ (HappensBefore t i j → HappensBefore t j k → HappensBefore t i k)

/-- Whether strand `s` of a machine is a context: a strand that is not a
member of an overlapped run. -/
def IsContext {P : Type} (m : Machine P) (s : StrandId) : Prop :=
  ∃ st : Strand P, m.strand? s = some st ∧ st.member = false

/-- Whether strand `s` of a machine has completed. -/
def CompletedIn {P : Type} (m : Machine P) (s : StrandId) : Prop :=
  ∃ st : Strand P, m.strand? s = some st ∧ st.completed = true

/-- The inputs name every ordered effect a machine has taken: each order of
`env.inputs` is at least as long as the effects of its kind the machine took,
the shared effects, the host effects, the ends of the execution and the ends
of each object's handles. The inputs of an execution are exactly these orders
[EXEC-7]; the model's orders are finite lists that the interpreter may run
past (`inTurn`), so a statement about the inputs of an execution takes this
as its premise. -/
def OrdersCover {P : Type} (env : Env) (m : Machine P) : Prop :=
  m.shared ≤ env.inputs.sharedOrder.length ∧ m.hostDone ≤ env.inputs.hostOrder.length ∧
    m.ends ≤ env.inputs.firstEnd.length ∧
    ∀ (o : ObjId) (ob : Obj), (o, ob) ∈ m.objects → ob.ended ≤ (env.inputs.handleEndOrder o).length

-- spec EXEC-7 557087f5cf53010c
/-- The environment with every order of the inputs left open and a trusted
base that reports no exhaustion: an execution under it may take any step a
strand or the host has. The outcomes and writes the host produces, where it
terminates, the input values, the choices at overlap sites and the walk of a
release stay.

The orders of an execution are read from it: under this environment no
strand waits for its place in a list, and the order of each kind of effect
is the order in which its trace takes them. A run under a prescribed list
that stops with the list not used up, as `blockedByOrder` in
`Fixtures/Determinism.lean` does, is a device of the model and no execution;
prescribed orders serve only to compare two executions that received the
same inputs (`InputsDetermineContexts`). -/
def Env.unordered (env : Env) : Env :=
  { env with
    inputs := { env.inputs with hostOrder := [], sharedOrder := [],
                                handleEndOrder := fun _ => [], firstEnd := [] },
    exhaust := Exhaust.never }

/-- No execution of the code, in any order of its inputs, has a stuck strand
or a race: what SAFE-1 and SAFE-3 state of an accepted program. -/
def SafeRuns {C P : Type} [Code C P] (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m →
    (∀ s why, stepStrand c env.unordered m s ≠ StrandStep.stop (Stop.stuck why)) ∧
      ¬ Race m.trace

/-- Some strand of the machine has met resource exhaustion [EXEC-8]: the
execution has not ended, and the trusted base says that the next step of some
strand that has not completed meets it (`Machine.exhausted`), so every strand
that has not completed is in that stop. -/
def MeetsExhaustion {P : Type} (env : Env) (m : Machine P) : Prop :=
  m.ended = none ∧ m.exhausted env = true

-- spec EXEC-7 be201504eebf0fb7
/-- EXEC-7, line 4: of code no execution of which, in any order of its inputs,
has a stuck strand or a race (`SafeRuns`), two executions that receive the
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
racing step from ever executing, so safety is taken over every order; and
whether a trusted base reports exhaustion depends on how far each strand has
got, which is no input [SCOPE-3].

The statement is false of the machine as it stands, for two causes that the
last section of `Fixtures/Determinism.lean` shows on safe code. A scope exit
of one strand may name a binding of another strand's activation
(`foreignScopeEnd`), and then whether that activation's return still ends the
binding depends on which came first. And a guard whose test is false goes
back to reading its words, once another strand claimed one, by a step no
input orders (`guardReadsAgain`), so how often it reads a word differs. #779 owns
the correction of both, with the proofs of `StepsCommute` and `EndIsKept`
(`Determinism.lean`), which this statement rests on. -/
def InputsDetermineContexts : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m₁ m₂ : Machine P),
    SafeRuns c env →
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

/-- EXEC-2, line 7: each creation makes an object distinct from every object
that exists, so no two objects of an execution share an identity. -/
def CreationFresh : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m → (m.objects.map (·.1)).Nodup

/-- EXEC-2, lines 9 and 10: in every execution, each object's life ends at
most once. -/
def EndOfLifeOnce : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m → ∀ o : ObjId,
      (m.trace.toList.filter fun e =>
        match e.kind with
        | .endOfLife o' _ => o' == o
        | _ => false).length ≤ 1

/-- EXEC-8, line 2: once the execution has ended no strand takes a step,
and neither does the host. -/
def EndedTakesNoStep : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (src : StepSource),
    m.ended.isSome = true → stepAt c env m src = none

-- spec STOR-8 f44375a8a146a933
-- spec EXEC-8 9297a86b16c49d11
/-- STOR-8, lines 2 and 3: allocation fails in no step, and a strand stops
for exhaustion exactly when the trusted base says that the next step of some
strand that has not completed meets it: exhaustion ends the program, so it
stops every strand. -/
def AllocationTotal : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P),
    m.ended = none → m.strand? s = some st → st.completed = false →
    (stepStrand c env m s = .stop .exhausted ↔
      ∃ x ∈ m.strands, x.completed = false ∧ env.exhaust x.id x.steps = true)

theorem endedTakesNoStep : EndedTakesNoStep := by
  intro C P _ c env m src h
  cases hm : m.ended with
  | none => simp [hm] at h
  | some v =>
    cases src with
    | strand s => simp [stepAt, stepBy, stepStrand, hm]
    | host s => simp [stepAt, Machine.hostMay, hm]
    | terminate => simp [stepAt, Machine.hostMay, hm]

end Kernel
