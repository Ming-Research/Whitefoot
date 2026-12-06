import Whitefoot.Interpreter

/-!
# The statements of part L1

The sentences of chapter 2 that state a consequence rather than a definition,
each written as a closed `Prop`. `theorems.txt` lists each with its part and
whether it is proved; `lake exe theorems` checks the list against this
library.
-/

namespace Kernel

/-- The observable behavior of an execution: its external history and the
way it ends [EXEC-7]. -/
def observable {P : Type} (m : Machine P) : List Event × Option Held :=
  (history m.trace, m.ended)

/-- The events of one strand, in order. -/
def strandEvents (t : Array Event) (s : StrandId) : List Event :=
  t.toList.filter (·.strand == s)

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

/-- EXEC-7, line 3: two executions of the same code that receive the same
inputs in the same order and one and the same trusted base, and that have no
race, execute every context identically and have the same observable
behavior. Without the premise that neither has a race the sentence is false
of a racing execution; for an accepted program SAFE-3 supplies it. -/
def InputsDetermineContexts : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m₁ m₂ : Machine P),
    Reaches c env (Machine.start c) m₁ → Reaches c env (Machine.start c) m₂ →
    Final c env m₁ → Final c env m₂ →
    ¬ Race m₁.trace → ¬ Race m₂.trace →
    (∀ s st, m₁.strand? s = some st → st.member = false →
      strandEvents m₁.trace s = strandEvents m₂.trace s) ∧
    observable m₁ = observable m₂

/-- EXEC-2, line 6: each creation makes an object distinct from every object
that exists, so no two objects of an execution share an identity. -/
def CreationFresh : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m → (m.objects.map (·.1)).Nodup

/-- EXEC-2, lines 8 and 9: in every execution, each object's life ends at
most once. -/
def EndOfLifeOnce : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    Reaches c env (Machine.start c) m → ∀ o : ObjId,
      (m.trace.toList.filter fun e =>
        match e.kind with
        | .endOfLife o' _ => o' == o
        | _ => false).length ≤ 1

/-- EXEC-8, line 2: once the execution has ended no strand takes a step. -/
def EndedTakesNoStep : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId),
    m.ended.isSome = true → stepBy c env m s = none

-- spec STOR-8 f44375a8a146a933
/-- STOR-8, lines 2 and 3: allocation fails in no step, and a strand stops
for exhaustion exactly when the trusted base says so. -/
def AllocationTotal : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P),
    m.ended = none → m.strand? s = some st → st.completed = false →
    (stepStrand c env m s = .stop .exhausted ↔ env.exhaust s st.steps = true)

theorem endedTakesNoStep : EndedTakesNoStep := by
  intro C P _ c env m s h
  cases hm : m.ended with
  | none => simp [hm] at h
  | some v => simp [stepBy, stepStrand, hm]

def FaultNotAStatement : Nat := 0

theorem faultOtherType : True := trivial

def FaultUnlisted : Prop := True

end Kernel
