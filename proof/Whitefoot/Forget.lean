module

public import Whitefoot.Interpreter

/-!
# Forgetting internal events and strand step counts

A step can append events to the trace (`Machine.emit`) and increments
its strand's step count. Only the exhaustion test (`Machine.exhausted`)
consults the count to decide whether the machine may step.

Without exhaustion, forgetting before a step gives the same result up
to forgetting afterwards (`StepsIgnoreTraceAndCounts`, proved in
`ForgetProof.lean`). Even a loop with an unbounded trace may then have
only finitely many distinct machines. A walk over them
(`WalkClosure.lean`) proves properties of every reachable machine.

These definitions support proofs about part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- A strand with its count of steps set aside. -/
def Strand.unstep (st : Strand P) : Strand P := { st with steps := 0 }

/-- Keep the external history and reset each strand's step count. -/
def Machine.forget (m : Machine P) : Machine P :=
  { m with retiredTaken := 0, trace := (history m.trace).toArray, strands := m.strands.map Strand.unstep }

/-- A strand's step with `f` applied to the machine it gives, if any. -/
def StrandStep.map (f : Machine P → Machine P) : StrandStep P → StrandStep P
  | .next m e => .next (f m) e
  | .stop s => .stop s
  | .completed => .completed
  | .absent => .absent

/-- With no exhaustion a strand takes the same step after forgetting, up
to forgetting in the result. This includes the kind of stop and the list
of effects the inputs order. -/
def StepsIgnoreTraceAndCounts : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId),
    (∀ x n, env.exhaust x n = false) →
    (stepStrand c env m.forget s).map Machine.forget =
      (stepStrand c env m s).map Machine.forget

theorem Machine.forget_strand? (m : Machine P) (s : StrandId) :
    m.forget.strand? s = (m.strand? s).map Strand.unstep := by
  unfold Machine.strand? Machine.forget
  rw [List.find?_map] <;> rfl

theorem Machine.history_forget (m : Machine P) : history m.forget.trace = history m.trace := by
  simp [Machine.forget, history, List.filter_filter]

theorem Machine.forget_forget (m : Machine P) : m.forget.forget = m.forget := by
  have same : (Strand.unstep (P := P)) ∘ Strand.unstep = Strand.unstep := rfl
  simp only [Machine.forget, List.map_map, same, history, List.toList_toArray, List.filter_filter,
    Bool.and_self]

end Kernel
