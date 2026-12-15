import Whitefoot.Interpreter

/-!
# What a step does not read: the trace and the counts of steps

A machine records each event of its execution in its trace and counts each
strand's steps. No step reads either: a step appends to the trace
(`Machine.emit`) and adds one to its strand's count, and only exhaustion,
which the trusted base decides by a strand and its count, reads a count
(`Machine.exhausted`). `Machine.forget` sets both aside, keeping of the trace
its external history, which a step only extends.

With no exhaustion, the step of a strand from a machine and from the machine
with both set aside give the same stop, or machines that are alike once both
are set aside (`StepsIgnoreTraceAndCounts`, proved in `ForgetProof.lean`).
An execution that never ends, such as a member that loops, makes a trace and
counts that grow without bound; with them set aside its machines may be
finitely many, and a walk over them (`WalkClosure.lean`) proves what holds
of every machine it reaches.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

variable {C P : Type}

/-- A strand with its count of steps set aside. -/
def Strand.unstep (st : Strand P) : Strand P := { st with steps := 0 }

/-- A machine with what no step reads set aside: its trace cut to its
external history (`history`), and each strand's count of steps. -/
def Machine.forget (m : Machine P) : Machine P :=
  { m with trace := (history m.trace).toArray, strands := m.strands.map Strand.unstep }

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
