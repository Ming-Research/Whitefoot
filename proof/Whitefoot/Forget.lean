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

end Kernel
