import Whitefoot.Step

/-!
# Strands (WAIT-2)

A strand executes one step at a time. Each context is a strand, and so is
each member of an overlapped run. A strand's frames are its activations, the
running one first; a call that does not start a context pushes a frame on
its caller's strand.
-/

namespace Kernel

-- spec WAIT-2 b36e95d0894791cf
/-- What a strand waits for legally: a host outcome not yet produced, an
atomic statement on an object to take effect, or a strand it joins to
complete. -/
inductive Wait where
  | host
  | atomic (o : ObjId)
  | join (s : StrandId)
  deriving DecidableEq, Repr

/-- What a strand does next, besides executing its running frame's row. -/
inductive Mode (P : Type) where
  /-- Execute the row at the running frame's point. -/
  | run
  /-- At a join of `strands`, then reduce into `cells`, then go on. -/
  | joining (strands : List StrandId) (cells : List Cell) (next : P)
  /-- At the strand's `call`-th host call, outstanding until the host produces
  its outcome (`produced`), which the strand takes at its resume and writes to
  `dest` [HOST-2]. `writes` are the places the host may write through the
  call's arguments. -/
  | host (call : Nat) (dest : Place) (writes : List Place) (next : P) (produced : Option Held)
  /-- At an atomic statement on `targets` that has begun, until it takes
  effect. -/
  | atomic (targets : List ObjId) (next : P)

/-- A step a strand owes before its next row: a release [EXEC-6], or the end
of life of an object whose last handle it ended [EXEC-2], with the place of
the close that receives the state, if any. -/
inductive Pending where
  | release (p : Place)
  | endOfLife (o : ObjId) (receiver : Option Place)
  /-- The end of an activation a self-tail transfer replaced [FN-10], once
  its remaining releases have run: its bindings leave the store. -/
  | drop (act : ActId)

/-- One activation: its point, its identity, where its results go in its
caller, result ordinal `i` to the `i`-th of `dests` [FN-1], and the contexts
it started that are not joined yet. -/
structure Frame (P : Type) where
  point : P
  act : ActId
  dests : List Place := []
  children : List StrandId := []

-- spec WAIT-2 3d9627450e19ec2f
/-- A strand: a context, the entry executing in the root context `[]` and
each start beginning one further context, or a member of an overlapped run,
the members starting together at the step that starts the run and joined at
a step of their starter. Its first activation, `(id, 0)`, keeps its
bindings until the strand is joined. -/
structure Strand (P : Type) where
  id : StrandId
  frames : List (Frame P)
  mode : Mode P := .run
  pending : List Pending := []
  /-- The objects its atomic statement holds, from the step at which the
  statement takes effect until it completes. -/
  holding : List ObjId := []
  completed : Bool := false
  /-- Whether it is a member of an overlapped run. -/
  member : Bool := false
  /-- The activations it has begun. -/
  acts : Nat := 1
  /-- The objects it has created. -/
  creations : Nat := 0
  /-- The steps it has taken. -/
  steps : Nat := 0
  /-- The strands it has started. -/
  started : Nat := 0
  /-- The host calls it has made. -/
  hostCalls : Nat := 0
  /-- The input values it has taken. -/
  inputs : Nat := 0

end Kernel
