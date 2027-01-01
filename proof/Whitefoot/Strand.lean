module

public import Whitefoot.Step

/-!
# Strands (WAIT-2)

A strand executes one step at a time. Each context is a strand, and so is
each member of an overlap site whose permission the implementation takes. A
strand's frames are its activations, the running one first; a call that does
not start a context pushes a frame on its caller's strand, and so do the
members of a site executed in order.

Each frame has an origin: the strand id a context or a member has whether or
not its site's permission is taken. Activation and object identities, the
counts of inputs and the turns the inputs' orders give are the origin's
(`Counts`), so one execution's inputs drive both choices alike.
-/

@[expose] public section


namespace Kernel

-- spec WAIT-2 b36e95d0894791cf
-- spec WAIT-2 c80cd14a82864539
/-- What a strand waits for legally: a host outcome not yet produced, an
atomic statement on an object to take effect, or a strand it joins to
complete. A strand reaches such a wait at each waiting host call, atomic
statement and join it begins, also where the wait ends at once: the row of
each sets the strand's `Mode` to `host`, `atomic` or `joining`, and the end
of the wait is a later step of the strand, whether or not it waits in
between. A host call that does not wait (`Control.hostNow`) is one step and
no wait. -/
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
  /-- At a host call, the `call`-th of its running activation's origin,
  outstanding until the host produces its outcome (`produced`), which the
  strand takes at its resume and writes to `dest` [HOST-2]. `writes` are the
  places the host may write through the call's arguments. The running frame
  already stands at `next`, as a caller stands at its resume point while the
  function it called runs. -/
  | host (call : Nat) (dest : Place) (writes : List Place) (next : P) (produced : Option Held)
  /-- At an atomic statement on `target` that has begun: its guard's reads of
  one-word cells so far, each value with the count of claims of its cell when
  it was read, then the point at which it takes effect. -/
  | atomic (target : ObjId) (header : Atomic) (seen : List (Held × Nat)) (next : P)

/-- Whether a strand's mode is an atomic statement on `o` that has begun and
not yet taken effect. -/
def Mode.begun {P : Type} (o : ObjId) : Mode P → Bool
  | .atomic t h _ _ => (h.held t).contains o
  | _ => false

/-- A step a strand owes before its next row: a release [EXEC-6], with the
order in which it ends the handles the released value holds, the derived
walk of the place's type [STOR-3]; or the end of life of an object whose last
handle it ended [EXEC-2], with the place of the close that receives the
state, if any. -/
inductive Pending where
  | release (p : Place) (walk : Owned → List ObjId)
  | endOfLife (o : ObjId) (receiver : Option Place)
  /-- Retire the activation a self-tail transfer replaced [FN-10] or a
  whole-statement start returned from [WAIT-3], after its pending releases.
  Its bindings leave scope [REF-2] and the store. -/
  | drop (act : ActId)

/-- One activation: its point, its identity, where its results go in its
caller, result ordinal `i` to the `i`-th of `dests` [FN-1], the contexts it
started that are not joined yet, and its origin, the context or member it
executes for. -/
structure Frame (P : Type) where
  point : P
  act : ActId
  dests : List Place := []
  children : List StrandId := []
  origin : StrandId

/-- What one origin has used so far: the activations it began, its first
counting as one; the strands it started, members included; the objects it
created; the input values and host outcomes it took; and the overlap sites
it reached. -/
structure Counts where
  acts : Nat := 1
  started : Nat := 0
  creations : Nat := 0
  inputs : Nat := 0
  hostCalls : Nat := 0
  sites : Nat := 0

/-- Where a member of an overlap site belongs: the origin that reached the
site, how many sites that origin reached before it, the member's place among
the site's members, counting from 0, and whether the implementation took the
site's permission. -/
structure MemberKey where
  origin : StrandId
  site : Nat
  index : Nat
  taken : Bool
  deriving DecidableEq, Repr

/-- A caller suspended at a guard. Its original frames resume at a retry.
The origin's counters delimit the identities local to this evaluation. -/
structure GuardAttempt (P : Type) where
  target : ObjId
  header : Atomic
  entry : P
  frames : List (Frame P)
  receiver : ActId
  name : String
  origin : StrandId
  base : Counts

def GuardAttempt.result {P : Type} (a : GuardAttempt P) : Root := .binding a.receiver a.name

-- spec WAIT-2 3d9627450e19ec2f
/-- A strand: a context, the entry executing in the root context `[]` and
each start beginning one further context, or a member of an overlap site
whose permission is taken, the members starting together at the step that
reaches the site and joined at a step of their starter. Its first
activation, `(id, 0)`, keeps the bindings the join needs. A returning context
that owes a result release keeps its last activation's storage until its
pending cleanup retires it. -/
structure Strand (P : Type) where
  id : StrandId
  frames : List (Frame P)
  mode : Mode P := .run
  pending : List Pending := []
  attempt : Option (GuardAttempt P) := none
  /-- The states at a false answer, or the order position at a deferred
  true answer. A change allows a new evaluation. -/
  waitStates : Option (List (Option Held)) := none
  waitTurn : Option Nat := none
  /-- The objects its atomic statement holds, the statement's target first,
  through guard evaluation and the successful block. -/
  holding : List ObjId := []
  /-- Whether the handle of that statement's target is read-only. -/
  readOnly : Bool := false
  completed : Bool := false
  /-- Whether it is a member of an overlap site. -/
  member : Bool := false
  /-- For a member, the strand that started it. -/
  starter : StrandId := []
  /-- For a member, each cell it accumulates with the copy that stands for
  it [WAIT-2], then its starter's: a cell of an enclosing site that this
  site does not accumulate reaches the starter's copy. -/
  redirect : List (CellPlaces × Place) := []
  /-- For a member, the objects its starter's atomic statement holds, the
  target first, through which the member reaches their states as the
  statement's block does [SHARE-3]; the member does not hold them, so it keeps
  no other statement waiting, and the starter holds them until after the
  join. -/
  within : List ObjId := []
  /-- Whether the handle of that statement's target is read-only. -/
  withinReadOnly : Bool := false
  /-- For a context a binding statement started, the binding of its starter
  that receives its result at the join [WAIT-3]. -/
  resultTo : Option Place := none
  /-- The result such a context returned. -/
  result : Option Held := none
  /-- The derived release walk for a whole-statement start's result. -/
  resultRelease : Option (Owned → List ObjId) := none
  /-- The steps it has taken. -/
  steps : Nat := 0
  /-- Outstanding changes keyed by the receiving activation. A tail
  replacement keeps its receiver and needs no transfer of this state. -/
  windows : List (ActId × List WindowExtent) := []

/-- The origin of a strand's running activation, or the strand's own id when
it has none. -/
def Strand.origin {P : Type} (st : Strand P) : StrandId :=
  match st.frames with
  | f :: _ => f.origin
  | [] => st.id

/-- What the strand's next step reaches: the objects its own atomic statement
holds, or, for a member, those its starter's statement holds, and the
copies of the cells it accumulates. A member executed in order reaches the
same, as frames of its starter's strand. -/
def Strand.reach {P : Type} (st : Strand P) : StrandReach :=
  if st.holding.isEmpty then { holding := st.within, readOnly := st.withinReadOnly, redirect := st.redirect }
  else { holding := st.holding, readOnly := st.readOnly, redirect := st.redirect }

/-- The place a strand's step reaches for a place its code names
(`Place.redirectBy`). -/
def Strand.reached {P : Type} (st : Strand P) (p : Place) : Place :=
  p.redirectBy st.reach.redirect

/-- The objects a write, consumption or claim of the strand's step is
admitted under (`StrandReach.writeHolding`). -/
def Strand.writes {P : Type} (st : Strand P) : List ObjId :=
  st.reach.writeHolding

end Kernel
