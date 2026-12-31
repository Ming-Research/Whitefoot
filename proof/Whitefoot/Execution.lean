module

public import Whitefoot.Strand
public import Whitefoot.Prelude.Maps

/-!
# Events, inputs, races and stops (EXEC-4, EXEC-7, EXEC-8)

An execution's trace lists the events its steps made, in the order the steps
executed. Happens-before and races are read from the trace; the inputs are
what the machine is given; a strand that takes no further step is in one of
four stops.
-/

@[expose] public section


namespace Kernel

-- spec HOST-2 f41464d1cf81855d
-- spec HOST-2 c86b9153fb557e9c
-- spec HOST-2 953d76235c5d08e6
-- spec HOST-2 d3f1f428bd30448f
-- spec HOST-2 1cba864c3632569c
-- spec HOST-2 f798e261da9dcd1a
-- spec HOST-2 04209826e84f4e59
-- spec HOST-2 ae59ce969aa9552d
/-- What one step did that the definitions below read. The host execution
events are HOST-2's five: a context's host call (`hostCall`), the host's
production of its outcome (`hostProduce`), the context's resume with it
(`hostResume`), a context's end of the execution (`ended`), and the host's
termination (`hostTermination`). Each names its source (`Event.source`), its
context (`Event.strand`), the outstanding call it concerns (the context's
call count, `call`), and its change of state: the call becomes outstanding;
its outcome and what the host writes through its arguments are fixed once;
the context takes the outcome and goes on; the execution ends with a status.
A produced outcome does not change, since a call has one `hostProduce`
(`WellFormedHistory` in `Host.lean`), and a deadline or a cancellation is an
outcome the host produces like any other. -/
inductive EvKind where
  /-- An access the step made. -/
  | access (a : Access)
  /-- A completed window application or its caller-visible effects.
  This record makes no access or scheduling edge. -/
  | window (boundary : WindowBoundary)
  /-- The creation of an object. -/
  | create (o : ObjId)
  /-- A share of a handle of an object. -/
  | share (o : ObjId)
  /-- The start of another strand. -/
  | start (child : StrandId)
  /-- A join of a strand that has completed. -/
  | join (child : StrandId)
  /-- An atomic statement on an object begins, reading its handle; from here
  it counts as one handle of the object [EXEC-2]. -/
  | atomicBegin (o : ObjId)
  /-- An atomic statement takes effect on an object it holds. A statement is
  one shared effect at its point [SHARE-3], however many objects it names:
  `point` marks the event of its target, which is that effect, and is `false`
  on the event of each object beside the target. -/
  | atomicEffect (o : ObjId) (point : Bool)
  /-- An atomic statement on an object completes. -/
  | atomicEnd (o : ObjId)
  /-- A close of a handle of an object, a shared effect [SHARE-3]. -/
  | close (o : ObjId)
  /-- A handle of an object ends. -/
  | handleEnd (o : ObjId)
  /-- An object's life ends; `received` when a close receives its state. -/
  | endOfLife (o : ObjId) (received : Bool)
  /-- A context starts its `call`-th host call, of `fn` with the argument
  values `args`: the call becomes outstanding [HOST-2]. -/
  | hostCall (fn : HostFn) (args : List Owned) (call : Nat)
  /-- The host produces the outcome of the context's `call`-th host call and
  writes the values `writes` through its arguments, one for each of the
  call's write places in order; its source is the host. The event names the
  values and not the places, which the call names: a place names an
  activation by its count, which is no part of what the host does
  [HOST-3]. -/
  | hostProduce (call : Nat) (outcome : Held) (writes : List Held)
  /-- The context takes the produced outcome of its `call`-th host call and
  goes on. -/
  | hostResume (call : Nat)
  /-- A host call of `fn` with the argument values `args` that does not wait:
  it completes in the step that makes it, so its call, the host's production
  of its outcome and of the values `writes` it writes through the arguments,
  and the context's resume are one event and one host effect, the context's
  `call`-th host call [HOST-2]. It carries the accesses of the step that
  makes it, the state the call reaches, which [HOST-1]'s order reads. -/
  | hostNow (fn : HostFn) (args : List Owned) (call : Nat) (outcome : Held) (writes : List Held)
      (accesses : List Access)
  /-- Allocations are freed by a release. -/
  | free (allocations : Nat)
  /-- A step put a reference into the whole root `r`, a binding or an
  argument. The event records the selected places [REF-1] and any range
  base and selecting key sets. Later events determine validity [REF-2]
  even when the selection is empty. -/
  | refBind (r : Root) (targets : List Place) (support : RefSupport)
  /-- The bindings `roots` leave scope, at a scope's exit or at the return of
  their activation [REF-2, STOR-3]. -/
  | scopeEnd (roots : List Root)
  /-- A context ends the execution: the entry's return, or a waiting host call
  whose permitted histories end with it [HOST-2]. -/
  | ended
  /-- The host terminates the execution with a status, at any point, also
  where no host call is outstanding; its source is the host. -/
  | hostTermination (status : Held)
  deriving DecidableEq

/-- The event a row's record makes. -/
def RowEvent.toEvKind : RowEvent → EvKind
  | .access a _ => .access a
  | .refBind r ts b => .refBind r ts b

/-- The events of a write of `v` to `p` by an access `a`: the access, then,
for a reference written to a whole root, the places it selects. -/
def EvKind.ofWrite (a : Access) (p : Place) (v : Held) : List EvKind :=
  (RowEvent.ofWrite a p v).map RowEvent.toEvKind

/-- An event, with the context or strand whose step made it, or whose host
call a host event concerns, the origin of the activation that made it
(`Frame.origin`), and whether a step of the host made it (`byHost`). -/
structure Event where
  strand : StrandId
  kind : EvKind
  origin : StrandId
  /-- Whether a step of the host made the event: a production of an outcome,
  with the writes it makes through the call's arguments, or a termination
  [HOST-2, HOST-3]. -/
  byHost : Bool := false
  deriving DecidableEq

/-- What makes a step: a strand; the host, producing the outcome of a
strand's outstanding call; or the host, terminating the execution. Every step
but the host's two is a strand's [HOST-2]. A production names the strand
whose call it concerns, so that the order of host effects, which names that
strand's origin, decides which production may come next, as it decides a
strand's own host effects [EXEC-7]. -/
inductive StepSource where
  | strand (s : StrandId)
  | host (s : StrandId)
  | terminate
  deriving DecidableEq, Repr

/-- The strand a source's step concerns: a strand's own, the strand whose
outstanding call the host produces for, and for the host's termination the
root context, which its event names (`terminateStep`). -/
def StepSource.concerns : StepSource → StrandId
  | .strand s => s
  | .host s => s
  | .terminate => []

/-- The events of the point of a statement on `target` with header `h`: that
of the target, which is the statement's one shared effect, then that of each
object beside it. -/
def Atomic.effects (h : Atomic) (target : ObjId) : List EvKind :=
  .atomicEffect target true :: (freshObjects [target] h.beside).map (EvKind.atomicEffect · false)

theorem Atomic.effects_of {h : Atomic} {target : ObjId} {k : EvKind} (mem : k ∈ h.effects target) :
    ∃ i ∈ h.held target, ∃ point, k = .atomicEffect i point := by
  rcases List.mem_cons.mp mem with rfl | rest
  · exact ⟨target, h.target_mem_held target, true, rfl⟩
  · obtain ⟨i, fresh, rfl⟩ := List.mem_map.mp rest
    exact ⟨i, List.mem_cons_of_mem _ fresh, false, rfl⟩

theorem Atomic.effect_mem {h : Atomic} {target i : ObjId} (held : i ∈ h.held target) :
    ∃ point, EvKind.atomicEffect i point ∈ h.effects target := by
  rcases List.mem_cons.mp held with rfl | fresh
  · exact ⟨true, List.mem_cons_self ..⟩
  · exact ⟨false, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, fresh, rfl⟩)⟩

namespace Event

/-- The source of an event, the source of the step that made it: for an
event a step of the host made, the host terminating where it is a
termination, and otherwise the host producing for the event's strand, its
production and the writes the production makes through the call's arguments
[HOST-2, HOST-3]; for every other event, its strand. -/
def source (e : Event) : StepSource :=
  if e.byHost then
    match e.kind with
    | .hostTermination _ => .terminate
    | _ => .host e.strand
  else .strand e.strand

-- spec SHARE-3 e1382698b0f57ea4
/-- Whether the event is a shared effect [SHARE-3]: an atomic statement's
point, a close, or a read or a claim of a one-word cell. -/
def shared (e : Event) : Bool :=
  match e.kind with
  | .access a => a.shared
  | .atomicEffect _ point => point
  | .close _ => true
  | _ => false

/-- Whether the event is a host execution event. -/
def host (e : Event) : Bool :=
  match e.kind with
  | .hostCall .. => true
  | .hostProduce .. => true
  | .hostResume _ => true
  | .hostNow .. => true
  | .ended => true
  | .hostTermination _ => true
  | _ => false

/-- Whether the event ends the execution. -/
def ending (e : Event) : Bool :=
  match e.kind with
  | .ended => true
  | .hostTermination _ => true
  | _ => false

end Event

/-- Whether one of the five orders puts event `i` before event `j` of a
trace: the order of one strand's steps; a start before every step of the
strand it starts; every step of a strand before the join that waits for it;
the one total order of shared effects; and each end of a handle of an object
before the object's end of life. Every one of them runs forward in the trace,
whose order is the order the steps executed in.

An atomic statement is one shared effect, at the step where it takes effect,
and its reads and writes of its objects' states take effect at that point
[SHARE-3]. The machine makes them in the steps between that point and the
statement's completion, while no other statement holds any of them, so in the
order of shared effects the completion of a statement comes before the next
statement on the same object takes effect. This holds of each object a
statement names, its target or one beside it. -/
def direct (t : Array Event) (i j : Nat) : Bool :=
  match t[i]?, t[j]? with
  | some a, some b =>
    decide (i < j) &&
      (a.strand == b.strand ||
        (match a.kind with
         | .start c => b.strand == c
         | _ => false) ||
        (match b.kind with
         | .join c => a.strand == c
         | _ => false) ||
        (a.shared && b.shared) ||
        (match a.kind, b.kind with
         | .atomicEnd o, .atomicEffect o' _ => o == o'
         | .handleEnd o, .endOfLife o' _ => o == o'
         | _, _ => false))
  | _, _ => false

/-- The events reachable from event `i` by one or more of the five orders:
entry `j` is `true` when `i` happens before `j`. -/
def reachFrom (t : Array Event) (i : Nat) : Array Bool := Id.run do
  let mut r : Array Bool := (List.replicate t.size false).toArray
  for j in [i + 1:t.size] do
    let mut hit := direct t i j
    for k in [i + 1:j] do
      if r[k]! && direct t k j then
        hit := true
    r := r.set! j hit
  return r

-- spec EXEC-4 5cf2b8ed172dcb7a
/-- Happens-before: the transitive closure of the five orders (`direct`).
Since each order runs forward in the trace, a chain of them does too, and the
closure is computed in one forward pass. -/
def hb (t : Array Event) (i j : Nat) : Bool :=
  decide (i < j) && (reachFrom t i)[j]!

/-- Happens-before as a proposition. -/
def HappensBefore (t : Array Event) (i j : Nat) : Prop := hb t i j = true

/-- Whether events `i` and `j` are accesses that different strands make, whose
places overlap, and at least one of which writes or consumes. -/
def conflict (t : Array Event) (i j : Nat) : Bool :=
  match t[i]?, t[j]? with
  | some ⟨s, .access a, _, _⟩, some ⟨s', .access b, _, _⟩ => s != s' && a.overlaps b && (a.writes || b.writes)
  | _, _ => false

-- spec EXEC-4 71804e0a1cf91a2f
/-- Whether a trace has a race: two conflicting accesses, neither of which
happens before the other. -/
def races (t : Array Event) : Bool :=
  (List.range t.size).any fun i =>
    let r := reachFrom t i
    (List.range t.size).any fun j => decide (i < j) && conflict t i j && !r[j]!

/-- A race as a proposition. -/
def Race (t : Array Event) : Prop := races t = true

-- spec EXEC-7 ac66785949ef8c9f
/-- The inputs of an execution, exactly: the outcome the host produces for
each host call, by origin and by the count of that origin's host calls; the
order in which outstanding host operations produce their outcomes, which also
orders the host effects of different strands; the one total order of shared
effects; the order in which the handles of each object end; which of several
ends of the execution executes first; and each value or order a row of the operation
table or a declaration of appendix A or B states to be an input, by origin
and count. Each order lists origins in turn: a context's origin is its
strand, and a member of an overlap site has its own whether or not its
site's permission is taken (`Frame.origin`). -/
structure Inputs where
  hostOutcome : StrandId → Nat → Held := fun _ _ => .owned .unit
  /-- What the host writes through a host call's arguments, by origin and by
  the count of that origin's host calls, as the outcome is keyed: one value
  for each write place of the call in order, fewer when the host writes fewer
  [HOST-3]. -/
  hostWrites : StrandId → Nat → List Held := fun _ _ => []
  /-- Whether the host terminates the execution, and where: once this many
  host effects have taken effect, with this status [HOST-2]. The termination
  takes that place of the order of host effects, so no strand's host effect
  takes it or a later one (`inTurn`). -/
  termination : Option (Nat × Held) := none
  hostOrder : List StrandId := []
  sharedOrder : List StrandId := []
  handleEndOrder : ObjId → List StrandId := fun _ => []
  firstEnd : List StrandId := []
  inputValue : StrandId → Nat → Held := fun _ _ => .owned .unit
  /-- Position, allocation and release-order witnesses shared by every map
  operation.
  A particular scan's extent remains a counted input. -/
  maps : Prelude.MapInputs := {}

-- spec EXEC-7 94f553d0810487cb
/-- The external history of an execution: its host execution events, each
with its strand, in order. With the way the execution ends this is its
observable behavior (`observable` in `Statements.lean`). It is HOST-2's
external history, the one list the histories appendix B permits are
predicates over (`HostPermits` in `Host.lean`). -/
def history (t : Array Event) : List Event :=
  t.toList.filter Event.host

-- spec EXEC-8 6da4882c137a5c66
/-- The four stops of a strand that has not completed and takes no further
step: it waits legally; it has met resource exhaustion; its execution has
ended; or it is stuck, its next step not being defined. -/
inductive Stop where
  | waits (w : Wait)
  | exhausted
  | ended
  | stuck (why : String)
  deriving DecidableEq, Repr

end Kernel
