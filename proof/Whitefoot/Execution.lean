import Whitefoot.Strand

/-!
# Events, inputs, races and stops (EXEC-4, EXEC-7, EXEC-8)

An execution's trace lists the events its steps made, in the order the steps
executed. Happens-before and races are read from the trace; the inputs are
what the machine is given; a strand that takes no further step is in one of
four stops.
-/

namespace Kernel

/-- What one step did that the definitions below read. -/
inductive EvKind where
  /-- An access the step made. -/
  | access (a : Access)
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
  /-- An atomic statement takes effect on an object: its point, a shared
  effect [SHARE-3]. -/
  | atomicEffect (o : ObjId)
  /-- An atomic statement on an object completes. -/
  | atomicEnd (o : ObjId)
  /-- A close of a handle of an object, a shared effect [SHARE-3]. -/
  | close (o : ObjId)
  /-- A handle of an object ends. -/
  | handleEnd (o : ObjId)
  /-- An object's life ends; `received` when a close receives its state. -/
  | endOfLife (o : ObjId) (received : Bool)
  /-- A host call starts, a host execution event [HOST-2]. -/
  | hostCall
  /-- A host call that does not wait takes effect, with the accesses of the
  step that makes it: its call, the outcome's production and the resumption
  in one step [HOST-2]. -/
  | hostNow (accesses : List Access)
  /-- The host produces a call's outcome and the context resumes with it. -/
  | hostOutcome
  /-- Allocations are freed by a release. -/
  | free (allocations : Nat)
  /-- A step put a reference into the whole root `r`, a binding or an
  argument: `targets` are the places it selects [REF-1], and `base` a range
  reference's base, the place its range step applies to. A reference's
  validity is read from the events after it [REF-2]. -/
  | refBind (r : Root) (targets : List Place) (base : Option Place)
  /-- The bindings `roots` leave scope, at a scope's exit or at the return of
  their activation [REF-2, STOR-3]. -/
  | scopeEnd (roots : List Root)
  /-- The execution ends. -/
  | ended
  deriving DecidableEq, Repr

/-- The event a row's record makes. -/
def RowEvent.toEvKind : RowEvent → EvKind
  | .access a _ => .access a
  | .refBind r ts b => .refBind r ts b

/-- The events of a write of `v` to `p` by an access `a`: the access, then,
for a reference written to a whole root, the places it selects. -/
def EvKind.ofWrite (a : Access) (p : Place) (v : Held) : List EvKind :=
  (RowEvent.ofWrite a p v).map RowEvent.toEvKind

/-- An event, with the strand whose step made it and the origin of the
activation that made it (`Frame.origin`). -/
structure Event where
  strand : StrandId
  kind : EvKind
  origin : StrandId
  deriving DecidableEq, Repr

namespace Event

-- spec SHARE-3 e1382698b0f57ea4
/-- Whether the event is a shared effect [SHARE-3]: an atomic statement's
point, a close, or a read or a claim of a one-word cell. -/
def shared (e : Event) : Bool :=
  match e.kind with
  | .access a => a.shared
  | .atomicEffect _ => true
  | .close _ => true
  | _ => false

/-- Whether the event is a host execution event. -/
def host (e : Event) : Bool :=
  match e.kind with
  | .hostCall => true
  | .hostNow _ => true
  | .hostOutcome => true
  | .ended => true
  | _ => false

end Event

/-- Whether one of the five orders puts event `i` before event `j` of a
trace: the order of one strand's steps; a start before every step of the
strand it starts; every step of a strand before the join that waits for it;
the one total order of shared effects; and each end of a handle of an object
before the object's end of life. Every one of them runs forward in the trace,
whose order is the order the steps executed in.

An atomic statement is one shared effect, at the step where it takes effect,
and its reads and writes of its object's state take effect at that point
[SHARE-3]. The machine makes them in the steps between that point and the
statement's completion, while no other statement holds the object, so in the
order of shared effects the completion of a statement comes before the next
statement on the same object takes effect. -/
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
         | .atomicEnd o, .atomicEffect o' => o == o'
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
  | some ⟨s, .access a, _⟩, some ⟨s', .access b, _⟩ => s != s' && a.overlaps b && (a.writes || b.writes)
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

-- spec EXEC-7 2a11fc496c29c216
/-- The inputs of an execution, exactly: the outcome the host produces for
each host call, by origin and by the count of that origin's host calls; the
order in which outstanding host operations produce their outcomes, which also
orders the host effects of different strands; the one total order of shared
effects; the order in which the handles of each object end; which of several
ends of the execution executes first; and each value a row of the operation
table or a declaration of appendix A or B states to be an input, by origin
and count. Each order lists origins in turn: a context's origin is its
strand, and a member of an overlap site has its own whether or not its
site's permission is taken (`Frame.origin`). -/
structure Inputs where
  hostOutcome : StrandId → Nat → Held := fun _ _ => .owned .unit
  hostOrder : List StrandId := []
  sharedOrder : List StrandId := []
  handleEndOrder : ObjId → List StrandId := fun _ => []
  firstEnd : List StrandId := []
  inputValue : StrandId → Nat → Held := fun _ _ => .owned .unit

-- spec EXEC-7 94f553d0810487cb
/-- The external history of an execution: its host execution events, each
with its strand, in order. With the way the execution ends this is its
observable behavior (`observable` in `Statements.lean`). -/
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
