import Whitefoot.Objects

/-!
# One step of a strand, executions and the interpreter (EXEC-5, EXEC-8, WAIT-2)

`stepStrand` is the one step function: what the next step of one strand does
to the machine, or the stop it is in. An execution is any sequence of steps
of strands that the inputs allow (`Reaches`), and the interpreter `run` takes
one of them, choosing among the strands that can step by the inputs' orders
and otherwise by strand order.
-/

namespace Kernel

/-- What a run is given besides the code: the inputs of the execution, the
trusted base's exhaustion, and the order in which a release walks the parts
of a value, which [PROV-6] fixes. -/
structure Env where
  inputs : Inputs := {}
  exhaust : Exhaust := Exhaust.never
  walk : Owned → List ObjId := Owned.handles

/-- What a step is, as far as the inputs order it: a step that is neither a
host effect nor a shared effect nor the end of a handle nor an end of the
execution is `inner`, and its interleaving is not an input. A step that ends
the execution is a host execution event of the external history as well as an
end, so it carries both `host` and `ending`: the order of host effects places
it among the host effects of every strand, and the order of ends among the
other ends. -/
inductive Effect where
  | inner
  | shared
  | host
  | handleEnd (o : ObjId)
  | ending
  deriving DecidableEq, Repr

/-- What a strand's next step gives: the machine after it, with what the
inputs order of it; or why the strand takes no step now. -/
inductive StrandStep (P : Type) where
  | next (m : Machine P) (effects : List Effect)
  | stop (s : Stop)
  | completed
  | absent

variable {C P : Type}

/-- Why a return is not defined when its results are not one for each of
its caller's destinations [FN-1]. -/
def whyResults : String := "a return whose results are not one for each destination"

/-- Why a self-tail transfer's end of the replaced activation is not defined:
a binding of it still holds a value whose release does work [FN-10]. -/
def whyTailRelease : String := "a tail transfer leaves a value whose release does work"

/-- Why an overlapped strand's host call is not defined [HOST-2, WAIT-2]. -/
def whyMemberHost : String := "an overlapped strand at a host call"

/-- Whether a held value's release does work. -/
def Held.releaseWork : Held → Bool
  | .owned v => v.releaseWork
  | .ref _ => false

/-- The store with an activation begun and its parameters bound. -/
def bindArgs (store : Store) (act : ActId) (args : List (String × Held)) : Store :=
  args.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) (store.beginActivation act)

/-- Write each place its value, in order, as a row's writes are. -/
def writeAll (m : Machine P) (s : StrandId) (holding : List ObjId) :
    List (Place × Held) → Except String (Machine P)
  | [] => .ok m
  | (p, v) :: rest =>
    match lifecycleWrite m s holding p v with
    | .ok m => writeAll m s holding rest
    | .error e => .error e

/-- The host produces the outcome `v` of strand `s`'s `call`-th host call and
writes `writes` through its arguments [HOST-2, HOST-3]: the event that fixes
them, then the writes. -/
def produce (m : Machine P) (s : StrandId) (holding : List ObjId) (call : Nat) (v : Held)
    (writes : List (Place × Held)) : Except String (Machine P) :=
  writeAll (m.emit s [.hostProduce call v (writes.map Prod.snd)]) s holding writes

/-- The strand with its running frame at another point. -/
def Strand.goto (st : Strand P) (next : P) : Strand P :=
  match st.frames with
  | f :: rest => { st with frames := { f with point := next } :: rest }
  | [] => st

-- spec WAIT-2 b9f9ca221f21ee68
/-- Start the members of an overlapped run, each a new strand in a new
activation, with a copy of its own of each cell of `cells`, a binding of
that activation: an operation's copy starts at its identity, a mark's copy
starts unmarked. -/
def startMembers (m : Machine P) (st : Strand P) (cells : List Cell) :
    List (P × List (String × Held)) → Machine P × Strand P × List StrandId
  | [] => (m, st, [])
  | (entry, args) :: rest =>
    let child := st.id ++ [st.started]
    let act : ActId := (child, 0)
    let copies : List (String × Held) := cells.map fun c =>
      (c.copy, .owned (match c.family with
        | .op identity _ => identity
        | .mark _ => Owned.bool false))
    let member : Strand P := { id := child, frames := [{ point := entry, act }], member := true }
    let m' : Machine P :=
      { m with store := bindArgs m.store act (args ++ copies), strands := m.strands ++ [member] }
    let (m'', st'', ids) := startMembers (m'.emit st.id [.start child])
      { st with started := st.started + 1 } cells rest
    (m'', st'', child :: ids)

/-- At the join of an overlapped run, combine the members' copies of one cell
into it: an operation's copies in member order, from the cell's value; a
mark's constant to the cell when some member marked it. -/
def reduceCell (m : Machine P) (s : StrandId) (holding : List ObjId) (acts : List ActId)
    (c : Cell) : Except String (Machine P) :=
  let reads := acts.map fun a => EvKind.access { kind := .read, place := Place.binding a c.copy }
  match c.family with
  | .op _ combine =>
    match m.store.get? c.cell with
    | some (.owned v0) =>
      let copies := acts.filterMap fun a =>
        match m.store.get? (Place.binding a c.copy) with
        | some (.owned w) => some w
        | _ => none
      if copies.length != acts.length then .error "a member's copy holds no value" else
      let m := m.emit s (EvKind.access { kind := .read, place := c.cell } :: reads)
      lifecycleWrite m s holding c.cell (.owned (copies.foldl combine v0))
    | _ => .error "a reduced cell that holds no value"
  | .mark constant =>
    let marked := acts.any fun a =>
      match m.store.get? (Place.binding a c.copy) with
      | some (.owned w) => w.isTrue
      | _ => false
    let m := m.emit s reads
    if marked then lifecycleWrite m s holding c.cell (.owned constant) else .ok m

/-- Reduce into every cell of a join, in order. -/
def reduceCells (m : Machine P) (s : StrandId) (holding : List ObjId) (acts : List ActId) :
    List Cell → Except String (Machine P)
  | [] => .ok m
  | c :: cs =>
    match reduceCell m s holding acts c with
    | .ok m => reduceCells m s holding acts cs
    | .error e => .error e

-- spec WAIT-2 6bb521decb5702e9
-- spec WAIT-2 37c1d559b090ed8b
-- spec HOST-2 bab4a054b1102861
-- spec HOST-2 a8b40a50f3fad47d
-- spec HOST-2 34839e3d310bb09d
-- spec FN-1 42b8249c4810e866
-- spec FN-10 04ae5dc58304ec37
-- spec FN-10 e67aa406138473d0
/-- Carry out the control a row ended with, for strand `st` whose running
frame is `f`. A call pushes an activation on the caller's own strand, so it
executes there, in order; only `start` and `overlap` begin strands, whose
steps interleave with others' (`Reaches`). A return hands its results back
together, result ordinal `i` to the caller's `i`-th destination, and a
caller names them only through those destinations [FN-1].

A host call that waits becomes outstanding and the strand waits legally
until the host produces its outcome (`produceStep`); one that does not wait
completes in its own step, its outcome produced at once. A host call that
ends the execution (`endExecution`) does not complete, and what holds after
the end is [EXEC-8]'s. Only a waiting host call ends the execution by a
call, so no overlapped member holds one [WAIT-2]: none contains a waiting
call [PAR-1, PAR-2], and the machine gives such a step no meaning.

A self-tail transfer (`tail`) captures its arguments, then runs the
activation's remaining releases in their ordinary order, then ends the
replaced activation, its bindings leaving the store (`Pending.drop`), while
the new activation's parameters already hold the captured values and its
frame takes the old one's place, so no caller continuation, result copy or
release remains and the strand's frames do not grow [FN-10]. The transfer
leaves the activation, so the contexts it started must have been joined
[WAIT-3].

A return that leaves behind a value whose release does work, in a binding of
its activation or as a result no destination receives, is not defined. This
is the model's choice until the construct table's return row [GRAM-13] gives
a return's accesses and [STOR-3, LIV-1] the releases on its edge: a handle
ends only when a close or a release consumes it [EXEC-2, EXEC-3], so a return
that dropped it would leave an object whose end of life never comes, and
chapter 2 states no step that ends it. The choice holds of every return but
the one that ends the execution, the return of the root context's last
activation [EXEC-8]; the last return of a started context or an overlapped
member leaves its activation for the join, which reads the members' copies,
and its result reaches no one. -/
def applyControl (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (ctl : Control P) (eff : List Effect) : StrandStep P :=
  let s := st.id
  let here := fun (next : P) => { f with point := next } :: callers
  match ctl with
  | .goto next => .next (m.setStrand { st with frames := here next }) eff
  | .call entry args dests resume =>
    let act : ActId := (s, st.acts)
    .next (({ m with store := bindArgs m.store act args } : Machine P).setStrand
      { st with frames := { point := entry, act, dests } :: here resume, acts := st.acts + 1 }) eff
  | .ret results =>
    let received := !callers.isEmpty && !f.dests.isEmpty
    if !f.children.isEmpty then
      .stop (.stuck "a return before the contexts its activation started are joined")
    else if s.isEmpty && callers.isEmpty then
      .next (({ m with ended := some (results.head?.getD (.owned .unit)) } : Machine P).emit s
        [.ended]) (eff ++ [.host, .ending])
    else if received && results.length != f.dests.length then
      .stop (.stuck whyResults)
    else if (m.store.activation f.act).any Held.releaseWork then
      .stop (.stuck "a return while a binding of the activation holds a value whose release does work")
    else if !received && results.any Held.releaseWork then
      .stop (.stuck "a return of a value whose release does work to no destination")
    else
      match callers with
      | g :: rest =>
        let m : Machine P := { m with store := m.store.dropActivation f.act }
        match writeAll m s st.holding (if received then f.dests.zip results else []) with
        | .ok m => .next (m.setStrand { st with frames := g :: rest }) eff
        | .error e => .stop (.stuck e)
      | [] => .next (m.setStrand { st with completed := true, frames := [] }) eff
  | .tail entry args releases =>
    if !f.children.isEmpty then
      .stop (.stuck "a tail transfer before the contexts its activation started are joined")
    else
      let act : ActId := (s, st.acts)
      .next (({ m with store := bindArgs m.store act args } : Machine P).setStrand
        { st with frames := { point := entry, act, dests := f.dests } :: callers,
                  acts := st.acts + 1,
                  pending := st.pending ++ releases.map Pending.release ++ [Pending.drop f.act] }) eff
  | .start entry args next =>
    let child := s ++ [st.started]
    let act : ActId := (child, 0)
    let started : Strand P := { id := child, frames := [{ point := entry, act }] }
    let m' : Machine P :=
      { m with store := bindArgs m.store act args, strands := m.strands ++ [started] }
    .next ((m'.emit s [.start child]).setStrand
      { st with started := st.started + 1,
                frames := { f with point := next, children := f.children ++ [child] } :: callers }) eff
  | .join next =>
    .next (m.setStrand { st with mode := .joining f.children [] next,
                                 frames := { f with children := [] } :: callers }) eff
  | .overlap members cells next =>
    let (m', st', ids) := startMembers m st cells members
    .next (m'.setStrand { st' with mode := .joining ids cells next }) eff
  | .create kind value dest next =>
    match create m s st.holding (s, st.creations) kind value dest with
    | .ok m => .next (m.setStrand { st with frames := here next, creations := st.creations + 1 }) eff
    | .error e => .stop (.stuck e)
  | .share o dest next =>
    match share m s st.holding o dest with
    | .ok m => .next (m.setStrand { st with frames := here next }) eff
    | .error e => .stop (.stuck e)
  | .close handle dest next =>
    let o := match m.store.get? handle with
      | some (.owned (.handle o)) => [Effect.shared, Effect.handleEnd o]
      | _ => []
    match close m s st.holding handle dest with
    | .ok (m, pend) =>
      .next (m.setStrand { st with frames := here next, pending := pend ++ st.pending }) (eff ++ o)
    | .error e => .stop (.stuck e)
  | .release places next =>
    .next (m.setStrand { st with frames := here next,
                                 pending := st.pending ++ places.map Pending.release }) eff
  | .atomicBegin targets next =>
    if !st.holding.isEmpty then .stop (.stuck "an atomic statement inside another")
    else
      match beginStatement m s targets.eraseDups with
      | .ok m => .next (m.setStrand { st with mode := .atomic targets.eraseDups next }) eff
      | .error e => .stop (.stuck e)
  | .atomicEnd next =>
    match completeStatement m s st.holding with
    | .ok (m, pend) =>
      .next (m.setStrand { st with holding := [], frames := here next, pending := pend ++ st.pending })
        (eff ++ st.holding.map Effect.handleEnd)
    | .error e => .stop (.stuck e)
  | .host fn args waits dest writes next =>
    let k := st.hostCalls
    if st.member then .stop (.stuck whyMemberHost)
    else if waits then
      .next ((m.emit s [.hostCall fn args k]).setStrand
        { st with mode := .host k dest writes next none, hostCalls := k + 1 }) (eff ++ [.host])
    else
      -- A host call that does not wait completes in its own step: the host
      -- produces its outcome and the context resumes with it at once.
      let v := env.inputs.hostOutcome s k
      let ws := writes.zip (env.inputs.hostWrites s k)
      match produce (m.emit s [.hostCall fn args k]) s st.holding k v ws with
      | .error e => .stop (.stuck e)
      | .ok m' =>
        match lifecycleWrite (m'.emit s [.hostResume k]) s st.holding dest v with
        | .ok m'' => .next (m''.setStrand { st with frames := here next, hostCalls := k + 1 })
            (eff ++ [.host, .host, .host])
        | .error e => .stop (.stuck e)
  | .input dest next =>
    match lifecycleWrite m s st.holding dest (env.inputs.inputValue s st.inputs) with
    | .ok m => .next (m.setStrand { st with frames := here next, inputs := st.inputs + 1 }) eff
    | .error e => .stop (.stuck e)
  | .endExecution fn args status =>
    if st.member then .stop (.stuck whyMemberHost)
    else
      .next ((({ m with ended := some status } : Machine P).emit s
        [.hostCall fn args st.hostCalls, .ended]).setStrand { st with hostCalls := st.hostCalls + 1 })
        (eff ++ [.host, .host, .ending])

-- spec EXEC-5 37d029fb801eee2f
/-- Execute the row at the running frame's point: its accesses, then its
control. A step that is not defined changes nothing: the strand is stuck. -/
def rowStep [Code C P] (c : C) (env : Env) (m : Machine P) (st : Strand P) : StrandStep P :=
  match st.frames with
  | [] => .stop (.stuck "a strand with no activation")
  | f :: callers =>
    match execRow st.holding (Code.rowAt c f.point f.act) m.store [] with
    | .stuck why => .stop (.stuck why)
    | .ok store accs ctl =>
      let m1 := ({ m with store } : Machine P).emit st.id (accs.map EvKind.access)
      applyControl env m1 st f callers ctl ((accs.filter Access.shared).map fun _ => Effect.shared)

/-- A step the strand owes: a release, or an end of life. -/
def pendingStep (env : Env) (m : Machine P) (st : Strand P) : Pending → StrandStep P
  | .release p =>
    let ends := match m.store.get? p with
      | some (.owned v) => (env.walk v).map Effect.handleEnd
      | _ => []
    match release env.walk m st.id p with
    | .ok (m, pend) => .next (m.setStrand { st with pending := pend ++ st.pending }) ends
    | .error e => .stop (.stuck e)
  | .endOfLife o r =>
    match endOfLife m st.id o r with
    | .ok (m, pend) => .next (m.setStrand { st with pending := pend ++ st.pending }) []
    | .error e => .stop (.stuck e)
  | .drop act =>
    if (m.store.activation act).any Held.releaseWork then
      .stop (.stuck whyTailRelease)
    else
      .next (({ m with store := m.store.dropActivation act } : Machine P).setStrand st) []

/-- Whether the execution has met exhaustion: the trusted base says that the
next step of some strand that has not completed meets it. -/
def Machine.exhausted (m : Machine P) (env : Env) : Bool :=
  m.strands.any fun x => !x.completed && env.exhaust x.id x.steps

-- spec EXEC-8 c5792c7f782b4389
/-- The next step of strand `s`. Once the execution has ended no strand takes
a step, so no join, release or other scope exit executes; the end is the
return of the entry, which the root context `[]` executes, a context's end
event (`Control.endExecution`), or the host's termination (`terminateStep`), and
when several could end it the first to execute does. Exhaustion, which the trusted base
decides, stops the whole execution: once it has met exhaustion, every strand
that has not completed is in that stop, whatever its step would have done
[STOR-8, SCOPE-3]. -/
def stepStrand [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) : StrandStep P :=
  match m.ended with
  | some _ => .stop .ended
  | none =>
    match m.strand? s with
    | none => .absent
    | some st =>
      if st.completed then .completed
      else if m.exhausted env then .stop .exhausted
      else
        let st := { st with steps := st.steps + 1 }
        match st.pending with
        | p :: rest => pendingStep env m { st with pending := rest } p
        | [] =>
          match st.mode with
          | .run => rowStep c env m st
          | .joining ids cells next =>
            let waiting := ids.find? fun i =>
              match m.strand? i with
              | some x => !x.completed
              | none => false
            match waiting with
            | some i => .stop (.waits (.join i))
            | none =>
              let acts : List ActId := ids.map fun i => (i, 0)
              match reduceCells (m.emit s (ids.map EvKind.join)) s st.holding acts cells with
              | .ok m' =>
                let m'' : Machine P := { m' with store := acts.foldl Store.dropActivation m'.store }
                .next (m''.setStrand (Strand.goto { st with mode := .run } next)) []
              | .error e => .stop (.stuck e)
          | .host k dest _ next produced =>
            match produced with
            | none => .stop (.waits .host)
            | some v =>
              match lifecycleWrite (m.emit s [.hostResume k]) s st.holding dest v with
              | .ok m' => .next (m'.setStrand (Strand.goto { st with mode := .run } next)) [.host]
              | .error e => .stop (.stuck e)
          | .atomic targets next =>
            let busy := targets.find? fun o =>
              m.strands.any fun x => x.id != s && x.holding.contains o
            match busy with
            | some o => .stop (.waits (.atomic o))
            | none =>
              .next ((m.emit s (targets.map EvKind.atomicEffect)).setStrand
                (Strand.goto { st with mode := .run, holding := targets } next)) [.shared]

/-- Whether an order's place gives strand `s` its turn: it names `s`, or the
order's list is used up. -/
def namesNext (s : StrandId) : Option StrandId → Bool
  | some x => x == s
  | none => true

/-- Whether the inputs say that the host terminates the execution once `n`
host effects have taken effect: `termination` names a count no greater. -/
def terminatesBy (env : Env) (n : Nat) : Bool :=
  match env.inputs.termination with
  | some (k, _) => decide (k ≤ n)
  | none => false

/-- Whether the inputs say that the host terminates the execution now. -/
def terminates (env : Env) (m : Machine P) : Bool := terminatesBy env m.hostDone

-- spec EXEC-7 2a11fc496c29c216
/-- Whether the inputs give strand `s` its turn for an effect that comes `k`
places after the effects of its kind already taken. Host effects, the steps
that end the execution among them, follow the order of host effects; shared
effects the one total order of shared effects; the ends of an object's
handles that object's order; and the ends of the execution the order of
ends. An order whose list is used up gives every strand a turn, so the
interpreter can run code under orders that name only a prefix of its
effects; a run past the end of an order is not determined by its inputs
(`OrdersCover` in `Statements.lean`). The place of the order of host effects
that the host's termination takes, and every later one, is no strand's turn
(`Inputs.termination`). -/
def inTurn (env : Env) (m : Machine P) (s : StrandId) (k : Nat) : Effect → Bool
  | .inner => true
  | .shared => namesNext s (env.inputs.sharedOrder[m.shared + k]?)
  | .host => namesNext s (env.inputs.hostOrder[m.hostDone + k]?) && !terminatesBy env (m.hostDone + k)
  | .handleEnd o =>
    match m.obj? o with
    | some ob => namesNext s ((env.inputs.handleEndOrder o)[ob.ended + k]?)
    | none => true
  | .ending => namesNext s (env.inputs.firstEnd[m.ends + k]?)

/-- Whether the inputs give strand `s` its turn for every ordered effect of
one step, taken in the machine `m` before it. A step may take several effects
of one kind, such as the ends of two handles of one object that a released
value holds: each takes its own place in its order, the `k`th of them,
counting from 0, the `k`th after the places already taken. -/
def stepInTurn (env : Env) (m : Machine P) (s : StrandId) (e : List Effect) : Bool :=
  (List.range e.length).all fun i =>
    match e[i]? with
    | some x => inTurn env m s ((e.take i).count x) x
    | none => true

/-- The machine after a step, its counts of ordered effects advanced by the
effects of each kind the step took. The count of an object's handle ends is
the object's own, which the end of each handle advances (`endHandle`). -/
def commit (m : Machine P) (e : List Effect) : Machine P :=
  { m with shared := m.shared + e.count .shared,
           hostDone := m.hostDone + e.count .host,
           ends := m.ends + e.count .ending }

-- spec EXEC-7 b51b8fe0166e0ac8
/-- A step of strand `s` that the inputs allow. An execution may take any
such step next (`Reaches`): the interleaving of steps the inputs do not order
is not an input, and nothing records where a strand executes or whether two
execute at once. -/
def stepBy [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) : Option (Machine P) :=
  match stepStrand c env m s with
  | .next m' e => if stepInTurn env m s e then some (commit m' e) else none
  | _ => none

/-- Whether the host may take a step: the execution has not ended and has
met no exhaustion. -/
def Machine.hostMay (m : Machine P) (env : Env) : Bool :=
  m.ended.isNone && !m.exhausted env

/-- The host's production of the outcome of strand `s`'s outstanding waiting
host call, when the inputs give `s` its turn in the order of host effects
[HOST-2]: the outcome and what the host writes through the call's arguments
are the inputs' (`Inputs.hostOutcome`, `Inputs.hostWrites`), the writes take
effect now, and the strand takes the outcome at its resume. A host call that
does not wait has no such step: it completes in the step that makes it
(`applyControl`). -/
def produceStep (env : Env) (m : Machine P) (s : StrandId) : Option (Machine P) :=
  match m.strand? s with
  | none => none
  | some st =>
    match st.mode with
    | .host k dest writes next none =>
      if !st.completed && stepInTurn env m s [.host] then
        let v := env.inputs.hostOutcome s k
        match produce m s st.holding k v (writes.zip (env.inputs.hostWrites s k)) with
        | .ok m' => some (commit (m'.setStrand { st with mode := .host k dest writes next (some v) }) [.host])
        | .error _ => none
      else none
    | _ => none

/-- The host's termination of the execution with its status, once as many
host effects as `termination` names have taken effect, also where no host
call is outstanding [HOST-2]. -/
def terminateStep (env : Env) (m : Machine P) : Option (Machine P) :=
  match env.inputs.termination with
  | some (k, status) =>
    if k ≤ m.hostDone then
      some (commit (({ m with ended := some status } : Machine P).emit []
        [.hostTermination status]) [.host, .ending])
    else none
  | none => none

/-- A step of a source that the inputs allow: a strand's (`stepBy`), or the
host's production of a strand's outcome or termination of the execution,
which it takes only while the execution has not ended and has met no
exhaustion. -/
def stepAt [Code C P] (c : C) (env : Env) (m : Machine P) : Source → Option (Machine P)
  | .strand s => stepBy c env m s
  | .host s => if m.hostMay env then produceStep env m s else none
  | .terminate => if m.hostMay env then terminateStep env m else none

/-- The machine at the start of an execution: the entry, in the root
context, in activation 0. -/
def Machine.start [Code C P] (c : C) (record : Bool := true) : Machine P :=
  { store := { acts := [([], 0)] },
    strands := [{ id := [], frames := [{ point := Code.entry c, act := ([], 0) }] }], record }

/-- The machines an execution of code may pass through, from `m`: each a
step of some strand or of the host that the inputs allow. -/
inductive Reaches [Code C P] (c : C) (env : Env) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : Reaches c env m m
  | step (m m' m'' : Machine P) (src : Source) :
      stepAt c env m src = some m' → Reaches c env m' m'' → Reaches c env m m''

/-- A machine at which neither a strand nor the host takes a further step. -/
def Final [Code C P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ src, stepAt c env m src = none

-- spec WAIT-2 595bf723476d9bff
/-- An unbounded execution `ms` under the schedule `sched`, which at each turn
gives the source, a strand or one of the host's steps, that tries to step, is fair when each strand that can step
at some turn either steps or stops being able to at some later turn. This is
the progress premise: a strand that does not wait, or whose host outcome has
been produced or whose joined strand has completed, eventually takes its next
step, and a begun atomic statement whose object is free eventually takes
effect. -/
def Fair [Code C P] (c : C) (env : Env) (ms : Nat → Machine P) (sched : Nat → Source) : Prop :=
  (∀ n, ms (n + 1) = (stepAt c env (ms n) (sched n)).getD (ms n)) ∧
  ∀ n s, (stepAt c env (ms n) s).isSome →
    ∃ k, n ≤ k ∧ ((sched k = s ∧ (stepAt c env (ms k) s).isSome) ∨ (stepAt c env (ms k) s).isNone)

/-- How a run of the interpreter ends. -/
inductive Outcome (P : Type) where
  /-- The execution ended with a status. -/
  | ended (status : Held) (m : Machine P)
  /-- No strand takes a further step that the inputs allow; `stops` gives the
  stop of each strand that has not completed and takes no step at all. -/
  | stopped (stops : List (StrandId × Stop)) (m : Machine P)
  /-- The run took the number of steps it was given. -/
  | outOfFuel (m : Machine P)

/-- The stop of each strand that takes no step now. -/
def stopsOf [Code C P] (c : C) (env : Env) (m : Machine P) : List (StrandId × Stop) :=
  m.strands.filterMap fun st =>
    match stepStrand c env m st.id with
    | .stop x => some (st.id, x)
    | _ => none

/-- The step the interpreter takes, one that `stepAt` allows: the host's
termination when the inputs say it terminates now; else the first strand
whose step the inputs do not order; else the first whose ordered effects are
in turn; else the host's production of the outcome of the first strand whose
production is in turn. When the inputs allow no step, the run takes none. -/
def pick [Code C P] (c : C) (env : Env) (m : Machine P) : Option (Machine P) :=
  if terminates env m then stepAt c env m .terminate
  else
    let cs := m.strands.filterMap fun st =>
      match stepStrand c env m st.id with
      | .next m' e => some (st.id, m', e)
      | _ => none
    match cs.find? (fun (_, _, e) => e.all (· == .inner)) with
    | some (_, m', e) => some (commit m' e)
    | none =>
      match cs.find? (fun (s, _, e) => stepInTurn env m s e) with
      | some (_, m', e) => some (commit m' e)
      | none => m.strands.findSome? fun st => stepAt c env m (.host st.id)

-- spec EXEC-8 cf5cf92e6d642f49
/-- Run from a machine for at most `fuel` steps. When no strand can step, the
run stops and reports each strand's stop; an execution whose strands all
wait for one another is reported so, which is not an outcome of the
program. -/
def runFrom [Code C P] (c : C) (env : Env) : Nat → Machine P → Outcome P
  | 0, m => .outOfFuel m
  | n + 1, m =>
    match m.ended with
    | some v => .ended v m
    | none =>
      match pick c env m with
      | some m' => runFrom c env n m'
      | none => .stopped (stopsOf c env m) m

/-- Run code with an environment for at most `fuel` steps; `record` keeps the
trace of events. -/
def run [Code C P] (c : C) (env : Env := {}) (fuel : Nat := 10000000) (record : Bool := true) :
    Outcome P :=
  runFrom c env fuel (Machine.start c record)

end Kernel
