import Whitefoot.GuardDispatch
import Whitefoot.Determinism
import Whitefoot.FrameHistory
import Whitefoot.PremiseForms
import Fixtures.Orders

/-!
# Scripts on `InputsDetermineContexts`, the determinism statement of part L1

Each script is code for the machine of `proof/Whitefoot`, driven by an
explicit schedule, the strands that step in order, or run over every
interleaving its inputs allow. A `#guard` fails the build when the machine
gives another outcome.

Sections 1 to 3 show that each premise of `InputsDetermineContexts` is
needed: without it two executions of the section's script differ. Sections 4
and 6 test two rules of the machine that the statement rests on: a binding
exists only while its activation does, and a share is defined only while its
object has a handle that has not ended. Section 5 tests, on the scripts of
`Examples.lean` and `Orders.lean`, the statement's conclusion and the two
statements it rests on that are hardest to prove, `StepsCommute` and
`EndIsKept`, at every state of every interleaving; its controls fail them.
Section 7 tests `SameRespectsSteps` on two pairs of machines that a comparison
of list orders, or one that leaves an object's walk out, would get wrong, and
section 8 shows that the first two premises on what a strand may touch
(`StrandsKeepApart`) are needed. Section 9 shows that safety has to be asked
of the executions the host does not terminate. Section 10 checks the
activation number an ordinary callee actually sees. A change of the machine that
breaks one of them fails the build here.

Each test below is a `Bool` and says in its comment which `Prop` of the
library it tests. The tests read any code whose points have an equality;
`Fixtures/OverlapCaseTrees.lean` runs them on the first case of automatic
overlap too.
-/

namespace Probe.Determinism

open Kernel

variable {C P : Type} [Code C P] [BEq P]

/-- The machine after the strands of `sched` each take one step the inputs
allow, in order, from the start; `none` when the inputs allow one of them no
step. -/
def after (c : C) (env : Env) (sched : List StrandId) : Option (Machine P) :=
  sched.foldlM (fun m s => stepBy c env m s) (Machine.start c)

/-- The sources that may step at a machine: each strand it has, the host's
production of each one's outcome, and the host's termination. A strand the
machine does not have takes no step (`StrandStep.absent`), and the host
produces no outcome for it, so these are all the sources `Final` asks of. -/
def sources (m : Machine P) : List StepSource :=
  m.strands.flatMap (fun st => [StepSource.strand st.id, StepSource.host st.id]) ++ [StepSource.terminate]

/-- Tests `Final`: no source has a step the inputs allow. -/
def isFinal (c : C) (env : Env) (m : Machine P) : Bool :=
  (sources m).all fun a => (stepAt c env m a).isNone

/-- Tests `OrdersCover`: each of its four comparisons. -/
def covers (env : Env) (m : Machine P) : Bool :=
  decide (m.shared ≤ env.inputs.sharedOrder.length) &&
    decide (m.hostDone ≤ env.inputs.hostOrder.length) &&
    decide (m.ends ≤ env.inputs.firstEnd.length) &&
    m.objects.all fun (o, ob) => decide (ob.ended ≤ (env.inputs.handleEndOrder o).length)

/-- The code a machine's execution ended with. -/
def endCode (m : Machine P) : Option Int :=
  match m.ended with
  | some [(.owned (.agg _ _ (.full (.int _ _ c) .nil)))] => some c
  | _ => none

/-- Whether some strand of the machine is stuck. -/
def anyStuck (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck _) => true
    | _ => false

/-- Every machine an execution under `env` may pass through from `m` within
`fuel` steps, one entry for each sequence of steps. -/
def reach (c : C) (env : Env) : Nat → Machine P → List (Machine P)
  | 0, m => [m]
  | n + 1, m =>
    m :: ((sources m).filterMap fun a => stepAt c env m a).flatMap fun m' => reach c env n m'

/-- Whether no machine an execution under `env` passes through within `fuel`
steps has a stuck strand or a race. `safe c env.unordered fuel` tests
`SafeRuns c env` within `fuel` steps; under `env` itself it tests the same of
the executions the orders of `env` allow, which section 3 shows is not
enough. -/
def safe (c : C) (env : Env) (fuel : Nat) : Bool :=
  (reach c env fuel (Machine.start c)).all fun m => !anyStuck c env m && !races m.trace

/-! ## 1. A step that is stuck in one interleaving

The root context writes `x`, starts context `[0]` with a reference to `x`,
consumes `x` and joins. `[0]` reads `x` and ends the execution. -/

def hiddenStuck : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "x"))] none (0, 2)),
    fun a => .consume (v a "x") fun _ => .finish (.goto (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p fun _ => .finish (.goto (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.endExecution "exit_now" [] (status 4)) ]
]⟩

/-- `[0]`'s end of the execution, a host call that starts and the end, takes
the first two places of the order of host effects. -/
def contextEnds : Env := { inputs := { hostOrder := [[0], [0]], firstEnd := [[0]] } }

-- `[0]` reads before the root consumes: the execution ends with 4.
#guard (after hiddenStuck contextEnds [[], [], [0], [0]]).any fun m =>
  isFinal hiddenStuck contextEnds m && covers contextEnds m && !races m.trace &&
    endCode m == some 4 &&
    history m.trace == [Event.mk [0] (.hostCall "exit_now" [] 0) [0] false, Event.mk [0] .ended [0] false]
-- The root consumes first: `[0]`'s read is stuck and makes no event, the root
-- waits at its join, and the execution never ends.
#guard (after hiddenStuck contextEnds [[], [], [], []]).any fun m =>
  isFinal hiddenStuck contextEnds m && covers contextEnds m && !races m.trace &&
    endCode m == none && history m.trace == [] && anyStuck hiddenStuck contextEnds m
-- Over all interleavings the code is not safe: one has a stuck strand.
#guard !safe hiddenStuck contextEnds.unordered 8

/-! ## 2. Exhaustion beside an end

The root context starts context `[0]` and ends the execution; `[0]` takes
inner steps, and the trusted base reports exhaustion at its third. -/

def exhaustBesideEnd : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [] (status 3)) ],
  [ fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.goto (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

def exhaustsAtThird : Env :=
  { inputs := { hostOrder := [[], []], firstEnd := [[]] }, exhaust := fun s n => s == [0] && n == 2 }

-- The root ends the execution before `[0]` has taken two steps.
#guard (after exhaustBesideEnd exhaustsAtThird [[], []]).any fun m =>
  isFinal exhaustBesideEnd exhaustsAtThird m && covers exhaustsAtThird m && !races m.trace &&
    endCode m == some 3 &&
    history m.trace == [Event.mk [] (.hostCall "exit_now" [] 0) [] false, Event.mk [] .ended [] false]
-- `[0]` takes two steps first: every strand stops for exhaustion.
#guard (after exhaustBesideEnd exhaustsAtThird [[], [0], [0]]).any fun m =>
  isFinal exhaustBesideEnd exhaustsAtThird m && covers exhaustsAtThird m && !races m.trace &&
    endCode m == none && history m.trace == [] && !anyStuck exhaustBesideEnd exhaustsAtThird m
-- No interleaving has a stuck strand or a race.
#guard safe exhaustBesideEnd exhaustsAtThird.unordered 8

/-- Tests `MeetsExhaustion`: the execution has not ended and some strand of
the machine has met resource exhaustion. -/
def meetsExhaustion (env : Env) (m : Machine P) : Bool :=
  m.ended.isNone && m.exhausted env

-- The second execution meets exhaustion and the first does not: a statement
-- that takes only executions that meet none leaves the second out.
#guard (after exhaustBesideEnd exhaustsAtThird [[], []]).any fun m =>
  !meetsExhaustion exhaustsAtThird m
#guard (after exhaustBesideEnd exhaustsAtThird [[], [0], [0]]).any fun m =>
  meetsExhaustion exhaustsAtThird m

/-! ## 3. An order that names a strand that never takes its turn

Contexts `[0]` and `[1]` each read the other's variable of the root and write
their own. A context that reads 0 goes on with an inner step; one that reads 1
reads a one-word cell, a shared effect, whose place in the order of shared
effects the inputs give to a strand that does not exist. `[0]` then ends the
execution. -/

/-- A binding of the root context's first activation. -/
def rootVar (name : String) : Place := Place.binding ([], 0) name

/-- Read `other`, write 1 to `mine`, and go on: at once when `other` held 0,
after a read of the one-word cell otherwise. -/
def crossing (mine other : String) (next : Pt) : Row Pt :=
  .read (rootVar other) fun x =>
    .write (rootVar mine) (.owned (u8 1))
      (match x with
       | .owned (.int _ _ 0) => .finish (.goto next)
       | _ => .read (rootVar "w") (handleOf fun o => .read ⟨.word o, []⟩ fun _ => .finish (.goto next)))

def blockedByOrder : Script := ⟨[
  [ fun a => .write (v a "p") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .write (v a "q") (.owned (u8 0)) (.finish (.goto (0, 2))),
    fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 3)),
    fun _ => .finish (.start (1, 0) [] none (0, 4)),
    fun _ => .finish (.start (2, 0) [] none (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => crossing "p" "q" (1, 1),
    fun _ => .finish (.endExecution "exit_now" [] (status 1)) ],
  [ fun _ => crossing "q" "p" (2, 1),
    fun _ => .finish (.ret []) ]
]⟩

def namesAnAbsentStrand : Env :=
  { inputs := { sharedOrder := [[9]], hostOrder := [[0], [0]], firstEnd := [[0]] } }

-- `[0]` steps first and ends the execution with 1.
#guard (after blockedByOrder namesAnAbsentStrand [[], [], [], [], [], [0], [0]]).any fun m =>
  isFinal blockedByOrder namesAnAbsentStrand m && covers namesAnAbsentStrand m &&
    endCode m == some 1 &&
    history m.trace == [Event.mk [0] (.hostCall "exit_now" [] 0) [0] false, Event.mk [0] .ended [0] false]
-- `[1]` steps first and completes; `[0]` then has a step the order never
-- allows, and the execution never ends.
#guard (after blockedByOrder namesAnAbsentStrand [[], [], [], [], [], [1], [1], []]).any fun m =>
  isFinal blockedByOrder namesAnAbsentStrand m && covers namesAnAbsentStrand m &&
    endCode m == none && history m.trace == [] && !anyStuck blockedByOrder namesAnAbsentStrand m
-- Under these inputs no execution has a stuck strand or a race.
#guard safe blockedByOrder namesAnAbsentStrand 12
-- With every order allowed, one has a race: both contexts' steps execute.
#guard !safe blockedByOrder namesAnAbsentStrand.unordered 12

/-! ## 4. A parameter bound with no access

The root context writes the binding `p` of the first activation of context
`[1]`, which does not exist yet, starts context `[0]`, then starts context
`[1]` with the argument `p`, 7. `[0]` reads that binding and ends the
execution with what it read.

A start binds a parameter with no access. In the machine of eb2fa8316 the
root's write was defined, no interleaving had a stuck strand or a race, and
`[0]` read 1 or 7 as the start came after or before its read. Now a binding
exists only while its activation does, and the root's write is not defined. -/

def silentBind : Script := ⟨[
  [ fun _ => .write (Place.binding ([1], 0) "p") (.owned (u8 1)) (.finish (.goto (0, 1))),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun _ => .finish (.start (2, 0) [("p", .owned (u8 7))] none (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .read (Place.binding ([1], 0) "p") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.endExecution "exit_now" [] (status n))
      | _ => .outside "not a u8" ],
  [ fun _ => .finish (.ret []) ]
]⟩

-- The root is stuck at its first step.
#guard anyStuck silentBind contextEnds (Machine.start silentBind)
#guard !safe silentBind contextEnds.unordered 10

/-- The same with no write before the start, the contexts started in the other
order: the root starts `[0]` with the argument `p`, 7, then `[1]`, which reads
that binding and ends the execution. The binding exists from the start of
`[0]`, a step of the root before it starts `[1]`. -/
def boundThenRead : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("p", .owned (u8 7))] none (0, 1)),
    fun _ => .finish (.start (2, 0) [] none (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.ret []) ],
  [ fun _ => .read (Place.binding ([0], 0) "p") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.endExecution "exit_now" [] (status n))
      | _ => .outside "not a u8" ]
]⟩

-- No interleaving has a stuck strand or a race; section 5 checks that every
-- execution ends with 7.
#guard safe boundThenRead (Env.unordered {}) 10

/-! ## 5. Over every interleaving of the fixture scripts

For a script whose executions have no stuck strand and no race, take as
inputs the orders of the execution the interpreter takes. Then, over every
interleaving those inputs allow: the final machines agree (`agree`, the
conclusion of `InputsDetermineContexts`); wherever two strands both have a
step that does not end the execution, the two steps can be taken in either
order and give the same state (`commutesAt`, `StepsCommute`); and a step that
ends the execution is the same step after another strand's step
(`endKeptAt`, `EndIsKept`). Every state of these interleavings is one an
execution with every order open reaches, of code whose executions are safe:
`Good` holds of it. -/

mutual
/-- A value as a list of numbers, one list for each value. -/
def ownedKey : Owned → List Int
  | .int bits signed value => [0, Int.ofNat bits, if signed then 1 else 0, value]
  | .float width bits => [7, Int.ofNat width, Int.ofNat bits]
  | .unit => [1]
  | .handle o => [2, Int.ofNat o.2, Int.ofNat o.1.length] ++ o.1.map Int.ofNat
  | .agg heap tag parts => [3, if heap then 1 else 0, Int.ofNat tag] ++ partsKey parts
  | .keyed entries => 8 :: sparseKey entries

def sparseKey : Sparse → List Int
  | .nil (.map numbers) => [9, if numbers then 1 else 0]
  | .nil (.filled .hole) => [11]
  | .nil (.filled (.int bits signed value)) => [12, bits, if signed then 1 else 0, value]
  | .nil (.filled (.bool b)) => [13, if b then 1 else 0]
  | .cell gap ps rest => 10 :: Int.ofNat gap :: (partsKey ps ++ sparseKey rest)

/-- Parts as a list of numbers. -/
def partsKey : Parts → List Int
  | .nil => [4]
  | .vacant rest => 5 :: partsKey rest
  | .full v rest => 6 :: (ownedKey v ++ partsKey rest)
end

def heldSame : Held → Held → Bool
  | .owned v, .owned w => ownedKey v == ownedKey w
  | .ref p ks, .ref q js => p == q && ks == js
  | .range b ps ks, .range c qs js => b == c && ps == qs && ks == js
  | _, _ => false

def listSame {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listSame p as bs
  | _, _ => false

def optHeldSame : Option Held → Option Held → Bool
  | some h, some h' => heldSame h h'
  | none, none => true
  | _, _ => false

def frameSame (f g : Frame P) : Bool :=
  f.point == g.point && f.act == g.act && f.dests == g.dests && f.children == g.children &&
    f.origin == g.origin

def modeSame : Mode P → Mode P → Bool
  | .run, .run => true
  | .joining ids cells next, .joining ids' cells' next' =>
    ids == ids' && cells.length == cells'.length && next == next'
  | .host k dest writes next produced, .host k' dest' writes' next' produced' =>
    k == k' && dest == dest' && writes == writes' && next == next' && optHeldSame produced produced'
  | .atomic o h seen next, .atomic o' h' seen' next' =>
    o == o' && h.readOnly == h'.readOnly && h.words == h'.words &&
      listSame (fun (a, k) (b, l) => heldSame a b && k == l) seen seen' && next == next'
  | _, _ => false

/-- Whether two pending actions are the same: a release by its place, since
its walk is a function the code fixes, and an end of life by its object and
receiver. -/
def pendingSame : Pending → Pending → Bool
  | .release p _, .release q _ => p == q
  | .endOfLife o r, .endOfLife o' r' => o == o' && r == r'
  | .drop a, .drop a' => a == a'
  | _, _ => false

/-- Whether two redirects are the same: which elements a cell takes is a
function the code fixes, so the elements are compared by their steps. -/
def redirectSame : CellPlaces × Place → CellPlaces × Place → Bool
  | (c, p), (c', p') =>
    c.toPlace == c'.toPlace && c.elements.map (·.steps) == c'.elements.map (·.steps) && p == p'

def strandSame (s t : Strand P) : Bool :=
  s.id == t.id && listSame frameSame s.frames t.frames && modeSame s.mode t.mode &&
    listSame pendingSame s.pending t.pending && s.holding == t.holding &&
    s.readOnly == t.readOnly && s.completed == t.completed && s.member == t.member &&
    s.starter == t.starter && listSame redirectSame s.redirect t.redirect && s.within == t.within &&
    s.withinReadOnly == t.withinReadOnly && s.resultTo == t.resultTo &&
    optHeldSame s.result t.result && s.steps == t.steps

/-- The counts of one origin, field by field. -/
def countsSame (a b : Counts) : Bool :=
  a.acts == b.acts && a.started == b.started && a.creations == b.creations &&
    a.inputs == b.inputs && a.hostCalls == b.hostCalls && a.sites == b.sites

/-- Two lists of events alike (`EventsAlike`): the same events in the same order, the roots of
a scope end in any order. -/
def eventsAlike : List Event → List Event → Bool :=
  listSame fun e e' =>
    match e.kind, e'.kind with
    | .scopeEnd rs, .scopeEnd rs' => rs.isPerm rs' && { e with kind := e'.kind } == e'
    | _, _ => e == e'

/-- Whether two machines give an object the same walk of the value it holds in
the first: a walk is a function, compared by the handles it gives there. An
object that holds no value has nothing left to walk. -/
def walkSame (m n : Machine P) (o : ObjId) (ob : Obj) : Bool :=
  match m.store.get? ⟨ob.kind.root o, []⟩, m.walk? o, n.walk? o with
  | some (.owned x), some w, some w' => w x == w' x
  | some _, w, w' => w.isSome == w'.isSome
  | none, _, _ => true

/-- Tests `Machine.Same`: the same value at each root, the same activations
that exist, the same bindings ended, the same objects with their walks
(`walkSame`) and strands, the same counts of each origin and
the same members of overlap sites, whatever the order of their lists;
the same `record`, end and counts of ordered effects; the same external
history; and alike events of each strand (`eventsAlike`), compared for every
strand that has an event in either trace, the other strands having none in
both. A root, an object and a strand are looked up by identity, which no two
entries of one list share. A cell of a join holds a function, which no test
compares: the cells of two modes are compared by their number. -/
def same (m n : Machine P) : Bool :=
  let within (a b : Store) : Bool := a.roots.all fun (r, h) =>
    match b.root? r with
    | some h' => heldSame h h'
    | none => false
  let strandsIn (a b : Machine P) : Bool := a.strands.all fun st =>
    match b.strand? st.id with
    | some st' => strandSame st st'
    | none => false
  within m.store n.store && within n.store m.store &&
    m.store.acts.all (fun a => n.store.acts.contains a) &&
    n.store.acts.all (fun a => m.store.acts.contains a) &&
    m.endedBindings.all (fun r => n.endedBindings.contains r) &&
    n.endedBindings.all (fun r => m.endedBindings.contains r) &&
    m.objects.all (fun (o, ob) => n.obj? o == some ob && walkSame m n o ob) &&
    n.objects.all (fun (o, ob) => m.obj? o == some ob) &&
    strandsIn m n && strandsIn n m &&
    m.origins.all (fun (o, k) => countsSame (n.counts o) k) &&
    n.origins.all (fun (o, k) => countsSame (m.counts o) k) &&
    m.members.all (fun x => n.members.contains x) && n.members.all (fun x => m.members.contains x) &&
    m.record == n.record && (m.ended == n.ended) &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends &&
    history m.trace == history n.trace &&
    ((m.trace.toList ++ n.trace.toList).map (·.strand)).all fun s =>
      eventsAlike (strandEvents m.trace s) (strandEvents n.trace s)

/-- The inputs whose orders are those a trace took: the origin of each shared
effect, of each host effect, of each end of a handle of each object and of
each end of the execution, in the trace's order; the orders name origins
(`inTurn`). -/
def ordersOf (t : Array Event) : Env :=
  { inputs := {
      sharedOrder := (t.toList.filter Event.shared).map (·.origin),
      hostOrder := (t.toList.filter Event.host).map (·.origin),
      handleEndOrder := fun o => t.toList.filterMap fun e =>
        match e.kind with
        | .handleEnd x => if x == o then some e.origin else none
        | _ => none,
      firstEnd := t.toList.filterMap fun e =>
        match e.kind with
        | .ended => some e.origin
        | _ => none } }

/-- The orders of the execution the interpreter takes with no order given,
under `base`'s choice at each overlap site, which they keep; by default no
site is taken. -/
def itsOrders (c : C) (base : Env := {}) : Env :=
  { ordersOf (traceOf (run c base)) with overlap := base.overlap }

/-- The choice that takes every overlap site. -/
def takeEvery : Env := { overlap := fun _ _ => true }

/-- The machines of a list, later copies of a state left out. -/
def distinct (ms : List (Machine P)) : List (Machine P) :=
  ms.foldl (fun acc m => if acc.any (same m) then acc else acc ++ [m]) []

/-- The states an execution under `env` may be in after 0, 1, … `fuel` steps
from the states of `level`, one of each. -/
def levels (c : C) (env : Env) : Nat → List (Machine P) → List (List (Machine P))
  | 0, level => [level]
  | n + 1, level =>
    level :: levels c env n
      (distinct (level.flatMap fun m => (sources m).filterMap fun a => stepAt c env m a))

/-- `innerStep` of `Determinism.lean`: a step of a source that the inputs
allow, after which the execution has not ended and the orders still cover the
machine. -/
def inner (c : C) (env : Env) (m : Machine P) (s : StepSource) : Option (Machine P) :=
  match stepAt c env m s with
  | some m' => if m'.ended.isNone && covers env m' then some m' else none
  | none => none

/-- `endStep` of `Determinism.lean`: a step of a source that the inputs allow,
that ends the execution, and after which the orders still cover the
machine. -/
def endingStep (c : C) (env : Env) (m : Machine P) (s : StepSource) : Option (Machine P) :=
  match stepAt c env m s with
  | some m' => if m'.ended.isSome && covers env m' then some m' else none
  | none => none

/-- Tests `StepsCommute` at `m`: each two sources that both have an inner
step can take the two in either order, each an inner step, to machines that
hold the same state. -/
def commutesAt (c : C) (env : Env) (m : Machine P) : Bool :=
  let ids := sources m
  ids.all fun a => ids.all fun b =>
    a == b ||
      (match inner c env m a, inner c env m b with
       | some ma, some mb =>
         (match inner c env ma b, inner c env mb a with
          | some mab, some mba => same mab mba
          | _, _ => false)
       | _, _ => true)

/-- Tests `EndIsKept` at `m`: a step of one source that ends the execution
is, after an inner step of another source, still a step that ends it, with
the same observable behavior and the same events of the ending source. -/
def endKeptAt (c : C) (env : Env) (m : Machine P) : Bool :=
  let ids := sources m
  ids.all fun a => ids.all fun b =>
    a == b ||
      (match endingStep c env m a, inner c env m b with
       | some ma, some mb =>
         (match endingStep c env mb a with
          | some mba =>
            history mba.trace == history ma.trace && (mba.ended == ma.ended) &&
              sourceEvents mba.trace a == sourceEvents ma.trace a
          | none => false)
       | _, _ => true)

/-- Whether strand `s` of a machine is a context (`IsContext`). -/
def isContext (m : Machine P) (s : StrandId) : Bool :=
  match m.strand? s with
  | some st => !st.member
  | none => false

/-- Whether strand `s` of a machine has completed (`CompletedIn`). -/
def completedIn (m : Machine P) (s : StrandId) : Bool :=
  match m.strand? s with
  | some st => st.completed
  | none => false

/-- Tests the conclusion of `InputsDetermineContexts` on the machines `ms`
that are final, that the orders cover and that meet no exhaustion: each two
have the same observable behavior, and of each context's events those of one
are a prefix of those of the other, and the same where the context completed
in both, up to the order of the roots of a scope end (`eventsAlike`). There
is at least one such machine. -/
def agree (c : C) (env : Env) (ms : List (Machine P)) : Bool :=
  let fs := ms.filter fun m => isFinal c env m && covers env m && !meetsExhaustion env m
  !fs.isEmpty && fs.all fun m => fs.all fun n =>
    history m.trace == history n.trace && (m.ended == n.ended) &&
      ((m.strands ++ n.strands).map (·.id)).all fun s =>
        !(isContext m s || isContext n s) ||
          let (l, l') := (strandEvents m.trace s, strandEvents n.trace s)
          let k := min l.length l'.length
          eventsAlike (l.take k) (l'.take k) &&
            (!(completedIn m s && completedIn n s) || l.length == l'.length)

/-- The states of every interleaving under `env`, when `fuel` steps reach the
end of each. -/
def allStates (c : C) (env : Env) (fuel : Nat) : Option (List (Machine P)) :=
  let ls := levels c env fuel [Machine.start c]
  if (ls.getLast?.map List.isEmpty).getD false then some (ls.foldl (· ++ ·) []) else none

/-- Under the orders of the interpreter's execution: the final machines
agree, and the two local properties hold at every state. -/
def confluent (c : C) (fuel : Nat) (base : Env := {}) : Bool :=
  (allStates c (itsOrders c base) fuel).any fun ms =>
    agree c (itsOrders c base) ms &&
      ms.all fun m => commutesAt c (itsOrders c base) m && endKeptAt c (itsOrders c base) m

/-- The local properties alone, at every state. -/
def locally (c : C) (fuel : Nat) : Bool :=
  (allStates c (itsOrders c) fuel).any fun ms =>
    ms.all fun m => commutesAt c (itsOrders c) m && endKeptAt c (itsOrders c) m

-- Scripts with no stuck strand and no race in any interleaving.
#guard safe twoClaims (Env.unordered {}) 16 && confluent twoClaims 24
#guard safe reduction (Env.unordered {}) 16 && confluent reduction 24
-- `reduction`'s site taken: its members run as two strands.
#guard safe reduction takeEvery.unordered 16 && confluent reduction 24 takeEvery
#guard safe frozenLastHandle (Env.unordered {}) 16 && confluent frozenLastHandle 24
#guard safe closeDuringStatement (Env.unordered {}) 20 && confluent closeDuringStatement 30
#guard safe twoHandlesInOne (Env.unordered {}) 20 && confluent twoHandlesInOne 30
#guard safe endCutsShort (Env.unordered {}) 10 && confluent endCutsShort 16
#guard confluent Orders.twoStatements 48

#guard confluent boundThenRead 12

/-- The number of pairs of inner steps of different sources that `commutesAt`
compares, over the states of every interleaving under the interpreter's
orders. -/
def pairs (c : C) (fuel : Nat) (base : Env := {}) : Nat :=
  match allStates c (itsOrders c base) fuel with
  | none => 0
  | some ms =>
    (ms.map fun m =>
      let ids := sources m
      (ids.map fun a => (ids.filter fun b =>
        a != b && (inner c (itsOrders c base) m a).isSome &&
          (inner c (itsOrders c base) m b).isSome).length).foldl (· + ·) 0).foldl (· + ·) 0

-- Each script with two strands that have inner steps at one state gives
-- `commutesAt` pairs to compare; in `endCutsShort` the end comes before any.
-- `reduction` has two strands only where its site is taken: not taken, its
-- members run in order on the root's strand.
#guard pairs reduction 24 == 0
#guard [pairs twoClaims 24, pairs reduction 24 takeEvery, pairs frozenLastHandle 24,
  pairs closeDuringStatement 30, pairs twoHandlesInOne 30, pairs Orders.twoStatements 48,
  pairs boundThenRead 12].all (· != 0)

-- Controls. Section 1's script has a stuck strand in one interleaving, and
-- under its inputs, which cover both its executions, its final machines
-- differ.
#guard (allStates hiddenStuck contextEnds 10).any fun ms =>
  !agree hiddenStuck contextEnds ms
-- The racing control of `Examples.lean`: two writes of one place in either
-- order give two states.
#guard !safe racing (Env.unordered {}) 10
#guard !locally racing 12

/-- The root context writes `x`, starts context `[0]` with a reference to it
and writes `x` again; `[0]` reads `x` and ends the execution with it. -/
def racingEnd : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "x"))] none (0, 2)),
    fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 3))),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p fun x =>
        (match x with
         | .owned (.int _ _ n) => .finish (.endExecution "exit_now" [] (status n))
         | _ => .outside "not a u8")
      | _ => .outside "not a reference" ]
]⟩

-- A step that ends the execution with what it read is another step after the
-- root's write: `endKeptAt` fails.
#guard !safe racingEnd (Env.unordered {}) 10
#guard !locally racingEnd 12

/-! ## 6. A share beside the end of an object's last handle

The root context creates a frozen object, starts context `[0]` and releases
the object's one handle. `[0]` shares the object, which it names with no
handle of its own, and ends the execution. A share makes no access and takes
no place in an order, so nothing the trace holds orders it against the end of
the handle; it is defined only while the object has a handle that has not
ended. -/

def shareBesideLastEnd : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "a") (0, 1)),
    fun _ => .finish (.start (1, 0) [] none (0, 2)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles)] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.share firstObject (v a "g") (1, 1)),
    fun _ => .finish (.endExecution "exit_now" [] (status 5)) ]
]⟩

/-- The root context ends the object's one handle, and `[0]` ends the
execution. -/
def rootEndsHandle : Env :=
  { inputs := { handleEndOrder := fun o => if o == firstObject then [[]] else [],
                hostOrder := [[0], [0]], firstEnd := [[0]] } }

-- Where the root is about to end the handle and `[0]` to share, both steps
-- are allowed and neither strand is stuck.
#guard (after shareBesideLastEnd rootEndsHandle [[], [], []]).any fun m =>
  !anyStuck shareBesideLastEnd rootEndsHandle m &&
    (stepBy shareBesideLastEnd rootEndsHandle m []).isSome &&
    (stepBy shareBesideLastEnd rootEndsHandle m [0]).isSome
-- After the end of the handle the share is not defined: a share is defined
-- only for an object that has a handle that has not ended. In the machine of
-- f33222b66 it was defined until the end of life, a step later, and the two
-- orders of the two steps gave two states.
#guard (after shareBesideLastEnd rootEndsHandle [[], [], [], []]).any fun m =>
  anyStuck shareBesideLastEnd rootEndsHandle m
#guard !safe shareBesideLastEnd rootEndsHandle.unordered 10

/-! ## 7. Two orders the state keeps that no rule gives a meaning

A store lists an activation's roots in the order their last whole writes were
made, so two members that each write a binding of their starter leave the two
in either order, and the end of the starter's activation lists the roots it
ends in that order. No rule reads the order, so `Machine.Same` compares the
roots of a scope end in any order. The walk that an object's creation gives
is state: the end of the object's life reads it, and no event records it, so
`Machine.Same` compares it. -/

/-- Tests `SameRespectsSteps` along `sched`: wherever the two machines hold
the same state, a step of the next strand from both leaves them so. -/
def respectsAlong (c : C) (env : Env) : List StrandId → Machine P → Machine P → Bool
  | [], _, _ => true
  | s :: rest, m, m' =>
    match stepBy c env m s, stepBy c env m' s with
    | some n, some n' => (!same m m' || same n n') && respectsAlong c env rest n n'
    | none, none => true
    | _, _ => !same m m'

/-- The root context calls a function that writes `x` and `y` and reaches an
overlap site whose two members each write one of them through a reference;
the function then returns, both bindings ending with its activation. -/
def membersWriteBindings : Script := ⟨[
  [ fun _ => .finish (.call (1, 0) [] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .write (v a "x") (.owned (u8 0)) (.write (v a "y") (.owned (u8 0)) (.finish (.goto (1, 1)))),
    fun a => .finish (.overlap
      [((2, 0), [("r", .ref (v a "x"))]), ((2, 0), [("r", .ref (v a "y"))])] [] (1, 2)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u8 1)) (.finish (.goto (2, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The root's return takes the one place of the order of host effects and of
the order of ends. -/
def rootReturns : Env :=
  { inputs := { hostOrder := [[]], firstEnd := [[]] }, overlap := fun _ _ => true }

/-- The machines after the two members, the first before the second and the
second before the first, each at the root's step after the join. -/
def writtenBindings : Option (Machine Pt × Machine Pt) := do
  let m ← after membersWriteBindings rootReturns [[], [], [], [0], [0], [1], [1], []]
  let m' ← after membersWriteBindings rootReturns [[], [], [], [1], [1], [0], [0], []]
  return (m, m')

/-- The machine after two more steps of the root, the returns. -/
def returned (m : Machine Pt) : Option (Machine Pt) :=
  ([[], []] : List StrandId).foldlM (fun m s => stepBy membersWriteBindings rootReturns m s) m

#guard safe membersWriteBindings rootReturns.unordered 16
#guard writtenBindings.any fun (m, m') => same m m'
#guard writtenBindings.any fun (m, m') =>
  respectsAlong membersWriteBindings rootReturns [[], []] m m'
-- `confluent` keeps one of the states `same` relates, so it does not see two
-- schedules that part later: the two final machines are compared here.
#guard writtenBindings.any fun (m, m') =>
  match returned m, returned m' with
  | some n, some n' => isFinal membersWriteBindings rootReturns n &&
      isFinal membersWriteBindings rootReturns n' && agree membersWriteBindings rootReturns [n, n']
  | _, _ => false

/-- The machine with the roots of each scope end of its trace changed. -/
def endsChanged (f : List Root → List Root) (m : Machine Pt) : Machine Pt :=
  { m with trace := m.trace.map fun e =>
      match e.kind with
      | .scopeEnd rs => { e with kind := .scopeEnd (f rs) }
      | _ => e }

-- `same` ignores the order of the roots of a scope end alone, not the roots.
#guard (writtenBindings.bind fun (m, _) => returned m).any fun n =>
  same n (endsChanged List.reverse n) && !same n (endsChanged List.tail n) &&
    !same n (endsChanged (fun rs => rs ++ rs.take 1) n)

/-- The root context creates a one-word cell and two frozen objects, starts
context `[0]`, which claims the cell, and reads the cell; the value it read
chooses the walk its creation of a third object gives, the two handles that
object's value holds in one order or the other. -/
def walkByWord : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .frozen Owned.handles (u8 1) (v a "a") (0, 2)),
    fun a => .finish (.create .frozen Owned.handles (u8 2) (v a "b") (0, 3)),
    fun _ => .finish (.start (1, 0) [] none (0, 4)),
    fun a => .read ⟨.word firstObject, []⟩ fun x =>
      .consume (v a "a") fun h => .consume (v a "b") fun k =>
        match x, h, k with
        | .owned (.int _ _ n), .owned h, .owned k =>
          .finish (.create .frozen (if n == 0 then Owned.handles else fun w => w.handles.reverse)
            (Owned.agg false 0 (.full h (.full k .nil))) (v a "f") (0, 5))
        | _, _, _ => .outside "not two handles",
    fun _ => .finish (.join (0, 6)),
    fun a => .finish (.scopeExit [] [(v a "f", Owned.handles)] (0, 7)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .claim ⟨.word firstObject, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The machines after the root reads the cell before `[0]`'s claim, and
after it, each at the root's step after the join. -/
def walkMachines : Option (Machine Pt × Machine Pt) := do
  let m ← after walkByWord (Env.unordered {}) [[], [], [], [], [], [0], [0], [], []]
  let m' ← after walkByWord (Env.unordered {}) [[], [], [], [], [0], [0], [], [], []]
  return (m, m')

#guard safe walkByWord (Env.unordered {}) 20
-- Each execution takes the root's exit, the release of `f`, the end of its
-- life and the release of the value it held.
#guard walkMachines.any fun (m, m') =>
  let ends := fun m => ([[], [], [], []] : List StrandId).foldlM
    (fun m s => stepBy walkByWord (Env.unordered {}) m s) m
  match ends m, ends m' with
  | some n, some n' => strandEvents n.trace [] != strandEvents n'.trace []
  | _, _ => false
-- So the two machines, which differ in that walk alone, are not the same.
#guard walkMachines.any fun (m, m') => !same m m'
#guard walkMachines.any fun (m, m') =>
  respectsAlong walkByWord (Env.unordered {}) [[], [], [], []] m m'

/-! ## 8. The premises on what a strand may touch

Under the same inputs, which cover both, two final executions of safe code
differ here even where the roots of a scope end are compared in any order.
Each of the first two scripts fails one of the two premises on the code in
`StrandsKeepApart` and meets the other, and meets the two on the count of
handles (`rules`). In the first a guard names a one-word cell, tests false and
reads the cell again, by a step that no input orders. In the second a context
is started with a reference, and writes a binding beside the end of its scope.
The last script meets all four, and its steps commute. -/

/-- The control each row ends with that a strand may execute at some machine
of `ms`. -/
def controlsAt (c : C) (ms : List (Machine P)) : List (Control P) :=
  ms.flatMap fun m => m.strands.filterMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ ctl => some ctl
      | .stuck _ => none
    | _, _, _ => none

/-- Tests four premises of `StrandsKeepApart` at the machines of the script's
interleavings, with every order open and no termination by the host:
`StartArgsAreValues` and `GuardsNameNoWord` on the rows a strand may execute
there, then `HandlesCountedIn` and `StoredHandlesLive`. -/
def rules (c : C) (env : Env) (fuel : Nat) : Option (List Bool) :=
  (allStates c env.unterminated.unordered fuel).map fun ms =>
    let ctls := controlsAt c ms
    [ ctls.all fun ctl => match ctl with
        | .start _ args _ _ _ => args.all fun a => match a.2 with | .owned _ => true | _ => false
        | _ => true,
      ctls.all fun ctl => match ctl with
        | .atomicBegin _ h _ => h.words.isEmpty
        | _ => true,
      ms.all handlesCountedAt, ms.all storedHandlesLiveB ]

/-- The machine after `sched` and then, `fuel` times at most, a step of the
first source that has one. -/
def finishedAfter (c : C) (env : Env) (sched : List StrandId) (fuel : Nat) : Option (Machine P) :=
  (after c env sched).map fun m =>
    (List.range fuel).foldl (fun m _ => ((sources m).findSome? fun a => stepAt c env m a).getD m) m

/-- Whether two executions under `env` end, are covered by its orders, and do
not agree even up to the order of the roots of a scope end. -/
def part (c : C) (env : Env) (m m' : Option (Machine P)) : Bool :=
  match m, m' with
  | some m, some m' => [m, m'].all (fun m => isFinal c env m && covers env m && m.ended.isSome) &&
      !agree c env [m, m']
  | _, _ => false

/-- The root waits at a statement on `s` until the word `w` it read is 1 or
the state is 1. The started context claims the word, making it 1, and then
executes a statement on `s` that makes the state 1. -/
def guardReadsAgain : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.share o (v a "s2") (0, 4))),
    fun a => .consume (v a "w2") fun h => .consume (v a "s2") fun g =>
      .finish (.start (1, 0) [("w", h), ("s", g)] none (0, 5)),
    fun a => .read (v a "s") (handleOf fun o => .read (v a "w") (handleOf fun wo =>
      .finish (.atomicBegin o
        { words := [⟨.word wo, []⟩],
          test := fun vs => match vs with
            | [.owned (.int _ _ 1)] => .result true
            | _ => .read ⟨.state o, []⟩ fun x => .result (heldSame x (.owned (u8 1))) } (0, 6)))),
    fun _ => .finish (.atomicEnd (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (1, 2))),
    fun a => .read (v a "s") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (1, 3)))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles), (v a "s", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The orders of the execution in which, after `[0]`'s claim, the root tests
the guard, finds it false and goes back to the word, which it reads again
after `[0]`'s statement. -/
def guardOrder : Env :=
  ordersOf (((finishedAfter guardReadsAgain (Env.unordered {})
    (List.replicate 7 [] ++ [[0], [], [0], [0], [0]]) 24).map (·.trace)).getD #[])

#guard guardOrder.inputs.sharedOrder == [[], [0], [0], [], []]
#guard safe guardReadsAgain (Env.unordered {}) 24
-- Under those orders the root may also test first after `[0]`'s statement: the
-- test is true, and it takes effect without a second read.
#guard part guardReadsAgain guardOrder
  (finishedAfter guardReadsAgain guardOrder (List.replicate 7 [] ++ [[0], []]) 24)
  (finishedAfter guardReadsAgain guardOrder (List.replicate 7 [] ++ [[0], [0], [0], [0]]) 24)
#guard rules guardReadsAgain guardOrder 40 == some [true, false, true, true]

/-- The root calls a function that writes `x`, starts a context with a
reference to `x` and ends the scope of `x`, its own binding, while the context
writes `x`. A scope's end is no access, so the two make no race. -/
def writeBesideScopeEnd : Script := ⟨[
  [ fun _ => .finish (.call (1, 0) [] [] (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (1, 1))),
    fun a => .finish (.start (2, 0) [("r", .ref (v a "x"))] none (1, 2)),
    fun _ => .finish (.scopeExit ["x"] [] (1, 3)),
    fun _ => .finish (.join (1, 4)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u8 1)) (.finish (.goto (2, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

#guard safe writeBesideScopeEnd rootReturns.unordered 16
-- The function's exit comes before the context's write, or after it: the
-- write makes `x` a binding the function's return ends once more.
#guard part writeBesideScopeEnd rootReturns
  (finishedAfter writeBesideScopeEnd rootReturns [[], [], [], [], [0]] 16)
  (finishedAfter writeBesideScopeEnd rootReturns [[], [], [], [0], []] 16)
#guard rules writeBesideScopeEnd rootReturns 16 == some [false, true, true, true]

/-- The root shares an object while a context ends another handle of it: both
steps change the object's count of handles. -/
def shareBesideHandleEnd : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "c") (0, 4))),
    fun _ => .finish (.join (0, 5)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles), (v a "c", Owned.handles)] (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

-- The two steps are not independent (`StepLabel.Independent`), since one ends
-- a handle of the object the other shares, and still commute.
#guard safe shareBesideHandleEnd (Env.unordered {}) 24
#guard locally shareBesideHandleEnd 24
#guard pairs shareBesideHandleEnd 24 != 0
#guard rules shareBesideHandleEnd {} 24 == some [true, true, true, true]

/-! ## 9. A race that the host's termination hides

The host terminates the execution before any host effect of a strand, so no
strand's host effect ever has a turn. The root reaches a site whose two
members each read the binding the other writes, write their own, and go on by
an inner step where they read 0 and by a host call where they read 1. The
member that steps second reads 1, and its host call has no turn: its step is
none, no event shows its accesses, and no execution has a race. -/

/-- Read the target of `other`, write 1 to the target of `mine`, and go on: by
an inner step when the read gave 0, by a host call that does not wait
otherwise. -/
def membersCross : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.write (v a "y") (.owned (u8 0)) (.finish (.goto (0, 1)))),
    fun a => .finish (.overlap
      [((1, 0), [("mine", .ref (v a "x")), ("other", .ref (v a "y"))]),
       ((1, 0), [("mine", .ref (v a "y")), ("other", .ref (v a "x"))])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "mine") fun q => .read (v a "other") fun r =>
      match q, r with
      | .ref q _, .ref r _ => .read r fun x => .write q (.owned (u8 1))
          (match x with
           | .owned (.int _ _ 0) => .finish (.goto (1, 1))
           | _ => .finish (.host "now" [] false (v a "t") [] (1, 1)))
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The host terminates the execution at the first place of the order of host
effects, and every site is taken. -/
def terminatesFirst : Env :=
  { inputs := { termination := some (0, status 7), hostOrder := [[]], firstEnd := [[]] },
    overlap := fun _ _ => true }

#guard safe membersCross terminatesFirst.unordered 12
#guard rules membersCross terminatesFirst 12 == some [true, true, true, true]
-- The two members' steps are both allowed and neither is after the other.
#guard (allStates membersCross terminatesFirst 12).any fun ms =>
  ms.any fun m => !commutesAt membersCross terminatesFirst m
-- Where the host does not terminate the execution, the race shows.
#guard !safe membersCross { terminatesFirst with
  inputs := { terminatesFirst.inputs with termination := none } }.unordered 12

/-! ## 10. A row can observe the activation counter

The extra helper calls here are ordinary, deliberately charged calls.
They model the cost of incorrectly charging failed attempts. The
observable difference already exists before comparing event histories.
-/

private def parityAfter (helpers : Nat) : Script := ⟨[
  ((List.range helpers).map fun i => fun _ => Row.finish (.call (1, 0) [] [] (0, i + 1))) ++
    [ fun a => .finish (.call (2, 0) [] [v a "byte"] (0, helpers + 1)),
      fun a => .read (v a "byte") fun h => match h with
        | .owned (.int 8 false n) => .finish (.ret [statusOwned n])
        | _ => .outside "missing parity byte" ],
  [ fun _ => .finish (.ret []) ],
  [ fun a => .finish (.ret [u8 (Int.ofNat (a.2 % 2))]) ]
]⟩

private def dispatchedParity (helpers : Nat) (record : Bool) : Option (Nat × Int) := do
  let c := parityAfter helpers
  let env : Env := { inputs := { hostOrder := [[]], firstEnd := [[]] } }
  let start := Machine.start c record
  let called ← (List.range (2 * helpers + 1)).foldlM (fun m _ => stepBy c env m []) start
  let frame ← (called.strand? []).bind (·.frames.head?)
  guard (frame.point == (2, 0) && frame.act.1 == [])
  let returned ← stepBy c env called []
  let some (.owned (.int 8 false byte)) := returned.store.get? (v ([], 0) "byte") | none
  let ended ← stepBy c env returned []
  guard (ended.ended == some [status byte] && ended.record == record)
  return (frame.act.2, byte)

#guard [false, true].all fun record =>
  dispatchedParity 1 record == some (2, 0) &&
  dispatchedParity 2 record == some (3, 1) &&
  dispatchedParity 3 record == some (4, 0)

/-- Tail transfer to the same point changes the installation before
the pending drop runs. There is no intermediate empty stack. -/
private def tailBirth (record : Bool) : Option Bool := do
  let c : Script := ⟨[[fun _ => .finish (.tail (0, 0) [] [])]]⟩
  let env : Env := { inputs := {} }
  let m := Machine.start c record
  let n ← stepBy c env m []
  let done ← stepBy c env n []
  let old : FrameSlot := ⟨[], 0, ([], 0)⟩
  let fresh : FrameSlot := ⟨[], 0, ([], 1)⟩
  let st ← n.strand? []
  let top ← fresh.frame? n
  return top.point == (0, 0) && !st.pending.isEmpty &&
    old.born? [m] == some 0 && (old.born? [n, m]).isNone &&
    fresh.born? [n, m] == some 1 && fresh.born? [done, n, m] == some 1 &&
    (old.born? [done, n, m]).isNone

#guard [false, true].all fun record => tailBirth record == some true

/-- Exercise the counter boundary with two actual call and return
steps. The script itself has no guard. Only the allocation component
is published here, independently of stack and event publication. -/
private def allocationBoundary (record : Bool) : Option Bool := do
  let c := parityAfter 1
  let env : Env := { inputs := {} }
  let start := Machine.start c record
  let called ← stepBy c env start []
  let returned ← stepBy c env called []
  let base := start.counts []
  let final := returned.counts []
  let used ← GuardAllocation.between? base final
  let other := start.setCounts [0] { acts := 9, inputs := 3, hostCalls := 4 }
  let published ← used.publish? other []
  let stale := other.setCounts [] { base with sites := base.sites + 1 }
  return (called.counts []).acts == 2 && final.acts == 2 &&
    (other.counts []).acts == 1 && (published.counts []).acts == 2 &&
    (published.counts [0]).acts == 9 && (published.counts [0]).inputs == 3 &&
    (published.counts [0]).hostCalls == 4 && (used.publish? published []).isNone &&
    (used.publish? stale []).isNone &&
    (GuardAllocation.between? base { final with inputs := 1 }).isNone &&
    (GuardAllocation.between? base { final with hostCalls := 1 }).isNone &&
    (GuardAllocation.between? final base).isNone

#guard [false, true].all fun record => allocationBoundary record == some true

example {P C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    {s : StrandId} {st : Strand P} {f : Frame P} {below : List (Frame P)}
    {out : Store} {events : List RowEvent} {entry resume : P}
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.call entry [] [] resume)) :
    history n.trace = history m.trace ∧
      (GuardAllocation.between? (m.counts f.origin) (n.counts f.origin)).isSome = true :=
  (GuardAllocation.call step found empty mode stack row).checked

-- Even if two cuts have equal machine contents, they must agree on
-- the entire prior history to identify the same installation.
example {P : Type} {slot : FrameSlot} {m n : Machine P}
    {before later final : List (Machine P)}
    (first : slot.InstalledAt m before final) (second : slot.InstalledAt n later final) :
    m = n ∧ before = later :=
  List.cons.inj (first.unique second)

end Probe.Determinism
