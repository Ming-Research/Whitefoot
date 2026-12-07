import Fixtures.Orders

/-!
# Scripts on `InputsDetermineContexts`, the determinism statement of part L1

Each script is code for the machine of `proof/Whitefoot`, driven by an explicit
schedule: the strands that step, in order. A `#guard` fails the check of this
file when the machine gives another outcome. `README.md` beside this file says
what each script is for, what its guards would have to give to reject the
reading it tests, and at which commits each section was checked: section 4 is
written for the machine with the change the record proposes, and the record
gives what the machine without it gave.
-/

namespace Probe.Determinism

open Kernel

/-- The machine after the strands of `sched` each take one step the inputs
allow, in order, from the start; `none` when the inputs allow one of them no
step. -/
def after (c : Script) (env : Env) (sched : List StrandId) : Option (Machine Pt) :=
  sched.foldlM (fun m s => stepBy c env m s) (Machine.start c)

/-- `Final`, for the strands the machine has: none has a step the inputs
allow. A strand the machine does not have takes no step. -/
def isFinal (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  m.strands.all fun st => (stepBy c env m st.id).isNone

/-- `OrdersCover` as a test. -/
def covers (env : Env) (m : Machine Pt) : Bool :=
  decide (m.shared ≤ env.inputs.sharedOrder.length) &&
    decide (m.hostDone ≤ env.inputs.hostOrder.length) &&
    decide (m.ends ≤ env.inputs.firstEnd.length) &&
    m.objects.all fun (o, ob) => decide (ob.ended ≤ (env.inputs.handleEndOrder o).length)

/-- The code a machine's execution ended with. -/
def endCode (m : Machine Pt) : Option Int :=
  match m.ended with
  | some (.owned (.agg _ _ (.full (.int _ _ c) .nil))) => some c
  | _ => none

/-- Whether some strand of the machine is stuck. -/
def anyStuck (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck _) => true
    | _ => false

/-- The inputs with no order and a trusted base that reports no exhaustion:
every step a strand has is allowed. It is `Env.unordered` of `Statement.lean`,
written again here because the two files are checked apart. -/
def free (env : Env) : Env :=
  { env with
    inputs := { env.inputs with hostOrder := [], sharedOrder := [],
                                handleEndOrder := fun _ => [], firstEnd := [] },
    exhaust := Exhaust.never }

/-- Every machine an execution under `env` may pass through from `m` within
`fuel` steps, one entry for each sequence of steps. -/
def reach (c : Script) (env : Env) : Nat → Machine Pt → List (Machine Pt)
  | 0, m => [m]
  | n + 1, m =>
    m :: (m.strands.filterMap fun st => stepBy c env m st.id).flatMap fun m' => reach c env n m'

/-- Whether no machine an execution under `env` passes through within `fuel`
steps has a stuck strand or a race. -/
def safe (c : Script) (env : Env) (fuel : Nat) : Bool :=
  (reach c env fuel (Machine.start c)).all fun m => !anyStuck c env m && !races m.trace

/-! ## 1. A step that is stuck in one interleaving

The root context writes `x`, starts context `[0]` with a reference to `x`,
consumes `x` and joins. `[0]` reads `x` and ends the execution. -/

def hiddenStuck : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "x"))] (0, 2)),
    fun a => .consume (v a "x") fun _ => .finish (.goto (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p => .read p fun _ => .finish (.goto (1, 1))
      | _ => .outside "not a reference",
    fun _ => .finish (.endExecution (status 4)) ]
]⟩

def contextEnds : Env := { inputs := { hostOrder := [[0]], firstEnd := [[0]] } }

-- `[0]` reads before the root consumes: the execution ends with 4.
#guard (after hiddenStuck contextEnds [[], [], [0], [0]]).any fun m =>
  isFinal hiddenStuck contextEnds m && covers contextEnds m && !races m.trace &&
    endCode m == some 4 && history m.trace == [Event.mk [0] .ended]
-- The root consumes first: `[0]`'s read is stuck and makes no event, the root
-- waits at its join, and the execution never ends.
#guard (after hiddenStuck contextEnds [[], [], [], []]).any fun m =>
  isFinal hiddenStuck contextEnds m && covers contextEnds m && !races m.trace &&
    endCode m == none && history m.trace == [] && anyStuck hiddenStuck contextEnds m
-- Over all interleavings the code is not safe: one has a stuck strand.
#guard !safe hiddenStuck (free contextEnds) 8

/-! ## 2. Exhaustion beside an end

The root context starts context `[0]` and ends the execution; `[0]` takes
inner steps, and the trusted base reports exhaustion at its third. -/

def exhaustBesideEnd : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] (0, 1)),
    fun _ => .finish (.endExecution (status 3)) ],
  [ fun _ => .finish (.goto (1, 1)),
    fun _ => .finish (.goto (1, 2)),
    fun _ => .finish (.ret none) ]
]⟩

def exhaustsAtThird : Env :=
  { inputs := { hostOrder := [[]], firstEnd := [[]] }, exhaust := fun s n => s == [0] && n == 2 }

-- The root ends the execution before `[0]` has taken two steps.
#guard (after exhaustBesideEnd exhaustsAtThird [[], []]).any fun m =>
  isFinal exhaustBesideEnd exhaustsAtThird m && covers exhaustsAtThird m && !races m.trace &&
    endCode m == some 3 && history m.trace == [Event.mk [] .ended]
-- `[0]` takes two steps first: every strand stops for exhaustion.
#guard (after exhaustBesideEnd exhaustsAtThird [[], [0], [0]]).any fun m =>
  isFinal exhaustBesideEnd exhaustsAtThird m && covers exhaustsAtThird m && !races m.trace &&
    endCode m == none && history m.trace == [] && !anyStuck exhaustBesideEnd exhaustsAtThird m
-- No interleaving has a stuck strand or a race.
#guard safe exhaustBesideEnd (free exhaustsAtThird) 8

/-- Whether some strand of the machine has met resource exhaustion. -/
def meetsExhaustion (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .stop .exhausted => true
    | _ => false

-- The second execution meets exhaustion and the first does not: a statement
-- that takes only executions that meet none leaves the second out.
#guard (after exhaustBesideEnd exhaustsAtThird [[], []]).any fun m =>
  !meetsExhaustion exhaustBesideEnd exhaustsAtThird m
#guard (after exhaustBesideEnd exhaustsAtThird [[], [0], [0]]).any fun m =>
  meetsExhaustion exhaustBesideEnd exhaustsAtThird m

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
    fun a => .finish (.create .word (u8 0) (v a "w") (0, 3)),
    fun _ => .finish (.start (1, 0) [] (0, 4)),
    fun _ => .finish (.start (2, 0) [] (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun _ => crossing "p" "q" (1, 1),
    fun _ => .finish (.endExecution (status 1)) ],
  [ fun _ => crossing "q" "p" (2, 1),
    fun _ => .finish (.ret none) ]
]⟩

def namesAnAbsentStrand : Env :=
  { inputs := { sharedOrder := [[9]], hostOrder := [[0]], firstEnd := [[0]] } }

-- `[0]` steps first and ends the execution with 1.
#guard (after blockedByOrder namesAnAbsentStrand [[], [], [], [], [], [0], [0]]).any fun m =>
  isFinal blockedByOrder namesAnAbsentStrand m && covers namesAnAbsentStrand m &&
    endCode m == some 1 && history m.trace == [Event.mk [0] .ended]
-- `[1]` steps first and completes; `[0]` then has a step the order never
-- allows, and the execution never ends.
#guard (after blockedByOrder namesAnAbsentStrand [[], [], [], [], [], [1], [1], []]).any fun m =>
  isFinal blockedByOrder namesAnAbsentStrand m && covers namesAnAbsentStrand m &&
    endCode m == none && history m.trace == [] && !anyStuck blockedByOrder namesAnAbsentStrand m
-- Under these inputs no execution has a stuck strand or a race.
#guard safe blockedByOrder namesAnAbsentStrand 12
-- With every order allowed, one has a race: both contexts' steps execute.
#guard !safe blockedByOrder (free namesAnAbsentStrand) 12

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
    fun _ => .finish (.start (1, 0) [] (0, 2)),
    fun _ => .finish (.start (2, 0) [("p", .owned (u8 7))] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun _ => .read (Place.binding ([1], 0) "p") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.endExecution (status n))
      | _ => .outside "not a u8" ],
  [ fun _ => .finish (.ret none) ]
]⟩

-- The root is stuck at its first step.
#guard anyStuck silentBind contextEnds (Machine.start silentBind)
#guard !safe silentBind (free contextEnds) 10

/-- The same with no write before the start, the contexts started in the other
order: the root starts `[0]` with the argument `p`, 7, then `[1]`, which reads
that binding and ends the execution. The binding exists from the start of
`[0]`, a step of the root before it starts `[1]`. -/
def boundThenRead : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [("p", .owned (u8 7))] (0, 1)),
    fun _ => .finish (.start (2, 0) [] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun _ => .finish (.ret none) ],
  [ fun _ => .read (Place.binding ([0], 0) "p") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.endExecution (status n))
      | _ => .outside "not a u8" ]
]⟩

-- No interleaving has a stuck strand or a race; section 5 checks that every
-- execution ends with 7.
#guard safe boundThenRead (free {}) 10

/-! ## 5. Over every interleaving of the fixture scripts

For a script whose executions have no stuck strand and no race, take as
inputs the orders of the execution the interpreter takes. Then, over every
interleaving those inputs allow: the final machines agree (`agree`, the
conclusion of the corrected statement), and wherever two strands both have a
step that does not end the execution, the two steps can be taken in either
order and give the same state (`commutesAt`), and a step that ends the
execution is the same step after another strand's step (`endKeptAt`). These
are the local properties the proof would rest on. -/

mutual
/-- A value as a list of numbers, one list for each value. -/
def ownedKey : Owned → List Int
  | .int bits signed value => [0, Int.ofNat bits, if signed then 1 else 0, value]
  | .unit => [1]
  | .handle o => [2, Int.ofNat o.2, Int.ofNat o.1.length] ++ o.1.map Int.ofNat
  | .agg heap tag parts => [3, if heap then 1 else 0, Int.ofNat tag] ++ partsKey parts

/-- Parts as a list of numbers. -/
def partsKey : Parts → List Int
  | .nil => [4]
  | .vacant rest => 5 :: partsKey rest
  | .full v rest => 6 :: (ownedKey v ++ partsKey rest)
end

def heldSame : Held → Held → Bool
  | .owned v, .owned w => ownedKey v == ownedKey w
  | .ref p, .ref q => p == q
  | _, _ => false

def listSame {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listSame p as bs
  | _, _ => false

def frameSame (f g : Frame Pt) : Bool :=
  f.point == g.point && f.act == g.act && f.dest == g.dest && f.children == g.children

def modeSame : Mode Pt → Mode Pt → Bool
  | .run, .run => true
  | .joining ids cells next, .joining ids' cells' next' =>
    ids == ids' && cells.length == cells'.length && next == next'
  | .host dest next, .host dest' next' => dest == dest' && next == next'
  | .atomic targets next, .atomic targets' next' => targets == targets' && next == next'
  | _, _ => false

def pendingSame : Pending → Pending → Bool
  | .release p, .release q => p == q
  | .endOfLife o r, .endOfLife o' r' => o == o' && r == r'
  | _, _ => false

def strandSame (s t : Strand Pt) : Bool :=
  s.id == t.id && listSame frameSame s.frames t.frames && modeSame s.mode t.mode &&
    listSame pendingSame s.pending t.pending && s.holding == t.holding &&
    s.completed == t.completed && s.member == t.member && s.acts == t.acts &&
    s.creations == t.creations && s.steps == t.steps && s.started == t.started &&
    s.hostCalls == t.hostCalls && s.inputs == t.inputs

/-- Whether two machines hold the same state: the same value at each root, the
same activations that exist, the same objects and strands, whatever the order
of their lists, the same counts and end, the same external history and the
same events of each strand. It tests the equivalence `eqv` of the record's
division of the proof. -/
def same (m n : Machine Pt) : Bool :=
  let within (a b : Store) : Bool := a.roots.all fun (r, h) =>
    match b.root? r with
    | some h' => heldSame h h'
    | none => false
  within m.store n.store && within n.store m.store &&
    m.store.acts.all (fun a => n.store.acts.contains a) &&
    n.store.acts.all (fun a => m.store.acts.contains a) &&
    m.objects.all (fun (o, ob) => n.obj? o == some ob) &&
    n.objects.all (fun (o, ob) => m.obj? o == some ob) &&
    m.strands.all (fun st =>
      match n.strand? st.id with
      | some st' => strandSame st st'
      | none => false) &&
    n.strands.all (fun st => (m.strand? st.id).isSome) &&
    m.shared == n.shared && m.hostDone == n.hostDone && m.ends == n.ends &&
    m.ended.isSome == n.ended.isSome && endCode m == endCode n &&
    history m.trace == history n.trace &&
    m.strands.all (fun st => strandEvents m.trace st.id == strandEvents n.trace st.id)

/-- The inputs whose orders are those a trace took: the strand of each shared
effect, of each host effect, of each end of a handle of each object and of
each end of the execution, in the trace's order. -/
def ordersOf (t : Array Event) : Env :=
  { inputs := {
      sharedOrder := (t.toList.filter Event.shared).map (·.strand),
      hostOrder := (t.toList.filter Event.host).map (·.strand),
      handleEndOrder := fun o => t.toList.filterMap fun e =>
        match e.kind with
        | .handleEnd x => if x == o then some e.strand else none
        | _ => none,
      firstEnd := t.toList.filterMap fun e =>
        match e.kind with
        | .ended => some e.strand
        | _ => none } }

/-- The orders of the execution the interpreter takes with no order given. -/
def itsOrders (c : Script) : Env := ordersOf (traceOf (run c))

/-- The machines of a list, later copies of a state left out. -/
def distinct (ms : List (Machine Pt)) : List (Machine Pt) :=
  ms.foldl (fun acc m => if acc.any (same m) then acc else acc ++ [m]) []

/-- The states an execution under `env` may be in after 0, 1, … `fuel` steps
from the states of `level`, one of each. -/
def levels (c : Script) (env : Env) : Nat → List (Machine Pt) → List (List (Machine Pt))
  | 0, level => [level]
  | n + 1, level =>
    level :: levels c env n
      (distinct (level.flatMap fun m => m.strands.filterMap fun st => stepBy c env m st.id))

/-- A step of a strand that the inputs allow and that does not end the
execution. -/
def inner (c : Script) (env : Env) (m : Machine Pt) (s : StrandId) : Option (Machine Pt) :=
  match stepBy c env m s with
  | some m' => if m'.ended.isSome then none else some m'
  | none => none

/-- From `m`, each two strands that both have a step that does not end the
execution, within the orders, can take the two in either order, to the same
state. -/
def commutesAt (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  let ids := m.strands.map (·.id)
  ids.all fun a => ids.all fun b =>
    a == b ||
      (match inner c env m a, inner c env m b with
       | some ma, some mb =>
         !(covers env ma && covers env mb) ||
           (match inner c env ma b, inner c env mb a with
            | some mab, some mba => same mab mba
            | _, _ => false)
       | _, _ => true)

/-- From `m`, a step of one strand that ends the execution is, after a step
of another strand that does not, still a step that ends it, with the same
status, the same external history and the same events of the ending strand.
It tests the field `kept` of `Ending` in `Confluence.lean`. -/
def endKeptAt (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  let ids := m.strands.map (·.id)
  ids.all fun a => ids.all fun b =>
    a == b ||
      (match stepBy c env m a, inner c env m b with
       | some ma, some mb =>
         !(ma.ended.isSome && covers env ma && covers env mb) ||
           (match stepBy c env mb a with
            | some mba =>
              mba.ended.isSome && endCode mba == endCode ma &&
                history mba.trace == history ma.trace &&
                strandEvents mba.trace a == strandEvents ma.trace a
            | none => false)
       | _, _ => true)

/-- Every two final machines have the same observable behavior, and of each
strand's events those of one are a prefix of those of the other. -/
def agree (c : Script) (env : Env) (ms : List (Machine Pt)) : Bool :=
  let fs := ms.filter fun m => isFinal c env m
  !fs.isEmpty && fs.all fun m => fs.all fun n =>
    history m.trace == history n.trace && endCode m == endCode n &&
      m.ended.isSome == n.ended.isSome &&
      (m.strands ++ n.strands).all fun st =>
        (strandEvents m.trace st.id).isPrefixOf (strandEvents n.trace st.id) ||
          (strandEvents n.trace st.id).isPrefixOf (strandEvents m.trace st.id)

/-- The states of every interleaving under `env`, when `fuel` steps reach the
end of each. -/
def allStates (c : Script) (env : Env) (fuel : Nat) : Option (List (Machine Pt)) :=
  let ls := levels c env fuel [Machine.start c]
  if (ls.getLast?.map List.isEmpty).getD false then some (ls.foldl (· ++ ·) []) else none

/-- Under the orders of the interpreter's execution: the final machines
agree, and the two local properties hold at every state. -/
def confluent (c : Script) (fuel : Nat) : Bool :=
  (allStates c (itsOrders c) fuel).any fun ms =>
    agree c (itsOrders c) ms &&
      ms.all fun m => commutesAt c (itsOrders c) m && endKeptAt c (itsOrders c) m

/-- The local properties alone, at every state. -/
def locally (c : Script) (fuel : Nat) : Bool :=
  (allStates c (itsOrders c) fuel).any fun ms =>
    ms.all fun m => commutesAt c (itsOrders c) m && endKeptAt c (itsOrders c) m

-- Scripts with no stuck strand and no race in any interleaving.
#guard safe twoClaims (free {}) 16 && confluent twoClaims 24
#guard safe reduction (free {}) 16 && confluent reduction 24
#guard safe frozenLastHandle (free {}) 16 && confluent frozenLastHandle 24
#guard safe closeDuringStatement (free {}) 20 && confluent closeDuringStatement 30
#guard safe twoHandlesInOne (free {}) 20 && confluent twoHandlesInOne 30
#guard safe endCutsShort (free {}) 10 && confluent endCutsShort 16
#guard confluent Orders.twoStatements 48

#guard confluent boundThenRead 12

/-- The numbers, under the interpreter's orders, of states, of pairs of steps
that `commutesAt` compares, and of final states. -/
def sizes (c : Script) (fuel : Nat) : Nat × Nat × Nat :=
  match allStates c (itsOrders c) fuel with
  | none => (0, 0, 0)
  | some ms =>
    (ms.length,
     (ms.map fun m =>
        let ids := m.strands.map (·.id)
        (ids.map fun a => (ids.filter fun b =>
          a != b &&
            (match inner c (itsOrders c) m a, inner c (itsOrders c) m b with
             | some ma, some mb => covers (itsOrders c) ma && covers (itsOrders c) mb
             | _, _ => false)).length).foldl (· + ·) 0).foldl (· + ·) 0,
     (ms.filter fun m => isFinal c (itsOrders c) m).length)

#eval [sizes twoClaims 24, sizes reduction 24, sizes frozenLastHandle 24,
  sizes closeDuringStatement 30, sizes twoHandlesInOne 30, sizes endCutsShort 16,
  sizes Orders.twoStatements 48, sizes boundThenRead 12]

-- Controls. Section 1's script has a stuck strand in one interleaving, and its
-- final machines differ.
#guard (allStates hiddenStuck (itsOrders hiddenStuck) 10).any fun ms =>
  !agree hiddenStuck (itsOrders hiddenStuck) ms
-- The racing control of `Examples.lean`: two writes of one place in either
-- order give two states.
#guard !safe racing (free {}) 10
#guard !locally racing 12

/-- The root context writes `x`, starts context `[0]` with a reference to it
and writes `x` again; `[0]` reads `x` and ends the execution with it. -/
def racingEnd : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "x"))] (0, 2)),
    fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 3))),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p => .read p fun x =>
        (match x with
         | .owned (.int _ _ n) => .finish (.endExecution (status n))
         | _ => .outside "not a u8")
      | _ => .outside "not a reference" ]
]⟩

-- A step that ends the execution with what it read is another step after the
-- root's write: `endKeptAt` fails.
#guard !safe racingEnd (free {}) 10
#guard !locally racingEnd 12

/-! ## 6. A share beside the end of an object's last handle

The root context creates a frozen object, starts context `[0]` and releases
the object's one handle. `[0]` shares the object, which it names with no
handle of its own, and ends the execution. A share makes no access and takes
no place in an order, so nothing the trace holds orders it against the end of
the handle; it is defined only while the object has a handle that has not
ended. -/

def shareBesideLastEnd : Script := ⟨[
  [ fun a => .finish (.create .frozen (u8 3) (v a "a") (0, 1)),
    fun _ => .finish (.start (1, 0) [] (0, 2)),
    fun a => .finish (.release [v a "a"] (0, 3)),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret (some (status 0))) ],
  [ fun a => .finish (.share firstObject (v a "g") (1, 1)),
    fun _ => .finish (.endExecution (status 5)) ]
]⟩

/-- The root context ends the object's one handle, and `[0]` ends the
execution. -/
def rootEndsHandle : Env :=
  { inputs := { handleEndOrder := fun o => if o == firstObject then [[]] else [],
                hostOrder := [[0]], firstEnd := [[0]] } }

-- Where the root is about to end the handle and `[0]` to share, both steps
-- are allowed and neither strand is stuck.
#guard (after shareBesideLastEnd rootEndsHandle [[], [], []]).any fun m =>
  !anyStuck shareBesideLastEnd rootEndsHandle m &&
    (stepBy shareBesideLastEnd rootEndsHandle m []).isSome &&
    (stepBy shareBesideLastEnd rootEndsHandle m [0]).isSome
-- After the end of the handle the share is not defined: a share is defined
-- only for an object that has a handle that has not ended. In the machine of
-- f33222b66 it was defined until the end of life, a step later, and the two
-- orders of the two steps gave two states (`README.md`, result 7).
#guard (after shareBesideLastEnd rootEndsHandle [[], [], [], []]).any fun m =>
  anyStuck shareBesideLastEnd rootEndsHandle m
#guard !safe shareBesideLastEnd (free rootEndsHandle) 10

end Probe.Determinism
