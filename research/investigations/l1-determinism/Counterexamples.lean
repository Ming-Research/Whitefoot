import Fixtures.Examples

/-!
# Scripts on `InputsDetermineContexts` as part L1 states it at eb2fa8316

Each script is code for the machine of `proof/Whitefoot`, driven by an explicit
schedule: the strands that step, in order. A `#guard` fails the check of this
file when the machine gives another outcome. `README.md` beside this file says
what each script is for and what its guards would have to give to reject the
reading it tests.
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

/-- The inputs with no order: every step a strand has is allowed. -/
def free (env : Env) : Env :=
  { env with inputs := { env.inputs with hostOrder := [], sharedOrder := [],
                                         handleEndOrder := fun _ => [], firstEnd := [] } }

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
execution with what it read. -/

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

-- `[0]` reads before the root starts `[1]`: the execution ends with 1.
#guard (after silentBind contextEnds [[], [], [0]]).any fun m =>
  isFinal silentBind contextEnds m && covers contextEnds m && endCode m == some 1
-- `[0]` reads after: the execution ends with 7.
#guard (after silentBind contextEnds [[], [], [], [0]]).any fun m =>
  isFinal silentBind contextEnds m && covers contextEnds m && endCode m == some 7
-- No interleaving has a stuck strand or a race: the start binds `p` with no
-- access, so nothing the trace holds conflicts with `[0]`'s read.
#guard safe silentBind (free contextEnds) 10

end Probe.Determinism
