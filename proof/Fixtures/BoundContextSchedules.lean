import Fixtures.Concurrency
import Fixtures.Determinism
import Whitefoot.FairEnd

/-!
# Schedules of the first concurrent program

Scripts of `tests/programs/bound_context_block_end.wf`, of variants of it
that move its join, of `tests/programs/deadlock_loop_join.wf`, and of two
contending strands, run on the draft's machine (`Interpreter.lean`) under
chosen schedules, under every interleaving (`explore`) and under every order
of their shared effects. Each `#guard` fails the build when the machine gives
another outcome. `research/investigations/places-and-progress/SCHEDULES.md`
states what each probe was expected to show before it first ran and what it
showed.

A script is transcribed from its source by hand. Each join stands where
[WAIT-3] puts it, which a probe cannot check: the probes show what the
machine tells apart, not what the source rules derive.
-/

namespace Probe.BoundContext

open Kernel Probe Probe.Concurrency Probe.Determinism

/-! ## Rows -/

/-- A `u64` value. -/
def w64 (n : Int) : Owned := .int 64 false n

/-- `index = start`, the loop's counter. -/
def setIndex (start : Int) (next : Pt) : ActId → Row Pt := fun a =>
  .write (v a "index") (.owned (w64 start)) (.finish (.goto next))

/-- The loop header: to `body` while `index < bound`, else to `exit`. -/
def loopHead (bound : Int) (body exit : Pt) : ActId → Row Pt := fun a =>
  .read (v a "index") fun i =>
    match i with
    | .owned (.int _ _ n) => .finish (.goto (if n < bound then body else exit))
    | _ => .outside "not an index"

/-- The loop's increment, then the back edge to the header `head`. -/
def loopStep (head : Pt) : ActId → Row Pt := fun a =>
  .read (v a "index") fun i =>
    match i with
    | .owned (.int b s n) => .write (v a "index") (.owned (.int b s (n + 1))) (.finish (.goto head))
    | _ => .outside "not an index"

/-- A statement with no guard. -/
def unguarded : ObjId → Atomic := fun _ => {}

/-- Begin an atomic statement on the object the handle `h` names. -/
def beginOn (h : String) (header : ObjId → Atomic) (next : Pt) : ActId → Row Pt := fun a =>
  .read (v a h) (handleOf fun o => .finish (.atomicBegin o (header o) next))

/-- The statement's block `set value^ = x;`, then its end. -/
def storeEnd (h : String) (x : Int) (next : Pt) : ActId → Row Pt := fun a =>
  .read (v a h) (handleOf fun o => .write ⟨.state o, []⟩ (.owned (w64 x)) (.finish (.atomicEnd next)))

/-- The statement's block `set value^ = value^ + d;`, then its end. -/
def adjustEnd (h : String) (d : Int) (next : Pt) : ActId → Row Pt := fun a =>
  .read (v a h) (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
    match x with
    | .owned (.int b s n) => .write ⟨.state o, []⟩ (.owned (.int b s (n + d))) (.finish (.atomicEnd next))
    | _ => .outside "not a length")

/-- The statement's block `let dest = value^;`, then its end. -/
def readEnd (h dest : String) (next : Pt) : ActId → Row Pt := fun a =>
  .read (v a h) (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
    .write (v a dest) x (.finish (.atomicEnd next)))

/-- `let dest = shared_share(shared: &h);`. -/
def shareTo (h dest : String) (next : Pt) : ActId → Row Pt := fun a =>
  .read (v a h) (handleOf fun o => .finish (.share o (v a dest) next))

/-- `spawn` of the function at `entry`, its parameter `param` taking the
handle `h` moved; `dest` names the binding of a binding statement. -/
def startWith (h : String) (entry : Pt) (param : String) (dest : Option String) (next : Pt) :
    ActId → Row Pt := fun a =>
  .consume (v a h) fun x => .finish (.start entry [(param, x)] (dest.map (v a)) next)

/-- The join of the context whose result goes to the binding `name`. -/
def joinBinding (name : String) (next : Pt) : ActId → Row Pt := fun a =>
  .finish (.joinOne (v a name) next)

/-- The release of the handle `h` at its scope's end. -/
def releaseHandle (h : String) (next : Pt) : ActId → Row Pt := fun a =>
  .finish (.scopeExit [] [(v a h, Owned.handles)] next)

/-! ## The block-end case and its variants -/

/-- `wait_until_set`: `atomic value = &cell when value^ != 0_u64 { set
value^ = 2_u64; }`, then the handle's release and `return unit`. -/
def waitUntilSet : List (ActId → Row Pt) :=
  [ beginOn "cell" nonzero (1, 1),
    storeEnd "cell" 2 (1, 2),
    releaseHandle "cell" (1, 3),
    fun _ => .finish (.ret [.unit]) ]

/-- `main` of `bound_context_block_end.wf`. In the loop body the statement
after `let pending = spawn …` neither names `pending` nor leaves the block,
so the join is at the body's end, after the write of 1 and before the back
edge [WAIT-3]. -/
def blockEnd : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (w64 0) (v a "cell") (0, 1)),
    setIndex 0 (0, 2),
    loopHead 1 (0, 3) (0, 9),
    shareTo "cell" "handle" (0, 4),
    startWith "handle" (1, 0) "cell" (some "pending") (0, 5),
    beginOn "cell" unguarded (0, 6),
    storeEnd "cell" 1 (0, 7),
    joinBinding "pending" (0, 8),
    loopStep (0, 2),
    releaseHandle "cell" (0, 10),
    fun _ => .finish (.ret [statusOwned 0]) ],
  waitUntilSet
]⟩

/-- `blockEnd` with only the join moved before the parent's statement. -/
def earlyJoin : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (w64 0) (v a "cell") (0, 1)),
    setIndex 0 (0, 2),
    loopHead 1 (0, 3) (0, 9),
    shareTo "cell" "handle" (0, 4),
    startWith "handle" (1, 0) "cell" (some "pending") (0, 5),
    joinBinding "pending" (0, 6),
    beginOn "cell" unguarded (0, 7),
    storeEnd "cell" 1 (0, 8),
    loopStep (0, 2),
    releaseHandle "cell" (0, 10),
    fun _ => .finish (.ret [statusOwned 0]) ],
  waitUntilSet
]⟩

/-- `blockEnd` with `atomic value = &cell { let seen = value^; }` after the
loop and the exit status `seen`. With `late` the join is deferred from the
loop body's end to just before the return. -/
def readAfter (late : Bool) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (w64 0) (v a "cell") (0, 1)),
    setIndex 0 (0, 2),
    loopHead 1 (0, 3) (0, 9),
    shareTo "cell" "handle" (0, 4),
    startWith "handle" (1, 0) "cell" (some "pending") (0, 5),
    beginOn "cell" unguarded (0, 6),
    storeEnd "cell" 1 (if late then (0, 8) else (0, 7)),
    joinBinding "pending" (0, 8),
    loopStep (0, 2),
    beginOn "cell" unguarded (0, 10),
    readEnd "cell" "seen" (0, 11),
    if late then joinBinding "pending" (0, 12) else fun _ => .finish (.goto (0, 12)),
    releaseHandle "cell" (0, 13),
    fun a => exitWith (v a "seen") ],
  waitUntilSet
]⟩

/-! ## The full queue -/

/-- A guard `items^.len < cap` over the ring's length. -/
def lengthBelow (cap : Int) (o : ObjId) : Atomic :=
  { test := fun _ => .read ⟨.state o, []⟩ fun x =>
      .result (match x with
        | .owned (.int _ _ n) => n < cap
        | _ => false) }

/-- A guard `items^.len > 0`. -/
def nonempty (o : ObjId) : Atomic :=
  { test := fun _ => .read ⟨.state o, []⟩ fun x =>
      .result (match x with
        | .owned (.int _ _ n) => n > 0
        | _ => false) }

/-- `deadlock_loop_join.wf` over a ring of `cap` items, written as its
length, the one part its guards read: `produce` puts 9 items, joined at the
end of the starter's loop body; `consume`, started after the loop by a whole
statement, takes 9 and is joined when `main` returns [WAIT-3]. -/
def queue (cap : Int) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (w64 0) (v a "queue") (0, 1)),
    setIndex 0 (0, 2),
    loopHead 1 (0, 3) (0, 7),
    shareTo "queue" "produced" (0, 4),
    startWith "produced" (1, 0) "queue" (some "producer") (0, 5),
    joinBinding "producer" (0, 6),
    loopStep (0, 2),
    shareTo "queue" "consumed" (0, 8),
    startWith "consumed" (2, 0) "queue" none (0, 9),
    fun _ => .finish (.join (0, 10)),
    releaseHandle "queue" (0, 11),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ setIndex 0 (1, 1),
    loopHead 9 (1, 2) (1, 5),
    beginOn "queue" (lengthBelow cap) (1, 3),
    adjustEnd "queue" 1 (1, 4),
    loopStep (1, 1),
    releaseHandle "queue" (1, 6),
    fun _ => .finish (.ret [.unit]) ],
  [ setIndex 0 (2, 1),
    loopHead 9 (2, 2) (2, 5),
    beginOn "queue" nonempty (2, 3),
    adjustEnd "queue" (-1) (2, 4),
    loopStep (2, 1),
    releaseHandle "queue" (2, 6),
    fun _ => .finish (.ret []) ]
]⟩

/-! ## Repeated contention -/

/-- The root starts B, which begins one statement with no guard on `s`; the
root then takes `s` in a statement with no guard, for ever, each round with a
waiting host call after it when `hostWait`. -/
def contention (hostWait : Bool) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (w64 0) (v a "s") (0, 1)),
    shareTo "s" "s2" (0, 2),
    startWith "s2" (1, 0) "s" none (0, 3),
    beginOn "s" unguarded (0, 4),
    storeEnd "s" 1 (if hostWait then (0, 5) else (0, 3)),
    fun a => .finish (.host "wait" [] true (v a "outcome") [] (0, 3)) ],
  [ beginOn "s" unguarded (1, 1),
    storeEnd "s" 2 (1, 2),
    releaseHandle "s" (1, 3),
    fun _ => .finish (.ret []) ]
]⟩

/-! ## What a machine shows -/

/-- The first object the root creates: each script's shared object. -/
def theObject : ObjId := ([], 0)

/-- The root's first activation. -/
def rootAct : ActId := ([], 0)

/-- What the shared object's state holds, written out. -/
def cellValue (m : Machine Pt) : Option String :=
  (m.store.root? (.state theObject)).map renderHeld

/-- A value of the cell, written out. -/
def shown (n : Int) : String := renderHeld (.owned (w64 n))

/-- The values in order, each run of one value once. -/
def squeeze (xs : List String) : List String :=
  (xs.foldl (fun acc x =>
    match acc with
    | y :: _ => if x == y then acc else x :: acc
    | [] => [x]) []).reverse

/-- The stop strand `s` is in, if it takes no step. -/
def stopOf (c : Script) (env : Env) (m : Machine Pt) (s : StrandId) : Option Stop :=
  match stepStrand c env m s with
  | .stop x => some x
  | _ => none

/-- Whether some strand's next step is defined but the inputs' orders do not
give it its turn. -/
def orderBarred (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  m.ended.isNone && m.strands.any fun st =>
    match stepStrand c env m st.id with
    | .next _ e => !stepInTurn env m st.id e
    | _ => false

/-- Whether the execution has not ended and every strand that has not
completed waits for an atomic statement or a join, as [EXEC-8]'s third
paragraph states: none has a step, none waits for the host. -/
def allWaitLegally (c : Script) (env : Env) (m : Machine Pt) : Bool :=
  m.ended.isNone && m.strands.all fun st =>
    st.completed ||
      match stepStrand c env m st.id with
      | .stop (.waits (.atomic _)) => true
      | .stop (.waits (.join _)) => true
      | _ => false

/-- The strands in the order the run takes them: at each step the first of
`prio` whose step the inputs allow. -/
def greedyOrder (c : Script) (env : Env) (prio : List StrandId) : Nat → Machine Pt → List StrandId
  | 0, _ => []
  | n + 1, m =>
    match prio.find? fun s => (stepBy c env m s).isSome with
    | some s =>
      match stepBy c env m s with
      | some m' => s :: greedyOrder c env prio n m'
      | none => []
    | none => []

/-- The machines of a schedule: the start, then the machine after each
prefix of it (`after`). -/
def trail (c : Script) (env : Env) (sched : List StrandId) : Option (List (Machine Pt)) :=
  (List.range (sched.length + 1)).mapM fun k => after c env (sched.take k)

/-- The place of the first event of a trace that `p` selects. -/
def firstAt (m : Machine Pt) (p : Event → Bool) : Option Nat :=
  m.trace.toList.findIdx? p

/-- Whether an event is strand `s`'s statement taking effect. -/
def effectBy (s : StrandId) (e : Event) : Bool :=
  e.strand == s && match e.kind with
    | .atomicEffect _ => true
    | _ => false

/-- Whether an event is strand `s`'s statement beginning. -/
def beginBy (s : StrandId) (e : Event) : Bool :=
  e.strand == s && match e.kind with
    | .atomicBegin _ => true
    | _ => false

/-- Whether an event is the root's read of its loop's `index`. -/
def indexRead (e : Event) : Bool :=
  e.strand == [] && match e.kind with
    | .access a => a.kind == .read && a.place == v rootAct "index"
    | _ => false

/-- Whether the root joins context `[0]` before a later read of `index`, so
before its loop's last header test. -/
def joinBeforeExitTest (m : Machine Pt) : Bool :=
  match firstAt m (fun e => e.kind == .join [0]) with
  | some j => (m.trace.toList.drop (j + 1)).any indexRead
  | none => false

/-- The way each final machine of every interleaving ends, each once; `none`
when some interleaving is longer than `fuel` steps. -/
def endings (c : Script) (fuel : Nat := 80) : Option (List (Option String)) :=
  (explore c {} fuel (Machine.start c)).map fun ms => (ms.map fun m => m.ended.map renderHeld).eraseDups

/-- Whether every final machine of every interleaving satisfies `p`, there
being at least one; false when some interleaving is longer than `fuel`. -/
def everyFinal (c : Script) (p : Machine Pt → Bool) (fuel : Nat := 80) : Bool :=
  match explore c {} fuel (Machine.start c) with
  | some ms => !ms.isEmpty && ms.all p
  | none => false

/-! ## Orders of shared effects -/

/-- The permutations of a list, a repeated element giving repeated ones. -/
def perms : List StrandId → List (List StrandId)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

/-- How a run under one order of shared effects ends. -/
inductive OrderVerdict where
  | ended (code : Option Int)
  /-- A strand's step is defined, but the order does not give it its turn. -/
  | barred
  /-- Every strand that has not completed waits legally [EXEC-8]. -/
  | legalWaits
  | other
  deriving DecidableEq, Repr

/-- How the interpreter's run of `c` ends under a shared order. -/
def verdictOf (c : Script) (env : Env) : OrderVerdict :=
  let o := run c env
  match o with
  | .ended _ _ => .ended (exitOf o)
  | .stopped _ m =>
    if orderBarred c env m then .barred
    else if allWaitLegally c env m then .legalWaits
    else .other
  | .outOfFuel _ => .other

/-- Each order of the shared effects whose origins are `origins`, one entry
per effect, with how the run under it ends. The table speaks of every
execution only through `InputsDetermineContexts` (`Statements.lean`), which
is open. -/
def orderTable (c : Script) (origins : List StrandId) : List (List StrandId × OrderVerdict) :=
  (perms origins).eraseDups.map fun p => (p, verdictOf c { inputs := { sharedOrder := p } })

/-! ## The two schedules of `bound_context_block_end.wf` -/

/-- Schedule 1: the child steps whenever it can, so it begins its statement
while the cell holds 0 and waits. -/
def childFirst : Option (List (Machine Pt)) :=
  trail blockEnd {} (greedyOrder blockEnd {} [[0], []] 200 (Machine.start blockEnd))

/-- Schedule 2: the parent steps whenever it can, so it writes 1 before the
child begins. -/
def parentFirst : Option (List (Machine Pt)) :=
  trail blockEnd {} (greedyOrder blockEnd {} [[], [0]] 200 (Machine.start blockEnd))

/-- Whether the last machine ended with status `n`. -/
def endsWith (ms : List (Machine Pt)) (n : Int) : Bool :=
  ((ms.getLast?).bind (·.ended)).map renderHeld == some (renderHeld (status n))

-- Schedule 1: at one machine the child waits at its statement while the cell
-- holds 0 and the parent can step; the cell holds 0, then 1, then 2; the run
-- ends with status 0, the child's statement taking effect after the parent's.
#guard match childFirst with
  | some ms =>
    ms.any (fun m => stopOf blockEnd {} m [0] == some (.waits (.atomic theObject)) &&
        cellValue m == some (shown 0) && (stepBy blockEnd {} m []).isSome) &&
      squeeze (ms.filterMap cellValue) == [shown 0, shown 1, shown 2] &&
      endsWith ms 0 &&
      (match ms.getLast? with
       | some m => decide ((firstAt m (effectBy [])).getD 0 < (firstAt m (effectBy [0])).getD 0)
       | none => false)
  | none => false

-- Schedule 2: the child never waits, since the parent's statement took effect
-- before the child's began; the cell holds 0, then 1, then 2; status 0.
#guard match parentFirst with
  | some ms =>
    ms.all (fun m => match stopOf blockEnd {} m [0] with
        | some (.waits _) => false
        | _ => true) &&
      squeeze (ms.filterMap cellValue) == [shown 0, shown 1, shown 2] &&
      endsWith ms 0 &&
      (match ms.getLast? with
       | some m => decide ((firstAt m (effectBy [])).getD 0 < (firstAt m (beginBy [0])).getD 0)
       | none => false)
  | none => false

-- Every interleaving ends with status 0, the root joining the child before
-- its loop's last header test.
#guard everyFinal blockEnd fun m =>
  m.ended.map renderHeld == some (renderHeld (status 0)) && joinBeforeExitTest m

/-! ## The join moved before the write -/

-- Every interleaving stops with no end: the root waits at the join, the
-- child at its guard, no strand has a step, and each waits legally.
#guard everyFinal earlyJoin fun m =>
  m.ended.isNone && isFinal earlyJoin {} m && allWaitLegally earlyJoin {} m && !orderBarred earlyJoin {} m
#guard match run earlyJoin with
  | .stopped ss _ => ss.lookup [] == some (.waits (.join [0])) && ss.lookup [0] == some (.waits (.atomic theObject))
  | _ => false
-- Under both orders of the two statements the run stops in legal waits.
#guard (orderTable earlyJoin [[], [0]]).map (·.2) == [OrderVerdict.legalWaits, OrderVerdict.legalWaits]

/-- A machine at which no strand has a step, repeated for ever, is a fair
execution under every schedule: no strand can ever step, so none is owed a
turn. So the early join's final machine, which never completes its join, is
an execution `Fair` admits. It is the case of `fair_of_reaches_final`
(`FairEnd.lean`) that is final from its first turn. -/
theorem fair_of_final {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (h : Final c env m) (sched : Nat → StepSource) : Fair c env (fun _ => m) sched :=
  fair_of_reaches_final (N := 0) (fun n => by simp [h (sched n)]) h

/-- A strand a machine does not have takes no step. -/
theorem stepBy_of_absent {c : Script} {env : Env} {m : Machine Pt} {s : StrandId}
    (hs : m.strand? s = none) : stepBy c env m s = none :=
  stepBy_none_of_absent hs

/-- `isFinal` decides `Final`. -/
theorem final_of_isFinal {c : Script} {env : Env} {m : Machine Pt}
    (h : isFinal c env m = true) : Final c env m := by
  have hall := List.all_eq_true.mp h
  have each : ∀ s st, m.strand? s = some st →
      (stepAt c env m (.strand s)).isNone = true ∧ (stepAt c env m (.host s)).isNone = true := by
    intro s st hs
    have hf : m.strands.find? (·.id == s) = some st := hs
    have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hf
    have hid : st.id = s := by simpa using List.find?_some hf
    rw [← hid]
    refine ⟨hall _ ?_, hall _ ?_⟩
    all_goals
      simp only [Probe.Determinism.sources, List.mem_append, List.mem_flatMap]
      exact .inl ⟨st, hmem, by simp⟩
  intro src
  cases src with
  | terminate => simpa using hall .terminate (by simp [Probe.Determinism.sources])
  | strand s =>
    cases hs : m.strand? s with
    | none => exact stepBy_none_of_absent hs
    | some st => simpa using (each s st hs).1
  | host s =>
    cases hs : m.strand? s with
    | none => simp [stepAt, produceStep, hs]
    | some st => simpa using (each s st hs).2

/-! ## The join deferred to the function's exit -/

-- With the join at the loop body's end every interleaving reads 2 after the
-- loop; deferred to the exit, the read sees 1 or 2.
#guard endings (readAfter false) == some [some (renderHeld (status 2))]
#guard match endings (readAfter true) with
  | some es => es.length == 2 && es.contains (some (renderHeld (status 1))) &&
      es.contains (some (renderHeld (status 2)))
  | none => false
-- Deferred, the join comes after the loop's last header test.
#guard everyFinal (readAfter true) fun m => !joinBeforeExitTest m

/-! ## Orders no execution follows -/

-- The child's statement cannot take effect before the parent's: under that
-- order the parent's step is defined but barred, which is no deadlock.
#guard (orderTable blockEnd [[], [0]]).lookup [[], [0]] == some (OrderVerdict.ended (some 0))
#guard (orderTable blockEnd [[], [0]]).lookup [[0], []] == some OrderVerdict.barred
-- With the read after the loop only "write, child, read" is followed.
#guard (orderTable (readAfter false) [[], [0], []]).length == 3
#guard (orderTable (readAfter false) [[], [0], []]).all fun (o, x) =>
  if o == [[], [0], []] then x == OrderVerdict.ended (some 2) else x == OrderVerdict.barred

/-! ## Repeated contention -/

/-- The machines after each prefix of `sched`, as `trail` gives them, but a
strand that waits on the host's outcome of its call has the host produce it
first [HOST-2]: the production is a step of the host's, which no strand's
step takes. -/
def servedTrail (c : Script) (env : Env) (sched : List StrandId) : Option (List (Machine Pt)) :=
  (List.range (sched.length + 1)).mapM fun k =>
    (sched.take k).foldl (fun m s => m.bind fun x =>
      stepBy c env ((stepAt c env x (.host s)).getD x) s) (some (Machine.start c))

/-- Strand `[0]` begins its statement once, then the root alone steps, the
host producing each outcome the root waits on. -/
def contentionTrail (hostWait : Bool) : Option (List (Machine Pt)) :=
  servedTrail (contention hostWait) {} ([[], [], [], [0]] ++ List.replicate 40 [])

/-- A round of the root starts: it is at its statement's beginning, and B's
statement has begun. -/
def roundStart (m : Machine Pt) : Bool :=
  (match m.strand? [] with
   | some st => (st.frames.head?.map (·.point)) == some (0, 3) && st.pending.isEmpty &&
       (match st.mode with
        | .run => true
        | _ => false)
   | none => false) &&
  (match m.strand? [0] with
   | some st => (match st.mode with
       | .atomic _ _ _ _ => true
       | _ => false)
   | none => false)

/-- The rounds of a trail, each from one round's start to the next's; what
comes before the first start and from the last start on is left out. -/
def rounds (xs : List (Machine Pt)) : List (List (Machine Pt)) :=
  ((xs.foldr (fun x (acc : List (Machine Pt) × List (List (Machine Pt))) =>
    if roundStart x then ([], (x :: acc.1) :: acc.2) else (x :: acc.1, acc.2)) ([], [])).2).dropLast

/-- Whether some machine can step and a later one cannot. -/
def ableThenNot : List Bool → Bool
  | [] => false
  | true :: rest => rest.contains false || ableThenNot rest
  | false :: rest => ableThenNot rest

/-- Two machines alike but for what grows each round and no step reads with
every order open and constant host outcomes: strands' step counts, objects'
counts of ended handles, the counts of ordered effects and of each origin,
and the trace. -/
def roundSame (m n : Machine Pt) : Bool :=
  let reset := fun (st : Strand Pt) => { st with steps := 0 }
  m.strands.length == n.strands.length &&
  m.strands.all (fun st =>
    match n.strand? st.id with
    | some st' => strandSame (reset st) (reset st')
    | none => false) &&
  m.store.roots.length == n.store.roots.length &&
  m.store.roots.all (fun (r, h) =>
    match n.store.root? r with
    | some h' => heldSame h h'
    | none => false) &&
  m.objects.length == n.objects.length &&
  m.objects.all (fun (o, ob) =>
    match n.obj? o with
    | some ob' => ({ ob with ended := 0 } : Obj) == { ob' with ended := 0 }
    | none => false)

/-- What the contention probe shows of a trail: at least five whole rounds;
in each, B's statement can take effect at some machine and cannot at a later
one, the root then holding the object; B's statement never takes effect; and
from the second round on each round starts alike. -/
def starves (hostWait : Bool) : Bool :=
  match contentionTrail hostWait with
  | some ms =>
    let rs := rounds ms
    let starts := rs.filterMap (·.head?)
    decide (5 ≤ rs.length) &&
      rs.all (fun r => ableThenNot (r.map fun m => (stepBy (contention hostWait) {} m [0]).isSome)) &&
      (match ms.getLast? with
       | some m => (firstAt m (effectBy [0])).isNone
       | none => false) &&
      ((starts.drop 1).zip (starts.drop 2)).all fun (x, y) => roundSame x y
  | none => false

-- With a waiting host call in each round. The variant with statements alone
-- is proved for every round in `Starvation.lean`
-- (`contention_fair_not_starvationFree`).
#guard starves true

/-! ## The full queue -/

-- Every interleaving stops with the root waiting at its loop's join, the
-- producer at its guard with 8 items, and the consumer not started; each
-- strand waits legally and none has a step.
#guard everyFinal (queue 8) (fuel := 120) fun m =>
  m.ended.isNone && isFinal (queue 8) {} m && allWaitLegally (queue 8) {} m &&
    (m.strand? [1]).isNone && cellValue m == some (shown 8)
#guard match run (queue 8) with
  | .stopped ss _ => ss.lookup [] == some (.waits (.join [0])) && ss.lookup [0] == some (.waits (.atomic theObject))
  | _ => false
-- With room for 9 items the program ends with status 0.
#guard exitOf (run (queue 9)) == some 0

/-! ## The theorems' axioms

The axiom check of `StandardAxioms.lean` reads the two models' libraries, not
this one, so the theorems above are checked here, by the same comparison. -/

open Lean Elab Command in
/-- The axioms `name` depends on beyond Lean's standard three; an error when
no such declaration exists. -/
def extraAxioms (name : Name) : CommandElabM (List Name) := do
  unless (← getEnv).contains name do
    throwError "no declaration {name}"
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← liftCoreM <| collectAxioms name
  return axioms.toList.filter fun a => !standard.contains a

open Lean Elab Command in
/-- Fails unless each named declaration depends on no axiom beyond the
standard three. -/
elab "#standard_axioms_only " ids:ident* : command => do
  for id in ids do
    let extra ← extraAxioms id.getId
    unless extra.isEmpty do
      logError m!"{id.getId} depends on {extra}"

open Lean Elab Command in
/-- Fails unless each named declaration depends on some axiom beyond the
standard three: the check's control. -/
elab "#beyond_standard_axioms " ids:ident* : command => do
  for id in ids do
    let extra ← extraAxioms id.getId
    if extra.isEmpty then
      logError m!"{id.getId} depends on no axiom beyond the standard three"

/-- A theorem the kernel does not check, `native_decide` adding an axiom of
its own: the control that shows the check below fails on such a proof. -/
theorem nativeControl : (2 : Nat) + 2 = 4 := by native_decide

#beyond_standard_axioms Probe.BoundContext.nativeControl
#standard_axioms_only Probe.BoundContext.fair_of_final Probe.BoundContext.stepBy_of_absent
  Probe.BoundContext.final_of_isFinal

end Probe.BoundContext
