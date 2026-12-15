import Fixtures.BoundContextSchedules
import Whitefoot.WalkChoice

/-!
# The walk of every interleaving of the first concurrent program's script

The kernel evaluates one walk (`Walk.lean`) of `blockEnd`, the script of
`tests/programs/bound_context_block_end.wf` in `BoundContextSchedules.lean`,
under the empty environment with every order open. The theorems of
`Walk.lean`, and `walk_safe` of `WalkSafe.lean` that gathers them, turn it
into statements over every environment, as the proofs of the first case's
safety and progress do: under the empty environment every machine an
execution reaches passes `checked`, every execution that ends where no
source has a step ends with status 0, its shared state having held 1 and
later 2, and no execution takes 40 steps; under every environment no machine
an execution reaches has a stuck strand, every machine it reaches is one the
walk reaches or the host's termination of one, and from every machine an
execution reaches, some execution ends.

Each `#guard` fails the build when a walk that must be false is true, or
when its control, the same walk with the failing test left out, is false.
-/

namespace Probe.Walk

open Kernel Probe Probe.BoundContext

/-! ## The tests of the walk -/

/-- The `u64` the shared object's state holds, if it holds one. -/
def stateValue (m : Machine Pt) : Option Int :=
  match m.store.get? ⟨.state theObject, []⟩ with
  | some (.owned (.int 64 false k)) => some k
  | _ => none

/-- The code of the exit status the execution ended with, if any. -/
def exitCode (m : Machine Pt) : Option Int :=
  match m.ended with
  | some (.owned (.agg _ _ (.full (.int _ _ k) .nil))) => some k
  | _ => none

/-- How far the shared state has got: 1 once it has held 1, then 2 once it
has held 2. -/
def phase (p : Nat) (m : Machine Pt) : Nat :=
  if p == 0 && stateValue m == some 1 then 1
  else if p == 1 && stateValue m == some 2 then 2
  else p

/-- The test where no strand has a step: the execution ended with status 0,
its shared state having held 1 and later 2. -/
def endsAfterBoth (p : Nat) (m : Machine Pt) : Bool :=
  exitCode m == some 0 && p == 2

/-! ## The kernel's walk and what it proves of every environment -/

/-- Every interleaving of `blockEnd` under the empty environment with every
order open, evaluated by the kernel. -/
theorem blockEnd_walk :
    walk blockEnd ({} : Env).unordered (checked blockEnd) phase endsAfterBoth 40 0
      (Machine.start blockEnd) = true := by
  decide +kernel

/-- Every machine an execution reaches under the empty environment passes
`checked`. -/
theorem blockEnd_checked (m : Machine Pt)
    (h : Reaches blockEnd ({} : Env).unordered (Machine.start blockEnd) m) :
    checked blockEnd m = true :=
  walk_reaches blockEnd_walk h

/-- Every execution under the empty environment that ends where no source
has a step ends with status 0, its shared state having held 1 and later 2. -/
theorem blockEnd_ends_after_both (w : List StepSource) (m : Machine Pt)
    (hp : Confluence.Path (stepAt blockEnd ({} : Env).unordered) (Machine.start blockEnd) w m)
    (hf : Final blockEnd ({} : Env).unordered m) :
    endsAfterBoth (carryAlong blockEnd ({} : Env).unordered phase 0 (Machine.start blockEnd) w) m =
      true :=
  walk_final blockEnd_walk hp hf

/-- No execution under the empty environment takes 40 steps. -/
theorem blockEnd_bounded (w : List StepSource) (m : Machine Pt)
    (hp : Confluence.Path (stepAt blockEnd ({} : Env).unordered) (Machine.start blockEnd) w m) :
    w.length < 40 :=
  walk_bound blockEnd_walk hp

/-- `walk_safe` (`WalkSafe.lean`) of the walk, as the guarded division
variant's safety is (`FirstCaseDivisionWalk.lean`): under every environment
with every order open, no machine an execution reaches has a strand whose
next step is stuck; a machine an execution reaches where no source has a
step, the host not having ended the execution, is one the walk reaches where
none has; every machine an execution reaches is one the walk reaches or the
host's termination of one; and from every machine an execution reaches, some
execution ends. -/
theorem blockEnd_safe (env : Env) :
    (∀ m, Reaches blockEnd env.unordered (Machine.start blockEnd) m →
        ∀ s why, stepStrand blockEnd env.unordered m s ≠ .stop (.stuck why)) ∧
      (∀ m, Reaches blockEnd env.unordered (Machine.start blockEnd) m →
        Final blockEnd env.unordered m → m.endedByHost = false →
          Reaches blockEnd ({} : Env).unordered (Machine.start blockEnd) m ∧
            Final blockEnd ({} : Env).unordered m) ∧
      (∀ m, Reaches blockEnd env.unordered (Machine.start blockEnd) m →
        Reaches blockEnd ({} : Env).unordered (Machine.start blockEnd) m ∨
          ∃ x, Reaches blockEnd ({} : Env).unordered (Machine.start blockEnd) x ∧
            stepAt blockEnd env.unordered x .terminate = some m) ∧
      (∀ m, Reaches blockEnd env.unordered (Machine.start blockEnd) m →
        ∃ m', Reaches blockEnd env.unordered m m' ∧ Final blockEnd env.unordered m') :=
  walk_safe blockEnd_walk (fun _ h => h) env

/-- From every machine an execution reaches, under every environment with
every order open, some execution ends where no source has a step. -/
theorem blockEnd_ends (env : Env) (m : Machine Pt)
    (h : Reaches blockEnd env.unordered (Machine.start blockEnd) m) :
    ∃ m', Reaches blockEnd env.unordered m m' ∧ Final blockEnd env.unordered m' :=
  (blockEnd_safe env).2.2.2 m h

#standard_axioms_only Probe.Walk.blockEnd_walk Probe.Walk.blockEnd_checked
  Probe.Walk.blockEnd_ends_after_both Probe.Walk.blockEnd_bounded Probe.Walk.blockEnd_safe
  Probe.Walk.blockEnd_ends

/-! ## A code with an overlap site: one walk under each choice

`twoWrites` reaches one overlap site, whose two members each write a binding
of the root's activation through a reference, as the first case of automatic
overlap does (`OverlapCase.lean`). Its rows read no input, and only the root
context's first site reads the implementation's choice, at the key `([], 0)`.
The kernel walks every interleaving under the choice that takes the site and
under the one that overlaps nothing; `walk_safe_choice` (`WalkChoice.lean`)
carries each walk to every environment that chooses alike at that key, and
every environment chooses one of the two there. -/

/-- The root binds `A` and `B`, overlaps two members, each writing one of
them through a reference, and exits with status 0. -/
def twoWrites : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .write (v a "B") (.owned (u8 0)) (.finish (.goto (0, 2))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (v a "A")), ("x", .owned (u8 1))]),
       ((1, 0), [("r", .ref (v a "B")), ("x", .owned (u8 2))])] [] (0, 3)),
    fun _ => .finish (.ret (some (statusOwned 0))) ],
  [ fun a => .read (v a "x") fun x => Probe.Concurrency.writeThrough a x (1, 1),
    fun _ => .finish (.ret none) ]
]⟩

/-- Every interleaving of `twoWrites` under the choice that takes its site,
with every order open. -/
theorem twoWrites_walk_taken :
    walk twoWrites Probe.Concurrency.takeAll.unordered
      (checkedAt twoWrites Probe.Concurrency.takeAll ([], 0)) (fun _ _ => ())
      (fun _ _ => true) 20 () (Machine.start twoWrites) = true := by
  decide +kernel

/-- Every interleaving of `twoWrites` under the choice that overlaps
nothing, with every order open. -/
theorem twoWrites_walk_inOrder :
    walk twoWrites ({} : Env).unordered (checkedAt twoWrites {} ([], 0)) (fun _ _ => ())
      (fun _ _ => true) 20 () (Machine.start twoWrites) = true := by
  decide +kernel

/-- Under every environment with every order open, whether or not it takes
`twoWrites`'s site, no machine an execution reaches has a stuck strand. -/
theorem twoWrites_never_stuck (env : Env) :
    ∀ m, Reaches twoWrites env.unordered (Machine.start twoWrites) m →
      ∀ s why, stepStrand twoWrites env.unordered m s ≠ .stop (.stuck why) := by
  cases h : env.overlap [] 0 with
  | false =>
    exact (walk_safe_choice twoWrites_walk_inOrder checkedAt_parts env
      (show env.overlap [] 0 = false from h)).1
  | true =>
    exact (walk_safe_choice twoWrites_walk_taken checkedAt_parts env
      (show env.overlap [] 0 = true from h)).1

#standard_axioms_only Probe.Walk.twoWrites_walk_taken Probe.Walk.twoWrites_walk_inOrder
  Probe.Walk.twoWrites_never_stuck

-- Both choices end with status 0, the members' writes in `A` and `B`.
#guard [Probe.Concurrency.takeAll, ({} : Env)].all fun e =>
  match run twoWrites e with
  | .ended (.owned s) m =>
    s == statusOwned 0 && m.store.get? (v ([], 0) "A") == some (.owned (u8 1)) &&
      m.store.get? (v ([], 0) "B") == some (.owned (u8 2))
  | _ => false

-- The walk under the choice that takes the site is false when its test
-- refuses a strand that reads the choice, so the site is reached and read.
#guard !walk twoWrites Probe.Concurrency.takeAll.unordered
  (fun m => checkedAt twoWrites Probe.Concurrency.takeAll ([], 0) m && choiceAt twoWrites ([], 1) m)
  (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start twoWrites)

/-! ## Walks that are false -/

/-- The steps of the longest execution from `m`, if each takes fewer than
`fuel` steps. -/
def longest (c : Script) (env : Env) : Nat → Machine Pt → Option Nat
  | 0, _ => none
  | fuel + 1, m =>
    let next := nextMachines c env m
    if next.isEmpty then some 0
    else
      next.foldl
        (fun acc m' =>
          match acc, longest c env fuel m' with
          | some k, some l => some (max k (l + 1))
          | _, _ => none)
        (some 0)

-- The number of steps is exact: the walk of `blockEnd` is true with one step
-- more than its longest execution takes, and false with that many.
#guard match longest blockEnd ({} : Env).unordered 60 (Machine.start blockEnd) with
  | some k =>
    walk blockEnd ({} : Env).unordered (checked blockEnd) phase endsAfterBoth (k + 1) 0
        (Machine.start blockEnd) &&
      !walk blockEnd ({} : Env).unordered (checked blockEnd) phase endsAfterBoth k 0
        (Machine.start blockEnd)
  | none => false

-- With the join moved before the root's write every execution stops with
-- both contexts waiting, so no end passes the test at the end; with a test
-- at the end that every machine passes the walk is true.
#guard !walk earlyJoin ({} : Env).unordered (checked earlyJoin) phase endsAfterBoth 40 0
  (Machine.start earlyJoin)
#guard walk earlyJoin ({} : Env).unordered (checked earlyJoin) phase (fun _ _ => true) 40 0
  (Machine.start earlyJoin)

-- A test that one machine an execution reaches fails, the shared state
-- holding 1, makes the walk false.
#guard !walk blockEnd ({} : Env).unordered (fun m => checked blockEnd m && stateValue m != some 1)
  phase endsAfterBoth 40 0 (Machine.start blockEnd)

/-- A root that writes an input of the execution to a binding [EXEC-7], then
returns. -/
def takesInput : Script := ⟨[
  [ fun a => .finish (.input (v a "x") (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ]
]⟩

-- Its first step reads the environment: the start fails `envFree`, so a walk
-- whose test includes it is false; with no test at each machine the walk is
-- true.
#guard !envFree takesInput (Machine.start takesInput)
#guard !walk takesInput ({} : Env).unordered (envFree takesInput) (fun _ _ => ())
  (fun _ _ => true) 10 () (Machine.start takesInput)
#guard walk takesInput ({} : Env).unordered (fun _ => true) (fun _ _ => ())
  (fun _ _ => true) 10 () (Machine.start takesInput)

-- Repeated contention never ends, so no number of steps bounds its
-- executions: with no other test, the walk is false.
#guard !walk (contention false) ({} : Env).unordered (fun _ => true) (fun _ _ => ())
  (fun _ _ => true) 40 () (Machine.start (contention false))

end Probe.Walk
