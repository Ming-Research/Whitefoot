module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseProof.WalkPart0
public import Whitefoot.FirstCaseProof.WalkPart1
public import Whitefoot.FirstCaseProof.WalkPart2
public import Whitefoot.FirstCaseProof.WalkPart3

/-!
# The walk of every interleaving of the first concurrent case

The kernel follows every interleaving of `firstCaseCode` from its start under
the empty environment with every order open (`walk`, `Walk.lean`). It checks
the walk's top to depth `firstCaseSplit` here and the walks from the machines
there in the parts of `FirstCaseProof/WalkPart0.lean` to `WalkPart3.lean`,
which `firstCase_wholeWalk` joins. `firstCase_walk` and `firstCase_typedWalk`
are that walk with one of its two carried values. Safety, progress, the root
context's preservation of the started context and the realization of chapter
7's bodies all use them.

- The walk follows the steps of every source: each strand's and the host's.
  Under the empty environment no host outcome is given and the host never
  terminates the execution, so the host takes no step there; every other
  environment adds at most the host's termination as a last step
  (`reaches_empty`, `path_empty`).
- At each machine it tests that no strand's next step reads the environment,
  none is stuck and none takes more than one host effect, and that the host
  has not ended the execution (`checked`, `WalkSafe.lean`); that where the
  started context waits at its atomic statement the root context's step
  leaves that context's bindings out of its footprint and, where it writes
  the shared state, makes the guard true from false (`childKeptAt`,
  `WaitingChild.lean`); and that the machine records its trace, the step of
  every running frame realizes its node of `firstCaseBodies` and every object
  an atomic statement holds or has begun on lives (`firstCaseRealized`);
  `firstCaseNode` is the three.
- Along each sequence of steps it carries how far the shared object's state
  has got (`firstCasePhase`): 1 once it has held 1, then 2 once it has held 2
  after that. It also carries the objects the path created, with their types,
  and whether each begin on it was at the type its object was created with
  (`Created.next`, `WalkRealizes.lean`).
- At each machine where no source has a step (`firstCaseEndTest`) it tests that
  every begin on the path was so typed, and (`firstCaseEndsWell`)
  that the execution ended with status 0; that its trace ends each handle of
  the shared object before the object's end of life and that before the end
  (`lifeEndsBeforeEnd`); that its trace has no race by the check by events
  (`racesE`, `RaceByEvents.lean`); that its trace holds the events of
  `firstCaseOrder` in order; and that the state held 1 and then 2.
- No sequence of steps takes `firstCaseWalkSteps` steps.

`FirstCaseSafety.lean` carries the walk to every environment with
`walk_safe` and turns it into the first case's safety statements;
`FirstCaseProgress.lean` carries it with `path_empty` and turns it into the
progress; `WaitingChildKept.lean` turns it into `FirstCaseWaitingChildKept`;
`FirstCaseRealizes.lean` turns it into `RealizesProgram`. Each proof reads the
tests only through a lemma that projects its own conjuncts
(`FirstCaseProof/WalkTest.lean`), so a test added for one leaves the others'
proofs unchanged. What the walk costs is in
`research/investigations/places-and-progress/FIRST-CASE.md`.
-/

@[expose] public section


namespace Kernel

theorem firstCase_top :
    walkTopWith firstCaseCode ({} : Env).unordered firstCaseNode firstCaseCarry firstCaseEndTest
      firstCaseFrontier firstCaseSplit firstCaseStart (Machine.start firstCaseCode) = true := by
  decide +kernel

theorem firstCase_parts : ∀ k, k < firstCaseParts → firstCasePart k = true
  | 0, _ => firstCase_part_0
  | 1, _ => firstCase_part_1
  | 2, _ => firstCase_part_2
  | 3, _ => firstCase_part_3
  | 4, _ => firstCase_part_4
  | 5, _ => firstCase_part_5
  | 6, _ => firstCase_part_6
  | 7, _ => firstCase_part_7
  | 8, _ => firstCase_part_8
  | 9, _ => firstCase_part_9
  | 10, _ => firstCase_part_10
  | 11, _ => firstCase_part_11
  | 12, _ => firstCase_part_12
  | 13, _ => firstCase_part_13
  | 14, _ => firstCase_part_14
  | 15, _ => firstCase_part_15
  | 16, _ => firstCase_part_16
  | 17, _ => firstCase_part_17
  | 18, _ => firstCase_part_18
  | 19, _ => firstCase_part_19
  | 20, _ => firstCase_part_20
  | 21, _ => firstCase_part_21
  | 22, _ => firstCase_part_22
  | 23, _ => firstCase_part_23
  | n + 24, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 24 n))

/-- Every interleaving of the first case, under the empty environment with
every order open, passes `firstCaseNode` at each machine and `firstCaseEndTest`
with its phase and its path's creations where no source has a step, and none
takes `firstCaseWalkSteps` steps. -/
theorem firstCase_wholeWalk :
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCaseCarry
      firstCaseEndTest firstCaseWalkSteps firstCaseStart (Machine.start firstCaseCode) = true :=
  walk_of_split_at (n := firstCaseWalkSteps - firstCaseSplit) (d := firstCaseSplit) firstCase_top
    (walkAt_of_parts (by decide) firstCase_parts)

/-- The walk with its phase alone: every interleaving passes `firstCaseNode` at each machine and
`firstCaseEndsWell` with its phase where no source has a step, and none takes
`firstCaseWalkSteps` steps. -/
theorem firstCase_walk :
    walk firstCaseCode ({} : Env).unordered firstCaseNode firstCasePhase
      firstCaseEndsWell firstCaseWalkSteps 0 (Machine.start firstCaseCode) = true :=
  walk_map (φ := Prod.fst) (fun _ _ => rfl) (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)
    firstCaseWalkSteps firstCaseStart (Machine.start firstCaseCode) firstCase_wholeWalk

/-- The walk with its path's creations alone: where no source has a step, every
begin on the path was at its object's creation type and the trace has no
race. -/
theorem firstCase_typedWalk :
    walk firstCaseCode ({} : Env).unordered firstCaseNode
      (Created.next firstCaseCode firstCaseCells firstCaseBodies firstCaseNodeOf) firstCaseEndsTyped
      firstCaseWalkSteps (Created.start firstCaseCode firstCaseCells firstCaseBodies firstCaseNodeOf)
      (Machine.start firstCaseCode) = true :=
  walk_map (φ := Prod.snd) (fun _ _ => rfl) (fun _ _ h => firstCaseEndTest_typed h)
    firstCaseWalkSteps firstCaseStart (Machine.start firstCaseCode) firstCase_wholeWalk

end Kernel
