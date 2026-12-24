import Fixtures.OwnershipAtomic
import Whitefoot.WalkRealizes
import Whitefoot.WalkSplit

/-!
# The kernel's walk of the first case's transcription (#1224): its pieces

The kernel follows every interleaving of `firstAtomic` from its start under
the empty environment with every order open (`walk`, `Walk.lean`). At each
machine it tests that no strand's next step reads the environment
(`envFree`), that the machine records its trace, that the step of every
running frame realizes its node (`realizedAt`, reading the states on entry to
the nodes from the list `firstAtomic.ins`), and that every object a strand's
atomic statement holds or has begun on lives (`statementObjectsLiveB`). The
walk also checks begin records and declarations, each guard attempt and the
state returned by each row inside the statement. At each machine where no
strand has a step, that the trace has no race by events (`racesE`). No execution
takes 34 steps.

One kernel check of the whole walk, 4765 machines, needs more memory than a
proof build has, so the walk is split at depth 16 (`WalkSplit.lean`): the
machines at that depth are the first machines of 102 subtrees, whose paths
`firstAtomicFrontier` lists, and each subtree's walk of the 18 steps left is
a theorem of its own (`firstAtomicSubtree`, in
`OwnershipAtomicRealizesWalk1.lean` to `OwnershipAtomicRealizesWalk6.lean`,
which the build checks side by side). `OwnershipAtomicRealizes.lean` checks
the top of the walk and joins them. The cost is in
`research/investigations/spec-redesign/LEAN-L4.md`, "Realization for several
strands (#1224)".
-/

namespace OwnFixture

open Kernel

/-- The test at each machine of the walk of a lowering: no strand's next
step reads the environment, the machine records its trace, every running
frame's step realizes its node (`realizedAt`) under the valuation that gives a
symbol its own number, and every object a strand's atomic statement holds or
has begun on lives (`statementObjectsLiveB`). Begins are checked against all
creating nodes. -/
def realizedTest (L : Lowered) (m : Machine Pt) : Bool :=
  envFree L m && m.record && realizedAt L cells L.prog L.pr (fun p => some p) Sym.own L.insOf m &&
    statementObjectsLiveB m

/-- The test at each machine where no strand has a step: the trace has no
race by events. -/
def raceFreeEnd (_ : Unit) (m : Machine Pt) : Bool := !racesE m.trace.toList

/-- The paths of the machines at depth 16 of the walk of `firstAtomic`,
computed natively; the top's check (`firstAtomic_top`) asks every path it
meets at that depth to be here. -/
def firstAtomicFrontier : List (List Nat) :=
  lit% pathsAt firstAtomic ({} : Env).unordered 16 (Machine.start firstAtomic)

/-- The walk of the 18 steps left from the machine of the `k`-th path of
`firstAtomicFrontier`; true past the list's end. -/
def firstAtomicSubtree (k : Nat) : Bool :=
  (firstAtomicFrontier[k]?).all
    (walkAt firstAtomic ({} : Env).unordered (realizedTest firstAtomic) (fun _ _ => ())
      raceFreeEnd 18 () (Machine.start firstAtomic))

/-- Every subtree from the `k`-th on is true. -/
def SubtreesFrom (k : Nat) : Prop := ∀ i, k ≤ i → firstAtomicSubtree i = true

/-- One true subtree more. -/
theorem subtreesFrom_step {k : Nat} (hk : firstAtomicSubtree k = true) (h : SubtreesFrom (k + 1)) :
    SubtreesFrom k := by
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with e | lt
  · exact e ▸ hk
  · exact h i lt

/-- The list has 102 paths. -/
theorem firstAtomicFrontier_length : firstAtomicFrontier.length = 102 := by decide +kernel

/-- No subtree past the list's end has a path. -/
theorem subtreesFrom_end : SubtreesFrom 102 := by
  intro i hi
  unfold firstAtomicSubtree
  rw [List.getElem?_eq_none_iff.mpr (by rw [firstAtomicFrontier_length]; exact hi)]
  rfl

end OwnFixture
