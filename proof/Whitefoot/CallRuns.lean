module

public import Whitefoot.PathStands
public import Whitefoot.RowCover
public import Whitefoot.WaitingForm

/-!
# What an execution gives the writes of its calls [EFF-2, EFF-5, WAIT-1]

`rowCoveredFromStart` and `CallProof.unopened_of_begun` take facts about the
paths a program names, and others about the machines of one execution.
`CallPathsRead` and `CallsRunCovered` gather those that no other premise of
part L8 gives. S5-PREMISES/2179.md gives the owner of each.

Nothing here formalizes a sentence of the specification.
-/

@[expose] public section


namespace Kernel

attribute [local instance] PointReading.own

variable {T Ty K C P : Type}

/-- The assignment in chapter 7's WAIT-1 check is the one declared at
chapter 9's boundaries (#762). -/
def CallProof.WaitsDeclared (bodies : OwnProgram Ty) (prog : Prog T K) (vm : ViewMap) : Prop :=
  ∃ waits, WaitsFormed waits bodies ∧ ∀ k f, prog.fn? (vm.name k) = some f → waits k = f.boundary.waits

/-- What the reading of a program owes of its paths and of the functions that
wait (#762): the path of each written entry resolves (`writtenPathsResolve`),
a window's part ends the path that takes it (`PartsEndPaths`), and the two
views agree on what waits. -/
structure CallPathsRead [DecidableEq T] [TypeSys T] [ContractReads K] (bodies : OwnProgram Ty) (prog : Prog T K)
    (r : Realization T P) (vm : ViewMap) : Prop where
  written : writtenPathsResolve prog r.states = true
  parts : PartsEndPaths prog r
  waiting : CallProof.WaitsDeclared bodies prog vm
  opens : OpensOnlyWhereWaiting prog r

/-- A `writes` entry of the row of `A`'s function stands in machine `m`, where `A`
runs a row, and leads there to a place over `d`: each step is within its bounds
and of the variant its value holds, and a range at the end takes the elements
the window has (`SelectsNow`). `last` and `next` are read as a call reaches them.
`RowCovers` asks no bound, so there an index past the window's length selects a
free slot [EFF-2, WIN-1]. -/
def StandsUnderRow [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) (A : ActId) (d : Place) : Prop :=
  ∃ s st fr fn i f b, RunningFrame c env m s st fr ∧ fr.act = A ∧ AtNode prog r fr.point fn i f b ∧
    ∃ e ∈ f.boundary.row, e.cat = .writes ∧ ∃ ts,
      (r.states fn i).resolve ⟨.refParam e.root, e.steps⟩ = some (.path ⟨.refParam e.root, ts⟩) ∧
      ∃ x, rootSel m.store A (.refParam e.root) = some x ∧
        VariantsHeld (r.states fn i).tc (r.val m fr) m.store x (stepsDuringCall ts) ∧
        ∃ y, StateProof.PlacesSeen.SelectsNow (r.states fn i).tc (r.val m fr) m.store x (stepsDuringCall ts) y ∧
          ∃ p ∈ y.places, p.covers d = true

/-- A write made for activation `A` at a place it was passed, which the row of its
function covers in the store `A` first runs in, lies there under an entry that
stands. Where an entry over the place does not stand, as an index past the length,
the call made the place before it wrote there, and its row names that write too
[EFF-1]. -/
def WritesStandAtEntry [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ j A e, FirstRuns c env ms j A e → ∀ t n s x a, t < p → MadeAt ms t n s x a → BegunFrom c env ms p A x →
    PassedTo c env r ms p A t a.place → a.writes = true →
    RowCovers c env prog r ms t A (ms e).store true a.place → StandsUnderRow c env prog r (ms e) A a.place

/-- What the machines of an execution through turn `p` owe the cover of its
calls' writes. Each field is a statement of its own, with its owner there. -/
structure CallsRunCovered [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (c : C) (env : Env)
    (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P) (p : Nat) : Prop where
  refs : ReferencesKept c env prog r ms p
  passed : PassedPathsStandAt c env prog r (ms p)
  positions : ∀ q, q ≤ p → CoverPositionsKeptAt c env prog r (ms q)
  states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q
  stored : ∀ q, q < p → CoverTargetsStoredAt c env prog r (ms q)
  arguments : ∀ q, q < p → WrittenArgumentsStoredAt c env prog r (ms q) (ms (q + 1))
  rows : ∀ q, q < p → RowReachedByNodeAt c env prog r (ms q) (FunctionAt c env ms p)
  guards : ∀ q, q < p → GuardReadsReachedAt c env prog r ms q
  joins : ∀ q, q < p → JoinCoveredByRowAt c env prog r ms p q
  supplied : SuppliedKeepsRow c env prog r ms p
  controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)
  crossing : CrossingSlotsTouched c env prog r ms p
  standing : WritesStandAtEntry c env prog r ms p

end Kernel
