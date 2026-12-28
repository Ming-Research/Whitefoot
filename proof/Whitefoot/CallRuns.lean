import Whitefoot.RowCover
import Whitefoot.WaitingForm

/-!
# What an execution gives the writes of its calls [EFF-2, EFF-5, WAIT-1]

`rowCoveredFromStart` and `CallProof.unopened_of_begun` take facts about the
paths a program names, and others about the machines of one execution.
`CallPathsRead` and `CallsRunCovered` gather those that no other premise of
part L8 gives. S5-PREMISES/2179.md gives the owner of each.

Nothing here formalizes a sentence of the specification.
-/

namespace Kernel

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
  rows : ∀ q, q < p → RowReachedByNodeAt c env prog r (ms q)
  guards : ∀ q, q < p → GuardReadsReachedAt c env prog r ms q
  joins : ∀ q, q < p → JoinCoveredByRowAt c env prog r ms p q
  supplied : SuppliedKeepsRow c env prog r ms p
  controls : ∀ q, q < p → ControlsNameOwnAt c env prog r (ms q)
  crossing : CrossingSlotsTouched c env prog r ms p

end Kernel
