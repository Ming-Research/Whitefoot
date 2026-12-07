import Whitefoot.Interfaces

/-!
# The interface layer between calls and the relation language

Everything part L6 takes from the relation language of chapter 10, part L7
(work 495), or gives to it, is in this file and nowhere else, so that of the
two parts the one that merges later changes only this file.

L6 takes from a contract clause the places it reads through reference
parameters, with what EFF-5 reads of each position on them. Work 495 defines
the clauses themselves (`Requires`, `Ensures` and their resolved reads); when
it merges, its clauses become instances of `ContractReads`. L6 needs no
derivation of its own: whether two places are proved apart is OWN-7's
judgment of the state (`PathOverlap`), which asks the state itself.

L6 gives to L7 what work 495 calls a place context: a function's parameters
and modes, the row entries that write a reference's target, and whether the
build supplies its definition. When work 495 has merged, a map from
`Boundary` (`Boundary.lean`) onto its `PlaceCtx` is written in this file;
until then L7 reads nothing of L6.
-/

namespace Kernel

/-- What EFF-5 reads of one position on a contract footprint path: the
values it stands for at the call, one for an index or a page and two for a
range; whether it depends on a clause-bound variable or the result; whether
it lies in a requirement; and whether it is formed by arithmetic from
literals, named constants, const generics and whole by-value parameters
alone. -/
structure PosFacts where
  values : List String
  boundOrResult : Bool
  inRequirement : Bool
  closedArithmetic : Bool
  deriving DecidableEq, Repr

/-- One step of a contract footprint path: a step with no position, or a
position step with what EFF-5 reads of it. -/
inductive FootStep where
  | plain (s : RStep)
  | position (s : RStep) (facts : PosFacts)
  deriving DecidableEq, Repr

/-- One place a clause reads through reference parameter `param`, after
definitions expand [REL-1]. -/
structure FootRead where
  param : String
  steps : List FootStep
  deriving DecidableEq, Repr

/-- The reads of a contract clause through reference parameters: range
clauses with their binder bounds, guards and conclusions, entry-state reads
[MSR-3], measures, and the type invariants its parameters take, each a
`FootRead`. Work 495's `Requires` and `Ensures` give this when they merge. -/
class ContractReads (K : Type) where
  reads : K → List FootRead

end Kernel
