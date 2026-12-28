import Whitefoot.DescribeProof.Expressions.GuardPositions
import Whitefoot.DescribeProof.Expressions.WaitingHandles
import Fixtures.GuardEntry
import Fixtures.DeclaredPlaces

/-!
# Source and waiting-frame inputs to the expression walks (#2225)
-/

namespace WaitingReads

open Kernel Kernel.DescribeProof

example : ∀ (R : Reader) src, R.Reads src → GuardPositions (R.source src) :=
  guardPositions_of_reads

example (places : PlacesStep) (forms : ReferencesForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic) :
    EveryDescribed GuardsTake :=
  guards_of_reads places forms covered formed typed ways selects refs led keys others

example : StepStaysCovered → EveryDescribed HandlesRead := handlesRead_of_waiting

-- #2154 has the coverage in scope and passes no separate handle premise.
example (places : PlacesStep) (forms : ReferencesForm)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys) (others : OthersAndAtomic) :
    EveryDescribed HandlesTake :=
  handles_of_waiting places forms covered formed typed ways selects refs led keys others

-- The two occurrences spell the same expression. Only their positions
-- differ. This probes the parsed tree, independently of type acceptance.
private def sameSpelling : Option (Bool × Bool × Bool × Bool) := do
  let tree ← DeclaredPlaces.treeOf ("fn test(x: &Shared<Bool>) -> result: Bool reads(x) waits {\n" ++
    "  atomic x = &x^ when x^ {\n    return x^;\n  }\n}\n")
  let f ← (readSource tree).fn? "test"
  let s ← stmtAt f.body [0]
  let (_, p) ← (atomicTargets s).head?
  let g ← atomicGuard? s
  return (g.tokens.map (·.text) == (placeExpr p).tokens.map (·.text),
    TypedWalks.typed f [0] (placeExpr p), TypedWalks.typed f [0] g, TypedWalks.typed f [0, 0, 0] g)

#guard sameSpelling == some (true, true, false, true)

end WaitingReads
