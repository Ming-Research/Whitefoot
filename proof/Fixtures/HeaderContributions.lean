import Whitefoot.DescribeProof.ReferentVersions.HeaderContributions

/-! # Structural writes at a partial loop overlay (#2263) -/

namespace HeaderContributions

open Kernel Kernel.DescribeProof Kernel.ReferentVersions Kernel.ReferentVersions.HeaderOrigins

example {T : Type} [DecidableEq T] {o : OverlapAt T} {l : Loc T} {x : String}
    {writes : List PathAccess} (same : o.sameAccess writes true true l = true)
    (root : l.root = .refParam x) :
    ∃ p : CodePath, (⟨true, p⟩ : PathAccess) ∈ writes ∧ p.root = .refParam x ∧ l ∈ o.reached true p :=
  HeaderOrigins.same_write same root

-- The two missing origin applications are preserved at 7d9b487e86.
-- These check only the implications from an identified ownership access.
#print axioms HeaderOrigins.node_write
#print axioms HeaderOrigins.contributes_of_node
#print axioms HeaderOrigins.Contributes.region

end HeaderContributions
