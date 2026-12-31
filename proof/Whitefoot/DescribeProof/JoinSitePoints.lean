module

public import Whitefoot.Rows

/-!
# The points at a join site

The condition on the phases that read the scope of a join site.
-/

@[expose] public section

namespace Kernel.DescribeProof.KnownReferents

variable {f : SourceFn} {q : SPos} {ph : Nat}

/-- Phases 5 and 6 read the scope of the join site. -/
def AtSite (f : SourceFn) (q : SPos) (ph : Nat) : Prop :=
  ph = 5 ∨ ph = 6 → ∀ s, stmtAt f.body q = some s →
    (spawnBinding? s).isSome = true ∧ (blockAt f.body q.dropLast).isSome = true

end Kernel.DescribeProof.KnownReferents
