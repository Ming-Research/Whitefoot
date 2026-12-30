import Whitefoot.SafetyProof.LaunchBatch
import Whitefoot.SafetyProof.LaunchCopies
import Whitefoot.ConcurrencyProof.MemberLineage.Paths
import Whitefoot.CallProof.CopyOrigins

namespace MemberProbe.CopyDeclarations
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- A first hit must identify the actual numbered cell, even after inheritance. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p t : Nat} {z : Strand SourcePt} {d dst : Place} {cell : CellPlaces}
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (le : t ≤ p) (look : (ms t).strand? z.id = some z)
    (hit : z.redirect.find? (fun e => e.1.covers d) = some (cell, dst))
    (batches : ∀ i st g es cs q y k, MemberLaunch c env ms p i st g es cs q y k →
      Batch (ms i) (ms (i+1)) st g es cs q) :
    ∃ i st g es cs q y k n cl, i < t ∧ MemberLaunch c env ms p i st g es cs q y k ∧
      cs[n]? = some cl ∧ cell = cl.places ∧ dst = copyPlace (y,0) n ∧
      (ms (i+1)).store.root? dst.root = cl.family.initialCopy := by
  exact numberedOrigin run steps le look hit batches

end MemberProbe.CopyDeclarations
