import Whitefoot.DescribeProof.Returns.Typed

/-!
# Transport the caller's physical comparisons to a candidate return
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {u : SValuation}
  {ws : List (String × Place)}

/-- With no reference writes the candidate store agrees everywhere.
The history and the continuation result need not be fixed. -/
theorem empty_lookups (laws : StateLaws σ) (cov : CoversUnder σ st a u)
    (rooted : st.formalsRooted = true) (same : a.sameBut b)
    (outside : ∀ p, b.store.get? p = a.store.get? p) :
    lookupsKept st a b [] = true := by
  have changed : Changed (Listed []) a.store b.store :=
    changed_at_return (fun p _ => outside p) (by simp)
  refine (after_reads laws cov rooted same changed (by simp) ?_ ?_).2
  · intro r ver d c ty _ _ _ _ part _ z _ marked _
    rw [captureContents_agree (s := b.store) (t := a.store) c (fun p _ => outside p)]
    obtain ⟨⟨i, k⟩, eq⟩ := Option.isSome_iff_exists.mp marked
    simp [partAlike, eq]
  · simp

end Kernel.DescribeProof.Returns
