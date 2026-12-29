import Whitefoot.DescribeProof.CreatedStates
import Whitefoot.DescribeProof.SuppliedEntry
import Whitefoot.DescribeProof.ClauseReads.RootedReads
import Whitefoot.StateProof.FramesAlike

/-! # The value installed by a supplied shared constructor -/

namespace Kernel.DescribeProof.SuppliedBirth

open StateProof ClauseRoots RelSubst ReadMapProof NamedClauses

variable {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {x : String} {ty : σ.Ty}

/-- Transport the entry's one owned argument to the state root after both
writes. The parameter may have been consumed in the meantime. -/
theorem installed_argument (laws : StateLaws σ)
    (plain : ∀ y t k, σ.constant y = some (t, k) → σ.referent t = none)
    (formed : sig.formed = true) (params : sig.params = [(x, ty, false)])
    (positions : ∀ c ∈ σ.carries ty, (x, c, PlaceKind.requirement) ∈ invariantPositions σ.toRelSetting sig.ctx)
    (met : EntryMeets σ sig a) (same : a.entry = a.store)
    {p : Place} {v : Owned} (place : a.place x = some p) (get : a.store.get? p = some (.owned v))
    {after : Store} (kept : ConstantsKept σ.toRelSetting a.store after) (history : σ.History) (o : ObjId) :
    typedHeld σ (.owned v) ty = true ∧ InvariantsMet σ history after (.state o) v ty := by
  have mem : (x, ty, false) ∈ sig.params := by simp [params]
  obtain ⟨q, h, atQ, held, typed, _⟩ := met.1 _ _ _ mem
  cases Option.some.inj (atQ.symm.trans place)
  cases Option.some.inj (held.symm.trans get)
  exact ⟨typed, invariantsMet_store kept
    (entry_invariants laws plain formed params positions met same place get (.state o))⟩

end Kernel.DescribeProof.SuppliedBirth
