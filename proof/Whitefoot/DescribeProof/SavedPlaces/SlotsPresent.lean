module

public import Whitefoot.DescribeProof.SavedPlaces.StoreView
public import Whitefoot.StateProof.Header.HeldPlaces

/-!
# The slots of a run at an entry capture

The condition that a slice's places are present in both contents, and that a capture's
slots are disjoint.
-/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof

open StateProof.NamedPlaces StateProof.SavedInput

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v : SValuation}

/-- Only taking a run of a single place requires a bound on its
storage, and the same tags above each slot in both contents. Taking a subrange inherits its parent's witnesses. -/
def SlotsPresent (S : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String)
    (base : RunBase) (es : List Place) (ty : σ.Ty) : Prop :=
  let memo := evalAll σ v S
  let proj := S.projectionOf root
  ∀ ev, S.rootVer root = some ev → ∀ q,
    LandsFrom proj (v.place root) (proj.bind (contentIn memo)) base.toPlace q →
    ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      TagsAgree [contentValue memo ev, ownedOf (rootContent S a root)] (q ++ σ.toRelSetting.slotPath ty k) ∧
      ∀ y, some y ∈ [contentValue memo ev, ownedOf (rootContent S a root)] →
        Stands (y.at? q) (σ.toRelSetting.slotPath ty k)

end Kernel.DescribeProof.SavedPlaces
