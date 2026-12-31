module

public import Whitefoot.Interface.Relations
public import Whitefoot.Interpreter

/-!
# What an event or a store leaves of a place

A place that holds nothing to release, and an event that ends no reference to it.
-/

@[expose] public section

namespace Kernel

namespace CallWrites

/-- What an event leaves of a reference in root `r` that selects `ts` and depends
on `base`: it is of none of the kinds that end one [REF-2, PRE-1, SHARE-2]. -/
structure PreservesRef (r : Root) (ts : List Place) (base : RefSupport) (e : Event) : Prop where
  binds : ∀ q us b, e.kind = .refBind q us b → q ≠ r
  ends : ∀ rs, e.kind = .scopeEnd rs → ∀ x ∈ rs, x ≠ r ∧ ∀ q ∈ ts ++ base.places, q.root ≠ x
  completes : ∀ o, e.kind = .atomicEnd o → ∀ q ∈ ts ++ base.places, q.root ≠ .state o
  windows : ∀ b, e.kind = .window b → b.holders.contains r = false
  written : ∀ a, e.kind = .access a → a.kind ≠ .read →
    (∀ q ∈ ts, machineRel.properPrefix a.place q = false) ∧ ∀ q ∈ base.places, a.place.covers q = false
  taken : ∀ a, e.kind = .access a → a.kind = .consume → a.updateTarget = false → ∀ q ∈ ts, a.place.covers q = false

end CallWrites

end Kernel

namespace Kernel

namespace ReturnPlaces

/-- The place holds nothing whose release does work. -/
def Quiet (s : Store) (p : Place) : Prop :=
  ∀ h, s.get? p = some h → h.releaseWork = false

end ReturnPlaces

end Kernel
