module

public import Whitefoot.RowActsStatements.Storage
public import Whitefoot.StateProof.WholeTyped

/-!
# Where an update writes its call's result back (part L8, #2187)

An in-place update locates its target once, before the call, and the machine
saves that place for the return [OP-12]. The state names the target by a path
in the act after the call. What follows says that the two are one place, in the
store the call left, and what a write there needs of the types on the way.
-/

@[expose] public section


namespace Kernel

/-- The information about a reference and its enclosing storage used
to type a write. It can come from a row or from a returned call. A place in a constant's
storage is left out, since no write reaches one. -/
def TargetStorage {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (ref root : String) : Prop :=
  ∀ h rty, contentIn (evalAll σ v st) (st.canon ref) = some h →
    (st.tyOf (st.canon ref)).bind σ.referent = some rty →
    ReferentThere σ a.store rty h ∧
    (∀ x ∈ h.typedPlaces rty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces st a root, ∃ q, x.1 = u.1.below q ∧
      TypeLeads σ (tagsAt a.store u.1) u.2 q x.2) ∧
    ∀ d c ty, st.formal? root = some d → a.capture d = some c → (st.rootVer root).bind st.tyOf = some ty →
      ReferentThere σ a.store ty c

/-- The parameter's observations use its entry positions. -/
def TargetRegions {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (root : String) : Prop :=
  ∀ old, (root, old) ∈ st.roots → ∀ d, st.formal? root = some d → ∀ ty, st.tyOf old = some ty →
    ∀ o ∈ d.regions σ (frozenIndex st a.entry (a.inputs d) d) false,
      StateProof.WholeTyped.Selecting σ (fun x => frozenIndex st a.entry (a.inputs d) d (.name x)) o ty

/-- At the arrival `a`, under the valuation `v`, the act writes at the place `q`:
one of a binding by the path from its own root, and one through a reference
by the one target the reference has there, which is still valid and leads to
storage of its type. An act that writes no place asks nothing. -/
def WritesBackAt {σ : StateSetting} (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : Place) : Act σ → Prop
  | .write root path _ _ => referentBinding root = none ∧ placeUnder σ st v root path = some q
  | .through ref path _ _ => referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref ∧
      ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t path = some q ∧ TargetStorage st a v ref t.root ∧ TargetRegions st a t.root
  | _ => True

end Kernel
