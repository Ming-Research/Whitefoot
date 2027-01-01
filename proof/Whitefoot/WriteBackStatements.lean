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
