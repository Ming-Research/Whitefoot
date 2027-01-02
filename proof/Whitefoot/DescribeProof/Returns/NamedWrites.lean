module

public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.DescribeProof.SavedPlaces.Acts
public import Whitefoot.DescribeProof.HeldReferences.Known

/-! # Names at a substituted write

Use the actual argument even when the source of a capture is its parent.
The original parameter lookup fixes which argument produced the write. -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites SavedPlaces HeldReferences

theorem named_write {σ : StateSetting} {st : State σ} {a : ArrivalAt σ}
    {v : SValuation} {info : CallInfo σ} {x w : String × RowRegion}
    {t : RefTarget} {r : String} {g : Held} {tr ty : σ.Ty}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (written : w ∈ σ.rowWrites info.callee) (act : info.actualWrite st.canon w = some x)
    (ref : info.refs.lookup w.1 = some r) (typed : st.tyOf x.1 = some tr)
    (refer : σ.referent tr = some ty) (content : contentIn (evalAll σ v st) x.1 = some g)
    (only : chosenTargets st v x = [t]) (named : NamedValue st v a (st.canon r)) :
    (∀ q ∈ heldPlaces g, ∃ d ∈ st.locationsOf t x.1, d.root = t.root ∧
      ∃ path, pathOf st v t.root x.1 q = some path) ∧
      heldWithin σ st v t x.1 = true := by
  obtain ⟨_, lookup, eq⟩ := actual_ref (st := st) act
  rw [Option.some.inj (lookup.symm.trans ref)] at eq
  have canon := Growing.canon_of_has wf (has_of_tyOf typed)
  have known : st.placesKnown x.1 = true := by
    have twice : st.canon (st.canon r) = st.canon r := by rw [← eq, canon]
    rw [eq]
    unfold State.placesKnown
    rw [known_canon st _ twice]
    exact EntryRows.references_known (Bool.and_eq_true_iff.mp formed).1 ref
  have isRef : ((st.tyOf x.1).bind σ.referent).isSome = true := by rw [typed, Option.bind_some, refer]; rfl
  rw [← eq] at named
  have mem : x ∈ callWrites σ info st.canon := List.mem_filterMap.mpr ⟨w, written, act⟩
  have writes := written_writable formed mem only
  have names := ((named known isRef t only g content).ordinary writes).1
  constructor
  · obtain ⟨_, _, each⟩ := names
    intro q hq
    obtain ⟨d, hd, root, _, ks, s, _, _, _, placed, _⟩ := each q hq
    exact ⟨d, hd, root, ks.path ++ s, placed⟩
  · refine NamedReference.heldWithin (a := a) (g := g) laws ?_ ?_ (writable_ordinary writes)
    · rw [canon]
      exact names
    · rw [canon]
      exact content

end Kernel.DescribeProof.Returns
