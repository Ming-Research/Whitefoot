module

public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.DescribeProof.HeldReferences.Known
public import Whitefoot.DescribeProof.SavedPlaces.Acts

/-! # Location checks for all selected table operands -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites StateProof.Extend SavedPlaces

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {a : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)}

/-- A resolved write has already checked the locations of the reference.
An operand without such a write needs its own location evidence. -/
theorem table_bounds (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v a.store r e.held ty ∧ TargetKept σ st v r)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v w = [t] ∧
      rowPlaces σ st v a.store w.1 t w.2 = some qs)
    (saved : ∀ x r, info.refs.lookup x = some r →
      (¬ ∃ row, (st.canon r, row) ∈ callWrites σ info st.canon) →
      ∀ t ver, (st.targetsOf st.nodes.length (st.canon r)).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
        st.rootVer t.root = some ver →
        SourceWithin st v (st.writeSource (st.locationsOf t) t.root (st.canon r)) ver)
    (op : String) (k : Nat) (t : TableTarget) (member : (k, t) ∈ (tableCall st info op).windows)
    (selected : t.target.selected v (evalAll σ v st) = true) : SourceWithin st v t.src t.before := by
  obtain ⟨_, r, before, ref, target, version, eq⟩ := tableTarget_spec (windows_targets member)
  rw [eq]
  dsimp only
  have lookup := CallReads.lookup_of_mem (CallReads.nodup_right (CallReads.formed_of formed).keys) ref
  obtain ⟨e, he, name, ty, refers, typed, _⟩ := reference_entry formed args lookup
  rw [← name] at lookup
  have canon := Growing.canon_of_has well (has_of_tyOf typed)
  have hit : t.target ∈ (st.targetsOf st.nodes.length (st.canon r)).filter
      (RefTarget.selected v (evalAll σ v st)) := List.mem_filter.mpr ⟨target, selected⟩
  by_cases written : ∃ row, (st.canon r, row) ∈ callWrites σ info st.canon
  · obtain ⟨row, listed⟩ := written
    obtain ⟨u, _, only, places⟩ := one _ listed
    change t.target ∈ chosenTargets st v (st.canon r, row) at hit
    rw [only, List.mem_singleton] at hit
    subst u
    exact Writes.heldWithin_at (rowPlaces_within places) version
  obtain ⟨u, only, _⟩ := (initial e he r ty lookup refers).1
  rw [← CallReads.targetsOf_canon canon] at only
  rw [only, List.mem_singleton] at hit
  subst u
  exact saved e.name r lookup written t.target before only version

end Kernel.DescribeProof.Returns
