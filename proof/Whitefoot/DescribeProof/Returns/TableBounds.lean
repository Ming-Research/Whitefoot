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
An operand without such a write uses its own saved places. The latter
case needs the version witness. A saved word of a length has no place in a
version, so the caller excludes it. -/
theorem table_bounds (laws : StateLaws σ) (well : st.WellFormed = true)
    (formed : info.formedIn st = true) (args : ReturnArgs σ st info v params)
    (initial : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      SelectedSource σ st v a.store r e.held ty ∧ TargetKept σ st v r)
    (one : ∀ w ∈ callWrites σ info st.canon, ∃ t qs, chosenTargets st v w = [t] ∧
      rowPlaces σ st v a.store w.1 t w.2 = some qs)
    (saved : ∀ e ∈ params, ∀ r ty, info.refs.lookup e.name = some r → σ.referent e.ty = some ty →
      st.tyOf (st.canon r) = some e.ty → contentIn (evalAll σ v st) (st.canon r) = some e.held →
      ∀ t, (st.targetsOf st.nodes.length (st.canon r)).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      targetAt σ st v a.store t e.held ty = true →
      (st.writeSource (st.locationsOf t) t.root (st.canon r)).locs ≠ [] →
      (¬ ∃ row, (st.canon r, row) ∈ callWrites σ info st.canon) →
      NamedValue st v a (st.canon r) ∧ ∀ word : EntriesWord, e.held ≠ word.held)
    (op : String) (k : Nat) (t : TableTarget) (member : (k, t) ∈ (tableCall st info op).windows)
    (selected : t.target.selected v (evalAll σ v st) = true) :
    t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn (evalAll σ v st)))
      (contentIn (evalAll σ v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
      (contentValue (evalAll σ v st) t.before) = true := by
  obtain ⟨_, r, before, ref, target, version, eq⟩ := tableTarget_spec (windows_targets member)
  rw [eq]
  dsimp only
  have lookup := CallReads.lookup_of_mem (CallReads.nodup_right (CallReads.formed_of formed).keys) ref
  obtain ⟨e, he, name, ty, refers, typed, read⟩ := reference_entry formed args lookup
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
  by_cases empty : (st.writeSource (st.locationsOf t.target) t.target.root (st.canon r)).locs = []
  · simp only [RangeSource.within, empty, List.isEmpty_nil, Bool.true_or]
  obtain ⟨u, only, actual⟩ := (initial e he r ty lookup refers).1
  rw [← CallReads.targetsOf_canon canon] at only
  rw [only, List.mem_singleton] at hit
  subst u
  have known : st.placesKnown (st.canon r) = true := by
    unfold State.placesKnown
    rw [HeldReferences.known_canon st _ canon]
    exact EntryRows.references_known (Bool.and_eq_true_iff.mp formed).1 lookup
  have refer : ((st.tyOf (st.canon r)).bind σ.referent).isSome = true := by
    rw [typed, Option.bind_some, refers]
    rfl
  obtain ⟨value, noLength⟩ := saved e he r ty lookup refers typed read t.target only actual empty written
  obtain ⟨⟨ev, found, named⟩, _⟩ := (value known refer t.target only e.held read).resolve_right
    fun ⟨_, _, _, word, same⟩ => noLength word same
  have same := Option.some.inj (found.symm.trans version)
  subst ev
  dsimp only [State.writeSource, State.rangeSource]
  rw [canon, read]
  exact named.within laws (st.canon r) List.mem_cons_self

end Kernel.DescribeProof.Returns
