module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.ReferentVersions.HeaderEdges

/-! # Recovering stored referents from a whole write (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
  {r : String} {d : FormalReads} {ty : σ.Ty} {c : Held} {x : Option Owned}
  {s entry : Store} {p : Place} {e : RowEntry}

/-- The version agrees at the empty path for an ordinary reference.
For a range use each original ordinal separately. The entry capture
gives the locations, the current version gives the occupied values. -/
theorem ValueAt.stored_whole (value : ValueAt σ row alive s r d ty c x)
    (laws : StateLaws σ) (held : captureTyped σ ty d.mode entry p c = true)
    (mem : e ∈ row) (write : e.cat = .writes) (param : e.path.param = d.parameter)
    (bare : e.path.steps = []) : ReferentThere σ s ty c := by
  have tracked : Tracked row alive r d := tracked_row mem write param fun _ => bare
  have agree := value.agrees e mem write param
  have typed := value.base tracked
  rw [← Writes.capture_mode held] at typed
  cases c with
  | owned => cases held
  | ref base keys =>
    obtain ⟨w, present⟩ := Option.isSome_iff_exists.mp (value.present tracked)
    have same := agree [] base ⟨by simp [RowPath.below, bare], by simp [Place.below]⟩
    rw [Writes.bind_at_nil] at same
    have ordinary : ∀ y, x = some y → σ.typed y ty = true := typed
    exact ⟨w, same.symm.trans present, typedHeld_of_typed laws (ordinary w present)⟩
  | range base es keys =>
    simp only [captureTyped, Bool.and_eq_true] at held
    obtain ⟨_, _, initial⟩ := (Option.any_eq_true _ _).mp held.2
    obtain ⟨el, w, element, present, slots⟩ :
        ∃ el w, σ.element ty = some el ∧ x = some w ∧
          ∀ i y, w.at? [i] = some y → σ.typed y el = true := typed
    refine ⟨projectRange s es, rfl, placesApart_nodup held.1.1.2, ?_, el, element, ?_⟩
    · intro z hz
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp initial z hz)).1
    intro z hz
    obtain ⟨j, slot⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp
      (value.filled tracked base es keys rfl j z slot w present)
    have same := agree [j] z ⟨bare, j, rfl, slot⟩
    rw [present] at same
    exact ⟨y, same.symm.trans found, typedHeld_of_typed laws (slots j y found)⟩

/-- Apply the whole write in the state selected by the incoming edge,
using its capture and the type of its entry version. -/
theorem AtFormals.stored_whole {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (incoming : AtFormals st v (ValueAt σ row alive a.store))
    (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (formal : st.formal? r = some d) (type : st.tyOf (entryVerName r) = some ty)
    (cap : contentIn (evalAll σ v st) d.capture = some c)
    (whole : ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧ e.path.steps = []) :
    ReferentThere σ a.store ty c := by
  obtain ⟨e, mem, write, param, bare⟩ := whole
  obtain ⟨ver, actualTy, actual, root, found, saved, value⟩ := incoming r d formal
  have eqTy := Option.some.inj (found.symm.trans type)
  have eqCap := Option.some.inj (saved.symm.trans cap)
  subst actualTy actual
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨original, originalTy, parts⟩ := Iterations.formalParts_of laws agree
  have typeEq := Option.some.inj (parts.entryTy.symm.trans type)
  have capEq := Option.some.inj (parts.capture.symm.trans cap)
  subst originalTy original
  exact value.stored_whole laws parts.held mem write param bare

end Kernel.ReferentVersions
