import Whitefoot.ChapterSetting
import Whitefoot.DescribeProof.ClauseReads.Shape
import Whitefoot.StateProof.Header.Observed
import Whitefoot.StateProof.Header.Written
import Whitefoot.StateProof.MeasureInputs

/-!
# Reading a range length and reading below a range

The length name denotes a word even when the selected leg never
materializes a vector. The vector, where present, is a projection.
Use its source paths to type elements in the original capture.
-/

namespace Kernel.StateProof

/-- Restrict completed formal bases to the case needed by a single selection. -/
theorem single_bases_of_read_base {σ : StateSetting} {st : State σ} {v : SValuation}
    (bases : ∀ r d ver ty, st.formal? r = some d → st.rootVer r = some ver → st.tyOf ver = some ty →
      ReadBase σ ty (contentValue (evalAll σ v st) ver) (st.projectionOf r).isSome) :
    PointValues.SingleBases st v := by
  intro r d ver ty formal single root type
  have h := bases r d ver ty formal root type
  have plain : st.projectionOf r = none := by
    unfold State.projectionOf
    rw [formal]
    simp only [Option.bind_eq_bind, Option.bind_some, single]
    rfl
  rw [plain] at h
  exact h

/-- The range check on an extent node supplies the bounds for the
chapter's unsigned word. Arbitrary state settings need not admit it. -/
private theorem length_word {I : ChapterInput} {z : Int}
    (h : inTypeRange I.chapterSetting (.owned (.int 64 false z)) (I.chapterSetting.int 64 false) = true) :
    typedHeld I.chapterSetting (.owned (.int 64 false z)) (I.chapterSetting.int 64 false) = true := by
  refine Bool.and_eq_true_iff.2 ⟨h, ?_⟩
  change (decide (0 ≤ z) && decide (z ≤ (2 : Int)^64 - 1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have scalar : I.cells.scalar (.int 64 false) (.int 64 false z) = true := by
    change Owned.isInt 64 false (.int 64 false z) = true
    simp [Owned.isInt, inRange] <;> omega
  have prim : I.cells.primitive (.int 64 false) = true := rfl
  change fitsTy I.cells (.int 64 false) (.int 64 false z) = true
  simp [fitsTy, fitsF, prim, scalar]

theorem mapped_length_typed {I : ChapterInput} {st : State I.chapterSetting} {v : SValuation} {m : ReadMap}
    {u : ReadUse} {b : Bool} {y : String} {S : Bool → Store} {target : I.chapterSetting.Ty}
    {P : Bool → Owned → Prop} {base : RunBase} {es ks : List Place} {t : Term}
    (wf : st.WellFormed = true) (sel : u.selection = some b) (mapped : u.mapped m = some y)
    (len : u.term = .measure (.deref t) "len")
    (legs : Mapped st v S m u.root (.range base es ks) target P) :
    Holds1 st v y (.int 64 false (Int.ofNat es.length)) (I.chapterSetting.int 64 false) ∧
      typedHeld I.chapterSetting (.owned (.int 64 false (Int.ofNat es.length)))
        (I.chapterSetting.int 64 false) = true := by
  obtain ⟨_, _, _, _, length⟩ := legs
  obtain ⟨name, chosen, cases⟩ := mapped_selection sel mapped
  have used : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
    cases b with
    | false => exact Or.inl (by rw [show m.deref u.root = some name from chosen]; rfl)
    | true => exact Or.inr (by rw [show m.entryDeref u.root = some name from chosen]; rfl)
  obtain ⟨z, hz, held⟩ := length used
  have eq : y = z := by
    rcases cases with ⟨no, _⟩ | ⟨n, hn, ⟨eq, _⟩ | ⟨_, _, other⟩⟩
    · rw [hz] at no
      cases no
    · exact eq.trans (Option.some.inj (hn.symm.trans hz))
    · exact (other t len).elim
  subst y
  exact ⟨held, length_word (I := I) (Holds1.range wf held)⟩

theorem projected_element_typed {σ : StateSetting} {ty : σ.Ty} {src : RangeSource} {base : Option Place}
    {b d : RunBase} {es ks ps qs : List Place} {c : String} {w : Option Owned} {z x : Owned}
    {i j : Nat} {q : Place} (laws : StateLaws σ) (projected : src.projection = some c)
    (apart : placesApart es = true) (parentSlot : es[j]? = some q) (slot : ps[i]? = some q)
    (typed : ReadBase σ ty w true)
    (contents : src.contents base (some (.range b es ks)) (some (.range d ps qs)) w = some z)
    (present : z.at? [i] = some x) :
    w.bind (·.at? [j]) = some x ∧ ∃ el, σ.element ty = some el ∧ typedHeld σ (.owned x) el = true := by
  obtain ⟨el, a, element, rfl, atSlot⟩ := typed
  obtain ⟨xs, rfl, slots⟩ := HeaderPlaces.contents_slots contents
  obtain ⟨path, selected, value⟩ := slots i q slot
  have original := versionPath_projected (b := b) (ks := ks) projected base apart parentSlot
  obtain rfl := Option.some.inj (selected.symm.trans original)
  have found : a.at? [j] = some x := by
    rw [at_part, get?_ofList, value] at present
    exact present
  exact ⟨found, el, element, typedHeld_of_typed laws (atSlot j x found)⟩

end Kernel.StateProof
