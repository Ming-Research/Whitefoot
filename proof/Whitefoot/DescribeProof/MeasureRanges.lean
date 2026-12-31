module

public import Whitefoot.ChapterSetting
public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.StateProof.EntriesWord
public import Whitefoot.StateProof.Header.Observed
public import Whitefoot.StateProof.Header.Written
public import Whitefoot.StateProof.MeasureInputs

/-!
# Reading a range length and reading below a range

The length name denotes a word even when the selected leg never
materializes a vector. The vector, where present, is a projection.
Use its source paths to type elements in the original capture.
-/

@[expose] public section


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

/-- An element read at its subscript in the original capture, and a part
below it. No type of the whole run is involved. -/
theorem projected_slot_typed {σ : StateSetting} {src : RangeSource} {c ver : String} {v : SValuation}
    {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {path : SPath} {b : RunBase}
    {es ks : List Place} {ty : σ.Ty} {x : Owned} (laws : StateLaws σ)
    (projected : src.projection = some c) (whole : src.ref = c)
    (capture : contentIn memo c = some (.range b es ks)) (apart : placesApart es = true)
    (refers : (tyOf c).bind σ.referent = some ty) (base : ReadBase σ ty (contentValue memo ver) true)
    (indexed : ∃ i rest, path = .index i :: rest)
    (read : src.read σ v memo tyOf ver path = some (.owned x)) :
    ∃ target, pathTy σ ty path = some target ∧ typedHeld σ (.owned x) target = true := by
  obtain ⟨el, w, element, value, slots⟩ := base
  unfold RangeSource.read at read
  simp only [value, projected, whole, capture, Option.bind_eq_bind, Option.bind_some] at read
  split at read
  next q k address =>
    obtain ⟨u, part, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    obtain ⟨i, rest, z, _, y, _, target, eq, _, _, _, first, walk, last, _⟩ :=
      address_slot projected apart refers element address part
    subst path
    refine ⟨target, ?_, typedHeld_of_typed laws (laws.parts _ _ _ _ _ _ _ (slots _ y first) walk last)⟩
    simp only [pathTy, element, Option.bind_some]
    exact Writes.walk_type walk
  ·
    obtain ⟨_, number, _⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, _, _, _, found⟩ := number_at_map number
    obtain ⟨i, rest, rfl⟩ := indexed
    have different : ((.index i :: rest : SPath) == [.field "len"]) = false := by
      exact beq_eq_false_iff_ne.2 (by simp)
    have view : EntriesWord.ofView σ ty (.range b es ks) (.index i :: rest) = none := by
      simp [EntriesWord.ofView, StateSetting.entriesLength, different, guard]
    rw [refers] at found
    simp [RangeSource.numberAtMap, view] at found

end Kernel.StateProof
