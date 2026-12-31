module

public import Whitefoot.ChapterSettingProof.Parts
public import Whitefoot.SecondCaseState

/-!
# The two whole programs' settings read references, types and arrays exactly

The settings of `FirstCaseState.lean` and `SecondCaseState.lean` are smaller
than the chapters' own (`ChapterSetting.lean`), and the kernel's walks run in
them. These are the laws of `StateLaws` and `ReadsTrace` they have to meet for
what the walks prove to be about valid references [REF-2] and about one type
at a time; `Fixtures/SettingLaws.lean` holds the forms that fail them.
-/

@[expose] public section


namespace Kernel

/-! ## References -/

/-- The first program's states read the validity of a reference and the
capture of a range as chapter 7 gives them of the trace [REF-2]. -/
theorem firstCase_readsTrace : ReadsTrace firstCaseStateSetting ValidityDigest.ofTrace := ValidityDigest.answers

/-- The second program's do. -/
theorem secondCase_readsTrace : ReadsTrace secondCaseStateSetting ValidityDigest.ofTrace := ValidityDigest.answers

/-! ## Types -/

/-- Types the first program's setting takes for one are one. -/
theorem firstCase_same_ty (t u : firstCaseStateSetting.Ty) (h : firstCaseStateSetting.sameTy t u = true) : t = u :=
  (MT.same_iff _ _).1 h

/-- Types the second program's setting takes for one are one. -/
theorem secondCase_same_ty (t u : secondCaseStateSetting.Ty) (h : secondCaseStateSetting.sameTy t u = true) : t = u :=
  (MT.same_iff _ _).1 h

/-! ## The second program's arrays -/

theorem runOf?_spec {t : MT} {e : Ty} (h : runOf? t = some e) : ∃ paged, t = .owned (.run paged e) := by
  unfold runOf? at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

theorem lengthOf?_eq {t : MT} {a b : Owned} (count : a.partCount = b.partCount) : lengthOf? t a = lengthOf? t b := by
  unfold lengthOf?
  rw [count]

/-- The slot of an offset and the measure `len` read of a value only how many
parts it has, so two values with as many parts have one layout. -/
theorem secondCase_layout_stable (ty : secondCaseStateSetting.Ty) (a b : Owned) (q : LayoutQuery)
    (_ : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (_ : ∀ p ∈ layoutPaths secondCaseStateSetting ty a q, a.at? p = b.at? p) :
    SameLayout secondCaseStateSetting ty a b q := by
  refine ⟨rfl, ?_⟩
  cases q with
  | slot z =>
    exact congrArg (fun l : Option Nat => l.bind fun n => if 0 ≤ z ∧ z.toNat < n then some z.toNat else none)
      (lengthOf?_eq (t := ty) count)
  | segment z => exact fun _ _ _ => rfl
  | rowSlots sel => exact fun _ => rfl
  | measure m =>
    exact ⟨rfl, congrArg (fun l : Option Nat => if m == "len" then l.map Int.ofNat else none)
      (lengthOf?_eq (t := ty) count)⟩

/-- A range's projection is the plain sequence of the array's elements. -/
theorem secondCase_projection {ty el : MT} (h : secondCaseStateSetting.element ty = some el) :
    ∃ paged e, el = .owned e ∧ secondCaseStateSetting.projectionTy ty = .owned (.run paged e) := by
  have h' : (match runOf? ty with
    | some e => some (MT.owned e)
    | none => (arrayOf? ty).map fun (e, _) => MT.owned e) = some el := h
  cases hr : runOf? ty with
  | some e =>
    rw [hr] at h'
    obtain ⟨paged, rfl⟩ := runOf?_spec hr
    exact ⟨paged, e, (Option.some.inj h').symm, rfl⟩
  | none =>
    rw [hr] at h'
    cases ha : arrayOf? ty with
    | none =>
      rw [ha] at h'
      cases h'
    | some x =>
      rw [ha] at h'
      refine ⟨false, x.1, (Option.some.inj h').symm, ?_⟩
      show (match arrayOf? ty with
        | some (e, _) => MT.owned (.run false e)
        | none => ty) = _
      rw [ha]

/-- An offset of a range's projection selects the element at that position. -/
theorem secondCase_projection_slots (ty el : secondCaseStateSetting.Ty)
    (h : secondCaseStateSetting.element ty = some el) :
    secondCaseStateSetting.element (secondCaseStateSetting.projectionTy ty) = some el ∧
      secondCaseStateSetting.range (secondCaseStateSetting.projectionTy ty) = none ∧
      secondCaseStateSetting.variants (secondCaseStateSetting.projectionTy ty) = none ∧
      ∀ (ps : Parts) (z : Int),
        (secondCaseStateSetting.slot (secondCaseStateSetting.projectionTy ty) (.agg false 0 ps) z).map
            (secondCaseStateSetting.toRelSetting.slotPath (secondCaseStateSetting.projectionTy ty)) =
          if 0 ≤ z ∧ z.toNat < ps.length then some [z.toNat] else none := by
  obtain ⟨paged, e, rfl, proj⟩ := secondCase_projection h
  rw [proj]
  refine ⟨rfl, rfl, rfl, fun ps z => ?_⟩
  show (if 0 ≤ z ∧ z.toNat < ps.length then some z.toNat else none).map _ = _
  split <;> rfl

end Kernel
