module

public import Whitefoot.ChapterSettingProof.Parts
public import Whitefoot.SecondCaseState

/-!
# The two whole programs' settings read references, types and arrays exactly

The settings of `FirstCaseState.lean` and `SecondCaseState.lean` are smaller
than the chapters' own (`ChapterSetting.lean`), and the kernel's walks run in
them. These are the laws of `StateLaws` and `ReadsTrace` they have to meet for
what the walks prove to be about valid references [REF-2] and about one type
at a time, and `SecondCaseLaws.lean` proves more of the second's;
`Fixtures/SettingLaws.lean` holds the forms that fail them.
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

theorem runOf?_spec {t : MT} {e : Ty} (h : runOf? t = some e) :
    ∃ paged, t = .owned (.run paged e) ∧ isRunTy e = false := by
  unfold runOf? at h
  split at h
  · split at h
    · cases h
    · rename_i plain
      cases h
      exact ⟨_, rfl, by simpa using plain⟩
  · cases h

theorem arrayOf?_spec {t : MT} {e : Ty} {n : Nat} (h : arrayOf? t = some (e, n)) :
    isRunTy e = false ∧ n < 18446744073709551616 := by
  unfold arrayOf? at h
  split at h
  · split at h
    · rename_i fits
      cases h
      simpa using fits
    · cases h
  · cases h

theorem runOf?_run {paged : Bool} {e : Ty} (plain : isRunTy e = false) : runOf? (.owned (.run paged e)) = some e := by
  show (if isRunTy e then none else some e) = some e
  rw [plain]
  rfl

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
    ∃ paged e, el = .owned e ∧ isRunTy e = false ∧
      secondCaseStateSetting.projectionTy ty = .owned (.run paged e) := by
  have h' : (match runOf? ty with
    | some e => some (MT.owned e)
    | none => (arrayOf? ty).map fun (e, _) => MT.owned e) = some el := h
  cases hr : runOf? ty with
  | some e =>
    rw [hr] at h'
    obtain ⟨paged, rfl, plain⟩ := runOf?_spec hr
    exact ⟨paged, e, (Option.some.inj h').symm, plain, rfl⟩
  | none =>
    rw [hr] at h'
    cases ha : arrayOf? ty with
    | none =>
      rw [ha] at h'
      cases h'
    | some x =>
      rw [ha] at h'
      refine ⟨false, x.1, (Option.some.inj h').symm, (arrayOf?_spec (e := x.1) (n := x.2) ha).1, ?_⟩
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
  obtain ⟨paged, e, rfl, plain, proj⟩ := secondCase_projection h
  have run := runOf?_run (paged := paged) plain
  rw [proj]
  refine ⟨?_, rfl, rfl, fun ps z => ?_⟩
  · show (match runOf? (.owned (.run paged e)) with
      | some e => some (MT.owned e)
      | none => (arrayOf? (.owned (.run paged e))).map fun (x : Ty × Nat) => MT.owned x.1) = some (MT.owned e)
    rw [run]
  · show ((match runOf? (.owned (.run paged e)) with
        | some _ => some (Owned.agg false 0 ps).partCount
        | none => (arrayOf? (.owned (.run paged e))).map Prod.snd).bind fun n =>
          if 0 ≤ z ∧ z.toNat < n then some z.toNat else none).map
        (fun k => (if (runOf? (.owned (.run paged e))).isSome then [] else [Layout.slots]) ++ [k]) = _
    rw [run]
    show (if 0 ≤ z ∧ z.toNat < ps.length then some z.toNat else none).map (fun k => [k]) = _
    split <;> rfl

end Kernel
