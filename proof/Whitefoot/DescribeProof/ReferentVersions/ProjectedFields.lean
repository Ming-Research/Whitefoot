import Whitefoot.DescribeProof.ReferentVersions.EvaluatedFields
import Whitefoot.StateProof.Header.Written
import Whitefoot.StateProof.Writes.Contents

/-! # Projections of a captured argument (#2263)

An address is below one of the captured places. A subrange of a range
keeps the original elements, while a slice of one place takes slots below
it. An entries count is addressed through the map itself. -/

namespace Kernel.ReferentVersions

open StateProof StateProof.HeaderPlaces

variable {σ : StateSetting} {ty el : σ.Ty} {path : SPath} {base p : Place} {q : Path}

/-- Include just the places a further projection may select. -/
def CaptureFields (σ : StateSetting) (ty : σ.Ty) (path : SPath) (base : Place) (cap : Option Held) : Prop :=
  ∀ h, cap = some h → ∀ z ∈ h.targets.getD [], FieldsAt σ ty path base z

theorem CaptureFields.address {src : RangeSource} {idx : String → Option Int}
    {parent cap : Option Held} {refTy : Option σ.Ty} {version : Option Owned} {suffix : SPath}
    (fields : CaptureFields σ ty path base cap) (plain : src.projection = none)
    (address : src.address σ idx (some base) parent cap refTy version suffix = some (p, q)) :
    FieldsAt σ ty path base p := by
  obtain ⟨w, lands, rfl, _⟩ := Writes.address_parts address
  rw [plain] at lands
  obtain ⟨b, same, rfl⟩ := lands
  cases same
  have extend : ∀ z r tail, FieldsAt σ ty path base z →
      src.versionPath (some base) parent z = some r → q = r ++ tail →
      FieldsAt σ ty path base ⟨base.root, base.path ++ q⟩ := by
    intro z r tail atZ versionPath eq
    have atBase := versionPath_lands versionPath
    rw [plain] at atBase
    obtain ⟨_, equal, rfl⟩ := atBase
    cases equal
    refine atZ.below (ov_covers_iff.mpr ⟨rfl, tail, ?_⟩)
    simp only [eq, List.append_assoc]
  rcases address_steps address with
    ⟨z, ks, _, r, tail, _, held, _, versionPath, eq, _⟩ |
    ⟨b, es, ks, z, _, _, i, _, _, r, tail, _, held, selected, _, _, _, versionPath, eq, _⟩
  · exact extend z r tail (fields _ held z List.mem_cons_self) versionPath eq
  · exact extend z r tail (fields _ held z (List.mem_of_getElem? selected)) versionPath eq

theorem CaptureFields.slice {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {ref lo hi : String} {mode : RangeMode} {b : RunBase} {es ks : List Place}
    (fields : CaptureFields σ ty t.path base (contentIn memo ref))
    (cap : t.capture = .interval mode lo hi (some ref))
    (fit : t.fits σ v memo tyOf (.range b es ks) = true) (member : p ∈ es) :
    FieldsAt σ ty t.path base p := by
  simp only [RefTarget.fits, cap] at fit
  split at fit
  · next b' es' keys l u held _ _ =>
    rw [(of_decide_eq_true fit).2.2.2.2] at member
    exact fields _ held p (List.mem_of_mem_drop (List.mem_of_mem_take member))
  · next z keys l u held _ _ =>
    rw [(of_decide_eq_true fit).2.2.2] at member
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
    exact (fields _ held z List.mem_cons_self).below (ov_covers_iff.mpr ⟨rfl, [Layout.slots, k], rfl⟩)
  · cases fit

theorem ArgumentFields.of_steps {projected : Bool}
    (steps : StepsTo σ projected ty path q el) : ArgumentFields σ ty path q := by
  induction steps with
  | here => exact .nil
  | field part _ ih => exact .field part ih
  | payload part _ ih => exact .payload part ih
  | index => exact .index

theorem ArgumentFields.initial {rest : SPath} (fields : ArgumentFields σ ty (path ++ rest) q) :
    ArgumentFields σ ty path q := by
  induction path generalizing ty q with
  | nil => exact .nil
  | cons s path ih =>
    rw [List.cons_append] at fields
    cases fields with
    | field part more => exact .field part (ih more)
    | payload part more => exact .payload part (ih more)
    | index => exact .index

private theorem number_map {src : RangeSource} {cap : Option Held} {refTy rootTy : Option σ.Ty}
    {version : Option Owned} {suffix : SPath} {word : EntriesWord}
    (found : src.numberAtMap σ (some base) none cap refTy rootTy version suffix = some word) :
    word.map = base := by
  unfold RangeSource.numberAtMap at found
  obtain ⟨h, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨root, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨w, atMap, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp found
  cases result
  split at atMap
  · obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp atMap
    cases h with
    | ref z ks =>
      simp only [EntriesWord.saved, Option.bind_some] at saved
      obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
      split at saved
      · obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp saved
        cases result
        rfl
      · cases saved
    | _ => cases saved
  · obtain ⟨a, _, atMap⟩ := Option.bind_eq_some_iff.mp atMap
    obtain ⟨_, check, atMap⟩ := Option.bind_eq_some_iff.mp atMap
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp atMap
    cases result
    by_cases same : base = a.map
    · exact same.symm
    · simp [guard, same] at check

theorem FieldsAt.number {src : RangeSource} {cap : Option Held} {refTy : Option σ.Ty}
    {version : Option Owned} {suffix : SPath} {word : EntriesWord}
    (found : src.number σ (some base) none cap refTy (some ty) version suffix path = some word) :
    FieldsAt σ ty path base word.place := by
  have atMap : ∃ r, word.map = base.below r ∧ ArgumentFields σ ty path r := by
    unfold RangeSource.number RangeSource.numberUnder at found
    rcases Growing.orElse_cases found with direct | under
    · unfold RangeSource.numberFor at direct
      split at direct
      · next empty =>
        rw [List.isEmpty_iff.mp empty]
        exact ⟨[], by simpa [Place.below] using number_map direct, .nil⟩
      · obtain ⟨_, _, direct⟩ := Option.bind_eq_some_iff.mp direct
        simp only [Option.bind_some] at direct
        obtain ⟨⟨r, t⟩, mem, at_⟩ := List.exists_of_findSome?_eq_some direct
        exact ⟨r, number_map at_, .of_steps (wildParts_steps path false version ty (r, t) mem)⟩
    · obtain ⟨_, _, under⟩ := Option.bind_eq_some_iff.mp under
      simp only [Option.bind_some] at under
      obtain ⟨v, _, under⟩ := Option.bind_eq_some_iff.mp under
      obtain ⟨⟨r, _, _⟩, mem, at_⟩ := List.exists_of_findSome?_eq_some under
      obtain ⟨_, steps⟩ := valuesBelow_steps mem
      exact ⟨r, number_map at_, (ArgumentFields.of_steps steps).initial⟩
  obtain ⟨r, eq, fields⟩ := atMap
  have here : FieldsAt σ ty path base word.map := by
    rw [eq]
    refine ⟨ov_covers_iff.mpr ⟨rfl, r, rfl⟩, ?_⟩
    simpa only [Place.below, List.drop_left] using fields
  exact here.below (ov_covers_iff.mpr ⟨rfl, [Layout.lengths, word.count], rfl⟩)

end Kernel.ReferentVersions
