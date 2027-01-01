module

public import Whitefoot.DescribeProof.ReferentVersions.EvaluatedFields
public import Whitefoot.StateProof.Header.Written
public import Whitefoot.StateProof.Writes.Contents

/-! # Projections of a captured argument (#2263)

An address is below one of the captured places. A subrange of a range
keeps the original elements, while a slice of one place takes slots below
it. An entries count is addressed through the map itself. -/

@[expose] public section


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
  dsimp only at found
  split at found
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨w, saved, result⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp result
    cases Option.some.inj result
    unfold EntriesWord.saved at saved
    obtain ⟨_, atBase, saved⟩ := Option.bind_eq_some_iff.mp saved
    cases Option.some.inj atBase
    obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
    cases h with
    | ref z ks =>
      obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
      try dsimp only at saved
      split at saved
      · obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp saved
        cases Option.some.inj result
        rfl
      · cases saved
    | _ => exact nomatch (show (none : Option EntriesWord) = some word from saved)
  · obtain ⟨a, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, check, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, same, found⟩ := Option.bind_eq_some_iff.mp found
    cases Option.some.inj same
    obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp found
    cases Option.some.inj result
    exact (Option.some.inj (eq_of_beq (of_guard_some check))).symm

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
        obtain ⟨_, eq, direct⟩ := Option.bind_eq_some_iff.mp direct
        cases Option.some.inj eq
        obtain ⟨v, _, direct⟩ := Option.bind_eq_some_iff.mp direct
        obtain ⟨⟨r, t⟩, mem, at_⟩ := List.exists_of_findSome?_eq_some direct
        exact ⟨r, number_map at_, .of_steps (wildParts_steps path false version ty (r, t) mem)⟩
    · obtain ⟨_, _, under⟩ := Option.bind_eq_some_iff.mp under
      obtain ⟨_, eq, under⟩ := Option.bind_eq_some_iff.mp under
      cases Option.some.inj eq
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

variable {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)}
  {tyOf : String → Option σ.Ty} {name : String} {h : Held}

/-- Only the captured parent, never the current binding of the reference
variable, is used to interpret an element or a slice. -/
def ParentFields (σ : StateSetting) (ty : σ.Ty) (t : RefTarget) (base : Place)
    (memo : List (String × Option Held)) : Prop :=
  ∀ ref, t.capture.parent? = some ref → CaptureFields σ ty t.path base (contentIn memo ref)

theorem ParentFields.element {ref : String} {suffix : SPath}
    (parents : ParentFields σ ty t base memo) (plain : t.projection = none)
    (cap : t.capture = .element ref suffix) (atBase : v.place t.root = some base)
    (type : tyOf t.ver = some ty) (value : t.given σ v memo tyOf name = some h)
    (member : p ∈ h.targets.getD []) : FieldsAt σ ty t.path base p := by
  have parent := parents ref (by rw [cap]; rfl)
  have noRun : (Capture.element ref suffix).isRun = false := rfl
  have part : (Capture.element ref suffix != .plain) = true := by simp
  simp only [RefTarget.given, cap, noRun, part, Capture.isSaved, Bool.false_eq_true, ↓reduceIte,
    Capture.source, Capture.below, plain, atBase, type, Option.bind_none] at value
  split at value
  · next pair address =>
    cases Option.some.inj value
    obtain rfl := List.mem_singleton.mp member
    exact parent.address rfl address
  · obtain ⟨word, found, rfl⟩ := Option.map_eq_some_iff.mp value
    obtain rfl := List.mem_singleton.mp member
    exact FieldsAt.number found

theorem ParentFields.captured (laws : StateLaws σ)
    (parents : ParentFields σ ty t base memo) (plain : t.projection = none)
    (ordinary : ∀ mode, t.capture ≠ .formal mode)
    (atBase : v.place t.root = some base) (type : tyOf t.ver = some ty)
    (value : t.given σ v memo tyOf name = some h) :
    CaptureFields σ ty t.path base (some h) := by
  intro other same p member
  cases Option.some.inj same
  by_cases run : t.capture.isRun = true
  · unfold RefTarget.given at value
    rw [ite_eq_left run] at value
    split at value
    · next b es ks _ =>
      split at value
      · next fit =>
        cases Option.some.inj value
        change p ∈ es at member
        cases cap : t.capture with
        | plain | element => rw [cap] at run; cases run
        | formal mode => exact (ordinary mode cap).elim
        | interval mode lo hi ref =>
          cases ref with
          | none => exact FieldsAt.interval plain cap atBase type fit member
          | some r => exact (parents r (by rw [cap]; rfl)).slice cap fit member
        | entries map set =>
          have fields := parents map (by rw [cap]; rfl)
          simp only [RefTarget.fits, cap] at fit
          split at fit
          · next z ms _ _ held _ =>
            have slot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).2 p member
            obtain ⟨k, _, eq⟩ := (Option.any_eq_true _ _).mp slot
            rw [eq_of_beq eq]
            exact (fields _ held z List.mem_cons_self).below
              (ov_covers_iff.mpr ⟨rfl, [Layout.slots, k], rfl⟩)
          · cases fit
        | saved => exact FieldsAt.run plain cap atBase type fit member
        | page =>
          simp only [RefTarget.fits, cap, atBase, type] at fit
          replace fit := (Bool.and_eq_true_iff.mp fit).2
          split at fit
          · have slots := (of_decide_eq_true (Bool.and_eq_true_iff.mp fit).1).2.2
            apply FieldsAt.slot (idx := contentIndex memo) (parent := t.projection.bind (contentIn memo)) plain
            have present := List.mem_map_of_mem (f := t.slotAt σ (contentIndex memo) (some base)
              (t.projection.bind (contentIn memo)) (some ty)) member
            rw [slots] at present
            obtain ⟨k, _, eq⟩ := List.mem_map.mp present
            exact Option.isSome_iff_exists.mpr ⟨k, eq.symm⟩
          · cases fit
        | all =>
          simp only [RefTarget.fits, cap, atBase, type] at fit
          replace fit := (Bool.and_eq_true_iff.mp fit).2
          have slots := of_decide_eq_true (Bool.and_eq_true_iff.mp fit).1
          apply FieldsAt.slot (idx := contentIndex memo) (parent := t.projection.bind (contentIn memo)) plain
          have present := List.mem_map_of_mem (f := t.slotAt σ (contentIndex memo) (some base)
            (t.projection.bind (contentIn memo)) (some ty)) member
          rw [slots] at present
          obtain ⟨k, _, eq⟩ := List.mem_map.mp present
          exact Option.isSome_iff_exists.mpr ⟨k, eq.symm⟩
        | segment =>
          simp only [RefTarget.fits, cap, atBase, type] at fit
          replace fit := (Bool.and_eq_true_iff.mp fit).2
          exact FieldsAt.slot plain (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp fit).2 p member)).1
      · cases value
    · cases value
  · cases cap : t.capture with
    | plain =>
      cases h with
      | ref z ks =>
        obtain rfl := List.mem_singleton.mp member
        exact FieldsAt.direct laws plain cap atBase type value
      | owned => cases member
      | range =>
        have noRun : Capture.plain.isRun = false := rfl
        have noPart : (Capture.plain != .plain) = false := rfl
        simp only [RefTarget.given, cap, noRun, noPart, Capture.isSaved, Bool.false_eq_true, ↓reduceIte,
          plain, atBase, type] at value
        split at value
        · obtain ⟨⟨_, _⟩, _, bad⟩ := Option.map_eq_some_iff.mp value
          cases bad
        · cases value
    | element => exact parents.element plain cap atBase type value member
    | saved l =>
      unfold RefTarget.given at value
      rw [ite_eq_right run, cap] at value
      simp only [Capture.isSaved, ↓reduceIte] at value
      split at value
      · split at value
        · next fit =>
          cases Option.some.inj value
          obtain rfl := List.mem_singleton.mp member
          simp only [RefTarget.fits, cap, plain, atBase, type, Option.isSome_none, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at fit
          exact FieldsAt.saved plain (Bool.and_eq_true_iff.mp fit).1
        · cases value
      · cases value
    | interval | formal | page | segment | all | entries => exact (run (by rw [cap]; rfl)).elim

end Kernel.ReferentVersions
