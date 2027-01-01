module

public import Whitefoot.DescribeProof.ReferentVersions.ArgumentFields
public import Whitefoot.StateProof.Fits

/-! # Field offsets recovered from a reference value (#2263)

A saved target records only the path before its unknown suffix. A
direct walk records the entire path. Both supply the same initial offsets,
also for places reached later through an element of a slice. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {ty el : σ.Ty} {idx : String → Option Int} {path : SPath}
  {q tail : Path} {base p z : Place} {t : RefTarget}

theorem ArgumentFields.extendPath (fields : ArgumentFields σ ty path q) (suffix : Path) :
    ArgumentFields σ ty path (q ++ suffix) := by
  induction fields with
  | nil => exact .nil
  | index => exact .index
  | field atField _ ih => exact .field atField ih
  | payload atField _ ih => exact .payload atField ih

theorem ArgumentFields.of_after (found : afterPath σ idx ty path q = some (el, tail)) :
    ArgumentFields σ ty path q := by
  induction path generalizing ty q with
  | nil => exact .nil
  | cons step rest ih =>
    cases step with
    | index => exact .index
    | field f =>
      cases atField : σ.field ty f with
      | none => simp [afterPath, atField] at found
      | some pair =>
        obtain ⟨i, u⟩ := pair
        cases q with
        | nil => simp [afterPath, atField] at found
        | cons j more =>
          simp only [afterPath, atField] at found
          split at found
          · next same =>
            subst j
            exact .field atField (ih found)
          · cases found
    | payload v f =>
      cases atField : σ.payloadField ty v f with
      | none => simp [afterPath, atField] at found
      | some pair =>
        obtain ⟨i, u⟩ := pair
        cases q with
        | nil => simp [afterPath, atField] at found
        | cons j more =>
          simp only [afterPath, atField] at found
          split at found
          · next same =>
            subst j
            exact .payload atField (ih found)
          · cases found


/-- The physical path below the original referent need only start with
the known fields. Further projections cannot change those offsets. -/
def FieldsAt (σ : StateSetting) (ty : σ.Ty) (path : SPath) (base p : Place) : Prop :=
  base.covers p = true ∧ ArgumentFields σ ty path (p.path.drop base.path.length)

theorem FieldsAt.below (fields : FieldsAt σ ty path base p) (covers : p.covers z = true) :
    FieldsAt σ ty path base z := by
  obtain ⟨_, suffix, eq⟩ := ov_covers_iff.mp covers
  obtain ⟨_, earlier, prev⟩ := ov_covers_iff.mp fields.1
  refine ⟨ov_covers_trans fields.1 covers, ?_⟩
  have offsets := fields.2
  rw [← prev, List.drop_left] at offsets
  rw [← eq, ← prev, List.append_assoc, List.drop_left]
  exact offsets.extendPath suffix

theorem FieldsAt.walk (laws : StateLaws σ) {w : Owned}
    (walk : walkPath σ idx w ty path = some (q, el)) :
    FieldsAt σ ty path base (base.below q) := by
  have found := (afterPath_walk laws path w ty q el walk).2 []
  rw [List.append_nil] at found
  refine ⟨ov_covers_iff.mpr ⟨rfl, q, rfl⟩, ?_⟩
  simp only [Place.below, List.drop_left]
  exact ArgumentFields.of_after found

theorem FieldsAt.past {parent : Option Held} (plain : t.projection = none)
    (found : t.past σ idx (some base) parent (some ty) p = some (el, tail)) :
    FieldsAt σ ty t.path base p := by
  simp only [RefTarget.past, RefTarget.start, plain] at found
  split at found
  · next covers => exact ⟨covers, ArgumentFields.of_after found⟩
  · cases found

theorem FieldsAt.saved {parent : Option Held} (plain : t.projection = none)
    (leads : t.leadsTo σ idx (some base) parent (some ty) p = true) :
    FieldsAt σ ty t.path base p := by
  simp only [RefTarget.leadsTo, plain, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at leads
  obtain ⟨⟨_, _⟩, found⟩ := Option.isSome_iff_exists.mp leads
  exact FieldsAt.past plain found

theorem FieldsAt.slot {parent : Option Held} (plain : t.projection = none)
    (slot : (t.slotAt σ idx (some base) parent (some ty) p).isSome = true) :
    FieldsAt σ ty t.path base p := by
  unfold RefTarget.slotAt at slot
  split at slot
  · next found => exact FieldsAt.past plain found
  · cases slot

variable {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
  {name : String} {keys es : List Place} {b : RunBase}

/-- A run operand cannot itself provide a successful table place. -/
theorem given_not_run (value : t.given σ v memo tyOf name = some (.ref p keys)) :
    t.capture.isRun ≠ true := by
  intro run
  unfold RefTarget.given at value
  rw [ite_eq_left run] at value
  split at value
  · split at value <;> cases value
  · cases value

theorem FieldsAt.direct (laws : StateLaws σ) (plain : t.projection = none)
    (cap : t.capture = .plain) (atBase : v.place t.root = some base) (type : tyOf t.ver = some ty)
    (value : t.given σ v memo tyOf name = some (.ref p keys)) :
    FieldsAt σ ty t.path base p := by
  have noRun : Capture.plain.isRun = false := rfl
  have noPart : (Capture.plain != .plain) = false := rfl
  simp only [RefTarget.given, cap, noRun, noPart, Capture.isSaved, Bool.false_eq_true, ↓reduceIte,
    plain, atBase, type] at value
  cases content : contentValue memo t.ver with
  | none => rw [content] at value; cases value
  | some w =>
    rw [content] at value
    obtain ⟨⟨r, u⟩, walk, eq⟩ := Option.map_eq_some_iff.mp value
    cases eq
    exact FieldsAt.walk laws walk

/-- A contiguous range and a page both justify offsets for each original
element. An empty list of elements imposes no slot condition. -/
theorem FieldsAt.interval {lo hi : String} {mode : RangeMode} (plain : t.projection = none)
    (cap : t.capture = .interval mode lo hi none)
    (atBase : v.place t.root = some base) (type : tyOf t.ver = some ty)
    (fit : t.fits σ v memo tyOf (.range b es keys) = true) (member : p ∈ es) :
    FieldsAt σ ty t.path base p := by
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

theorem FieldsAt.run {l : HeaderLoc} (plain : t.projection = none)
    (cap : t.capture = .saved l)
    (atBase : v.place t.root = some base) (type : tyOf t.ver = some ty)
    (fit : t.fits σ v memo tyOf (.range b es keys) = true) (member : p ∈ es) :
    FieldsAt σ ty t.path base p := by
  simp only [RefTarget.fits, cap, atBase, type] at fit
  have atElement := List.all_eq_true.mp fit p member
  exact FieldsAt.saved plain (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp atElement).1).1

end Kernel.ReferentVersions
