module

public import Whitefoot.DescribeProof.Returns.WayOfEdits
public import Whitefoot.DescribeProof.WaysKept.ContainerTypes
public import Whitefoot.OwnProofs.RowEditAccess
public import Whitefoot.PathStands
public import Whitefoot.RegionReads

/-!
# The words above a target whose value the call took

An in-place update whose first argument is taken has each reference it passes apart from
the target [OP-12, EFF-5]. So a write of the call lies under a place that is apart from the
target. Such a place is no value around the target, and it has a type, which a layout word
of a window around the target has not. The call then leaves every value and every word by
which the target was found (`way_beside`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes StateProof.CallWrites _root_.Kernel.WaysKept

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {rt : Root → Option T} {before after : Store}
  {idx : String → Option Int} {D : Place → Prop} {dest : Place}

/-- Each place written lies under one that has a type and is apart from `dest`. -/
def WrittenBeside (tc : TypeCells T) (s : Store) (rt : Root → Option T) (D : Place → Prop) (dest : Place) : Prop :=
  ∀ d, D d → ∃ q, q.covers d = true ∧ (RowEdit.addressTy tc s rt q).isSome = true ∧ dest.overlaps q = false

theorem WrittenBeside.free (beside : WrittenBeside tc before rt D dest) :
    ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false := by
  intro d hd q over _
  refine Bool.eq_false_iff.2 fun hit => ?_
  obtain ⟨z, above, _, off⟩ := beside d hd
  exact Bool.false_ne_true ((Bool.or_eq_false_iff.1 off).2.symm.trans (ov_covers_trans above (ov_covers_trans hit over)))

/-- A place has one type in the setting and among the cells, and its value fits it. -/
def TypedAt (tc : TypeCells T) (rt : Root → Option T) (placeTy : σ.Ty → Option T) (s : Store) (p : Place)
    (ty : σ.Ty) : Prop :=
  ∃ u, placeTy ty = some u ∧ RowEdit.addressTy tc s rt p = some u ∧ holdsFitExcept tc s u p [] = true

theorem TypedAt.led {placeTy : σ.Ty → Option T} (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {p : Place} {ty el : σ.Ty} (typed : TypedAt tc rt placeTy before p ty) {a c : Owned} {u : Path}
    (here : ownedAt before p = some a) (leads : TypeLeads σ (tagsIn a) ty u el) (there : a.at? u = some c) :
    ∃ v, placeTy el = some v ∧ RowEdit.addressTy tc before rt (p.below u) = some v := by
  obtain ⟨T0, known, address, fit⟩ := typed
  refine led_address within law address fit leads (DescribeProof.ReferencesSelect.tagsAt_owned here).symm known address
    (ov_covers_refl p) ⟨c, ownedAt_get ?_⟩
  unfold Place.below
  rw [ownedAt_suffix, here, Option.bind_some, there]

/-- Where the steps of such a type lead to a value with slots two parts below it, the
machine has a window there. -/
theorem TypedAt.storage {placeTy : σ.Ty → Option T} (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {p : Place} {ty el : σ.Ty} (typed : TypedAt tc rt placeTy before p ty) {a c : Owned} {u : Path} {k : Nat}
    (here : ownedAt before p = some a) (leads : TypeLeads σ (tagsIn a) ty u el) (there : a.at? u = some c)
    (element : (σ.element el).isSome = true) (slot : σ.toRelSetting.slotPath el k = [Layout.slots, k]) :
    (RowEdit.storageAt tc before rt (p.below u)).isSome = true := by
  obtain ⟨v, known', address'⟩ := typed.led within law here leads there
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 element
  obtain ⟨v', _, plain, how⟩ := within el v none _ e known' (.slot k e he)
  rw [slot] at how
  rcases how with ⟨_, eq, _⟩ | ⟨_, _, elem⟩
  · cases eq
  · unfold RowEdit.storageAt
    rw [address', Option.bind_some, plain, elem]
    rfl

/-- No such write meets a word of a window around `dest`. -/
theorem word_clear [DecidableEq T] {w q d : Place} {i : Nat}
    (storage : (RowEdit.storageAt tc before rt w).isSome = true) (word : i ≠ Layout.slots)
    (around : w.covers dest = true) (above : q.covers d = true)
    (typed : (RowEdit.addressTy tc before rt q).isSome = true) (off : dest.overlaps q = false) :
    d.overlaps (w.below [i]) = false := by
  obtain ⟨_, storage⟩ := Option.isSome_iff_exists.1 storage
  obtain ⟨_, typed⟩ := Option.isSome_iff_exists.1 typed
  have outside := RowEditAccess.word_apart storage word typed
  have notOver : q.covers w = false := Bool.eq_false_iff.2 fun hit =>
    Bool.false_ne_true ((Bool.or_eq_false_iff.1 off).2.symm.trans (ov_covers_trans hit around))
  have notWord : q.covers (w.below [i]) = false := by
    refine Bool.eq_false_iff.2 fun hit => ?_
    obtain ⟨root, pre⟩ := ov_covers_iff.1 hit
    have pre : q.path <+: w.path ++ [i] := pre
    rcases List.prefix_concat_iff.1 pre with eq | pre
    · have over : (w.below [i]).covers q = true :=
        ov_covers_iff.2 ⟨root.symm, by rw [eq]; exact List.prefix_refl _⟩
      exact Bool.false_ne_true (outside.symm.trans over)
    · exact Bool.false_ne_true (notOver.symm.trans (ov_covers_iff.2 ⟨root, pre⟩))
  refine Bool.eq_false_iff.2 fun hit => ?_
  rcases Bool.or_eq_true_iff.1 hit with over | over
  · exact Bool.false_ne_true (notWord.symm.trans (ov_covers_trans above over))
  · obtain ⟨root1, pre1⟩ := ov_covers_iff.1 above
    obtain ⟨root2, pre2⟩ := ov_covers_iff.1 over
    rcases List.prefix_or_prefix_of_prefix pre1 pre2 with pre | pre
    · exact Bool.false_ne_true (notWord.symm.trans (ov_covers_iff.2 ⟨root2.symm.trans root1, pre⟩))
    · exact Bool.false_ne_true (outside.symm.trans (ov_covers_iff.2 ⟨root1.symm.trans root2, pre⟩))

theorem WrittenBeside.word [DecidableEq T] (beside : WrittenBeside tc before rt D dest)
    {p : Place} {r u t word : Path} {i : Nat} (eq : p.below r = dest)
    (storage : (RowEdit.storageAt tc before rt (p.below u)).isSome = true) (pre : (u ++ t) <+: r)
    (one : word = [i]) (ne : i ≠ Layout.slots) {d : Place} (hd : D d) : d.overlaps (p.below (u ++ word)) = false := by
  subst one
  obtain ⟨z, above, typed, off⟩ := beside d hd
  have around : (p.below u).covers dest = true := by
    rw [← eq]
    exact ov_covers_iff.2 ⟨rfl, (List.prefix_append_right_inj p.path).2 ((List.prefix_append _ _).trans pre)⟩
  have clear := word_clear storage ne around above typed off
  unfold Place.below at clear ⊢
  rw [List.append_assoc] at clear
  exact clear

section Words

variable [DecidableEq T] {placeTy : σ.Ty → Option T} {p : Place} {ty : σ.Ty} {a b : Owned} {r : Path}

theorem WrittenBeside.slots (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    (steps : WindowSteps σ tc placeTy) (beside : WrittenBeside tc before rt D dest) (eq : p.below r = dest)
    (typed : TypedAt tc rt placeTy before p ty) (here : ownedAt before p = some a) :
    SavedSlotWords σ before after D p ty a b r := by
  intro u el c d z k leads left _ element slot pre word listed edit hd over
  obtain ⟨v, known, _⟩ := typed.led within law here leads left
  obtain ⟨path, _⟩ := steps.physical el v c z k known slot
  have storage := typed.storage within law here leads left element path
  have single : ∃ i, word = [i] ∧ i ≠ Layout.slots := by
    rcases List.mem_append.1 listed with len | support
    · exact ⟨_, steps.len el c word (Option.mem_toList.1 len), by decide⟩
    · rcases steps.support el c z word support with e | e
      · exact ⟨_, e, by decide⟩
      · exact ⟨_, e, by decide⟩
  obtain ⟨i, one, ne⟩ := single
  rw [beside.word eq storage pre one ne hd] at over
  cases over

theorem WrittenBeside.groups (laws : StateLaws σ) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    (beside : WrittenBeside tc before rt D dest) (eq : p.below r = dest)
    (typed : TypedAt tc rt placeTy before p ty) (here : ownedAt before p = some a) {o : ObservationPath} :
    SavedGroupWords σ idx D o p ty a r := by
  intro u el c sel ks k leads left _ window _ _ _ pre word listed edit hd
  obtain ⟨element, path, words⟩ := window
  have storage := typed.storage within law here leads left element (k := k) (by
    unfold RelSetting.slotPath
    show σ.slotsPath el ++ [k] = _
    rw [path]
    rfl)
  obtain ⟨i, rest, one, ne, _⟩ := words c _ word listed
  have short := (laws.layout_flat el c _).1 _ listed
  have rest0 : rest = [] := List.eq_nil_of_length_eq_zero (by
    rw [one, List.length_cons] at short
    omega)
  rw [rest0] at one
  exact beside.word eq storage pre one ne hd

end Words

/-- The way to such a target is kept, whatever the call wrote. -/
theorem way_beside [DecidableEq T] {placeTy : σ.Ty → Option T} {h : Held} {r : Path} {o : ObservationPath} {ty : σ.Ty}
    {a : Owned} (laws : StateLaws σ) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    (steps : WindowSteps σ tc placeTy) (kept : KeptBeside (fun _ => True) D before after)
    (beside : WrittenBeside tc before rt D dest)
    (at_ : placeOf h r = some dest) (old : captureContents before h = some a)
    (typed : ∀ x ∈ h.typedPlaces ty, TypedAt tc rt placeTy before x.1 x.2) :
    r = [] ∨ ∃ b, captureContents after h = some b ∧ WayKept σ idx o ty h a b r := by
  refine way_kept laws kept trivial beside.free at_ old ?_ ?_
  · intro p ks b eq _
    subst eq
    have here : p.below r = dest := Option.some.inj at_
    have typed := typed (p, ty) List.mem_cons_self
    exact ⟨beside.slots within law steps here typed old, beside.groups laws within law here typed old⟩
  · intro base es ks i t e el c d eq split slot element left _
    subst eq
    subst split
    have here : e.below t = dest := by
      have at_ : es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some dest := at_
      rw [slot] at at_
      exact Option.some.inj at_
    have typed := typed (e, el) (List.mem_flatMap.2 ⟨el, Option.mem_toList.2 element,
      List.mem_map.2 ⟨e, List.mem_of_getElem? slot, rfl⟩⟩)
    exact ⟨beside.slots within law steps here typed left,
      fun s rest _ => beside.groups laws within law here typed left⟩

end Kernel.DescribeProof.Returns
