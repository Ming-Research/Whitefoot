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
open _root_.Kernel.DescribeProof.WaysKept (tagsAt_below tagsAt_here)

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {rt : Root → Option T} {before after : Store}
  {idx : String → Option Int} {D : Place → Prop} {dest : Place} {G : σ.Ty → SRowSelection → Prop}

/-- Each place written lies under one that has a type and is apart from `dest`. -/
def WrittenBeside (tc : TypeCells T) (s : Store) (rt : Root → Option T) (D : Place → Prop) (dest : Place) : Prop :=
  ∀ d, D d → ∃ q, q.covers d = true ∧ (RowEdit.addressTy tc s rt q).isSome = true ∧ dest.overlaps q = false

theorem WrittenBeside.free (beside : WrittenBeside tc before rt D dest) :
    ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false := by
  intro d hd q over _
  refine Bool.eq_false_iff.2 fun hit => ?_
  obtain ⟨z, above, _, off⟩ := beside d hd
  exact Bool.false_ne_true ((Bool.or_eq_false_iff.1 off).2.symm.trans (ov_covers_trans above (ov_covers_trans hit over)))

/-- A place has one type in the setting and among the cells. Each value from it down to
`dest`, but for the one at `dest`, has a tag where its type is no storage. That is all a
way down to `dest` asks of the values on it, and it holds when `dest` is empty. -/
def TypedAt (tc : TypeCells T) (rt : Root → Option T) (placeTy : σ.Ty → Option T) (s : Store) (dest p : Place)
    (ty : σ.Ty) : Prop :=
  ∃ u, placeTy ty = some u ∧ RowEdit.addressTy tc s rt p = some u ∧
    ∀ c b v, p.covers c = true → c.covers dest = true → c ≠ dest → RowEdit.addressTy tc s rt c = some b →
      (tc.primitive b || tc.handle b) = false → tc.elem b = none → s.get? c = some (.owned v) → v.tag?.isSome = true

/-- Steps from a typed place lead to typed places, where each value they leave has a tag
if its type is no storage. -/
private theorem led_tagged {placeTy : σ.Ty → Option T} (within : StepsWithin σ tc placeTy) {s : Store}
    {tags : Path → Option Nat} {t el : σ.Ty} {path : Path} (way : TypeLeads σ tags t path el) :
    ∀ {b : Place} {S : T}, tags = tagsAt s b → placeTy t = some S → RowEdit.addressTy tc s rt b = some S →
      (∃ w, s.get? (b.below path) = some (.owned w)) →
      (∀ a l u v, path = a ++ l → l ≠ [] → RowEdit.addressTy tc s rt (b.below a) = some u →
        (tc.primitive u || tc.handle u) = false → tc.elem u = none → s.get? (b.below a) = some (.owned v) →
        v.tag?.isSome = true) →
      ∃ v, placeTy el = some v ∧ RowEdit.addressTy tc s rt (b.below path) = some v := by
  induction way with
  | nil tags ty =>
    intro b S _ known address _ _
    exact ⟨S, known, by simpa [Place.below] using address⟩
  | cons t p mid el step _ ih =>
    intro b S agree known address there tagged
    subst agree
    obtain ⟨v, next, open_, how⟩ := within _ _ _ _ _ known step
    have here : b.below [] = b := by simp [Place.below]
    have present : ∃ w, s.get? ((b.below t).below p) = some (.owned w) := by
      rw [RowLastBinding.below_below]
      exact there
    have one : RowEdit.route tc s b S t = some v := by
      rcases how with ⟨i, rfl, elem, part⟩ | ⟨k, rfl, elem⟩
      · obtain ⟨w, read⟩ := there
        obtain ⟨a, got⟩ := EntriesTyped.get_owned_of_below (l := [i] ++ p) (by simp) read
        refine RowHeldFit.route_field got open_ elem (part a
          (tagged [] ([i] ++ p) S a rfl (by simp) (by rw [here]; exact address) open_ elem (by rw [here]; exact got)) ?_)
        rw [tagsAt_here]
        simp [tagAt, ownedAt, got]
      · exact RowHeldFit.route_slot open_ elem
    obtain ⟨u, last, found⟩ := ih (b := b.below t) (tagsAt_below s b t).symm next
      (RowHeldFit.addressTy_below address one) present fun a l u v eq ne typed plain none_ got => by
        rw [RowLastBinding.below_below] at typed got
        exact tagged (t ++ a) l u v (by rw [eq, List.append_assoc]) ne typed plain none_ got
    exact ⟨u, last, by rwa [RowLastBinding.below_below] at found⟩

theorem TypedAt.led {placeTy : σ.Ty → Option T} (within : StepsWithin σ tc placeTy)
    {p : Place} {ty el : σ.Ty} (typed : TypedAt tc rt placeTy before dest p ty) {a c : Owned} {u : Path}
    (here : ownedAt before p = some a) (leads : TypeLeads σ (tagsIn a) ty u el) (there : a.at? u = some c)
    (over : (p.below u).covers dest = true) :
    ∃ v, placeTy el = some v ∧ RowEdit.addressTy tc before rt (p.below u) = some v := by
  obtain ⟨T0, known, address, tagged⟩ := typed
  refine led_tagged within leads (DescribeProof.ReferencesSelect.tagsAt_owned here).symm known address
    ⟨c, ownedAt_get ?_⟩ ?_
  · unfold Place.below
    rw [ownedAt_suffix, here, Option.bind_some, there]
  · intro x l b v eq ne
    have below : p.below u = (p.below x).below l := by rw [RowLastBinding.below_below, eq]
    have above : (p.below x).covers dest = true := ov_covers_trans (by rw [below]; exact ov_covers_below _ l) over
    refine tagged (p.below x) b v (ov_covers_below p x) above fun same => ne ?_
    have len := (ov_covers_iff.1 over).2.length_le
    rw [below, ← same] at len
    simp only [Place.below, List.length_append] at len
    exact List.eq_nil_of_length_eq_zero (by omega)

/-- Where the steps of such a type lead to a value with slots two parts below it, the
machine has a window there. -/
theorem TypedAt.storage {placeTy : σ.Ty → Option T} (within : StepsWithin σ tc placeTy)
    {p : Place} {ty el : σ.Ty} (typed : TypedAt tc rt placeTy before dest p ty) {a c : Owned} {u : Path} {k : Nat}
    (here : ownedAt before p = some a) (leads : TypeLeads σ (tagsIn a) ty u el) (there : a.at? u = some c)
    (element : (σ.element el).isSome = true) (slot : σ.toRelSetting.slotPath el k = [Layout.slots, k])
    (over : (p.below u).covers dest = true) :
    (RowEdit.storageAt tc before rt (p.below u)).isSome = true := by
  obtain ⟨v, known', address'⟩ := typed.led within here leads there over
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

theorem above_target {p : Place} {r u t : Path} (eq : p.below r = dest) (pre : (u ++ t) <+: r) :
    (p.below u).covers dest = true := by
  rw [← eq]
  exact ov_covers_iff.2 ⟨rfl, (List.prefix_append_right_inj p.path).2 ((List.prefix_append _ _).trans pre)⟩

theorem WrittenBeside.word [DecidableEq T] (beside : WrittenBeside tc before rt D dest)
    {p : Place} {r u t word : Path} {i : Nat} (eq : p.below r = dest)
    (storage : (RowEdit.storageAt tc before rt (p.below u)).isSome = true) (pre : (u ++ t) <+: r)
    (one : word = [i]) (ne : i ≠ Layout.slots) {d : Place} (hd : D d) : d.overlaps (p.below (u ++ word)) = false := by
  subst one
  obtain ⟨z, above, typed, off⟩ := beside d hd
  have clear := word_clear storage ne (above_target eq pre) above typed off
  unfold Place.below at clear ⊢
  rw [List.append_assoc] at clear
  exact clear

section Words

variable [DecidableEq T] {placeTy : σ.Ty → Option T} {p : Place} {ty : σ.Ty} {a b : Owned} {r : Path}

theorem WrittenBeside.slots (within : StepsWithin σ tc placeTy)
    (steps : WindowSteps σ tc placeTy) (beside : WrittenBeside tc before rt D dest) (eq : p.below r = dest)
    (typed : TypedAt tc rt placeTy before dest p ty) (here : ownedAt before p = some a) :
    SavedSlotWords σ before after D p ty a b r := by
  intro u el c d z k leads left _ element slot pre word listed edit hd over
  have over' := above_target eq pre
  obtain ⟨v, known, _⟩ := typed.led within here leads left over'
  obtain ⟨path, _⟩ := steps.physical el v c z k known slot
  have storage := typed.storage within here leads left element path over'
  have single : ∃ i, word = [i] ∧ i ≠ Layout.slots := by
    rcases List.mem_append.1 listed with len | support
    · exact ⟨_, steps.len el c word (Option.mem_toList.1 len), by decide⟩
    · rcases steps.support el c z word support with e | e
      · exact ⟨_, e, by decide⟩
      · exact ⟨_, e, by decide⟩
  obtain ⟨i, one, ne⟩ := single
  rw [beside.word eq storage pre one ne hd] at over
  cases over

theorem WrittenBeside.groups (laws : StateLaws σ) (windows : ∀ t sel, G t sel → Windowed σ t) (within : StepsWithin σ tc placeTy)
    (beside : WrittenBeside tc before rt D dest) (eq : p.below r = dest)
    (typed : TypedAt tc rt placeTy before dest p ty) (here : ownedAt before p = some a) {o : ObservationPath} :
    SavedGroupWords σ G idx D o p ty a r := by
  intro u el c sel ks k leads left _ window _ _ _ pre word listed edit hd
  obtain ⟨element, path, words⟩ := windows _ _ window
  have storage := typed.storage within here leads left element (k := k) (by
    unfold RelSetting.slotPath
    show σ.slotsPath el ++ [k] = _
    rw [path]
    rfl) (above_target eq pre)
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
    {a : Owned} (laws : StateLaws σ) (windows : ∀ t sel, G t sel → Windowed σ t) (within : StepsWithin σ tc placeTy)
    (steps : WindowSteps σ tc placeTy) (kept : KeptBeside (fun _ => True) D before after)
    (beside : WrittenBeside tc before rt D dest)
    (at_ : placeOf h r = some dest) (old : captureContents before h = some a)
    (typed : ∀ x ∈ h.typedPlaces ty, x.1.covers dest = true → TypedAt tc rt placeTy before dest x.1 x.2) :
    r = [] ∨ ∃ b, captureContents after h = some b ∧ WayKept σ G idx o ty h a b r := by
  refine way_kept laws kept trivial beside.free at_ old ?_ ?_
  · intro p ks b eq _
    subst eq
    have here : p.below r = dest := Option.some.inj at_
    have typed := typed (p, ty) List.mem_cons_self (by rw [← here]; exact ov_covers_below p r)
    exact ⟨beside.slots within steps here typed old, beside.groups laws windows within here typed old⟩
  · intro base es ks i t e el c d eq split slot element left _
    subst eq
    subst split
    have here : e.below t = dest := by
      have at_ : es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some dest := at_
      rw [slot] at at_
      exact Option.some.inj at_
    have typed := typed (e, el) (List.mem_flatMap.2 ⟨el, Option.mem_toList.2 element,
      List.mem_map.2 ⟨e, List.mem_of_getElem? slot, rfl⟩⟩) (by rw [← here]; exact ov_covers_below e t)
    exact ⟨beside.slots within steps here typed left,
      fun s rest _ => beside.groups laws windows within here typed left⟩

end Kernel.DescribeProof.Returns
