module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-!
# What writes under chosen places leave of the others (#2030)

A run of writes takes one root from its value in a store to its value in a
later one (`FrameStep.Edits`). Each write lies under one of the places
`chosen`, and `z` is a place none of them lies strictly above (`Spared`).
Such a place keeps its typed position, and each place above it holds a value
where it did (`typed_after`, `holds_above`).

Whether its value still fits its type cannot be read from the writes: they
may leave a part without a value for a while, and what they write is known to
fit only at the end. So the fit is put together from the fits of `holes`,
places that lie above all the writes and whose values fit at the end
(`Holes`):

* where a hole lies at or above the place, the place's value is a part of the
  hole's (`RowHeldFit.project`), so long as the place holds one;
* where none does, its value is unchanged but at the holes under it, and
  their fits close it (`RowHeldFit.restore`).

`fits_after` states it of a part of a type, and `word_after` of a descriptor
word.
-/

@[expose] public section


namespace Kernel
namespace WritesUnder

open RowKept
open FrameStep (Edits get?_of_root)

variable {Ty : Type} {tc : TypeCells Ty} {rt : Root → Option Ty} {r : Root} {s t : Store} {q z : Place}
  {chosen : Place → Prop}

/-- A write of any content under a chosen place. -/
def Under (chosen : Place → Prop) (p : Place) (_ : Option Held) : Prop := ∃ c, chosen c ∧ c.covers p = true

/-- No chosen place lies strictly above `z`. -/
def Spared (chosen : Place → Prop) (z : Place) : Prop := ∀ c, chosen c → Protected c z

theorem Spared.write (h : Spared chosen z) {p : Place} {w : Option Held} (under : Under chosen p w) :
    Protected p z := by
  obtain ⟨c, hc, over⟩ := under
  exact fun x above lt hit => h c hc x above lt (ov_covers_trans over hit)

theorem Spared.above {l : Path} (h : Spared chosen (z.below l)) : Spared chosen z :=
  fun c hc => (h c hc).above

/-! ## The place and what lies above it -/

theorem holds_above (ed : Edits (Under chosen) r s t) (root : z.root = r) (spared : Spared chosen z)
    (above : q.covers z = true) (lt : q.path.length < z.path.length) : t.holds q = s.holds q := by
  induction ed with
  | refl => rfl
  | put _ under _ put ih =>
    have head := RowKept.Edit.head (.inr ⟨_, put⟩) (spared.write under q above lt)
    exact head.present.symm.trans ih
  | @same t u _ eq ih =>
    have value : u.get? q = t.get? q := get?_of_root (by rw [← (ov_covers_iff.mp above).1, root]; exact eq)
    unfold Store.holds at ih ⊢
    rw [value]
    exact ih

/-- A place no chosen place covers holds a value of the same shape. -/
theorem shape_after {q : Place} (ed : Edits (Under chosen) r s t) (root : q.root = r)
    (out : ∀ c, chosen c → c.covers q ≠ true) : (t.get? q).map Held.shape = (s.get? q).map Held.shape := by
  induction ed with
  | refl => rfl
  | put _ under _ put ih =>
    obtain ⟨c, hc, over⟩ := under
    exact (PlaceFrame.put_held put fun hit => out c hc (ov_covers_trans over hit)).trans ih
  | same _ eq ih =>
    exact (congrArg (Option.map Held.shape) (get?_of_root (by rw [root]; exact eq))).trans ih

/-- The typed position reads the root's own value only. -/
theorem typedAt_same [DecidableEq Ty] {ty : Ty} (same : t.root? z.root = s.root? z.root) :
    typedAt tc t rt ty z = typedAt tc s rt ty z := by
  have eq (u : Ty) : typeUnder tc t u ⟨z.root, []⟩ z = typeUnder tc s u ⟨z.root, []⟩ z := by
    unfold typeUnder
    rw [get?_of_root (q := ⟨z.root, []⟩) same]
  unfold typedAt
  generalize z.root = x at eq ⊢
  cases x <;> first | rfl | simp only [eq]

theorem typed_after [DecidableEq Ty] (ed : Edits (Under chosen) r s t) (root : z.root = r) (spared : Spared chosen z)
    {ty : Ty} (old : typedAt tc s rt ty z = true) : typedAt tc t rt ty z = true := by
  induction ed with
  | refl => exact old
  | put _ under _ put ih => exact RowKept.Edit.typed (.inr ⟨_, put⟩) (spared.write under) ih
  | @same t u _ eq ih => exact (typedAt_same (t := u) (s := t) (by rw [root]; exact eq)).trans ih

theorem address_after (ed : Edits (Under chosen) r s t) (root : z.root = r)
    (spared : Spared chosen z) : RowEdit.addressTy tc t rt z = RowEdit.addressTy tc s rt z := by
  induction ed with
  | refl => rfl
  | @put _ _ p _ _ under _ put ih =>
    refine (RowEdit.addressTy_put put fun over => Nat.le_of_not_lt fun lt => ?_).trans ih
    exact spared.write under p over lt (ov_covers_refl p)
  | same _ eq ih => exact (RowOperands.addressTy_congr (by rw [root]; exact eq) rfl).trans ih

/-- A storage of which the place is a part keeps its type. -/
theorem storage_after (ed : Edits (Under chosen) r s t) {i : Nat} {l : Path} (root : z.root = r)
    (spared : Spared chosen (z.below (i :: l))) :
    RowEdit.storageAt tc t rt z = RowEdit.storageAt tc s rt z := by
  unfold RowEdit.storageAt
  rw [address_after ed root spared.above]

/-- The place holds a value after writes that take none away from it. -/
theorem holds_after {S : Place → Option Held → Prop} (ed : Edits S r s t) (root : q.root = r)
    (kept : ∀ p w, S p w → p.covers q = true → p = q ∧ w ≠ none) (there : s.holds q = true) :
    t.holds q = true := by
  induction ed with
  | refl => exact there
  | @put _ _ p w _ here _ put ih =>
    by_cases over : p.covers q = true
    · obtain ⟨rfl, full⟩ := kept p w here over
      unfold Store.holds
      rw [StateProof.get?_put_self put]
      exact Option.isSome_iff_ne_none.mpr full
    · have head := RowKept.Edit.head (.inr ⟨w, put⟩) over
      exact head.present.symm.trans ih
  | @same t u _ eq ih =>
    have value : u.get? q = t.get? q := get?_of_root (by rw [root]; exact eq)
    unfold Store.holds at ih ⊢
    rw [value]
    exact ih

/-- A value with no parts that no write covers is still there. -/
theorem leaf_after (ed : Edits (Under chosen) r s t) (root : q.root = r) (free : ∀ c, chosen c → c.covers q = false)
    {v : Owned} (value : s.get? q = some (.owned v))
    (plain : ∀ b, SameHead (some (.owned v)) b → b = some (.owned v)) : t.get? q = some (.owned v) := by
  induction ed with
  | refl => exact value
  | @put _ _ p _ _ under _ put ih =>
    obtain ⟨c, hc, over⟩ := under
    have off : p.covers q ≠ true := fun hit => by
      have no := free c hc
      rw [ov_covers_trans over hit] at no
      cases no
    have head := RowKept.Edit.head (.inr ⟨_, put⟩) off
    rw [ih] at head
    exact plain _ head
  | same _ eq ih => exact (get?_of_root (by rw [root]; exact eq)).trans ih

/-! ## The value fits its type -/

/-- The places `holes` of the root `r` lie above every chosen place of it, and
none of those lies strictly above a hole. Each hole has a type, whose shape its
value has in `s` and in `t`. -/
structure Holes [DecidableEq Ty] (tc : TypeCells Ty) (rt : Root → Option Ty) (chosen : Place → Prop) (r : Root)
    (holes : List Place) (s t : Store) : Prop where
  root : ∀ a ∈ holes, a.root = r
  over : ∀ c, chosen c → c.root = r → ∃ a ∈ holes, a.covers c = true
  spared : ∀ a ∈ holes, Spared chosen a
  typed : ∀ a ∈ holes, ∃ T, typedAt tc s rt T a = true ∧ holdsFitExcept tc s T a [] = true ∧
    holdsFitExcept tc t T a [] = true

variable [DecidableEq Ty] {holes : List Place}

omit [DecidableEq Ty] in
/-- Every place strictly above one that holds a value holds one. -/
private theorem ancestors {v : Owned} (value : s.get? z = some (.owned v)) (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : s.holds q = true := by
  obtain ⟨root, l, path⟩ := ov_covers_iff.mp above
  obtain rfl : z = q.below l := EntryOccupancy.place_below root path.symm
  have ne : l ≠ [] := by
    rintro rfl
    simp [Place.below] at lt
  obtain ⟨w, hw⟩ := EntriesTyped.get_owned_of_below ne value
  simp [Store.holds, hw]

omit [DecidableEq Ty] in
private theorem take_above {n : Nat} (lt : n < z.path.length) :
    (⟨z.root, z.path.take n⟩ : Place).covers z = true ∧
      (⟨z.root, z.path.take n⟩ : Place).path.length < z.path.length :=
  ⟨ov_covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩, by simp only [List.length_take]; omega⟩

/-- The type of a typed place outside the constants and the frozen values is
the one its address gives. -/
private theorem typed_address (fixed : ∀ c, r ≠ .constant c) (nf : r.isFrozen = false) (root : q.root = r) {ty : Ty}
    (typed : typedAt tc s rt ty q = true) : RowEdit.addressTy tc s rt q = some ty := by
  have nc : ∀ c, q.root ≠ .constant c := fun c eq => fixed c (root.symm.trans eq)
  exact CallFill.address_of_typed nc (RowEdit.typedAt_some nc (by rw [root]; exact nf) typed) typed

/-- A hole no other hole lies above counts as filled after the writes where it
did before: they reach no word of the storage it is a slot of. -/
private theorem filled_after (h : Holes tc rt chosen r holes s t) (fixed : ∀ c, r ≠ .constant c)
    (nf : r.isFrozen = false) {u : Store}
    (ed : Edits (Under chosen) r s u) {x : Place} (hx : x ∈ holes)
    (top : ∀ a ∈ holes, a.covers x = true → a = x) : slotFilled tc u rt x = slotFilled tc s rt x := by
  rcases EntryOccupancy.slot_cases (tc := tc) x with always | ⟨w, j, rfl⟩
  · rw [always, always]
  have root : w.root = r := h.root (w.below [Layout.slots, j]) hx
  have spared := h.spared _ hx
  induction ed with
  | refl => rfl
  | @put t₁ u _ _ before under inside put ih =>
    refine Eq.trans ?_ ih
    apply EntryOccupancy.slotFilled_same
    · unfold RowEdit.storageAt
      rw [address_after (.put before under inside put) root spared.above,
        address_after before root spared.above]
    · intro T storage
      have words : ∀ i, i ≠ Layout.slots → wordAt u w i = wordAt t₁ w i := by
        intro i word
        refine (EntryOccupancy.word_head (RowKept.Edit.head (.inr ⟨_, put⟩) fun hit => ?_)).symm
        obtain ⟨c, hc, over⟩ := under
        have cover := ov_covers_trans over hit
        obtain ⟨a, ha, above⟩ := h.over c hc ((ov_covers_iff.mp cover).1.symm.trans root)
        rcases cover_one (ov_covers_trans above cover) with high | same
        · obtain rfl := top a ha (ov_covers_trans high (ov_covers_below w _))
          have le := (ov_covers_iff.mp high).2.length_le
          simp only [Place.below, List.length_append, List.length_cons] at le
          omega
        · obtain ⟨A, typed, _⟩ := h.typed a ha
          have address := typed_address fixed nf (h.root a ha) typed
          rw [storage_after before root spared] at storage
          have no := RowEditAccess.word_apart storage word address
          rw [← same, ov_covers_refl] at no
          cases no
      simp only [descriptor, words _ RowEditClass.len_ne_slots, words _ RowEditClass.head_ne_slots,
        words _ RowEditClass.cap_ne_slots]
  | @same t₁ u _ eq ih =>
    refine Eq.trans ?_ ih
    have there : u.root? w.root = t₁.root? w.root := by rw [root]; exact eq
    apply EntryOccupancy.slotFilled_same
    · exact RowOperands.storageAt_congr there rfl
    · intro _ _
      have words : ∀ i, wordAt u w i = wordAt t₁ w i := fun i => by
        unfold wordAt
        rw [get?_of_root (q := w.below [i]) there]
      simp only [descriptor, words]

/-- The part of a type a spared place names keeps its shape but at the holes. -/
private theorem open_after (h : Holes tc rt chosen r holes s t) (fixed : ∀ c, r ≠ .constant c)
    (nf : r.isFrozen = false) {u : Store}
    (ed : Edits (Under chosen) r s u) (root : q.root = r) (spared : Spared chosen q) {ty : Ty}
    (typed : typedAt tc s rt ty q = true) (old : holdsFitExcept tc s ty q holes = true) :
    holdsFitExcept tc u ty q holes = true := by
  induction ed with
  | refl => exact old
  | put before under inside put ih =>
    refine RowKept.Edit.fit (.inr ⟨_, put⟩) (fun c eq => fixed c (inside.symm.trans eq)) (by rw [inside]; exact nf)
      (fun _ => ?_)
      (placeTyped_of_typed (typed_after before root spared typed)) ih
    obtain ⟨c, hc, over⟩ := under
    obtain ⟨a, ha, above⟩ := h.over c hc ((ov_covers_iff.mp over).1.symm.trans inside)
    obtain ⟨A, typedA, _⟩ := h.typed a ha
    exact ⟨a, ha, ov_covers_trans above over, A, typed_after before (h.root a ha) (h.spared a ha) typedA⟩
  | same _ eq ih => exact FitEdit.fit_of_same (get?_of_root (by rw [root]; exact eq)) ih

/-- **What a spared place holds after the writes is of its type**, where it was
before them and the place holds a value. -/
theorem fits_after (law : LawfulCells tc) (fixed : ∀ c, r ≠ .constant c) (nf : r.isFrozen = false) (ed : Edits (Under chosen) r s t)
    (h : Holes tc rt chosen r holes s t) (root : q.root = r) (spared : Spared chosen q) {ty : Ty}
    (typed : typedAt tc s rt ty q = true) (old : holdsFitExcept tc s ty q [] = true) (there : t.holds q = true) :
    holdsFitExcept tc t ty q [] = true := by
  have nc : ∀ c, q.root ≠ .constant c := fun c eq => fixed c (root.symm.trans eq)
  have before := typed_address fixed nf root typed
  have after : RowEdit.addressTy tc t rt q = some ty := (address_after ed root spared).trans before
  have placed : ∀ a ∈ holes, ∃ T, RowEdit.addressTy tc s rt a = some T ∧ RowEdit.addressTy tc t rt a = some T ∧
      holdsFitExcept tc s T a [] = true ∧ holdsFitExcept tc t T a [] = true := by
    intro a ha
    obtain ⟨T, typedA, first, last⟩ := h.typed a ha
    have address := typed_address fixed nf (h.root a ha) typedA
    exact ⟨T, address, (address_after ed (h.root a ha) (h.spared a ha)).trans address, first, last⟩
  obtain ⟨v, value⟩ := EntriesTyped.occupied old
  by_cases over : ∃ a ∈ holes, a.covers q = true
  · obtain ⟨a, ha, cover⟩ := over
    obtain ⟨T, _, address, _, last⟩ := placed a ha
    refine RowHeldFit.project law last address after cover (fun n lt => ?_) (.inl there)
    obtain ⟨above, less⟩ := take_above lt
    rw [holds_above ed root spared above less]
    exact ancestors value above less
  have off : ∀ a ∈ holes, a.covers q = false := fun a ha =>
    Bool.eq_false_iff.mpr fun cover => over ⟨a, ha, cover⟩
  have fit := open_after h fixed nf ed root spared typed (holdsFit_mono (L := []) (fun _ no => by cases no) old)
  refine RowHeldFit.restore (H := []) (X := holes) law ?_ ?_ ?_ (fun _ hd => hd) off fit after
  · intro x hx cover top _ T address
    obtain ⟨T', _, address', first, last⟩ := placed x hx
    obtain rfl := Option.some.inj (address'.symm.trans address)
    refine ⟨last, ?_⟩
    rw [filled_after h fixed nf ed hx top]
    exact EntryOccupancy.filled_of_fit before old (fun _ no => by cases no) cover
      (fun same => by have no := off x hx; rw [same, ov_covers_refl] at no; cases no) (EntriesTyped.occupied first)
  · intro x hx c T _ eq address _
    cases el : tc.elem T with
    | none => rfl
    | some e =>
      have none := RowHeldFit.slots_untyped address el
      obtain ⟨_, _, address', _⟩ := placed x hx
      rw [← eq, address'] at none
      cases none
  · intro d hd
    cases hd

/-- A descriptor word a spared place names holds a word after the writes. -/
theorem word_after (law : LawfulCells tc) (fixed : ∀ c, r ≠ .constant c) (nf : r.isFrozen = false) (ed : Edits (Under chosen) r s t)
    (h : Holes tc rt chosen r holes s t) (root : q.root = r) (spared : Spared chosen q) {ty : Ty}
    (typed : wordTyped tc s rt ty q = true) (old : holdsFitExcept tc s ty q [] = true) :
    holdsFitExcept tc t ty q [] = true := by
  have nc : ∀ c, q.root ≠ .constant c := fun c eq => fixed c (root.symm.trans eq)
  obtain rfl := wordTyped_ty typed
  by_cases over : ∃ a ∈ holes, a.covers q = true
  · obtain ⟨a, ha, cover⟩ := over
    obtain ⟨z, ws, T, rfl, path, base⟩ := wordPos_iff.mp (RowHeldFit.wordPos_of_typed nc typed)
    obtain ⟨A, typedA, _, last⟩ := h.typed a ha
    have address := typed_address fixed nf (h.root a ha) typedA
    obtain ⟨same, pre⟩ := ov_covers_iff.mp cover
    have high : a.covers z = true := by
      rcases List.prefix_or_prefix_of_prefix pre ⟨ws, rfl⟩ with up | ⟨l, down⟩
      · exact ov_covers_iff.mpr ⟨same, up⟩
      · obtain rfl : a = z.below l := EntryOccupancy.place_below same.symm down.symm
        have inner : l <+: ws := (List.prefix_append_right_inj z.path).mp pre
        by_cases empty : l = []
        · subst empty
          refine ov_covers_iff.mpr ⟨rfl, ?_⟩
          rw [show (z.below []).path = z.path from List.append_nil _]
          exact List.prefix_refl _
        · have none := RowEdit.word_route path base inner empty []
          rw [List.append_nil, address] at none
          cases none
    have less : z.path.length < (z.below ws).path.length := by
      have := List.length_pos_iff.mpr (wordPath_ne path)
      simp only [Place.below, List.length_append]
      omega
    obtain ⟨v, value⟩ := EntriesTyped.occupied old
    have kept := spared.above
    have whole : t.holds z = true := by
      rw [holds_above ed root spared (ov_covers_below z ws) less]
      exact ancestors value (ov_covers_below z ws) less
    have pre : ∀ n, n < z.path.length → t.holds ⟨z.root, z.path.take n⟩ = true := by
      intro n lt
      obtain ⟨above, shorter⟩ := take_above lt
      have over := ov_covers_trans above (ov_covers_below z ws)
      have lt' := Nat.lt_trans shorter less
      rw [holds_above ed root spared over lt']
      exact ancestors value over lt'
    exact RowHeldFit.word_fit law path (RowHeldFit.project law last
      ((address_after ed (h.root a ha) (h.spared a ha)).trans address)
      ((address_after (z := z) ed root kept).trans base) high pre (.inl whole))
  · have free : ∀ c, chosen c → c.covers q = false := by
      intro c hc
      refine Bool.eq_false_iff.mpr fun cover => ?_
      obtain ⟨a, ha, above⟩ := h.over c hc ((ov_covers_iff.mp cover).1.symm.trans root)
      exact over ⟨a, ha, ov_covers_trans above cover⟩
    obtain ⟨v, value, plain⟩ := RowHeldFit.word_head_same law old rfl
    exact FitEdit.fit_of_same ((leaf_after ed root free value plain).trans value.symm) old

end WritesUnder
end Kernel
