module

public import Whitefoot.DescribeProof.Returns.WayOfEdits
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

/-- The values above `dest` that select a slot by words of their own are windows of the
machine, each with its words beside its slots. -/
def WindowsAbove (σ : StateSetting) (tc : TypeCells T) (s : Store) (rt : Root → Option T)
    (idx : String → Option Int) (p : Place) (ty : σ.Ty) (a : Owned) (r : Path) : Prop :=
  ∀ (u : Path) (el : σ.Ty) (c : Owned) (k : Nat), TypeLeads σ (tagsIn a) ty u el → a.at? u = some c →
    (u ++ σ.toRelSetting.slotPath el k) <+: r →
    ((σ.element el).isSome = true ∨
      ∃ sel ks, (∀ lo hi, sel ≠ .interval lo hi) ∧ σ.rowSlots el c sel idx = some ks ∧ k ∈ ks) →
    (RowEdit.storageAt tc s rt (p.below u)).isSome = true ∧ RegionReads.WordsBesideSlots σ el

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

theorem WrittenBeside.word [DecidableEq T] (laws : StateLaws σ) (beside : WrittenBeside tc before rt D dest)
    {p : Place} {ty : σ.Ty} {a : Owned} {r : Path} (eq : p.below r = dest)
    (windows : WindowsAbove σ tc before rt idx p ty a r) {u : Path} {el : σ.Ty} {c : Owned} {k : Nat}
    (leads : TypeLeads σ (tagsIn a) ty u el) (here : a.at? u = some c)
    (pre : (u ++ σ.toRelSetting.slotPath el k) <+: r)
    (selects : (σ.element el).isSome = true ∨
      ∃ sel ks, (∀ lo hi, sel ≠ .interval lo hi) ∧ σ.rowSlots el c sel idx = some ks ∧ k ∈ ks)
    {q : LayoutQuery} {word : Path} (listed : word ∈ layoutPaths σ el c q) {d : Place} (hd : D d) :
    d.overlaps (p.below (u ++ word)) = false := by
  obtain ⟨storage, words⟩ := windows u el c k leads here pre selects
  obtain ⟨i, rest, rfl, ne, _⟩ := words c q word listed
  have short := (laws.layout_flat el c q).1 _ listed
  have rest0 : rest = [] := List.eq_nil_of_length_eq_zero (by
    rw [List.length_cons] at short
    omega)
  subst rest0
  obtain ⟨z, above, typed, off⟩ := beside d hd
  have around : (p.below u).covers dest = true := by
    rw [← eq]
    exact ov_covers_iff.2 ⟨rfl, (List.prefix_append_right_inj p.path).2 ((List.prefix_append _ _).trans pre)⟩
  have clear := word_clear storage ne around above typed off
  unfold Place.below at clear ⊢
  rw [List.append_assoc] at clear
  exact clear

/-- The way to such a target is kept, whatever the call wrote. -/
theorem way_beside [DecidableEq T] {h : Held} {r : Path} {o : ObservationPath} {ty : σ.Ty} {a : Owned}
    (laws : StateLaws σ) (kept : KeptBeside (fun _ => True) D before after)
    (beside : WrittenBeside tc before rt D dest)
    (at_ : placeOf h r = some dest) (old : captureContents before h = some a)
    (one : ∀ p ks, h = .ref p ks → WindowsAbove σ tc before rt idx p ty a r)
    (elements : ∀ base es ks i t e el c, h = .range base es ks → r = i :: t → es[i]? = some e →
      σ.element ty = some el → ownedAt before e = some c → WindowsAbove σ tc before rt idx e el c t) :
    r = [] ∨ ∃ b, captureContents after h = some b ∧ WayKept σ idx o ty h a b r := by
  refine way_kept laws kept trivial beside.free at_ old ?_ ?_
  · intro p ks b eq _
    subst eq
    have here : p.below r = dest := Option.some.inj at_
    refine ⟨fun u el c d z k leads left _ element slot pre word listed edit hd over => ?_,
      fun u el c sel gs k leads left _ plain slots named pre word listed edit hd => ?_⟩
    · exact absurd over (by
        rw [beside.word laws here (one p ks rfl) leads left pre (.inl element) listed hd]
        exact Bool.false_ne_true)
    · exact beside.word laws here (one p ks rfl) leads left pre (.inr ⟨sel, gs, plain, slots, named⟩) listed hd
  · intro base es ks i t e el c d eq split slot element left _
    subst eq
    subst split
    have here : e.below t = dest := by
      have at_ : es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some dest := at_
      rw [slot] at at_
      exact Option.some.inj at_
    have windows := elements base es ks i t e el c rfl rfl slot element left
    refine ⟨fun u el' c' d' z k leads left' _ element' slot' pre word listed edit hd over => ?_,
      fun s rest _ u el' c' sel gs k leads left' _ plain slots named pre word listed edit hd => ?_⟩
    · exact absurd over (by
        rw [beside.word laws here windows leads left' pre (.inl element') listed hd]
        exact Bool.false_ne_true)
    · exact beside.word laws here windows leads left' pre (.inr ⟨sel, gs, plain, slots, named⟩) listed hd

end Kernel.DescribeProof.Returns
