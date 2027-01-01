module

public import Whitefoot.CallProof.OutsideKept
public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.Returns.SavedSelection
public import Whitefoot.DescribeProof.SavedPlaces.Paths
public import Whitefoot.StateProof.CallWrites.Places
public import Whitefoot.DescribeProof.WaysKept.Paths

/-!
# A saved walk beside edits to the caller's store
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes _root_.Kernel.WaysKept

variable {σ : StateSetting} {before after : Store} {dest : Place} {idx : String → Option Int}
  {ty : σ.Ty} {h : Held} {path : SPath}

/-- What a change at the places of `D` leaves at the roots of `Z`: a place apart from
them all, and the head of one that lies under none of them. -/
structure KeptBeside (Z : Root → Prop) (D : Place → Prop) (before after : Store) : Prop where
  apart : ∀ {q : Place}, Z q.root → (∀ d, D d → d.overlaps q = false) → after.get? q = before.get? q
  head : ∀ {q : Place}, Z q.root → (∀ d, D d → d.covers q = false) →
    RowKept.SameHead (before.get? q) (after.get? q)

theorem KeptBeside.of_edits {Z : Root → Prop} {D : Place → Prop} (kept : CallProof.KeptOutside Z D before after) :
    KeptBeside Z D before after :=
  ⟨fun root free => kept.apart root free, fun root free => kept.head root free⟩

/-- A replay says it of every root. -/
theorem KeptBeside.of_changed {D : Place → Prop} (changed : StateProof.CallWrites.Changed D before after) :
    KeptBeside (fun _ => True) D before after := by
  refine ⟨fun _ free => changed.frame _ free, fun {q} _ free => ?_⟩
  by_cases hit : ∃ d, D d ∧ q.covers d = true
  · obtain ⟨d, hd, over⟩ := hit
    have ne : q ≠ d := by
      intro eq
      have no := free d hd
      rw [eq, ov_covers_refl] at no
      cases no
    rcases changed.above d hd q over ne free with ⟨_, _, _, _, left, right, len⟩ | ⟨_, _, left, right, numbers⟩
    · rw [ownedAt_get left, ownedAt_get right]
      exact .agg len
    · rw [ownedAt_get left, ownedAt_get right]
      exact .keyed numbers
  · have same := changed.frame q fun d hd => by
      unfold Place.overlaps
      rw [free d hd, Bool.false_or]
      exact Bool.eq_false_iff.2 fun over => hit ⟨d, hd, over⟩
    rw [same]
    exact .same _

theorem saved_ancestors {Z : Root → Prop} {D : Place → Prop}
    (kept : KeptBeside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    {p : Place} {a : Owned} {r : Path} (here : ownedAt before p = some a)
    (eq : dest = p.below r) (ne : r ≠ []) :
    ∃ b, ownedAt after p = some b ∧ HeadsAbove a b r := by
  subst dest
  have same (q : Place) (over : q.covers (p.below r) = true) (strict : q ≠ p.below r) :
      RowKept.SameHead (before.get? q) (after.get? q) :=
    kept.head (by rw [← (ov_covers_iff.mp over).1]; exact root) fun d hd => free d hd q over strict
  have diff : p ≠ p.below r := by
    intro e
    have paths : p.path = p.path ++ r := congrArg Place.path e
    exact ne (by simpa using paths.symm)
  have head := head_eq (same p (ov_covers_below p r) diff)
  rw [here, Option.map_some] at head
  obtain ⟨b, there, _⟩ := Option.map_eq_some_iff.mp head
  refine ⟨b, there, ?_⟩
  intro u pre strict
  have over : (p.below u).covers (p.below r) = true :=
    ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
  have unequal : p.below u ≠ p.below r :=
    fun e => strict (List.append_cancel_left (congrArg Place.path e))
  have stable := head_eq (same _ over unequal)
  unfold Place.below at stable
  rwa [ownedAt_suffix, ownedAt_suffix, here, there, Option.bind_some, Option.bind_some] at stable

/-- The first walk starts at a typed value, including when a range
index has already selected the element at which the suffix starts. -/
theorem first_walk_room (laws : StateLaws σ) (live : ReferentThere σ before ty h)
    {p : Place} {el tp : σ.Ty} {tail : SPath} {a : Owned} {r : Path}
    (start : WalkStart σ idx ty h path p el tail) (here : ownedAt before p = some a)
    (walk : walkPath σ idx a el tail = some (r, tp)) (nonempty : tail ≠ []) :
    ReferencesSelect.room a r = true := by
  have typed : σ.typed a el = true := by
    apply typed_of_typedHeld
    cases start with
    | ref p ks path =>
      obtain ⟨w, cap, ok⟩ := live
      have eq : w = a := Option.some.inj (cap.symm.trans here)
      subst w
      exact ok
    | range base es ks i rest z elem p _ _ element at_ =>
      obtain ⟨_, _, _, _, e, elem', values⟩ := live
      obtain rfl := Option.some.inj (elem'.symm.trans element)
      obtain ⟨w, found, ok⟩ := values p (List.mem_of_getElem? at_)
      obtain rfl := Option.some.inj (found.symm.trans here)
      exact ok
  have clear := SavedPlaces.walk_clear laws tail a el tp r typed walk
  have stands := SavedPlaces.walk_stands tail a el walk clear
  cases last : r.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp last) (walk_ne_nil nonempty walk)
  | some i =>
    obtain ⟨u, eq⟩ := List.getLast?_eq_some_iff.mp last
    obtain ⟨hp, tag, ps, parent, bound⟩ := stands u i [] eq
    rw [Option.bind_some] at parent
    unfold ReferencesSelect.room
    rw [eq, List.dropLast_concat, List.getLast?_concat, parent]
    exact decide_eq_true bound

/-- For the length only the admission of the frozen offset matters.
All other layout words need protection from edits. -/
def SavedSlotWords (σ : StateSetting) (before after : Store) (D : Place → Prop) (p : Place)
    (ty : σ.Ty) (a b : Owned) (r : Path) : Prop :=
  ∀ (u : Path) (el : σ.Ty) (c d : Owned) (z : Int) (k : Nat),
    TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d →
    (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r →
    ∀ word ∈ layoutPaths σ el c (.slot z), ∀ edit, D edit →
      edit.overlaps (p.below (u ++ word)) = true →
      σ.measurePath el c "len" = some word ∧
      lengthAdmits (ownedAt before (p.below (u ++ word))) z =
        lengthAdmits (ownedAt after (p.below (u ++ word))) z

section Words

variable {Z : Root → Prop} {D : Place → Prop} {p : Place} {a b c d : Owned} {u : Path}

theorem at_word (word : Path) (here : ownedAt before p = some a)
    (left : a.at? u = some c) : ownedAt before (p.below (u ++ word)) = c.at? word := by
  unfold Place.below
  rw [ownedAt_suffix, here, Option.bind_some, rel_at?_append, left, Option.bind_some]

theorem saved_word (word : Path) (kept : KeptBeside Z D before after)
    (root : Z p.root) (here : ownedAt before p = some a) (there : ownedAt after p = some b)
    (left : a.at? u = some c) (right : b.at? u = some d)
    (free : ∀ edit, D edit → edit.overlaps (p.below (u ++ word)) = false) :
    c.at? word = d.at? word := by
  rw [← at_word word here left, ← at_word word there right]
  unfold ownedAt
  rw [kept.apart (q := p.below (u ++ word)) root free]

private theorem saved_admission (word : Path) (kept : KeptBeside Z D before after)
    (root : Z p.root) (here : ownedAt before p = some a) (there : ownedAt after p = some b)
    (left : a.at? u = some c) (right : b.at? u = some d) {z : Int}
    (hit : ∀ edit, D edit → edit.overlaps (p.below (u ++ word)) = true →
      lengthAdmits (ownedAt before (p.below (u ++ word))) z =
        lengthAdmits (ownedAt after (p.below (u ++ word))) z) :
    lengthAdmits (c.at? word) z = lengthAdmits (d.at? word) z := by
  by_cases touched : ∃ edit, D edit ∧ edit.overlaps (p.below (u ++ word)) = true
  · obtain ⟨edit, hd, over⟩ := touched
    rw [← at_word word here left, ← at_word word there right]
    exact hit edit hd over
  · have same := saved_word word kept root here there left right fun edit hd =>
      Bool.eq_false_iff.mpr fun over => touched ⟨edit, hd, over⟩
    rw [same]

end Words

theorem saved_slots {Z : Root → Prop} {D : Place → Prop} {p : Place} {a b : Owned} {r : Path}
    (laws : StateLaws σ) (kept : KeptBeside Z D before after) (root : Z p.root)
    (here : ownedAt before p = some a) (there : ownedAt after p = some b)
    (heads : HeadsAbove a b r) (words : SavedSlotWords σ before after D p ty a b r) :
    SlotsAbove σ ty a b r := by
  intro u el c d z k leads left right element selected pre
  have strict : u ≠ r := by
    have le := pre.length_le
    simp only [RelSetting.slotPath, List.length_append, List.length_singleton] at le
    intro eq
    rw [eq] at le
    omega
  have same := heads u ((List.prefix_append _ _).trans pre) strict
  obtain ⟨d', at_, tag, count⟩ := headIn_some same left
  have eq := Option.some.inj (at_.symm.trans right)
  subst d'
  have wordHit := words u el c d z k leads left right element selected pre
  suffices fixed : σ.slot el c z = σ.slot el d z from fixed.symm.trans selected
  refine (laws.slot_admitted el c d z tag.symm count.symm ?_ ?_).2
  · intro word len
    have mem : word ∈ layoutPaths σ el c (.slot z) := by
      unfold layoutPaths
      dsimp only
      rw [len]
      exact List.mem_append_left _ List.mem_cons_self
    exact saved_admission word kept root here there left right (fun edit hd hit =>
      (wordHit word mem edit hd hit).2)
  · intro word mem other
    exact saved_word word kept root here there left right fun edit hd =>
      Bool.eq_false_iff.mpr fun hit => other (wordHit word mem edit hd hit).1

/-- Recover the route using only strict ancestors. The last step can
end at a vacant part. The slot premise concerns each actual offset,
even when the length of the containing window has changed. -/
theorem saved_walk_of_edits {Z : Root → Prop} {D : Place → Prop}
    (kept : KeptBeside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    (words : ∀ p el tp tail a b r, WalkStart σ idx ty h path p el tail →
      ownedAt before p = some a → ownedAt after p = some b →
      walkPath σ idx a el tail = some (r, tp) → dest = p.below r → tail ≠ [] →
      SavedSlotWords σ before after D p el a b r)
    (laws : StateLaws σ) (live : ReferentThere σ before ty h) :
    SavedWalk σ before after idx ty h path dest := by
  intro p el tp tail a r start here walk eq nonempty
  have ne := walk_ne_nil nonempty walk
  obtain ⟨b, there, heads⟩ := saved_ancestors kept root free here eq ne
  have slots := saved_slots laws kept (p := p) (by rw [eq] at root; exact root) here there heads
    (words p el tp tail a b r start here there walk eq nonempty)
  refine ⟨b, there, heads, slots, ?_⟩
  exact fun _ => .inr (first_walk_room laws live start here walk nonempty)

end Kernel.DescribeProof.Returns
