import Whitefoot.CallProof.OutsideKept
import Whitefoot.DescribeProof.ClauseReads.Shape
import Whitefoot.DescribeProof.Returns.FirstTarget
import Whitefoot.DescribeProof.SavedPlaces.Paths
import Whitefoot.DescribeProof.WaysKept.Paths

/-!
# A saved walk beside edits to the caller's store
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes WaysKept

variable {σ : StateSetting} {before after : Store} {dest : Place} {idx : String → Option Int}
  {ty : σ.Ty} {h : Held} {path : SPath}

theorem saved_ancestors {Z : Root → Prop} {D : Place → Prop}
    (kept : CallProof.KeptOutside Z D before after) (root : Z dest.root)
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

/-- The layout words are protected from edits. For the length we
can instead show that both lengths admit the frozen offset. -/
def SavedSlotWords (σ : StateSetting) (D : Place → Prop) (p : Place)
    (ty : σ.Ty) (a b : Owned) (r : Path) : Prop :=
  ∀ (u : Path) (el : σ.Ty) (c d : Owned) (z : Int) (k : Nat),
    TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d →
    (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r →
    let free := fun word => ∀ edit, D edit → edit.overlaps (p.below (u ++ word)) = false
    (∀ word ∈ σ.layoutSupport el c (.slot z), free word) ∧
      ((∀ word, σ.measurePath el c "len" = some word → free word) ∨
        ∃ n m, σ.measure el "len" c = some n ∧ σ.measure el "len" d = some m ∧ z < n ∧ z < m)

theorem saved_slots {Z : Root → Prop} {D : Place → Prop} {p : Place} {a b : Owned} {r : Path}
    (laws : StateLaws σ) (kept : CallProof.KeptOutside Z D before after) (root : Z p.root)
    (here : ownedAt before p = some a) (there : ownedAt after p = some b)
    (heads : HeadsAbove a b r) (words : SavedSlotWords σ D p ty a b r) :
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
  have word_eq (word : Path)
      (free : ∀ edit, D edit → edit.overlaps (p.below (u ++ word)) = false) :
      c.at? word = d.at? word := by
    have stable : ownedAt before (p.below (u ++ word)) = ownedAt after (p.below (u ++ word)) := by
      unfold ownedAt
      rw [kept.apart (q := p.below (u ++ word)) root free]
    unfold Place.below at stable
    rwa [ownedAt_suffix, ownedAt_suffix, here, there, Option.bind_some, Option.bind_some,
      rel_at?_append, rel_at?_append, left, right, Option.bind_some, Option.bind_some] at stable
  obtain ⟨support, length⟩ := words u el c d z k leads left right element selected pre
  suffices fixed : σ.slot el c z = σ.slot el d z from fixed.symm.trans selected
  rcases length with fixed | ⟨n, m, old, new, low, high⟩
  · refine (laws.layout_stable el c d (.slot z) tag.symm count.symm ?_).2
    intro word mem
    apply word_eq
    rcases List.mem_append.mp mem with len | layout
    · exact fixed word (Option.mem_toList.mp len)
    · exact support word layout
  · exact laws.slot_within_both el c d z n m tag.symm count.symm
      (fun word mem => word_eq word (support word mem)) old new low high

/-- Recover the route using only strict ancestors. The last step can
end at a vacant part. The slot premise concerns each actual offset,
even when the length of the containing window has changed. -/
theorem saved_walk_of_edits {Z : Root → Prop} {D : Place → Prop}
    (kept : CallProof.KeptOutside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    (words : ∀ p el tp tail a b r, WalkStart σ idx ty h path p el tail →
      ownedAt before p = some a → ownedAt after p = some b →
      walkPath σ idx a el tail = some (r, tp) → dest = p.below r → tail ≠ [] →
      SavedSlotWords σ D p el a b r)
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
