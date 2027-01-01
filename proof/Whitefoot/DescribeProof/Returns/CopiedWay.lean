module

public import Whitefoot.DescribeProof.Returns.LengthKept
public import Whitefoot.DescribeProof.Returns.TerminalKept
public import Whitefoot.DescribeProof.WaysKept.ContainerTypes

/-!
# The way to a target whose value the call left in place

An in-place update that copies its first argument leaves the target's value where it is,
and the call may still push to or pop from a window above the target [OP-12]. Of the words
by which the target was found only such a length can then have changed. The target holds a
value after the call as it did before, so each length still admits the target's offset
(`WayStands.slots`), and each page or segment still selects its slot (`WayStands.groups`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes _root_.Kernel.WaysKept

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {placeTy : σ.Ty → Option T}

variable {ty : σ.Ty} {a b : Owned} {r : Path}

/-- Each window above `r` has the words in the second value that it has in the first, or
another length alone, and then the slot on the way to `r` still holds a value. -/
structure WayStands (σ : StateSetting) (tc : TypeCells T) (placeTy : σ.Ty → Option T) (ty : σ.Ty) (a b : Owned)
    (r : Path) : Prop where
  layout : WindowSteps σ tc placeTy
  heads : HeadsAbove a b r
  windows : ∀ (u : Path) (el : σ.Ty) (c d : Owned) (k : Nat), TypeLeads σ (tagsIn a) ty u el →
    a.at? u = some c → b.at? u = some d → (σ.element el).isSome = true →
      ((∃ z, σ.slot el c z = some k) ∨ σ.toRelSetting.slotPath el k = [Layout.slots, k]) →
        (u ++ σ.toRelSetting.slotPath el k) <+: r →
          (∀ i, i ≠ Layout.slots → c.at? [i] = d.at? [i]) ∨
            ∃ v, placeTy el = some v ∧ LengthEdit tc v c d k ∧
              ∀ i, i ≠ Layout.slots → i ≠ Layout.len → c.at? [i] = d.at? [i]

private theorem heads_at {u t : Path} {c d : Owned} (heads : HeadsAbove a b r) (left : a.at? u = some c)
    (right : b.at? u = some d) (ne : t ≠ []) (pre : (u ++ t) <+: r) : c.tag? = d.tag? ∧ c.partCount = d.partCount := by
  have strict : u ≠ r := by
    intro eq
    have le := pre.length_le
    have pos := List.length_pos_iff.2 ne
    rw [eq, List.length_append] at le
    omega
  obtain ⟨d', there, tag, count⟩ := headIn_some (heads u ((List.prefix_append _ _).trans pre) strict) left
  obtain rfl : d' = d := Option.some.inj (there.symm.trans right)
  exact ⟨tag.symm, count.symm⟩

theorem WayStands.slots (W : WayStands σ tc placeTy ty a b r) (laws : StateLaws σ) : SlotsAbove σ ty a b r := by
  intro u el c d z k leads left right element selected pre
  obtain ⟨tag, count⟩ := heads_at W.heads left right (by simp [RelSetting.slotPath]) pre
  suffices fixed : σ.slot el c z = σ.slot el d z from fixed.symm.trans selected
  rcases W.windows u el c d k leads left right element (.inl ⟨z, selected⟩) pre with all | ⟨v, typed, E, same⟩
  · refine (laws.layout_stable el c d (.slot z) tag count fun word listed => ?_).2
    rcases List.mem_append.1 listed with word' | support
    · rw [W.layout.len el c word (Option.mem_toList.1 word')]
      exact all _ (by decide)
    · rcases W.layout.support el c z word support with rfl | rfl
      · exact all _ (by decide)
      · exact all _ (by decide)
  refine (laws.slot_admitted el c d z tag count ?_ ?_).2
  · intro word is
    rw [W.layout.len el c word is]
    exact E.admits_kept W.layout typed selected
  · intro word mem other
    rcases List.mem_append.1 mem with word' | support
    · exact absurd (Option.mem_toList.1 word') other
    · rcases W.layout.support el c z word support with rfl | rfl
      · exact same _ (by decide) (by decide)
      · exact same _ (by decide) (by decide)

theorem WayStands.groups {idx : String → Option Int} {A : Prop} {o : ObservationPath}
    (W : WayStands σ tc placeTy ty a b r) (laws : StateLaws σ) (known : A)
    (whole : ∀ w, ObservationStep.group (.window w) ∉ o) :
    GroupsAbove σ (Grouped A tc placeTy idx) idx o ty a b r := by
  intro u el c d sel ks k leads left right mem group plain slots named pre ks' later
  obtain ⟨⟨element, path, words⟩, kind⟩ := group
  obtain ⟨tag, count⟩ := heads_at W.heads left right (by simp [RelSetting.slotPath]) pre
  have single : ∀ q, ∀ word ∈ layoutPaths σ el c q, ∃ i, word = [i] ∧ i ≠ Layout.slots := by
    intro q word listed
    obtain ⟨i, rest, one, apart, _⟩ := words c _ word listed
    have short := (laws.layout_flat el c _).1 _ listed
    have rest0 : rest = [] := List.eq_nil_of_length_eq_zero (by
      rw [one, List.length_cons] at short
      omega)
    exact ⟨i, by rw [one, rest0], apart⟩
  have slot : σ.toRelSetting.slotPath el k = [Layout.slots, k] := by
    unfold RelSetting.slotPath
    show σ.slotsPath el ++ [k] = _
    rw [path]
    rfl
  rcases W.windows u el c d k leads left right element (.inr slot) pre with all | ⟨v, typed, E, same⟩
  · have layout : SameLayout σ el c d (.group idx sel) := laws.layout_stable el c d _ tag count fun word listed => by
      obtain ⟨i, rfl, apart⟩ := single _ word listed
      exact all i apart
    obtain rfl := Option.some.inj (slots.symm.trans ((group_slots layout).trans later))
    exact named
  rcases kind with ⟨lo, hi, eq⟩ | ⟨w, eq⟩ | ⟨v', e, alike, slotsAlike, kind⟩
  · exact absurd eq (plain lo hi)
  · subst eq
    exact absurd mem (whole w)
  · obtain rfl : v = v' := Option.some.inj (typed.symm.trans (alike known))
    refine E.selected_kept laws slotsAlike tag count kind (fun word listed ne => ?_) slots later named
    obtain ⟨i, rfl, apart⟩ := single _ word listed
    exact same i apart fun eq => ne (by rw [eq])

end Kernel.DescribeProof.Returns
