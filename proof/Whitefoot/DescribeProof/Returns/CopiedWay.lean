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

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {placeTy : σ.Ty → Option T}

/-- Steps read the tags of the values they leave, and of no other. -/
theorem leads_same {tags : Path → Option Nat} {t el : σ.Ty} {path : Path} (way : TypeLeads σ tags t path el) :
    ∀ {tags' : Path → Option Nat}, (∀ x y, path = x ++ y → y ≠ [] → tags x = tags' x) →
      TypeLeads σ tags' t path el := by
  induction way with
  | nil _ ty => exact fun _ => .nil _ ty
  | @cons tags ty t q mid el step _ ih =>
    intro tags' same
    have ne : t ≠ [] := by
      cases step <;> simp [RelSetting.slotPath]
    have first := same [] (t ++ q) rfl fun eq => ne (List.append_eq_nil_iff.1 eq).1
    exact .cons t q mid el (by rw [← first]; exact step) (ih fun x y eq no =>
      same (t ++ x) y (by rw [eq, List.append_assoc]) no)

/-- Two values of a type that agree above `r` but for the lengths of windows, the second
of which holds a value at `r`. -/
structure CopiedWay (σ : StateSetting) (tc : TypeCells T) (placeTy : σ.Ty → Option T) (ty : σ.Ty) (a b : Owned)
    (r : Path) : Prop where
  law : LawfulCells tc
  within : StepsWithin σ tc placeTy
  layout : WindowSteps σ tc placeTy
  typed : ∃ t, placeTy ty = some t ∧ (∃ n, fitsF tc n t a [] = true) ∧ ∃ n, fitsF tc n t b [] = true
  heads : HeadsAbove a b r
  held : (b.at? r).isSome = true
  words : ∀ (u : Path) (el : σ.Ty) (v : T) (c d : Owned) (k i : Nat), TypeLeads σ (tagsIn a) ty u el →
    placeTy el = some v → (tc.elem v).isSome = true → a.at? u = some c → b.at? u = some d →
      (u ++ [Layout.slots, k]) <+: r → i ≠ Layout.slots → i ≠ Layout.len → c.at? [i] = d.at? [i]

variable {ty : σ.Ty} {a b : Owned} {r : Path}

/-- What such values have at a window above `r`. -/
theorem CopiedWay.edit (W : CopiedWay σ tc placeTy ty a b r) {u : Path} {el : σ.Ty} {c d : Owned} {k : Nat}
    (leads : TypeLeads σ (tagsIn a) ty u el) (left : a.at? u = some c) (right : b.at? u = some d)
    (element : (σ.element el).isSome = true) (slot : σ.toRelSetting.slotPath el k = [Layout.slots, k])
    (pre : (u ++ σ.toRelSetting.slotPath el k) <+: r) :
    ∃ v, placeTy el = some v ∧ LengthEdit tc v c d k ∧
      ∀ i, i ≠ Layout.slots → i ≠ Layout.len → c.at? [i] = d.at? [i] := by
  obtain ⟨t, known, ⟨_, before⟩, _, after⟩ := W.typed
  rw [slot] at pre
  have shorter : ∀ x y, u = x ++ y → x <+: r ∧ x ≠ r := by
    intro x y eq
    have over : x <+: u ++ [Layout.slots, k] := ⟨y ++ [Layout.slots, k], by rw [eq, List.append_assoc]⟩
    refine ⟨over.trans pre, fun same => ?_⟩
    have le := pre.length_le
    rw [← same, eq] at le
    simp only [List.length_append, List.length_cons, List.length_nil] at le
    omega
  have leads' : TypeLeads σ (tagsIn b) ty u el := leads_same leads fun x y eq _ => by
    have same := W.heads x (shorter x y eq).1 (shorter x y eq).2
    unfold tagsIn
    unfold _root_.Kernel.WaysKept.headIn at same
    cases hb : b.at? x <;> cases ha : a.at? x <;> rw [hb, ha] at same <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at same
    · rfl
    · exact same.1.symm
  obtain ⟨v, n, typed, fit⟩ := led_fits W.within W.law leads known before left
  obtain ⟨v', n', typed', fit'⟩ := led_fits W.within W.law leads' known after right
  obtain rfl : v = v' := Option.some.inj (typed.symm.trans typed')
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 element
  obtain ⟨v', _, plain, how⟩ := W.within el v none _ e typed (.slot k e he)
  have elem : (tc.elem v).isSome = true := by
    rw [slot] at how
    rcases how with ⟨_, eq, _⟩ | ⟨_, _, elem⟩
    · cases eq
    · rw [elem]
      rfl
  have same := fun i => W.words u el v c d k i leads typed elem left right pre
  have held : (d.at? [Layout.slots, k]).isSome = true := by
    obtain ⟨rest, eq⟩ := pre
    have held := W.held
    rw [← eq, rel_at?_append, rel_at?_append, right, Option.bind_some] at held
    cases at_ : d.at? [Layout.slots, k] with
    | none => rw [at_] at held; cases held
    | some => rfl
  exact ⟨v, typed, {
    law := W.law
    before := ⟨n, fit⟩
    after := ⟨n', fit'⟩
    elem
    open_ := plain
    plain := W.layout.plain el v typed element
    cap := same _ (by decide) (by decide)
    head := same _ (by decide) (by decide)
    bounds := same _ (by decide) (by decide)
    held }, same⟩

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
          (∀ q, ∀ word ∈ layoutPaths σ el c q, c.at? word = d.at? word) ∨
            ∃ v, placeTy el = some v ∧ LengthEdit tc v c d k ∧
              ∀ i, i ≠ Layout.slots → i ≠ Layout.len → c.at? [i] = d.at? [i]

omit [DecidableEq T] in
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
  · exact (laws.layout_stable el c d (.slot z) tag count (all _)).2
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
  have slot : σ.toRelSetting.slotPath el k = [Layout.slots, k] := by
    unfold RelSetting.slotPath
    show σ.slotsPath el ++ [k] = _
    rw [path]
    rfl
  rcases W.windows u el c d k leads left right element (.inr slot) pre with all | ⟨v, typed, E, same⟩
  · have layout : SameLayout σ el c d (.group idx sel) := laws.layout_stable el c d _ tag count (all _)
    obtain rfl := Option.some.inj (slots.symm.trans ((group_slots layout).trans later))
    exact named
  rcases kind with ⟨lo, hi, eq⟩ | ⟨w, eq⟩ | ⟨v', e, alike, slotsAlike, kind⟩
  · exact absurd eq (plain lo hi)
  · subst eq
    exact absurd mem (whole w)
  · obtain rfl : v = v' := Option.some.inj (typed.symm.trans (alike known))
    refine E.selected_kept laws slotsAlike tag count kind (fun word listed ne => ?_) slots later named
    obtain ⟨i, rest, one, apart, _⟩ := words c _ word listed
    have short := (laws.layout_flat el c _).1 _ listed
    have rest0 : rest = [] := List.eq_nil_of_length_eq_zero (by
      rw [one, List.length_cons] at short
      omega)
    subst rest0
    subst one
    exact same i apart fun eq => ne (by rw [eq])

end Kernel.DescribeProof.Returns
