import Whitefoot.StateProof.CallWrites.Mixed
import Whitefoot.StateProof.Writes

/-!
# The paths of a root's version and the places of the store

A root's captured value takes each path of its version to a place of the
store (`placeOf`): below the root's own place, or below the element of a range
that the path's first step numbers. `Changed` is what a returned call says of
the store: a place apart from every written one is as it was, and the values
above a written place keep their shapes. `alike_after` gives from these that
the version with the written parts taken from the store after the call
(`Mixed`) and that store are alike at an observed part.
-/

namespace Kernel
namespace StateProof
namespace CallWrites

open Writes

variable {σ : StateSetting}

/-- The place a path of a root's version leads to. -/
def placeOf : Held → Path → Option Place
  | .ref p _, x => some ⟨p.root, p.path ++ x⟩
  | .range _ es _, i :: r => es[i]?.map fun p => ⟨p.root, p.path ++ r⟩
  | _, _ => none

theorem physical_placeOf (c : Held) (part : ObservedPart) : physicalObservation c part = placeOf c part.path := by
  unfold physicalObservation
  generalize part.path = x
  cases c <;> cases x <;> rfl

/-- A range's elements lie apart. -/
def Apart (c : Held) : Prop := ∀ b es ks, c = .range b es ks → placesApart es = true

theorem content_placeOf (s : Store) {c : Held} {x : Path} {z : Place} (h : placeOf c x = some z) :
    ((captureContents s c).bind fun w => w.at? x) = ownedAt s z := by
  cases c with
  | owned _ => cases h
  | ref p =>
    cases h
    exact (ownedAt_suffix s p x).symm
  | range b es =>
    cases x with
    | nil => cases h
    | cons i r =>
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 (show es[i]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some z from h)
      show (projectRange s es).at? (i :: r) = _
      rw [projectRange_at, he]
      rfl

/-- A path that leads to no place has the same shape in every store. -/
theorem shape_placeless (s t : Store) {c : Held} {x : Path} (h : placeOf c x = none) :
    shapeAt (captureContents s c) x = shapeAt (captureContents t c) x := by
  cases c with
  | owned _ => rfl
  | ref p => cases h
  | range b es =>
    cases x with
    | nil =>
      rw [shapeAt_nil, shapeAt_nil]
      show some (some (false, 0, (projectSlots s es).length)) = some (some (false, 0, (projectSlots t es).length))
      rw [projectSlots_length, projectSlots_length]
    | cons i r =>
      have hn : es[i]? = none := Option.map_eq_none_iff.1
        (show es[i]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = none from h)
      show ((projectRange s es).at? (i :: r)).map Owned.shape = ((projectRange t es).at? (i :: r)).map Owned.shape
      rw [projectRange_at, projectRange_at, hn]
      rfl

theorem placeOf_append {c : Held} {x : Path} {z : Place} (h : placeOf c x = some z) (r : Path) :
    placeOf c (x ++ r) = some ⟨z.root, z.path ++ r⟩ := by
  cases c with
  | owned _ => cases h
  | ref p =>
    cases h
    show some (⟨p.root, p.path ++ (x ++ r)⟩ : Place) = _
    rw [List.append_assoc]
  | range b es =>
    cases x with
    | nil => cases h
    | cons i t =>
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 (show es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some z from h)
      show es[i]?.map (fun p => (⟨p.root, p.path ++ (t ++ r)⟩ : Place)) = _
      rw [he, Option.map_some, List.append_assoc]

/-- A path above another leads above it. -/
theorem placeOf_mono {c : Held} {x y : Path} {z z' : Place} (hy : placeOf c y = some z') (hx : placeOf c x = some z)
    (h : y <+: x) : z'.covers z = true := by
  obtain ⟨r, rfl⟩ := h
  rw [placeOf_append hy r] at hx
  cases hx
  exact covers_append z' r

/-- A place that covers another comes from a path above the other's. -/
theorem placeOf_order {c : Held} (ha : Apart c) {x y : Path} {z z' : Place} (hy : placeOf c y = some z')
    (hx : placeOf c x = some z) (h : z'.covers z = true) : y <+: x := by
  cases c with
  | owned _ => cases hy
  | ref p =>
    cases hy
    cases hx
    exact (List.prefix_append_right_inj p.path).1 (covers_iff.1 h).2
  | range b es =>
    cases y with
    | nil => cases hy
    | cons i t =>
      cases x with
      | nil => cases hx
      | cons j r =>
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 (show es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some z' from hy)
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 (show es[j]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = some z from hx)
        have hij : i = j := by
          by_cases hij : i = j
          · exact hij
          · obtain ⟨g1, g2⟩ := covers_iff.1 h
            have h1 : e.covers ⟨e'.root, e'.path ++ r⟩ = true :=
              covers_iff.2 ⟨g1, (List.prefix_append e.path t).trans g2⟩
            have h2 := apart_of_covers (placesApart_get (ha b es _ rfl) he he' hij) h1
            unfold Place.overlaps at h2
            rw [covers_append e' r, Bool.true_or] at h2
            cases h2
        subst hij
        rw [he] at he'
        cases he'
        obtain ⟨u, hu⟩ := (List.prefix_append_right_inj e.path).1 (covers_iff.1 h).2
        exact ⟨u, by rw [List.cons_append, hu]⟩

/-! ## What a returned call says of the store -/

/-- The store `t` after a change of `s` at the places of `W`. -/
structure Changed (W : Place → Prop) (s t : Store) : Prop where
  frame : ∀ z, (∀ q, W q → q.overlaps z = false) → t.get? z = s.get? z
  above : ∀ q, W q → ancestorsKept s t q = true

theorem Changed.value {W : Place → Prop} {s t : Store} (C : Changed W s t) {z : Place}
    (h : ∀ q, W q → q.overlaps z = false) : ownedAt t z = ownedAt s z := by
  rw [ownedAt_eq, ownedAt_eq, C.frame z h]

/-- Above a written place both stores hold an aggregate of one variant and
one size. -/
theorem ancestors_agg {s t : Store} {q : Place} (h : ancestorsKept s t q = true) {z : Place}
    (hz : z.covers q = true) (hne : z ≠ q) : ∃ hp tg ps qs, ownedAt s z = some (.agg hp tg ps) ∧
      ownedAt t z = some (.agg hp tg qs) ∧ ps.length = qs.length := by
  obtain ⟨r, rfl⟩ := covers_split hz
  have hr : r ≠ [] := by
    intro he
    apply hne
    rw [he, List.append_nil]
  have hlt : z.path.length < (z.path ++ r).length := by
    rw [List.length_append]
    have := List.length_pos_iff.2 hr
    omega
  have h1 := List.all_eq_true.1 (show (List.range (z.path ++ r).length).all _ = true from h) z.path.length
    (List.mem_range.2 hlt)
  dsimp only at h1
  rw [List.take_left] at h1
  change (match s.get? z, t.get? z with
    | some (.owned (.agg h tag ps)), some (.owned (.agg k tag' qs)) => h == k && tag == tag' && ps.length == qs.length
    | _, _ => false) = true at h1
  rw [ownedAt_eq, ownedAt_eq]
  split at h1
  · next h2 h3 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨rfl, rfl⟩, h4⟩ := h1
    rw [h2, h3]
    exact ⟨_, _, _, _, rfl, rfl, h4⟩
  · cases h1

theorem ancestors_shape {s t : Store} {q : Place} (h : ancestorsKept s t q = true) {z : Place}
    (hz : z.covers q = true) (hne : z ≠ q) : (ownedAt t z).map Owned.shape = (ownedAt s z).map Owned.shape := by
  obtain ⟨hp, tg, ps, qs, h1, h2, h3⟩ := ancestors_agg h hz hne
  rw [h1, h2]
  simp only [Option.map_some, Owned.shape, h3]

/-- A place no written place covers keeps the shape of its value. -/
theorem Changed.shape {W : Place → Prop} {s t : Store} (C : Changed W s t) {z : Place}
    (h : ∀ q, W q → q.covers z = false) : (ownedAt t z).map Owned.shape = (ownedAt s z).map Owned.shape := by
  by_cases hq : ∃ q, W q ∧ z.covers q = true
  · obtain ⟨q, hw, hc⟩ := hq
    refine ancestors_shape (C.above q hw) hc fun he => ?_
    have := h q hw
    rw [← he, covers_self] at this
    cases this
  · rw [C.value fun q hw => ?_]
    unfold Place.overlaps
    rw [h q hw, Bool.false_or]
    cases hc : z.covers q with
    | false => rfl
    | true => exact absurd ⟨q, hw, hc⟩ hq

/-- A place no written place covers keeps whether it holds a value, and the
types whose range the value lies in. -/
theorem Changed.ranged {W : Place → Prop} {s t : Store} (C : Changed W s t) {z : Place}
    (h : ∀ q, W q → q.covers z = false) : (ownedAt t z).isSome = (ownedAt s z).isSome ∧
      ∀ ty : σ.Ty, (ownedAt t z).all (fun w => inTypeRange σ (.owned w) ty) =
        (ownedAt s z).all (fun w => inTypeRange σ (.owned w) ty) := by
  by_cases hq : ∃ q, W q ∧ z.covers q = true
  · obtain ⟨q, hw, hc⟩ := hq
    obtain ⟨hp, tg, ps, qs, h1, h2, _⟩ := ancestors_agg (C.above q hw) hc fun he => by
      have := h q hw
      rw [← he, covers_self] at this
      cases this
    rw [h1, h2]
    refine ⟨rfl, fun ty => ?_⟩
    show inTypeRange σ (.owned (.agg hp tg qs)) ty = inTypeRange σ (.owned (.agg hp tg ps)) ty
    exact inRange_tag ty (.inl ⟨tg, rfl, rfl⟩)
  · rw [C.value fun q hw => ?_]
    · exact ⟨rfl, fun _ => rfl⟩
    · unfold Place.overlaps
      rw [h q hw, Bool.false_or]
      cases hc : z.covers q with
      | false => rfl
      | true => exact absurd ⟨q, hw, hc⟩ hq

theorem Changed.shape_at {W : Place → Prop} {s t : Store} (C : Changed W s t) {c : Held} {x : Path}
    (h : ∀ z, placeOf c x = some z → ∀ q, W q → q.covers z = false) :
    shapeAt (captureContents t c) x = shapeAt (captureContents s c) x := by
  cases hx : placeOf c x with
  | none => exact shape_placeless t s hx
  | some z =>
    unfold Kernel.shapeAt
    rw [content_placeOf t hx, content_placeOf s hx]
    exact C.shape (h z hx)

/-- A part of a root's own content apart from every written place, not a length
an element is looked up by, is alike before and after the change. -/
theorem alike_kept {W : Place → Prop} {s t : Store} (C : Changed W s t) {c : Held} {part : ObservedPart} {z : Place}
    (hx : placeOf c part.path = some z) (hl : part.lookup = none) (h : ∀ q, W q → PartApart q z part) :
    Alike (captureContents s c) (captureContents t c) part := by
  refine ⟨fun y hy _ => (C.shape_at fun z' hz' q hq => ?_).symm, fun _ hp => ?_, fun _ _ h => ?_⟩
  · cases hc : q.covers z' with
    | false => rfl
    | true =>
      have h1 := partApart_covers (h q hq)
      obtain ⟨a1, a2⟩ := covers_iff.1 hc
      obtain ⟨b1, b2⟩ := covers_iff.1 (placeOf_mono hz' hx hy)
      rw [covers_iff.2 ⟨b1.trans a1, a2.trans b2⟩] at h1
      cases h1
  · rw [content_placeOf s hx, content_placeOf t hx]
    exact (C.value fun q hq => partApart_overlaps (h q hq) hp).symm
  · rw [hl] at h
    cases h

/-- What one root's version and the written places have to do with one
another: the paths of `Q` lead to the places written through the root, and
every other written place is one of `F`. -/
structure OwnPaths (W : Place → Prop) (Q : Path → Prop) (F : Place → Prop) (c : Held) : Prop where
  apart : Apart c
  own : ∀ q, Q q → ∃ z, placeOf c q = some z ∧ W z
  split : ∀ z, W z → (∃ q, Q q ∧ placeOf c q = some z) ∨ F z

/-- A path no written path is above, and that leads below no place written
through another root, keeps its shape. -/
theorem OwnPaths.shape {W : Place → Prop} {Q : Path → Prop} {F : Place → Prop} {c : Held} (R : OwnPaths W Q F c)
    {s t : Store} (C : Changed W s t) {x : Path} (hu : ∀ q, Q q → ¬ q <+: x)
    (hf : ∀ z, placeOf c x = some z → ∀ q, F q → q.covers z = false) :
    shapeAt (captureContents t c) x = shapeAt (captureContents s c) x := by
  refine C.shape_at fun z hz q hq => ?_
  rcases R.split q hq with ⟨y, hy, hyz⟩ | h
  · cases hc : q.covers z with
    | false => rfl
    | true => exact absurd (placeOf_order R.apart hyz hz hc) (hu y hy)
  · exact hf z hz q h

/-- Above a written path both stores hold one aggregate's shape. -/
theorem OwnPaths.above {W : Place → Prop} {Q : Path → Prop} {F : Place → Prop} {c : Held} (R : OwnPaths W Q F c)
    {s t : Store} (C : Changed W s t) {q y : Path} (hq : Q q) (hy : y <+: q) (hne : y ≠ q) :
    shapeAt (captureContents t c) y = shapeAt (captureContents s c) y := by
  obtain ⟨z, hz, hw⟩ := R.own q hq
  cases hx : placeOf c y with
  | none => exact shape_placeless t s hx
  | some z' =>
    unfold Kernel.shapeAt
    rw [content_placeOf t hx, content_placeOf s hx]
    refine ancestors_shape (C.above z hw) (placeOf_mono hx hz hy) fun he => hne ?_
    obtain ⟨r, rfl⟩ := hy
    rw [placeOf_append hx r, he] at hz
    have h1 := congrArg (fun p : Option Place => p.map fun p => p.path.length) hz
    simp only [Option.map_some, List.length_append, Option.some.injEq] at h1
    have : r = [] := List.length_eq_zero_iff.1 (by omega)
    rw [this, List.append_nil]

/-- The value at a path the version and the store before agreed on is the
store's after the call, where no other root's write overlaps its place. -/
theorem value_after {W : Place → Prop} {Q : Path → Prop} {F : Place → Prop} {c : Held} (R : OwnPaths W Q F c)
    {s t : Store} (C : Changed W s t) {w p m : Owned} (hp : captureContents t c = some p) (M : Mixed Q w p m)
    (T : ∀ q, Q q → Takes w p q) {x : Path} {z : Place} (hx : placeOf c x = some z)
    (hv : w.at? x = (captureContents s c).bind fun v => v.at? x) (hf : ∀ q, F q → q.overlaps z = false) :
    p.at? x = m.at? x := by
  refine content_ext fun r => ?_
  rw [← rel_at?_append, ← rel_at?_append]
  by_cases h1 : ∃ q, Q q ∧ q <+: x ++ r
  · obtain ⟨q, hq, h⟩ := h1
    exact Or.inl (M.under q _ hq h).symm
  have h1' : ∀ q, Q q → ¬ q <+: x ++ r := fun q hq h => h1 ⟨q, hq, h⟩
  have hs : ∀ v : Owned, Kernel.shapeAt (v.at? x) r = Kernel.shapeAt (some v) (x ++ r) := by
    intro v
    rw [shapeAt_some, rel_at?_append]
    rfl
  by_cases h2 : ∃ q, Q q ∧ x ++ r <+: q
  · obtain ⟨q, hq, h⟩ := h2
    obtain ⟨g1, g2⟩ := (T q hq).above _ h fun he => h1' q hq (he ▸ List.prefix_refl _)
    refine Or.inr ?_
    rw [hs, hs, M.above _ h1', ← g1]
    exact ⟨rfl, g2⟩
  · refine Or.inl ?_
    rw [M.beside _ fun q hq => ⟨h1' q hq, fun h => h2 ⟨q, hq, h⟩⟩]
    have hz := placeOf_append hx r
    have e1 : p.at? (x ++ r) = ownedAt t ⟨z.root, z.path ++ r⟩ := by
      have h := content_placeOf t hz
      rw [hp] at h
      exact h
    have e2 : w.at? (x ++ r) = ownedAt s ⟨z.root, z.path ++ r⟩ := by
      rw [← content_placeOf s hz, at_append, ← hv, rel_at?_append]
    rw [e1, e2]
    refine C.value fun q hq => ?_
    rcases R.split q hq with ⟨y, hy, hyz⟩ | h
    · unfold Place.overlaps
      rw [Bool.or_eq_false_iff]
      constructor
      · cases hc : q.covers ⟨z.root, z.path ++ r⟩ with
        | false => rfl
        | true => exact absurd (placeOf_order R.apart hyz hz hc) (h1' y hy)
      · cases hc : (⟨z.root, z.path ++ r⟩ : Place).covers q with
        | false => rfl
        | true => exact absurd ⟨y, hy, placeOf_order R.apart hz hyz hc⟩ h2
    · exact apart_of_covers (by rw [overlaps_comm]; exact hf q h) (covers_append z r)

/-- **The store after the call and the version are alike** at an observed
part that lies at or below a written place, or at which the version and the
store before the call were alike. Of a length an element is looked up by the
stores before and after the call are asked to be alike too, where the root's
own writes leave it. -/
theorem alike_after {W : Place → Prop} {Q : Path → Prop} {F : Place → Prop} {c : Held} (R : OwnPaths W Q F c)
    {s t : Store} (C : Changed W s t) {w p m : Owned} (hp : captureContents t c = some p) (M : Mixed Q w p m)
    (T : ∀ q, Q q → Takes w p q) {part : ObservedPart} {z : Place} (hx : placeOf c part.path = some z)
    (hf : part.lookup = none → ∀ q, F q → PartApart q z part)
    (hk : part.lookup.isSome = true →
      (∃ q, Q q ∧ q <+: part.path) ∨ Alike (captureContents s c) (some p) part)
    (hs : (∃ q, Q q ∧ q <+: part.path) ∨ Alike (some w) (captureContents s c) part) :
    Alike (some p) (some m) part := by
  by_cases h1 : ∃ q, Q q ∧ q <+: part.path
  · obtain ⟨q, hq, h⟩ := h1
    refine ⟨fun y hy _ => ?_, fun _ _ => (M.under q _ hq h).symm, fun z _ _ => ?_⟩
    case refine_2 => exact congrArg (fun x => lengthAdmits x z) (M.under q _ hq h).symm
    by_cases h2 : ∃ q', Q q' ∧ q' <+: y
    · obtain ⟨q', hq', h'⟩ := h2
      rw [shapeAt_some, shapeAt_some, M.under q' y hq' h']
    · have h2' : ∀ q', Q q' → ¬ q' <+: y := fun q' hq' h' => h2 ⟨q', hq', h'⟩
      have hyq : y <+: q := (List.prefix_or_prefix_of_prefix hy h).resolve_right (h2' q hq)
      rw [M.above y h2']
      exact ((T q hq).above y hyq fun he => h2' q hq (he ▸ List.prefix_refl _)).1.symm
  · have h1' : ∀ q, Q q → ¬ q <+: part.path := fun q hq h => h1 ⟨q, hq, h⟩
    obtain ⟨a1, a2, a3⟩ := hs.resolve_left h1
    cases hl : part.lookup with
    | some k =>
      obtain ⟨b1, _, b3⟩ := (hk (by rw [hl]; rfl)).resolve_left h1
      refine ⟨fun y hy hn => ?_, fun h => ?_, fun z' b h => ?_⟩
      · rw [M.above y fun q hq h => h1' q hq (h.trans hy), a1 y hy hn, b1 y hy hn]
      · rw [hl] at h
        cases h
      · refine ((a3 z' b h).trans (b3 z' b h)).symm.trans ?_
        show lengthAdmits (w.at? part.path) z' = lengthAdmits (m.at? part.path) z'
        by_cases h2 : ∃ q, Q q ∧ part.path <+: q
        · obtain ⟨q, hq, h⟩ := h2
          have h3 := ((T q hq).above _ h fun he => h1' q hq (he ▸ List.prefix_refl _)).2
          rw [admits_shape h3, admits_shape (by rw [M.above _ h1']; exact h3)]
        · rw [M.beside _ fun q hq => ⟨h1' q hq, fun h => h2 ⟨q, hq, h⟩⟩]
    | none =>
      have hf := hf hl
      refine ⟨fun y hy _ => ?_, fun _ hpre => ?_, fun _ _ h => ?_⟩
      case refine_3 =>
        rw [hl] at h
        cases h
      · have hu : ∀ q, Q q → ¬ q <+: y := fun q hq h => h1' q hq (h.trans hy)
        rw [M.above y hu, a1 y hy (not_marked hl), ← hp]
        refine R.shape C hu fun z' hz' q hq => ?_
        cases hc : q.covers z' with
        | false => rfl
        | true =>
          have h3 := partApart_covers (hf q hq)
          obtain ⟨b1, b2⟩ := covers_iff.1 hc
          obtain ⟨c1, c2⟩ := covers_iff.1 (placeOf_mono hz' hx hy)
          rw [covers_iff.2 ⟨c1.trans b1, b2.trans c2⟩] at h3
          cases h3
      · exact value_after R C hp M T hx (a2 hl hpre) fun q hq => partApart_overlaps (hf q hq) hpre

/-! ## The premise of a written path -/

theorem shapeAt_take {w s : Owned} {q : Path} (h : writesAlike w s q = true) :
    (∀ y : Path, y <+: q → y ≠ q → Kernel.shapeAt (some w) y = Kernel.shapeAt (some s) y ∧
      (Kernel.shapeAt (some w) y).join.isSome = true) ∧ (q ≠ [] → (w.setAt q none).isSome = true) := by
  unfold writesAlike at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun y hy hne => ?_, fun hq => ?_⟩
  · have hlt : y.length < q.length := by
      rcases Nat.lt_or_ge y.length q.length with h1 | h1
      · exact h1
      · exact absurd (hy.eq_of_length (Nat.le_antisymm hy.length_le h1)) hne
    have h1 : (Kernel.shapeAt (some w) (q.take y.length) == Kernel.shapeAt (some s) (q.take y.length) &&
        (Kernel.shapeAt (some w) (q.take y.length)).join.isSome) = true :=
      List.all_eq_true.1 h.1 y.length (List.mem_range.2 hlt)
    rw [← List.prefix_iff_eq_take.1 hy, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1
  · rcases Bool.or_eq_true_iff.1 h.2 with h1 | h1
    · exact absurd (List.isEmpty_iff.1 h1) hq
    · exact h1

/-- The parts of the store after the call can be taken where the version and
the store before it met the write alike. -/
theorem takes_of {W : Place → Prop} {Q : Path → Prop} {F : Place → Prop} {c : Held} (R : OwnPaths W Q F c)
    {s t : Store} (C : Changed W s t) {w v p : Owned} (hv : captureContents s c = some v)
    (hp : captureContents t c = some p) {q : Path} (hq : Q q) (h : writesAlike w v q = true) : Takes w p q := by
  obtain ⟨h1, h2⟩ := shapeAt_take h
  refine ⟨fun y hy hne => ⟨?_, (h1 y hy hne).2⟩, h2⟩
  rw [(h1 y hy hne).1, ← hv, ← hp]
  exact (R.above C hq hy hne).symm

end CallWrites
end StateProof
end Kernel
