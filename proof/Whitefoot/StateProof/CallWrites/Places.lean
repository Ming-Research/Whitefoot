module

public import Whitefoot.StateProof.CallWrites.Parents
public import Whitefoot.StateProof.Writes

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

@[expose] public section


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

theorem layout_placeless (s t : Store) {c : Held} {x : Path} (h : placeOf c x = none) :
    writeShapeAt (captureContents s c) x = writeShapeAt (captureContents t c) x := by
  cases c with
  | owned _ => rfl
  | ref p => cases h
  | range b es =>
    cases x with
    | nil =>
      rw [writeShapeAt_nil, writeShapeAt_nil]
      show some (some (WriteShape.agg false 0 (projectSlots s es).length)) =
        some (some (WriteShape.agg false 0 (projectSlots t es).length))
      rw [projectSlots_length, projectSlots_length]
    | cons i r =>
      have hn : es[i]? = none := Option.map_eq_none_iff.1
        (show es[i]?.map (fun p => (⟨p.root, p.path ++ r⟩ : Place)) = none from h)
      show ((projectRange s es).at? (i :: r)).map Owned.writeShape = ((projectRange t es).at? (i :: r)).map Owned.writeShape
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

/-- A physical ancestor may be outside the captured version, as when a
parameter refers to the payload of a map entry. A sparse parent keeps its
default. The frame separately protects entries away from the writes. -/
def SameParent (s t : Store) (z : Place) : Prop :=
  (∃ hp tg ps qs, ownedAt s z = some (.agg hp tg ps) ∧ ownedAt t z = some (.agg hp tg qs) ∧ ps.length = qs.length) ∨
  ∃ m n, ownedAt s z = some (.keyed m) ∧ ownedAt t z = some (.keyed n) ∧ n.numbers = m.numbers

def KeptAbove (W : Place → Prop) (s t : Store) : Prop :=
  ∀ q, W q → ∀ z : Place, z.covers q = true → z ≠ q → (∀ q', W q' → q'.covers z = false) → SameParent s t z

/-- The store `t` after a change of `s` at the places of `W`. -/
structure Changed (W : Place → Prop) (s t : Store) : Prop where
  frame : ∀ z, (∀ q, W q → q.overlaps z = false) → t.get? z = s.get? z
  above : KeptAbove W s t

theorem Changed.value {W : Place → Prop} {s t : Store} (C : Changed W s t) {z : Place}
    (h : ∀ q, W q → q.overlaps z = false) : ownedAt t z = ownedAt s z := by
  rw [ownedAt_eq, ownedAt_eq, C.frame z h]

/-- What `ancestorsKept` says of the places written through one root. -/
theorem ancestors_agg {written : List (String × Place)} {s t : Store} {x : String} {q : Place}
    (h : ancestorsKept written s t (x, q) = true) {z : Place} (hz : z.covers q = true) (hne : z ≠ q)
    (hno : ∀ y, (x, y) ∈ written → y.covers z = false) : SameParent s t z := by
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
  change ((written.any fun y => y.1 == x && y.2.covers z) || match s.get? z, t.get? z with
    | some (.owned (.agg h tag ps)), some (.owned (.agg k tag' qs)) => h == k && tag == tag' && ps.length == qs.length
    | some (.owned (.keyed m)), some (.owned (.keyed n)) => decide (n.numbers = m.numbers)
    | _, _ => false) = true at h1
  have hnone : (written.any fun y => y.1 == x && y.2.covers z) = false := by
    rw [List.any_eq_false]
    rintro ⟨x', y⟩ hm hb
    dsimp only at hb
    rw [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨rfl, hb⟩ := hb
    rw [hno y hm] at hb
    cases hb
  rw [hnone, Bool.false_or] at h1
  unfold SameParent
  simp only [ownedAt_eq]
  split at h1
  · next h2 h3 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨rfl, rfl⟩, h4⟩ := h1
    rw [h2, h3]
    exact Or.inl ⟨_, _, _, _, rfl, rfl, h4⟩
  · next h2 h3 =>
    rw [h2, h3]
    exact Or.inr ⟨_, _, rfl, rfl, of_decide_eq_true h1⟩
  · cases h1

theorem KeptAbove.shape {W : Place → Prop} {s t : Store} (K : KeptAbove W s t) {q z : Place} (hq : W q)
    (hz : z.covers q = true) (hne : z ≠ q) (hno : ∀ q', W q' → q'.covers z = false) :
    (ownedAt t z).map Owned.shape = (ownedAt s z).map Owned.shape := by
  rcases K q hq z hz hne hno with ⟨hp, tg, ps, qs, h1, h2, h3⟩ | ⟨m, n, h1, h2, _⟩
  · rw [h1, h2]
    simp only [Option.map_some, Owned.shape, h3]
  · simp only [h1, h2, Option.map_some, Owned.shape]

theorem KeptAbove.layout {W : Place → Prop} {s t : Store} (K : KeptAbove W s t) {q z : Place} (hq : W q)
    (hz : z.covers q = true) (hne : z ≠ q) (hno : ∀ q', W q' → q'.covers z = false) :
    (ownedAt t z).map Owned.writeShape = (ownedAt s z).map Owned.writeShape := by
  rcases K q hq z hz hne hno with ⟨hp, tg, ps, qs, h1, h2, h3⟩ | ⟨m, n, h1, h2, same⟩
  · rw [h1, h2]
    simp only [Option.map_some, Owned.writeShape, h3]
  · simp only [h1, h2, Option.map_some, Owned.writeShape, same]

/-- A place no written place covers keeps the shape of its value. -/
theorem Changed.shape {W : Place → Prop} {s t : Store} (C : Changed W s t) {z : Place}
    (h : ∀ q, W q → q.covers z = false) : (ownedAt t z).map Owned.shape = (ownedAt s z).map Owned.shape := by
  by_cases hq : ∃ q, W q ∧ z.covers q = true
  · obtain ⟨q, hw, hc⟩ := hq
    refine C.above.shape hw hc (fun he => ?_) h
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
    have parent := C.above q hw z hc (fun he => by
      have := h q hw
      rw [← he, covers_self] at this
      cases this) h
    rcases parent with ⟨hp, tg, ps, qs, h1, h2, _⟩ | ⟨m, n, h1, h2, _⟩
    · rw [h1, h2]
      refine ⟨rfl, fun ty => ?_⟩
      show inTypeRange σ (.owned (.agg hp tg qs)) ty = inTypeRange σ (.owned (.agg hp tg ps)) ty
      exact inRange_tag ty (.inl ⟨tg, rfl, rfl⟩)
    · rw [h1, h2]
      refine ⟨rfl, fun ty => ?_⟩
      show inTypeRange σ (.owned (.keyed n)) ty = inTypeRange σ (.owned (.keyed m)) ty
      exact inRange_tag ty (.inr ⟨n, m, rfl, rfl⟩)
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

/-- Above a written path, where no written path is, both stores hold one
aggregate's shape. `own` are the places written through the root. -/
theorem shape_above {Q : Path → Prop} {own : Place → Prop} {c : Held} (ha : Apart c)
    (ho : ∀ q, Q q → ∃ z, placeOf c q = some z ∧ own z) (ho' : ∀ z, own z → ∃ q, Q q ∧ placeOf c q = some z)
    {s t : Store} (K : KeptAbove own s t) {q y : Path} (hq : Q q) (hy : y <+: q) (hne : y ≠ q)
    (hno : ∀ q', Q q' → ¬ q' <+: y) :
    writeShapeAt (captureContents t c) y = writeShapeAt (captureContents s c) y := by
  obtain ⟨z, hz, hw⟩ := ho q hq
  cases hx : placeOf c y with
  | none => exact layout_placeless t s hx
  | some z' =>
    unfold Kernel.writeShapeAt
    rw [content_placeOf t hx, content_placeOf s hx]
    refine K.layout hw (placeOf_mono hx hz hy) (fun he => hne ?_) fun z2 h2 => ?_
    · obtain ⟨r, rfl⟩ := hy
      rw [placeOf_append hx r, he] at hz
      have h1 := congrArg (fun p : Option Place => p.map fun p => p.path.length) hz
      simp only [Option.map_some, List.length_append, Option.some.injEq] at h1
      have : r = [] := List.length_eq_zero_iff.1 (by omega)
      rw [this, List.append_nil]
    · obtain ⟨q2, hq2, hz2⟩ := ho' z2 h2
      cases hc : z2.covers z' with
      | false => rfl
      | true => exact absurd (placeOf_order ha hz2 hx hc) (hno q2 hq2)

/-- The value at a path the version and the store before agreed on is the
store's after the call, where no other root's write overlaps its place. -/
theorem value_after {W : Place → Prop} {Q : Path → Prop} {F : Place → Prop} {c : Held} (R : OwnPaths W Q F c)
    {s t : Store} (C : Changed W s t) {w p m : Owned} (hp : captureContents t c = some p) (M : Mixed Q w p m)
    (T : ∀ q, Q q → Due Q w p q) {x : Path} {z : Place} (hx : placeOf c x = some z)
    (hv : w.at? x = (captureContents s c).bind fun v => v.at? x) (hf : ∀ q, F q → q.overlaps z = false) :
    p.at? x = m.at? x := by
  refine write_content_ext fun r => ?_
  rw [← rel_at?_append, ← rel_at?_append]
  by_cases h1 : ∃ q, Q q ∧ q <+: x ++ r
  · obtain ⟨q, hq, h⟩ := h1
    obtain ⟨q', hq', h', T'⟩ := taken_at T hq
    exact Or.inl (M.under q' _ hq' T' (h'.trans h)).symm
  have h1' : ∀ q, Q q → ¬ q <+: x ++ r := fun q hq h => h1 ⟨q, hq, h⟩
  have hs : ∀ v : Owned, Kernel.writeShapeAt (v.at? x) r = Kernel.writeShapeAt (some v) (x ++ r) := by
    intro v
    rw [writeShapeAt_some, rel_at?_append]
    rfl
  by_cases h2 : ∃ q, Q q ∧ x ++ r <+: q
  · obtain ⟨q, hq, h⟩ := h2
    obtain ⟨g1, g2⟩ := shape_over T hq h h1'
    refine Or.inr ?_
    rw [hs, hs, M.parents _ h1', ← g1]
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
    (T : ∀ q, Q q → Due Q w p q) {part : ObservedPart} {z : Place} (hx : placeOf c part.path = some z)
    (hf : part.lookup = none → ∀ q, F q → PartApart q z part)
    (hk : part.lookup.isSome = true →
      (∃ q, Q q ∧ q <+: part.path) ∨ Alike (captureContents s c) (some p) part)
    (hs : (∃ q, Q q ∧ q <+: part.path) ∨ Alike (some w) (captureContents s c) part) :
    Alike (some p) (some m) part := by
  by_cases h1 : ∃ q, Q q ∧ q <+: part.path
  · obtain ⟨q1, hq1, h1⟩ := h1
    obtain ⟨q, hq, h', Tq⟩ := taken_at T hq1
    have h := h'.trans h1
    refine ⟨fun y hy _ => ?_, fun _ _ => (M.under q _ hq Tq h).symm, fun z _ _ => ?_⟩
    case refine_2 => exact congrArg (fun x => lengthAdmits x z) (M.under q _ hq Tq h).symm
    by_cases h2 : ∃ q', Q q' ∧ q' <+: y
    · obtain ⟨q2, hq2, h2⟩ := h2
      obtain ⟨q', hq', h', T'⟩ := taken_at T hq2
      rw [shapeAt_some, shapeAt_some, M.under q' y hq' T' (h'.trans h2)]
    · have h2' : ∀ q', Q q' → ¬ q' <+: y := fun q' hq' h' => h2 ⟨q', hq', h'⟩
      have hyq : y <+: q := (List.prefix_or_prefix_of_prefix hy h).resolve_right (h2' q hq)
      rw [M.above y h2']
      exact shapeAt_of_parents (shape_over T hq hyq h2').1.symm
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
          have h3 := (shape_over T hq h h1').2
          rw [admits_parent h3, admits_parent (by rw [M.parents _ h1']; exact h3)]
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

/-- The parts of the store after the call can be taken where the version and
the store before it met the write alike, and no other written path is
above. -/
theorem due_of {Q : Path → Prop} {own : Place → Prop} {c : Held} (ha : Apart c)
    (ho : ∀ q, Q q → ∃ z, placeOf c q = some z ∧ own z) (ho' : ∀ z, own z → ∃ q, Q q ∧ placeOf c q = some z)
    {s t : Store} (K : KeptAbove own s t) {w v p : Owned} (hv : captureContents s c = some v)
    (hp : captureContents t c = some p) {q : Path} (hq : Q q) (h : writesAlike w v q = true) : Due Q w p q := by
  intro hout
  have T := takes_of_alike h
  refine ⟨fun y hy hne => ⟨?_, (T.above y hy hne).2⟩, T.part⟩
  rw [(T.above y hy hne).1, ← hv, ← hp]
  refine (shape_above ha ho ho' K hq hy hne fun q' hq' h' => hne (prefix_antisymm hy ?_)).symm
  rw [← hout q' hq' (h'.trans hy)]
  exact h'

end CallWrites
end StateProof
end Kernel
