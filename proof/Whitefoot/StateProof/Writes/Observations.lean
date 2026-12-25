import Whitefoot.StateProof.Selections
import Whitefoot.StateProof.Edges

/-!
# A write below an observed part keeps two contents' observations equal (piece 2b)

A formal's version agrees with the store at the observations of the formal's
rows alone. A write through the formal lies at or below a part a declared
write row reaches, so both contents hold the same value there before it, and
both take the same new value at the same path. This file proves that every
observation of the two contents is then equal after the write where it was
equal before (`observe_set`, `observe_range_set`).

The part's path is followed by the row's typed steps (`Reach`). At each value
on the way, `StateLaws.layout_apart` says that another step of an observation
reaches the same part or one apart from it, and that no layout word lies at,
above or below the part, so every lookup there answers as before. A row's
selector may name a slot no subscript selects. Two slots are the same or
apart by their paths, and `StateLaws.slots_apart` keeps the layout words out
of the slot.
-/

namespace Kernel
namespace StateProof
namespace Writes

variable {σ : StateSetting}

/-! ## The paths of an observation -/

/-- The part one step of an observation reaches in a value: that of a single
step, or that of a slot a row's selector names. -/
inductive PartAt (σ : StateSetting) (a : Owned) (ty : σ.Ty) : Path → σ.Ty → Prop
  | step {s : ObservationStep} {t : Path} {el : σ.Ty} :
      ObservationStep.part σ a ty s = some (t, el) → PartAt σ a ty t el
  | slot {sel : SRowSelection} {idx : String → Option Int} {ks : List Nat} {k : Nat} {el : σ.Ty} :
      σ.element ty = some el → σ.rowSlots ty a sel idx = some ks → k ∈ ks →
        PartAt σ a ty (σ.toRelSetting.slotPath ty k) el

/-- The path of a part, followed by the steps of an observation. -/
inductive Reach (σ : StateSetting) : Option Owned → σ.Ty → Path → Prop
  | here (w : Option Owned) (ty : σ.Ty) : Reach σ w ty []
  | step {a : Owned} {ty el : σ.Ty} {t r : Path} :
      PartAt σ a ty t el → Reach σ (a.at? t) el r → Reach σ (some a) ty (t ++ r)

theorem at_nil (w : Owned) : w.at? [] = some w := by simp [Owned.at?]

theorem bind_at_nil (w : Option Owned) : (w.bind fun x => x.at? []) = w := by
  cases w with
  | none => rfl
  | some w => exact at_nil w

theorem slotPath_ne_nil (ty : σ.Ty) (k : Nat) : σ.toRelSetting.slotPath ty k ≠ [] := by
  unfold RelSetting.slotPath
  simp

theorem part_ne_nil {a : Owned} {ty el : σ.Ty} {s : ObservationStep} {t : Path}
    (h : ObservationStep.part σ a ty s = some (t, el)) : t ≠ [] := by
  cases s with
  | field f =>
    obtain ⟨e, _, he⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases he
    exact List.cons_ne_nil _ _
  | payload vn f =>
    simp only [ObservationStep.part] at h
    split at h
    · split at h
      · cases h
        exact List.cons_ne_nil _ _
      · cases h
    · cases h
  | index z =>
    simp only [ObservationStep.part] at h
    split at h
    · cases h
      exact slotPath_ne_nil _ _
    · cases h
  | _ => simp [ObservationStep.part] at h

theorem partAt_ne_nil {a : Owned} {ty el : σ.Ty} {t : Path} (h : PartAt σ a ty t el) : t ≠ [] := by
  cases h with
  | step h => exact part_ne_nil h
  | slot _ _ _ => exact slotPath_ne_nil _ _

theorem pathsApart_iff {p q : Path} : pathsApart p q = true ↔ ¬ p <+: q ∧ ¬ q <+: p := by
  simp [pathsApart, ← List.isPrefixOf_iff_prefix]

theorem slotPath_apart (ty : σ.Ty) {k k' : Nat} (h : k ≠ k') :
    pathsApart (σ.toRelSetting.slotPath ty k) (σ.toRelSetting.slotPath ty k') = true := by
  have hne : ∀ {i j : Nat}, i ≠ j → ¬ σ.toRelSetting.slotPath ty i <+: σ.toRelSetting.slotPath ty j := by
    intro i j hij hp
    unfold RelSetting.slotPath at hp
    obtain ⟨r, hr⟩ := (List.prefix_append_right_inj _).1 hp
    exact hij (List.cons.inj hr).1
  exact pathsApart_iff.2 ⟨hne h, hne fun he => h he.symm⟩

/-- What a layout says of one step's part. -/
theorem step_apart (laws : StateLaws σ) {a : Owned} {ty el : σ.Ty} {s : ObservationStep} {t : Path}
    (h : ObservationStep.part σ a ty s = some (t, el)) :
    (∀ s' t' el', ObservationStep.part σ a ty s' = some (t', el') → (t = t' ∧ el = el') ∨ pathsApart t t' = true) ∧
      (∀ q, ∀ p ∈ layoutPaths σ ty a q, pathsApart t p = true) ∧
      ((σ.element ty).isSome = true → ∃ z, s = .index z) := by
  have hall : ∀ s' q, (ObservationStep.part σ a ty s').all (fun e => (t == e.1 && σ.sameTy el e.2) || pathsApart t e.1) = true ∧
      (layoutPaths σ ty a q).all (pathsApart t) = true ∧
      ((σ.element ty).isNone || match (generalizing := false) s with
        | .index _ => true
        | _ => false) = true := by
    intro s' q
    have h1 := laws.layout_apart a ty s s' q
    unfold layoutApart at h1
    rw [h] at h1
    simp only [Bool.and_eq_true] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  refine ⟨fun s' t' el' hs => ?_, fun q p hp => ?_, fun he => ?_⟩
  · have h1 := (hall s' (.slot 0)).1
    rw [hs] at h1
    rcases Bool.or_eq_true_iff.1 (show ((t == t' && σ.sameTy el el') || pathsApart t t') = true from h1) with h2 | h2
    · obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h2
      exact Or.inl ⟨beq_iff_eq.1 h3, laws.same_ty _ _ h4⟩
    · exact Or.inr h2
  · exact List.all_eq_true.1 (hall s q).2.1 p hp
  · have h1 := (hall s (.slot 0)).2.2
    cases hel : σ.element ty with
    | none => rw [hel] at he; cases he
    | some _ =>
      rw [hel] at h1
      cases s with
      | index z => exact ⟨z, rfl⟩
      | _ => simp at h1

/-- What a layout says of a part: a step reaches it or a part apart from it,
no word of the layout lies at, above or below it, and in a type with elements
it is a slot. -/
theorem part_apart (laws : StateLaws σ) {a : Owned} {ty el : σ.Ty} {t : Path} (h : PartAt σ a ty t el) :
    (∀ s' t' el', ObservationStep.part σ a ty s' = some (t', el') → (t = t' ∧ el = el') ∨ pathsApart t t' = true) ∧
      (∀ q, ∀ p ∈ layoutPaths σ ty a q, pathsApart t p = true) ∧
      ((σ.element ty).isSome = true → ∃ k, t = σ.toRelSetting.slotPath ty k ∧ σ.element ty = some el) := by
  have hindex : ∀ {z : Int} {t' : Path} {el' : σ.Ty}, ObservationStep.part σ a ty (.index z) = some (t', el') →
      ∃ k, t' = σ.toRelSetting.slotPath ty k ∧ σ.element ty = some el' := by
    intro z t' el' hs
    simp only [ObservationStep.part] at hs
    split at hs
    · next he _ =>
      cases hs
      exact ⟨_, rfl, he⟩
    · cases hs
  cases h with
  | step h =>
    obtain ⟨h1, h2, h3⟩ := step_apart laws h
    refine ⟨h1, h2, fun he => ?_⟩
    obtain ⟨z, rfl⟩ := h3 he
    exact hindex h
  | @slot sel idx ks k _ he hs hk =>
    refine ⟨fun s' t' el' hp => ?_, fun q p hp => ?_, fun _ => ⟨k, rfl, he⟩⟩
    · obtain ⟨z, rfl⟩ := (step_apart laws hp).2.2 (by rw [he]; rfl)
      obtain ⟨k', rfl, he'⟩ := hindex hp
      by_cases hkk : k = k'
      · subst hkk
        exact Or.inl ⟨rfl, Option.some.inj (he.symm.trans he')⟩
      · exact Or.inr (slotPath_apart ty hkk)
    · have h1 := laws.slots_apart a ty sel idx q
      unfold slotsApart at h1
      rw [hs] at h1
      exact List.all_eq_true.1 (List.all_eq_true.1 (show ks.all _ = true from h1) k hk) p hp

/-! ## The new content of a written part -/

/-- `w'` is `w` with `y` at the path `q`. -/
def Put (q : Path) (y w w' : Option Owned) : Prop :=
  (q = [] ∧ w' = y) ∨ ∃ a b, w = some a ∧ w' = some b ∧ q ≠ [] ∧ a.setAt q y = some b

theorem put_child {t q : Path} {y : Option Owned} {a b : Owned} (ht : t ≠ []) (h : a.setAt (t ++ q) y = some b) :
    Put q y (a.at? t) (b.at? t) := by
  cases q with
  | nil =>
    rw [List.append_nil] at h
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ht
    exact Or.inl ⟨rfl, (Owned.setAt_reads rest i a b y h).1⟩
  | cons i rest =>
    obtain ⟨c, d, h1, h2, h3⟩ := setAt_above t i rest a b y h
    exact Or.inr ⟨c, d, h1, h2, List.cons_ne_nil _ _, h3⟩

/-- What a write at or below the part `t` of a value keeps of the value. -/
structure Keeps (σ : StateSetting) (ty : σ.Ty) (t : Path) (a a' : Owned) : Prop where
  other : ∀ p, pathsApart t p = true → a'.at? p = a.at? p
  tag : a'.tag? = a.tag?
  layout : ∀ q, (∀ p ∈ layoutPaths σ ty a q, pathsApart t p = true) → SameLayout σ ty a a' q

theorem keeps_of_setAt (laws : StateLaws σ) (ty : σ.Ty) {t q : Path} {y : Option Owned} {a b : Owned}
    (ht : t ≠ []) (h : a.setAt (t ++ q) y = some b) : Keeps σ ty t a b := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ht
  rw [List.cons_append] at h
  have hap : ∀ p, pathsApart (i :: rest) p = true → ¬ (i :: (rest ++ q)) <+: p ∧ ¬ p <+: (i :: (rest ++ q)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := pathsApart_iff.1 hp
    have hpre : (i :: rest) <+: (i :: (rest ++ q)) := ⟨q, by simp⟩
    refine ⟨fun h3 => h1 (hpre.trans h3), fun h3 => ?_⟩
    rcases List.prefix_or_prefix_of_prefix hpre h3 with h4 | h4
    · exact h1 h4
    · exact h2 h4
  exact ⟨fun p hp => (Owned.setAt_reads (rest ++ q) i a b y h).2 p (hap p hp).1 (hap p hp).2,
    (setAt_shape h).1.symm, fun query hq => layout_setAt laws ty query h fun p hp => hap p (hq p hp)⟩

/-! ## Joined lists of observations

An observation of every element, or of a group, joins one list for each
offset. Each list holds the layout words of its lookup, a mark with the slot
found, and what is observed below the slot. The mark gives where the last
part starts and its paths where it ends, so equal joined lists are equal list
by list, whatever the offsets. -/

theorem under_split (P : Path) : ∀ (U U' R R' : List ObservedPart),
    (∀ x ∈ U, P <+: x.path) → (∀ x ∈ U', P <+: x.path) →
    (∀ x rest, R = x :: rest → ¬ P <+: x.path) → (∀ x rest, R' = x :: rest → ¬ P <+: x.path) →
    U ++ R = U' ++ R' → U = U'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], y :: U', R, _, _, hU', hR, _, h => by
    exact absurd (hU' y List.mem_cons_self) (hR y (U' ++ _) (by simpa using h))
  | x :: U, [], _, R', hU, _, _, hR', h => by
    exact absurd (hU x List.mem_cons_self) (hR' x (U ++ _) (by simpa using h.symm))
  | x :: U, y :: U', R, R', hU, hU', hR, hR', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, under_split P U U' R R' (fun z hz => hU z (List.mem_cons_of_mem _ hz))
      (fun z hz => hU' z (List.mem_cons_of_mem _ hz)) hR hR' h.2]

/-- The form of the lists one lookup gives, for each offset. -/
structure Blocks (vp : Path) (slotP : Nat → Path) (F D : Nat → List ObservedPart) (m : Nat → ObservedPart)
    (U : Nat → List ObservedPart) (k : Nat → Option Nat) : Prop where
  eq : ∀ i, F i = D i ++ m i :: U i
  words : ∀ i, ∀ x ∈ D i, x.descriptor = true
  mark : ∀ i, (m i).descriptor = false
  number : ∀ i, (m i).number = (k i).map Int.ofNat
  stop : ∀ i, k i = none → U i = []
  under : ∀ i n, k i = some n → ∀ x ∈ U i, (vp ++ slotP n) <+: x.path
  head : ∀ i n, k i = some n → ∀ j, ∀ x ∈ D j ++ [m j], ¬ (vp ++ slotP n) <+: x.path

theorem Blocks.starts {vp : Path} {slotP : Nat → Path} {F D : Nat → List ObservedPart} {m : Nat → ObservedPart}
    {U : Nat → List ObservedPart} {k : Nat → Option Nat} (B : Blocks vp slotP F D m U k) {i n : Nat}
    (hk : k i = some n) (l : List Nat) : ∀ x rest, l.flatMap F = x :: rest → ¬ (vp ++ slotP n) <+: x.path := by
  intro x rest h
  cases l with
  | nil => cases h
  | cons j l =>
    rw [List.flatMap_cons, B.eq j] at h
    refine B.head i n hk j x ?_
    cases hd : D j with
    | nil =>
      rw [hd] at h
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1]
      simp
    | cons y D' =>
      rw [hd] at h
      simp only [List.cons_append, List.cons.injEq] at h
      rw [h.1]
      simp

theorem flat_transfer {vp : Path} {slotP : Nat → Path} {F D : Nat → List ObservedPart} {m : Nat → ObservedPart}
    {U : Nat → List ObservedPart} {k : Nat → Option Nat} {G D' : Nat → List ObservedPart} {m' : Nat → ObservedPart}
    {U' : Nat → List ObservedPart} {k' : Nat → Option Nat} (B : Blocks vp slotP F D m U k)
    (B' : Blocks vp slotP G D' m' U' k') {F' G' : Nat → List ObservedPart} (hs : ∀ i j, F i = G j → F' i = G' j) :
    ∀ l l' : List Nat, l.flatMap F = l'.flatMap G → l.flatMap F' = l'.flatMap G'
  | [], [], _ => rfl
  | [], j :: l', h => by
    rw [List.flatMap_cons, B'.eq j] at h
    simp at h
  | i :: l, [], h => by
    rw [List.flatMap_cons, B.eq i] at h
    simp at h
  | i :: l, j :: l', h => by
    have heq : F i = G j := by
      rw [List.flatMap_cons, List.flatMap_cons, B.eq i, B'.eq j, List.append_assoc, List.append_assoc,
        List.cons_append, List.cons_append] at h
      obtain ⟨hm, hr⟩ := words_split (D i) (D' j) (B.words i) (B'.words j) (B.mark i) (B'.mark j) h
      rw [hm, hr] at h
      have hD : D i = D' j := List.append_cancel_right h
      have hk : (k i).map Int.ofNat = (k' j).map Int.ofNat := by
        rw [← B.number i, ← B'.number j, hm]
      have hU : U i = U' j := by
        cases hki : k i with
        | none =>
          cases hkj : k' j with
          | none => rw [B.stop i hki, B'.stop j hkj]
          | some _ => rw [hki, hkj] at hk; cases hk
        | some n =>
          cases hkj : k' j with
          | none => rw [hki, hkj] at hk; cases hk
          | some n' =>
            rw [hki, hkj] at hk
            simp only [Option.map_some, Option.some.injEq] at hk
            have hn : n = n' := Int.ofNat.inj hk
            subst hn
            exact under_split (vp ++ slotP n) _ _ _ _ (B.under i n hki) (B'.under j n hkj) (B.starts hki l)
              (B'.starts hkj l') hr
      rw [B.eq i, B'.eq j, hD, hm, hU]
    have ht : l.flatMap F = l'.flatMap G := by
      rw [List.flatMap_cons, List.flatMap_cons, heq] at h
      exact List.append_cancel_left h
    rw [List.flatMap_cons, List.flatMap_cons, hs i j heq, flat_transfer B B' hs l l' ht]

/-! ## The observation of one step, for the steps `Selections.lean` leaves out -/

theorem layoutWords_list (base : Path) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) :
    layoutWords σ false base ty (some a) q = (layoutPaths σ ty a q).map fun p =>
      { path := base ++ p, value := a.at? p, support := true, descriptor := true } := rfl

theorem layoutWords_marks (base : Path) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) :
    ∀ x ∈ layoutWords σ false base ty (some a) q, x.descriptor = true ∧ x.support = true := by
  intro x hx
  rw [layoutWords_list] at hx
  obtain ⟨p, _, he⟩ := List.mem_map.1 hx
  rw [← he]
  exact ⟨rfl, rfl⟩

theorem observe_measure (i : String → Option Int) (m : String) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (a : Owned) :
    observePath σ i (.measure m :: o) base ty (some a) false =
      layoutWords σ false base ty (some a) (.measure m) ++
        [{ path := base ++ (σ.measurePath ty a m).getD [], number := σ.measure ty m a,
           support := (σ.measurePath ty a m).isNone, backed := (σ.measurePath ty a m).isSome }] :=
  step_measure i m o base ty (some a)

theorem observe_measure_range (i : String → Option Int) (m : String) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (a : Owned) :
    observePath σ i (.measure m :: o) base ty (some a) true =
      [{ absentPart base with number := some (Int.ofNat a.partCount), backed := false, typed := m == "len" }] :=
  step_length i m o base ty (some a)

theorem observe_every (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (a : Owned) :
    observePath σ i (.every :: o) base ty (some a) false =
      layoutWords σ false base ty (some a) (.measure "len") ++ { absentPart base with number := σ.measure ty "len" a } ::
        (List.range ((σ.measure ty "len" a).getD 0).toNat).flatMap fun j =>
          observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) false :=
  step_every i o base ty (some a) false

theorem observe_every_range (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (a : Owned) :
    observePath σ i (.every :: o) base ty (some a) true =
      { absentPart base with number := some (Int.ofNat a.partCount) } ::
        (List.range a.partCount).flatMap fun j =>
          observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) true :=
  step_every i o base ty (some a) true

/-- The offsets of an interval, which only the positions give. -/
def intervalOffsets (i : String → Option Int) (lo hi : String) : Option (List Nat) := do
  let l ← i lo
  let h ← i hi
  if 0 ≤ l ∧ l ≤ h then some (List.range' l.toNat (h - l).toNat) else none

/-- What a selection of offsets observes. -/
def offsetsPart (σ : StateSetting) (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (a : Owned) (projected : Bool) : Option (List Nat) → List ObservedPart
  | none => [{ absentPart base with typed := false }]
  | some offsets => absentPart base :: offsets.flatMap fun j =>
      observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) projected

/-- What a selection of slots observes. -/
def slotsPart (σ : StateSetting) (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (a : Owned) : Option (List Nat) → List ObservedPart
  | none => [{ absentPart base with typed := false }]
  | some ks => absentPart base :: ks.flatMap (storedParts σ i o base ty (some a) false)

theorem positionsOf_slots {sel : SRowSelection} (hs : ∀ lo hi, sel ≠ .interval lo hi) (i : String → Option Int)
    (projected : Bool) (ty : σ.Ty) (a : Owned) :
    positionsOf σ i projected ty (some a) sel =
      σ.rowSlots (if projected then σ.projectionTy ty else ty) a sel i := by
  cases sel with
  | interval lo hi => exact absurd rfl (hs lo hi)
  | _ => rfl

theorem positionWords_slots {sel : SRowSelection} (hs : ∀ lo hi, sel ≠ .interval lo hi) (projected : Bool)
    (base : Path) (ty : σ.Ty) (w : Option Owned) :
    positionWords σ projected base ty w sel = layoutWords σ projected base ty w (.rowSlots sel) := by
  cases sel with
  | interval lo hi => exact absurd rfl (hs lo hi)
  | _ => rfl

theorem selectedParts_slots {sel : SRowSelection} (hs : ∀ lo hi, sel ≠ .interval lo hi) (i : String → Option Int)
    (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool) (k : Nat) :
    selectedParts σ i o base ty w projected sel k = storedParts σ i o base ty w projected k := by
  cases sel with
  | interval lo hi => exact absurd rfl (hs lo hi)
  | _ => rfl

/-- On a private projection a slot is the position of an element, so a slot
and a subscript observe the same. -/
theorem stored_projected (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (a : Owned)
    (j : Nat) : storedParts σ i o base ty (some a) true j =
      observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) true := by
  cases he : σ.element ty with
  | none => rw [stored_none i o base ty _ _ _ he, step_index_none i _ o base ty _ _ he]
  | some el =>
    refine (stored_slot i o base ty el a j he).trans (Eq.trans ?_ (observe_slot i _ o base ty el a he).symm)
    by_cases hc : j < a.partCount
    · have h1 : 0 ≤ Int.ofNat j ∧ (Int.ofNat j).toNat < a.partCount := ⟨Int.natCast_nonneg j, hc⟩
      simp only [ite_eq_left hc, ite_eq_left h1] <;> rfl
    · have h1 : ¬ (0 ≤ Int.ofNat j ∧ (Int.ofNat j).toNat < a.partCount) := fun h => hc h.2
      simp only [ite_eq_right hc, ite_eq_right h1]

theorem observe_interval (i : String → Option Int) (lo hi : String) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (a : Owned) (projected : Bool) :
    observePath σ i (.group (.interval lo hi) :: o) base ty (some a) projected =
      offsetsPart σ i o base ty a projected (intervalOffsets i lo hi) := by
  rw [step_group, show positionsOf σ i projected ty (some a) (.interval lo hi) = intervalOffsets i lo hi from rfl]
  cases intervalOffsets i lo hi <;> rfl

theorem observe_group (i : String → Option Int) (sel : SRowSelection) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (a : Owned) (hs : ∀ lo hi, sel ≠ .interval lo hi) :
    observePath σ i (.group sel :: o) base ty (some a) false =
      layoutWords σ false base ty (some a) (.rowSlots sel) ++ slotsPart σ i o base ty a (σ.rowSlots ty a sel i) := by
  rw [step_group, positionWords_slots hs,
    show positionsOf σ i false ty (some a) sel = σ.rowSlots ty a sel i from positionsOf_slots hs i false ty a]
  congr 1
  cases σ.rowSlots ty a sel i with
  | none => rfl
  | some ks =>
    exact congrArg (fun F => absentPart base :: List.flatMap F ks)
      (funext fun k => selectedParts_slots hs i o base ty (some a) false k)

theorem observe_group_range (i : String → Option Int) (sel : SRowSelection) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (a : Owned) (hs : ∀ lo hi, sel ≠ .interval lo hi) :
    observePath σ i (.group sel :: o) base ty (some a) true =
      offsetsPart σ i o base ty a true (σ.rowSlots (σ.projectionTy ty) a sel i) := by
  rw [step_group, positionWords_slots hs,
    show positionsOf σ i true ty (some a) sel = σ.rowSlots (σ.projectionTy ty) a sel i from
      positionsOf_slots hs i true ty a,
    show layoutWords σ true base ty (some a) (.rowSlots sel) = [] from rfl, List.nil_append]
  cases σ.rowSlots (σ.projectionTy ty) a sel i with
  | none => rfl
  | some ks =>
    exact congrArg (fun F => absentPart base :: List.flatMap F ks) (funext fun k =>
      (selectedParts_slots hs i o base ty (some a) true k).trans (stored_projected i o base ty a k))

theorem observe_group_none (i : String → Option Int) (sel : SRowSelection) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) :
    observePath σ i (.group sel :: o) base ty none false = [{ absentPart base with typed := false }] := by
  rw [step_group]
  cases sel <;> rfl

/-- Every part of an observation lies at or below the place it starts from. -/
theorem observe_prefix (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned),
    ∀ x ∈ observePath σ i o base ty w false, base <+: x.path
  | [], base, ty, w, x, hx => by
    rw [observe_nil, List.mem_singleton] at hx
    rw [hx]
    exact List.prefix_refl _
  | s :: o, base, ty, w, x, hx => by
    have ih := observe_prefix i o
    have habs : ∀ y : ObservedPart, y.path = base → base <+: y.path := fun y h => h ▸ List.prefix_refl _
    have hwords : ∀ a q, ∀ y ∈ layoutWords σ false base ty (some a) q, base <+: y.path := by
      intro a q y hy
      rw [layoutWords_list] at hy
      obtain ⟨p, _, he⟩ := List.mem_map.1 hy
      rw [← he]
      exact List.prefix_append _ _
    have hindex : ∀ z a, ∀ y ∈ observePath σ i (.index z :: o) base ty (some a) false, base <+: y.path := by
      intro z a y hy
      cases he : σ.element ty with
      | none =>
        rw [step_index_none i z o base ty _ _ he, List.mem_singleton] at hy
        exact habs y (by rw [hy]; rfl)
      | some el =>
        rw [observe_index i z o base ty el a he] at hy
        rcases List.mem_append.1 hy with h | h
        · exact hwords a (.slot z) y h
        · split at h
          · rcases List.mem_cons.1 h with h | h
            · exact habs y (by rw [h]; rfl)
            · exact (List.prefix_append _ _).trans (ih _ _ _ y h)
          · rw [List.mem_singleton] at h
            exact habs y (by rw [h]; rfl)
    have hoff : ∀ a off, ∀ y ∈ offsetsPart σ i o base ty a false off, base <+: y.path := by
      intro a off y hy
      cases off with
      | none => exact habs y (by rw [List.mem_singleton.1 hy]; rfl)
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact habs y (by rw [h]; rfl)
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
          exact hindex _ a y hj
    have hslots : ∀ a ks, ∀ y ∈ slotsPart σ i o base ty a ks, base <+: y.path := by
      intro a ks y hy
      cases ks with
      | none => exact habs y (by rw [List.mem_singleton.1 hy]; rfl)
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact habs y (by rw [h]; rfl)
        · obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
          cases he : σ.element ty with
          | none =>
            rw [stored_none i o base ty _ _ _ he, List.mem_singleton] at hk
            exact habs y (by rw [hk]; rfl)
          | some el =>
            rw [stored_whole i o base ty el a k he] at hk
            rcases List.mem_cons.1 hk with h | h
            · exact habs y (by rw [h]; rfl)
            · exact (List.prefix_append _ _).trans (ih _ _ _ y h)
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact habs x (by rw [hx]; rfl)
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [observePath] at hx
        simp only [hf, List.mem_singleton] at hx
        exact habs x (by rw [hx])
      | some e =>
        rw [step_field i f o base ty e.2 e.1 w false hf] at hx
        split at hx
        · exact (List.prefix_append _ _).trans (ih _ _ _ x hx)
        · exact habs x (by rw [List.mem_singleton.1 hx]; rfl)
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [observePath] at hx
        simp only [hv, List.mem_singleton] at hx
        exact habs x (by rw [hx])
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath] at hx
          simp only [hv, hf, List.mem_singleton] at hx
          exact habs x (by rw [hx])
        | some e =>
          rw [payload_form i u f o base ty e.2 e.1 vs w false hv hf] at hx
          rcases List.mem_cons.1 hx with h | h
          · exact habs x (by rw [h]; rfl)
          · split at h
            · exact (List.prefix_append _ _).trans (ih _ _ _ x h)
            · cases h
    | index z =>
      cases w with
      | none =>
        rw [observe_index_none, List.mem_singleton] at hx
        exact habs x (by rw [hx]; rfl)
      | some a => exact hindex z a x hx
    | measure m =>
      cases w with
      | none =>
        simp only [observePath] at hx
        rw [show ∀ (b : ObservedPart), ([] : List ObservedPart) ++ [b] = [b] from fun _ => rfl] at hx
        exact habs x (by rw [List.mem_singleton.1 hx]; exact List.append_nil _)
      | some a =>
        rw [observe_measure] at hx
        rcases List.mem_append.1 hx with h | h
        · exact hwords a _ x h
        · rw [List.mem_singleton.1 h]
          exact List.prefix_append _ _
    | every =>
      cases w with
      | none =>
        simp only [observePath] at hx
        rcases List.mem_cons.1 (show x ∈ _ :: List.flatMap _ (List.range 0) from hx) with h | h
        · exact habs x (by rw [h])
        · cases h
      | some a =>
        rw [observe_every] at hx
        rcases List.mem_append.1 hx with h | h
        · exact hwords a _ x h
        · rcases List.mem_cons.1 h with h | h
          · exact habs x (by rw [h]; rfl)
          · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
            exact hindex _ a x hj
    | group sel =>
      cases w with
      | none =>
        rw [observe_group_none, List.mem_singleton] at hx
        exact habs x (by rw [hx]; rfl)
      | some a =>
        by_cases hs : ∃ lo hi, sel = .interval lo hi
        · obtain ⟨lo, hi, rfl⟩ := hs
          rw [observe_interval] at hx
          exact hoff a _ x hx
        · rw [observe_group i sel o base ty a fun lo hi h => hs ⟨lo, hi, h⟩] at hx
          rcases List.mem_append.1 hx with h | h
          · exact hwords a _ x h
          · exact hslots a _ x h

/-! ## The part a row's observation ends at -/

/-- An observation that ends at contents has a path of typed steps, and shows
the contents there. One that takes a step ends below the place it starts
from. -/
theorem observe_terminal (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (w : Option Owned), (∀ m, ObservationStep.measure m ∉ o) →
    ∀ x ∈ observePath σ i o base ty w false, x.support = false →
      ∃ r, x.path = base ++ r ∧ Reach σ w ty r ∧ (x.value = w.bind fun a => a.at? r) ∧ (r = [] → o = [])
  | [], base, ty, w, _, x, hx, _ => by
    rw [observe_nil, List.mem_singleton] at hx
    rw [hx]
    exact ⟨[], (List.append_nil _).symm, .here _ _, (bind_at_nil w).symm, fun _ => rfl⟩
  | s :: o, base, ty, w, hm, x, hx, hsup => by
    suffices hG : ∃ r, r ≠ [] ∧ x.path = base ++ r ∧ Reach σ w ty r ∧ x.value = w.bind fun a => a.at? r by
      obtain ⟨r, h0, h1, h2, h3⟩ := hG
      exact ⟨r, h1, h2, h3, fun h => absurd h h0⟩
    have ih := fun base ty w => observe_terminal i o base ty w fun m h => hm m (List.mem_cons_of_mem _ h)
    have hno : ∀ y : ObservedPart, y.support = true → x = y → False := by
      intro y hy he
      rw [he, hy] at hsup
      cases hsup
    have hbelow : ∀ (a : Owned) (t : Path) (el : σ.Ty), PartAt σ a ty t el →
        x ∈ observePath σ i o (base ++ t) el (a.at? t) false →
        ∃ r, r ≠ [] ∧ x.path = base ++ r ∧ Reach σ (some a) ty r ∧ x.value = (some a).bind fun a => a.at? r := by
      intro a t el hp hin
      obtain ⟨r, h1, h2, h3, _⟩ := ih _ _ _ x hin hsup
      refine ⟨t ++ r, fun h => partAt_ne_nil hp (List.append_eq_nil_iff.1 h).1, by rw [h1, List.append_assoc],
        .step hp h2, ?_⟩
      rw [h3, Option.bind_some, rel_at?_append]
    have hindex : ∀ z a, x ∈ observePath σ i (.index z :: o) base ty (some a) false →
        ∃ r, r ≠ [] ∧ x.path = base ++ r ∧ Reach σ (some a) ty r ∧ x.value = (some a).bind fun a => a.at? r := by
      intro z a hy
      cases he : σ.element ty with
      | none =>
        rw [step_index_none i z o base ty _ _ he, List.mem_singleton] at hy
        exact (hno _ rfl hy).elim
      | some el =>
        rw [observe_index i z o base ty el a he] at hy
        rcases List.mem_append.1 hy with h | h
        · exact (hno x (layoutWords_marks base ty a (.slot z) x h).2 rfl).elim
        · cases hk : σ.slot ty a z with
          | none =>
            rw [hk] at h
            exact (hno _ rfl (List.mem_singleton.1 h)).elim
          | some k =>
            rw [hk] at h
            rcases List.mem_cons.1 h with h | h
            · exact (hno _ rfl h).elim
            · exact hbelow a _ el (.step (s := .index z) (by simp only [ObservationStep.part, he, hk])) h
    have hoff : ∀ a off, x ∈ offsetsPart σ i o base ty a false off →
        ∃ r, r ≠ [] ∧ x.path = base ++ r ∧ Reach σ (some a) ty r ∧ x.value = (some a).bind fun a => a.at? r := by
      intro a off hy
      cases off with
      | none => exact (hno _ rfl (List.mem_singleton.1 hy)).elim
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact (hno _ rfl h).elim
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
          exact hindex _ a hj
    have hslots : ∀ a sel', x ∈ slotsPart σ i o base ty a (σ.rowSlots ty a sel' i) →
        ∃ r, r ≠ [] ∧ x.path = base ++ r ∧ Reach σ (some a) ty r ∧ x.value = (some a).bind fun a => a.at? r := by
      intro a sel' hy
      cases hks : σ.rowSlots ty a sel' i with
      | none =>
        rw [hks] at hy
        exact (hno _ rfl (List.mem_singleton.1 hy)).elim
      | some l =>
        rw [hks] at hy
        rcases List.mem_cons.1 hy with h | h
        · exact (hno _ rfl h).elim
        · obtain ⟨k, hkl, hk⟩ := List.mem_flatMap.1 h
          cases he : σ.element ty with
          | none =>
            rw [stored_none i o base ty _ _ _ he, List.mem_singleton] at hk
            exact (hno _ rfl hk).elim
          | some el =>
            rw [stored_whole i o base ty el a k he] at hk
            rcases List.mem_cons.1 hk with h | h
            · exact (hno _ rfl h).elim
            · exact hbelow a _ el (.slot he hks hkl) h
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact (hno _ rfl hx).elim
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [observePath] at hx
        simp only [hf, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some e =>
        rw [step_field i f o base ty e.2 e.1 w false hf] at hx
        cases w with
        | none => exact (hno _ rfl (List.mem_singleton.1 hx)).elim
        | some a =>
          exact hbelow a _ e.2
            (.step (s := .field f) (by simp only [ObservationStep.part, hf, Option.map_some])) hx
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [observePath] at hx
        simp only [hv, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath] at hx
          simp only [hv, hf, List.mem_singleton] at hx
          exact (hno _ rfl hx).elim
        | some e =>
          rw [payload_form i u f o base ty e.2 e.1 vs w false hv hf] at hx
          rcases List.mem_cons.1 hx with h | h
          · exact (hno _ rfl h).elim
          · split at h
            · next hc =>
              cases w with
              | none => cases hc
              | some a =>
                refine hbelow a _ e.2 (.step (s := .payload u f) ?_) h
                simp only [ObservationStep.part, hv, hf]
                exact ite_eq_left hc
            · cases h
    | index z =>
      cases w with
      | none =>
        rw [observe_index_none, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some a => exact hindex z a hx
    | measure m => exact absurd List.mem_cons_self (hm m)
    | every =>
      cases w with
      | none =>
        simp only [observePath] at hx
        rcases List.mem_cons.1 (show x ∈ _ :: List.flatMap _ (List.range 0) from hx) with h | h
        · exact (hno _ rfl h).elim
        · cases h
      | some a =>
        rw [observe_every] at hx
        rcases List.mem_append.1 hx with h | h
        · exact (hno x (layoutWords_marks base ty a _ x h).2 rfl).elim
        · rcases List.mem_cons.1 h with h | h
          · exact (hno _ rfl h).elim
          · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
            exact hindex _ a hj
    | group sel =>
      cases w with
      | none =>
        rw [observe_group_none, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some a =>
        by_cases hs : ∃ lo hi, sel = .interval lo hi
        · obtain ⟨lo, hi, rfl⟩ := hs
          rw [observe_interval] at hx
          exact hoff a _ hx
        · rw [observe_group i sel o base ty a fun lo hi h => hs ⟨lo, hi, h⟩] at hx
          rcases List.mem_append.1 hx with h | h
          · exact (hno x (layoutWords_marks base ty a _ x h).2 rfl).elim
          · exact hslots a sel h

/-! ## One value on the way to the written part -/

/-- Two values and what a write at or below the same part of both makes of
them: observations below the part that were equal stay equal. -/
structure Both (σ : StateSetting) (ty : σ.Ty) (t : Path) (el : σ.Ty) (a b a' b' : Owned) :
    Prop where
  part : PartAt σ a ty t el
  left : Keeps σ ty t a a'
  right : Keeps σ ty t b b'
  child : ∀ (i : String → Option Int) (o : ObservationPath) (base : Path),
    observePath σ i o base el (a.at? t) false = observePath σ i o base el (b.at? t) false →
      observePath σ i o base el (a'.at? t) false = observePath σ i o base el (b'.at? t) false

variable {ty el : σ.Ty} {t : Path} {a b a' b' : Owned}

theorem Both.under (laws : StateLaws σ) (B : Both σ ty t el a b a' b') {s' : ObservationStep} {p : Path} {e : σ.Ty}
    (hp : ObservationStep.part σ a ty s' = some (p, e)) (i : String → Option Int) (o : ObservationPath) (base : Path)
    (h : observePath σ i o base e (a.at? p) false = observePath σ i o base e (b.at? p) false) :
    observePath σ i o base e (a'.at? p) false = observePath σ i o base e (b'.at? p) false := by
  rcases (part_apart laws B.part).1 s' p e hp with ⟨h1, h2⟩ | h1
  · subst h1
    subst h2
    exact B.child i o base h
  · rw [B.left.other p h1, B.right.other p h1]
    exact h

/-- Observations below a slot, whichever step names it. -/
theorem Both.slot (laws : StateLaws σ) (B : Both σ ty t el a b a' b') {e : σ.Ty} (he : σ.element ty = some e)
    (k : Nat) (i : String → Option Int) (o : ObservationPath) (base : Path)
    (h : observePath σ i o base e (a.at? (σ.toRelSetting.slotPath ty k)) false =
      observePath σ i o base e (b.at? (σ.toRelSetting.slotPath ty k)) false) :
    observePath σ i o base e (a'.at? (σ.toRelSetting.slotPath ty k)) false =
      observePath σ i o base e (b'.at? (σ.toRelSetting.slotPath ty k)) false := by
  obtain ⟨k0, ht, hel⟩ := (part_apart laws B.part).2.2 (by rw [he]; rfl)
  have hee : e = el := Option.some.inj (he.symm.trans hel)
  by_cases hk : k0 = k
  · rw [← hk, ← ht, hee] at h ⊢
    exact B.child i o base h
  · have h1 : pathsApart t (σ.toRelSetting.slotPath ty k) = true := by
      rw [ht]
      exact slotPath_apart ty hk
    rw [B.left.other _ h1, B.right.other _ h1]
    exact h

/-- Equal layout words give equal lookups before and after the write. -/
theorem Both.lookups (laws : StateLaws σ) (B : Both σ ty t el a b a' b') {base : Path} {q q' : LayoutQuery}
    (h : layoutWords σ false base ty (some a) q = layoutWords σ false base ty (some b) q') :
    layoutWords σ false base ty (some a') q = layoutWords σ false base ty (some a) q ∧
      layoutWords σ false base ty (some b') q' = layoutWords σ false base ty (some b) q' ∧
      SameLayout σ ty a a' q ∧ SameLayout σ ty b b' q' := by
  have hpaths : layoutPaths σ ty a q = layoutPaths σ ty b q' := by
    have h1 := congrArg (List.map fun x : ObservedPart => x.path.drop base.length) h
    simpa [layoutWords_list, List.map_map, Function.comp_def] using h1
  have ha := (part_apart laws B.part).2.1 q
  have hb : ∀ p ∈ layoutPaths σ ty b q', pathsApart t p = true := by
    rw [← hpaths]
    exact ha
  have hla := B.left.layout q ha
  have hlb := B.right.layout q' hb
  refine ⟨?_, ?_, hla, hlb⟩
  · rw [layoutWords_list, layoutWords_list, ← hla.1]
    exact List.map_congr_left fun p hp => by rw [B.left.other p (ha p hp)]
  · rw [layoutWords_list, layoutWords_list, ← hlb.1]
    exact List.map_congr_left fun p hp => by rw [B.right.other p (hb p hp)]

theorem Both.index (laws : StateLaws σ) (B : Both σ ty t el a b a' b') (i : String → Option Int)
    (o : ObservationPath) (base : Path) (z z' : Int)
    (h : observePath σ i (.index z :: o) base ty (some a) false = observePath σ i (.index z' :: o) base ty (some b) false) :
    observePath σ i (.index z :: o) base ty (some a') false =
      observePath σ i (.index z' :: o) base ty (some b') false := by
  cases he : σ.element ty with
  | none =>
    rw [step_index_none i z o base ty _ _ he, step_index_none i z' o base ty _ _ he]
  | some e =>
    rw [observe_index i z o base ty e a he, observe_index i z' o base ty e b he] at h
    rw [observe_index i z o base ty e a' he, observe_index i z' o base ty e b' he]
    have hda := fun x hx => (layoutWords_marks base ty a (.slot z) x hx).1
    have hdb := fun x hx => (layoutWords_marks base ty b (.slot z') x hx).1
    have hwords : layoutWords σ false base ty (some a) (.slot z) = layoutWords σ false base ty (some b) (.slot z') → _ :=
      B.lookups laws
    cases hk : σ.slot ty a z with
    | none =>
      cases hk' : σ.slot ty b z' with
      | none =>
        rw [hk, hk'] at h
        obtain ⟨h1, _, _⟩ := split_desc _ _ _ _ _ _ hda hdb rfl rfl h
        obtain ⟨w1, w2, l1, l2⟩ := hwords h1
        rw [show σ.slot ty a' z = none from (l1.2.symm.trans hk), show σ.slot ty b' z' = none from (l2.2.symm.trans hk')]
        change layoutWords σ false base ty (some a') (.slot z) ++ _ =
          layoutWords σ false base ty (some b') (.slot z') ++ _
        rw [w1, w2, h1]
      | some k' =>
        rw [hk, hk'] at h
        obtain ⟨_, h2, _⟩ := split_desc _ _ _ _ _ _ hda hdb rfl rfl h
        exact nomatch congrArg ObservedPart.number h2
    | some k =>
      cases hk' : σ.slot ty b z' with
      | none =>
        rw [hk, hk'] at h
        obtain ⟨_, h2, _⟩ := split_desc _ _ _ _ _ _ hda hdb rfl rfl h
        exact nomatch congrArg ObservedPart.number h2
      | some k' =>
        rw [hk, hk'] at h
        obtain ⟨h1, h2, h3⟩ := split_desc _ _ _ _ _ _ hda hdb rfl rfl h
        have hkk : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number h2))
        subst hkk
        obtain ⟨w1, w2, l1, l2⟩ := hwords h1
        rw [show σ.slot ty a' z = some k from (l1.2.symm.trans hk),
          show σ.slot ty b' z' = some k from (l2.2.symm.trans hk')]
        change layoutWords σ false base ty (some a') (.slot z) ++ _ =
          layoutWords σ false base ty (some b') (.slot z') ++ _
        rw [w1, w2, h1]
        dsimp only
        rw [B.under laws (s' := .index z) (by simp only [ObservationStep.part, he, hk]) i o _ h3]

/-- The lists of a value's lookups have the form of `Blocks`. -/
theorem blocks_of (laws : StateLaws σ) (i : String → Option Int) (o : ObservationPath) (base : Path) {ty e : σ.Ty}
    (he : σ.element ty = some e) (a : Owned) :
    ∃ D m U k, Blocks base (σ.toRelSetting.slotPath ty)
      (fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) false) D m U k := by
  refine ⟨fun j => layoutWords σ false base ty (some a) (.slot (Int.ofNat j)),
    fun j => { absentPart base with number := (σ.slot ty a (Int.ofNat j)).map Int.ofNat },
    fun j => match σ.slot ty a (Int.ofNat j) with
      | some k => observePath σ i o (base ++ σ.toRelSetting.slotPath ty k) e (a.at? (σ.toRelSetting.slotPath ty k)) false
      | none => [],
    fun j => σ.slot ty a (Int.ofNat j), ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    rw [observe_index i _ o base ty e a he]
    cases σ.slot ty a (Int.ofNat j) <;> rfl
  · exact fun j x hx => (layoutWords_marks base ty a _ x hx).1
  · intro j hj
    rw [show σ.slot ty a (Int.ofNat j) = none from hj]
  · intro j n hj x hx
    rw [show σ.slot ty a (Int.ofNat j) = some n from hj] at hx
    exact observe_prefix i o _ _ _ x hx
  · intro j n hj j' x hx hpre
    have hj' : σ.slot ty a (Int.ofNat j) = some n := hj
    rcases List.mem_append.1 hx with h | h
    · have h' : x ∈ (layoutPaths σ ty a (.slot (Int.ofNat j'))).map fun p =>
          ({ path := base ++ p, value := a.at? p, support := true, descriptor := true } : ObservedPart) := h
      obtain ⟨p, hp, hx'⟩ := List.mem_map.1 h'
      have hpart : ObservationStep.part σ a ty (.index (Int.ofNat j)) = some (σ.toRelSetting.slotPath ty n, e) := by
        simp only [ObservationStep.part, he, hj']
      have h1 := (pathsApart_iff.1 ((step_apart laws hpart).2.1 _ p hp)).1
      rw [← hx'] at hpre
      exact h1 ((List.prefix_append_right_inj base).1 hpre)
    · rw [List.mem_singleton.1 h] at hpre
      have h1 : (base ++ σ.toRelSetting.slotPath ty n).length ≤ base.length := hpre.length_le
      rw [List.length_append] at h1
      have h2 := List.length_pos_iff.2 (slotPath_ne_nil (σ := σ) ty n)
      omega

/-- So have the lists of the slots a row names. -/
theorem stored_blocks (i : String → Option Int) (o : ObservationPath) (base : Path) {ty e : σ.Ty}
    (he : σ.element ty = some e) (a : Owned) :
    ∃ m U k, Blocks base (σ.toRelSetting.slotPath ty) (storedParts σ i o base ty (some a) false) (fun _ => []) m U
      k := by
  refine ⟨fun j => { absentPart base with number := some (Int.ofNat j) },
    fun j => observePath σ i o (base ++ σ.toRelSetting.slotPath ty j) e (a.at? (σ.toRelSetting.slotPath ty j)) false,
    fun j => some j, fun j => stored_whole i o base ty e a j he, fun _ _ h => (nomatch h), fun _ => rfl,
    fun _ => rfl, fun j hj => ?_, fun j n hj x hx => ?_, fun j n _ j' x hx hpre => ?_⟩
  · exact absurd (show some j = none from hj) (by simp)
  · have hjn : j = n := Option.some.inj hj
    subst hjn
    exact observe_prefix i o _ _ _ x hx
  · have hx' : x = { absentPart base with number := some (Int.ofNat j') } := List.mem_singleton.1 hx
    rw [hx'] at hpre
    have h1 : (base ++ σ.toRelSetting.slotPath ty n).length ≤ base.length := hpre.length_le
    rw [List.length_append] at h1
    have h2 := List.length_pos_iff.2 (slotPath_ne_nil (σ := σ) ty n)
    omega

theorem Both.flat (laws : StateLaws σ) (B : Both σ ty t el a b a' b') (i : String → Option Int)
    (o : ObservationPath) (base : Path) (l l' : List Nat)
    (h : (l.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) false) =
      l'.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some b) false) :
    (l.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some a') false) =
      l'.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some b') false := by
  cases he : σ.element ty with
  | none =>
    have hc : ∀ w : Owned, (fun j : Nat => observePath σ i (.index (Int.ofNat j) :: o) base ty (some w) false) =
        fun _ => [absentPart base] := fun w => funext fun j => step_index_none i _ o base ty _ _ he
    rw [hc a, hc b] at h
    rw [hc a', hc b']
    exact h
  | some e =>
    obtain ⟨_, _, _, _, Ba⟩ := blocks_of laws i o base he a
    obtain ⟨_, _, _, _, Bb⟩ := blocks_of laws i o base he b
    exact flat_transfer Ba Bb (fun j j' hj => B.index laws i o base _ _ hj) l l' h

theorem Both.offsets (laws : StateLaws σ) (B : Both σ ty t el a b a' b') (i : String → Option Int)
    (o : ObservationPath) (base : Path) (l l' : Option (List Nat))
    (h : offsetsPart σ i o base ty a false l = offsetsPart σ i o base ty b false l') :
    offsetsPart σ i o base ty a' false l = offsetsPart σ i o base ty b' false l' := by
  cases l with
  | none =>
    cases l' with
    | none => rfl
    | some l' => exact nomatch congrArg ObservedPart.typed (List.cons.inj h).1
  | some l =>
    cases l' with
    | none => exact nomatch congrArg ObservedPart.typed (List.cons.inj h).1
    | some l' => exact congrArg (List.cons _) (B.flat laws i o base l l' (List.cons.inj h).2)

theorem Both.stored (laws : StateLaws σ) (B : Both σ ty t el a b a' b') (i : String → Option Int)
    (o : ObservationPath) (base : Path) (j j' : Nat)
    (h : storedParts σ i o base ty (some a) false j = storedParts σ i o base ty (some b) false j') :
    storedParts σ i o base ty (some a') false j = storedParts σ i o base ty (some b') false j' := by
  cases he : σ.element ty with
  | none => exact (stored_none i o base ty _ _ _ he).trans (stored_none i o base ty _ _ _ he).symm
  | some e =>
    rw [stored_whole i o base ty e a j he, stored_whole i o base ty e b j' he] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have hjj : j = j' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number h1))
    subst hjj
    rw [stored_whole i o base ty e a' j he, stored_whole i o base ty e b' j he, B.slot laws he j i o _ h2]

theorem Both.slots (laws : StateLaws σ) (B : Both σ ty t el a b a' b') (i : String → Option Int)
    (o : ObservationPath) (base : Path) (l l' : Option (List Nat))
    (h : slotsPart σ i o base ty a l = slotsPart σ i o base ty b l') :
    slotsPart σ i o base ty a' l = slotsPart σ i o base ty b' l' := by
  cases l with
  | none =>
    cases l' with
    | none => rfl
    | some l' => exact nomatch congrArg ObservedPart.typed (List.cons.inj h).1
  | some l =>
    cases l' with
    | none => exact nomatch congrArg ObservedPart.typed (List.cons.inj h).1
    | some l' =>
      have h1 : l.flatMap (storedParts σ i o base ty (some a) false) =
          l'.flatMap (storedParts σ i o base ty (some b) false) := (List.cons.inj h).2
      refine congrArg (List.cons _) (?_ : l.flatMap (storedParts σ i o base ty (some a') false) =
        l'.flatMap (storedParts σ i o base ty (some b') false))
      cases he : σ.element ty with
      | none =>
        have hc : ∀ w : Owned, storedParts σ i o base ty (some w) false = fun _ => [absentPart base] :=
          fun w => funext fun j => stored_none i o base ty _ _ j he
        rw [hc a, hc b] at h1
        rw [hc a', hc b']
        exact h1
      | some e =>
        obtain ⟨_, _, _, Ba⟩ := stored_blocks i o base he a
        obtain ⟨_, _, _, Bb⟩ := stored_blocks i o base he b
        exact flat_transfer Ba Bb (fun j j' hj => B.stored laws i o base j j' hj) l l' h1

theorem slotsPart_head (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (a : Owned)
    (l : Option (List Nat)) :
    ∃ m R, slotsPart σ i o base ty a l = m :: R ∧ m.descriptor = false := by
  cases l with
  | none => exact ⟨_, _, rfl, rfl⟩
  | some l => exact ⟨_, _, rfl, rfl⟩

/-- Equal observations of the two values stay equal. -/
theorem Both.observe (laws : StateLaws σ) (B : Both σ ty t el a b a' b')
    (whole : a = b → a' = b') (i : String → Option Int) (o : ObservationPath) (base : Path)
    (h : observePath σ i o base ty (some a) false = observePath σ i o base ty (some b) false) :
    observePath σ i o base ty (some a') false = observePath σ i o base ty (some b') false := by
  cases o with
  | nil =>
    rw [observe_nil, observe_nil] at h
    have hv : some a = some b := congrArg ObservedPart.value (List.cons.inj h).1
    rw [whole (Option.some.inj hv)]
  | cons s' o =>
    cases s' with
    | missing => rw [observe_missing, observe_missing]
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [observePath, observePath]
        simp only [hf]
      | some e =>
        rw [step_field i f o base ty e.2 e.1 _ false hf, step_field i f o base ty e.2 e.1 _ false hf] at h
        rw [step_field i f o base ty e.2 e.1 _ false hf, step_field i f o base ty e.2 e.1 _ false hf]
        exact B.under laws (s' := .field f) (by simp only [ObservationStep.part, hf, Option.map_some]) i o _ h
    | payload u f =>
      have ht : (some a').bind Owned.tag? = (some a).bind Owned.tag? := B.left.tag
      have ht' : (some b').bind Owned.tag? = (some b).bind Owned.tag? := B.right.tag
      cases hv : σ.variants ty with
      | none =>
        rw [observePath, observePath] at h ⊢
        simp only [hv] at h ⊢
        rw [ht, ht']
        exact h
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath, observePath] at h ⊢
          simp only [hv, hf] at h ⊢
          rw [ht, ht']
          exact h
        | some e =>
          rw [payload_form i u f o base ty e.2 e.1 vs _ false hv hf, payload_form i u f o base ty e.2 e.1 vs _ false hv hf] at h
          rw [payload_form i u f o base ty e.2 e.1 vs _ false hv hf, payload_form i u f o base ty e.2 e.1 vs _ false hv hf,
            ht, ht']
          obtain ⟨h1, h2⟩ := List.cons.inj h
          rw [h1]
          congr 1
          by_cases hc : (((some a).bind Owned.tag?).isSome && indexIn u vs == (some a).bind Owned.tag?) = true
          · by_cases hc' : (((some b).bind Owned.tag?).isSome && indexIn u vs == (some b).bind Owned.tag?) = true
            · rw [ite_eq_left hc, ite_eq_left hc'] at h2
              rw [ite_eq_left hc, ite_eq_left hc']
              refine B.under laws (s' := .payload u f) ?_ i o _ h2
              simp only [ObservationStep.part, hv, hf]
              exact ite_eq_left hc
            · exfalso
              have hn : ((some a).bind Owned.tag?).map Int.ofNat = ((some b).bind Owned.tag?).map Int.ofNat :=
                congrArg ObservedPart.number h1
              have hn' : (some a).bind Owned.tag? = (some b).bind Owned.tag? := by
                revert hn
                cases (some a).bind Owned.tag? <;> cases (some b).bind Owned.tag? <;> intro hn
                · rfl
                · cases hn
                · cases hn
                · simp only [Option.map_some, Option.some.injEq] at hn
                  rw [Int.ofNat.inj hn]
              rw [hn'] at hc
              exact hc' hc
          · by_cases hc' : (((some b).bind Owned.tag?).isSome && indexIn u vs == (some b).bind Owned.tag?) = true
            · exfalso
              have hn : ((some a).bind Owned.tag?).map Int.ofNat = ((some b).bind Owned.tag?).map Int.ofNat :=
                congrArg ObservedPart.number h1
              have hn' : (some a).bind Owned.tag? = (some b).bind Owned.tag? := by
                revert hn
                cases (some a).bind Owned.tag? <;> cases (some b).bind Owned.tag? <;> intro hn
                · rfl
                · cases hn
                · cases hn
                · simp only [Option.map_some, Option.some.injEq] at hn
                  rw [Int.ofNat.inj hn]
              rw [← hn'] at hc'
              exact hc hc'
            · rw [ite_eq_right hc, ite_eq_right hc']
    | measure m =>
      rw [observe_measure, observe_measure] at h ⊢
      obtain ⟨h1, h2, _⟩ := split_desc _ _ _ _ _ _ (fun x hx => (layoutWords_marks base ty a _ x hx).1)
        (fun x hx => (layoutWords_marks base ty b _ x hx).1) rfl rfl h
      obtain ⟨w1, w2, l1, l2⟩ := B.lookups laws h1
      have e1 : σ.measurePath ty a m = σ.measurePath ty a' m ∧ σ.measure ty m a = σ.measure ty m a' := l1.2
      have e2 : σ.measurePath ty b m = σ.measurePath ty b' m ∧ σ.measure ty m b = σ.measure ty m b' := l2.2
      rw [w1, w2, ← e1.1, ← e1.2, ← e2.1, ← e2.2]
      exact h
    | index z => exact B.index laws i o base z z h
    | every =>
      rw [observe_every, observe_every] at h ⊢
      obtain ⟨h1, h2, h3⟩ := split_desc _ _ _ _ _ _ (fun x hx => (layoutWords_marks base ty a _ x hx).1)
        (fun x hx => (layoutWords_marks base ty b _ x hx).1) rfl rfl h
      obtain ⟨w1, w2, l1, l2⟩ := B.lookups laws h1
      have e1 : σ.measurePath ty a "len" = σ.measurePath ty a' "len" ∧ σ.measure ty "len" a = σ.measure ty "len" a' := l1.2
      have e2 : σ.measurePath ty b "len" = σ.measurePath ty b' "len" ∧ σ.measure ty "len" b = σ.measure ty "len" b' := l2.2
      rw [w1, w2, ← e1.2, ← e2.2, h1, h2, B.flat laws i o base _ _ h3]
    | group sel =>
      by_cases hs : ∃ lo hi, sel = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval, observe_interval] at h ⊢
        exact B.offsets laws i o base _ _ h
      · have hs' : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi h => hs ⟨lo, hi, h⟩
        rw [observe_group i sel o base ty _ hs', observe_group i sel o base ty _ hs'] at h ⊢
        obtain ⟨m, R, hm, hd⟩ := slotsPart_head i o base ty a (σ.rowSlots ty a sel i)
        obtain ⟨m', R', hm', hd'⟩ := slotsPart_head i o base ty b (σ.rowSlots ty b sel i)
        have h0 := h
        rw [hm, hm'] at h0
        obtain ⟨h1, h2, h3⟩ := split_desc _ _ _ _ _ _ (fun x hx => (layoutWords_marks base ty a _ x hx).1)
          (fun x hx => (layoutWords_marks base ty b _ x hx).1) hd hd' h0
        have h4 : slotsPart σ i o base ty a (σ.rowSlots ty a sel i) =
            slotsPart σ i o base ty b (σ.rowSlots ty b sel i) := by rw [hm, hm', h2, h3]
        obtain ⟨w1, w2, l1, l2⟩ := B.lookups laws h1
        have e1 : σ.rowSlots ty a sel i = σ.rowSlots ty a' sel i := l1.2 i
        have e2 : σ.rowSlots ty b sel i = σ.rowSlots ty b' sel i := l2.2 i
        rw [w1, w2, ← e1, ← e2, h1, B.slots laws i o base _ _ h4]

/-! ## The whole way -/

/-- Two contents that hold the same at a part a typed path reaches in one of
them, each with the same new value at a path at or below the part, have equal
observations after the write where they had before. -/
theorem observe_set (laws : StateLaws σ) {w : Option Owned} {ty : σ.Ty} {r : Path} (hr : Reach σ w ty r) :
    ∀ {A w' A' y : Option Owned} {q : Path}, r <+: q → (w.bind fun x => x.at? r) = (A.bind fun x => x.at? r) →
      Put q y w w' → Put q y A A' → ∀ (i : String → Option Int) (o : ObservationPath) (base : Path),
        observePath σ i o base ty w false = observePath σ i o base ty A false →
          observePath σ i o base ty w' false = observePath σ i o base ty A' false := by
  induction hr with
  | here w ty =>
    intro A w' A' y q _ hv hp hp' i o base _
    rw [bind_at_nil, bind_at_nil] at hv
    subst hv
    have : w' = A' := by
      rcases hp with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3, h4⟩
      · rcases hp' with ⟨_, h5⟩ | ⟨_, _, _, _, h5, _⟩
        · rw [h2, h5]
        · exact absurd h1 h5
      · rcases hp' with ⟨h5, _⟩ | ⟨a1, b1, h5, h6, _, h7⟩
        · exact absurd h5 h3
        · rw [h1] at h5
          cases h5
          rw [h4] at h7
          rw [h2, h6, Option.some.inj h7]
    rw [this]
  | @step a ty el t r hpart _ ih =>
    intro A w' A' y q hpre hv hp hp' i o base h
    have ht := partAt_ne_nil hpart
    obtain ⟨tail, rfl⟩ := hpre
    rw [List.append_assoc] at hp hp'
    have hne : t ++ (r ++ tail) ≠ [] := by simp [ht]
    rcases hp with ⟨h1, _⟩ | ⟨a0, a', h1, h2, _, hset⟩
    · exact absurd h1 hne
    rcases hp' with ⟨h3, _⟩ | ⟨b, b', h3, h4, _, hset'⟩
    · exact absurd h3 hne
    cases h1
    subst h2
    subst h3
    subst h4
    have hv' : ((a.at? t).bind fun x => x.at? r) = ((b.at? t).bind fun x => x.at? r) := by
      rw [Option.bind_some, Option.bind_some, rel_at?_append, rel_at?_append] at hv
      exact hv
    have B : Both σ ty t el a b a' b' := ⟨hpart, keeps_of_setAt laws ty ht hset, keeps_of_setAt laws ty ht hset',
      fun i o base => ih (List.prefix_append r tail) hv' (put_child ht hset) (put_child ht hset') i o base⟩
    refine B.observe laws (fun hab => ?_) i o base h
    rw [hab, hset'] at hset
    exact (Option.some.inj hset).symm

/-! ## The elements of a range -/

/-- What a write below one selected element keeps of a range's contents. -/
structure Slots (n : Nat) (a a' : Owned) : Prop where
  count : a'.partCount = a.partCount
  tag : a'.tag? = a.tag?
  other : ∀ j, j ≠ n → a'.at? [j] = a.at? [j]

theorem slots_of_setAt {n : Nat} {q : Path} {y : Option Owned} {a b : Owned} (h : a.setAt (n :: q) y = some b) :
    Slots n a b := by
  refine ⟨(setAt_shape h).2.symm, (setAt_shape h).1.symm, fun j hj => ?_⟩
  refine (Owned.setAt_reads q n a b y h).2 [j] (fun hp => ?_) fun hp => ?_
  · obtain ⟨s, hs⟩ := hp
    exact hj (List.cons.inj hs).1.symm
  · obtain ⟨s, hs⟩ := hp
    exact hj (List.cons.inj hs).1

theorem range_steps (laws : StateLaws σ) {ty e : σ.Ty} (he : σ.element ty = some e) :
    (∀ f, σ.field ty f = none) ∧ ∀ (a : Owned) u f vs k el, σ.variants ty = some vs →
      σ.payloadField ty u f = some (k, el) → (a.tag?.isSome && indexIn u vs == a.tag?) = false := by
  have hel : (σ.element ty).isSome = true := by rw [he]; rfl
  refine ⟨fun f => ?_, fun a u f vs k el hv hf => ?_⟩
  · cases hf : σ.field ty f with
    | none => rfl
    | some x =>
      have hp : ObservationStep.part σ (.agg false 0 .nil) ty (.field f) = some ([x.1], x.2) := by
        simp only [ObservationStep.part, hf, Option.map_some]
      obtain ⟨_, h⟩ := (step_apart laws hp).2.2 hel
      cases h
  · cases hc : (a.tag?.isSome && indexIn u vs == a.tag?) with
    | false => rfl
    | true =>
      have hp : ObservationStep.part σ a ty (.payload u f) = some ([k], el) := by
        simp only [ObservationStep.part, hv, hf]
        exact ite_eq_left hc
      obtain ⟨_, h⟩ := (step_apart laws hp).2.2 hel
      cases h

theorem range_blocks (i : String → Option Int) (o : ObservationPath) (base : Path) {ty e : σ.Ty}
    (he : σ.element ty = some e) (a : Owned) :
    ∃ m U k, Blocks base (fun n => [n])
      (fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) true) (fun _ => []) m U k := by
  let k : Nat → Option Nat := fun j => if 0 ≤ Int.ofNat j ∧ (Int.ofNat j).toNat < a.partCount then
    some (Int.ofNat j).toNat else none
  refine ⟨fun j => { absentPart base with number := (k j).map Int.ofNat },
    fun j => match k j with
      | some n => observePath σ i o (base ++ [n]) e (a.at? [n]) false
      | none => [], k, ?_, fun _ _ h => (nomatch h), fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro j
    try dsimp only
    rw [observe_slot i _ o base ty e a he]
    have hk : (if 0 ≤ Int.ofNat j ∧ (Int.ofNat j).toNat < a.partCount then
        some (Int.ofNat j).toNat else none) = k j := rfl
    rw [hk]
    cases k j <;> rfl
  · intro j hj
    try dsimp only
    rw [hj]
  · intro j n hj x hx
    try dsimp only at hx
    rw [hj] at hx
    exact observe_prefix i o _ _ _ x hx
  · intro j n _ j' x hx hpre
    rw [List.nil_append, List.mem_singleton] at hx
    rw [hx] at hpre
    exact not_below base n [] hpre

/-- `observe_set` for the contents of a range: a write at or below the
element `n` of both, the observations below that element being kept equal. -/
theorem observe_range_set (laws : StateLaws σ) {ty e : σ.Ty} (he : σ.element ty = some e) {n : Nat} {a b a' b' : Owned}
    (hc : a.partCount = b.partCount) (S : Slots n a a') (S' : Slots n b b')
    (child : ∀ (i : String → Option Int) (o : ObservationPath) (base : Path),
      observePath σ i o base e (a.at? [n]) false = observePath σ i o base e (b.at? [n]) false →
        observePath σ i o base e (a'.at? [n]) false = observePath σ i o base e (b'.at? [n]) false)
    (i : String → Option Int) (o : ObservationPath) (base : Path)
    (h : observePath σ i o base ty (some a) true = observePath σ i o base ty (some b) true) :
    observePath σ i o base ty (some a') true = observePath σ i o base ty (some b') true := by
  have hc' : a'.partCount = b'.partCount := by rw [S.count, S'.count, hc]
  have under : ∀ (o : ObservationPath) (base : Path) (j : Nat),
      observePath σ i o base e (a.at? [j]) false = observePath σ i o base e (b.at? [j]) false →
        observePath σ i o base e (a'.at? [j]) false = observePath σ i o base e (b'.at? [j]) false := by
    intro o base j hj
    by_cases hjn : j = n
    · subst hjn
      exact child i o base hj
    · rw [S.other j hjn, S'.other j hjn]
      exact hj
  have hat : ∀ (o : ObservationPath) (z z' : Int),
      observePath σ i (.index z :: o) base ty (some a) true = observePath σ i (.index z' :: o) base ty (some b) true →
      observePath σ i (.index z :: o) base ty (some a') true =
        observePath σ i (.index z' :: o) base ty (some b') true := by
    intro o z z' hz
    rw [observe_slot i z o base ty e a he, observe_slot i z' o base ty e b he] at hz
    rw [observe_slot i z o base ty e a' he, observe_slot i z' o base ty e b' he, S.count, S'.count]
    revert hz
    generalize (if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none) = k
    generalize (if 0 ≤ z' ∧ z'.toNat < b.partCount then some z'.toNat else none) = k'
    intro hz
    cases k with
    | none =>
      cases k' with
      | none => rfl
      | some _ => exact nomatch congrArg ObservedPart.number (List.cons.inj hz).1
    | some k =>
      cases k' with
      | none => exact nomatch congrArg ObservedPart.number (List.cons.inj hz).1
      | some k' =>
        dsimp only at hz ⊢
        obtain ⟨h1, h2⟩ := List.cons.inj hz
        have hkk : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number h1))
        subst hkk
        rw [under o _ k h2]
  have hflat : ∀ (o : ObservationPath) (l l' : List Nat),
      (l.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some a) true) =
        (l'.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some b) true) →
      (l.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some a') true) =
        l'.flatMap fun j => observePath σ i (.index (Int.ofNat j) :: o) base ty (some b') true := by
    intro o l l' hl
    obtain ⟨_, _, _, Ba⟩ := range_blocks i o base he a
    obtain ⟨_, _, _, Bb⟩ := range_blocks i o base he b
    exact flat_transfer Ba Bb (fun j j' hj => hat o _ _ hj) l l' hl
  have hoff : ∀ (o : ObservationPath) (l : Option (List Nat)),
      offsetsPart σ i o base ty a true l = offsetsPart σ i o base ty b true l →
      offsetsPart σ i o base ty a' true l = offsetsPart σ i o base ty b' true l := by
    intro o l hl
    cases l with
    | none => rfl
    | some l => exact congrArg (List.cons _) (hflat o l l (List.cons.inj hl).2)
  obtain ⟨hfield, hpay⟩ := range_steps laws he
  cases o with
  | nil =>
    rw [observe_elements i base ty e a he, observe_elements i base ty e b he, ← hc] at h
    rw [observe_elements i base ty e a' he, observe_elements i base ty e b' he, ← hc', S.count]
    refine List.map_congr_left fun j hj => ?_
    have h1 : a.at? [j] = b.at? [j] :=
      congrArg ObservedPart.value (List.map_inj_left.1 h j hj)
    have h2 := under [] base j (by rw [h1])
    rw [observe_nil, observe_nil] at h2
    have h3 : a'.at? [j] = b'.at? [j] := congrArg ObservedPart.value (List.cons.inj h2).1
    rw [h3]
  | cons s' o =>
    cases s' with
    | missing => rw [observe_missing, observe_missing]
    | field f =>
      rw [observePath, observePath]
      simp only [hfield f]
    | payload u f =>
      have ht : (some a').bind Owned.tag? = (some a).bind Owned.tag? := S.tag
      have ht' : (some b').bind Owned.tag? = (some b).bind Owned.tag? := S'.tag
      cases hv : σ.variants ty with
      | none =>
        rw [observePath, observePath] at h ⊢
        simp only [hv] at h ⊢
        rw [ht, ht']
        exact h
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath, observePath] at h ⊢
          simp only [hv, hf] at h ⊢
          rw [ht, ht']
          exact h
        | some x =>
          obtain ⟨k, el⟩ := x
          have hp : ∀ c : Owned, (((some c).bind Owned.tag?).isSome && indexIn u vs == (some c).bind Owned.tag?) = false :=
            fun c => hpay c u f vs k el hv hf
          rw [observePath, observePath] at h ⊢
          simp only [hv, hf, hp, Bool.false_eq_true, ite_false] at h ⊢
          rw [ht, ht']
          exact h
    | measure m =>
      rw [observe_measure_range, observe_measure_range, hc']
    | index z => exact hat o z z h
    | every =>
      rw [observe_every_range, observe_every_range] at h ⊢
      have h1 := hflat o _ _ (List.cons.inj h).2
      rw [S.count, S'.count, h1, hc]
    | group sel =>
      by_cases hs : ∃ lo hi, sel = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval, observe_interval] at h ⊢
        exact hoff o _ h
      · have hs' : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi h => hs ⟨lo, hi, h⟩
        rw [observe_group_range i sel o base ty _ hs', observe_group_range i sel o base ty _ hs'] at h ⊢
        rw [← laws.projection_row_slots ty e a b sel i he hc] at h
        rw [laws.projection_row_slots ty e a' a sel i he S.count,
          laws.projection_row_slots ty e b' a sel i he (S'.count.trans hc.symm)]
        exact hoff o _ h

/-- `observe_terminal` for a range: the first step selects an element. -/
theorem range_terminal (laws : StateLaws σ) (i : String → Option Int) {ty e : σ.Ty} (he : σ.element ty = some e)
    (a : Owned) (o : ObservationPath) (hm : ∀ m, ObservationStep.measure m ∉ o) :
    ∀ x ∈ observePath σ i o [] ty (some a) true, x.support = false →
      ∃ n r, x.path = n :: r ∧ Reach σ (a.at? [n]) e r ∧ x.value = (a.at? [n]).bind fun c => c.at? r := by
  intro x hx hsup
  have hno : ∀ y : ObservedPart, y.support = true → x = y → False := by
    intro y hy he
    rw [he, hy] at hsup
    cases hsup
  have hindex : ∀ (o : ObservationPath) z, (∀ m, ObservationStep.measure m ∉ o) →
      x ∈ observePath σ i (.index z :: o) [] ty (some a) true →
      ∃ n r, x.path = n :: r ∧ Reach σ (a.at? [n]) e r ∧ x.value = (a.at? [n]).bind fun c => c.at? r := by
    intro o z ho hy
    rw [observe_slot i z o [] ty e a he] at hy
    split at hy
    · next n _ =>
      rcases List.mem_cons.1 hy with h | h
      · exact (hno _ rfl h).elim
      · obtain ⟨r, h1, h2, h3, _⟩ := observe_terminal i o _ _ _ ho x h hsup
        exact ⟨n, r, h1, h2, h3⟩
    · exact (hno _ rfl (List.mem_singleton.1 hy)).elim
  obtain ⟨hfield, hpay⟩ := range_steps laws he
  cases o with
  | nil =>
    rw [observe_elements i [] ty e a he] at hx
    obtain ⟨n, _, hn⟩ := List.mem_map.1 hx
    rw [← hn]
    exact ⟨n, [], rfl, .here _ _, (bind_at_nil _).symm⟩
  | cons s' o =>
    have ho : ∀ m, ObservationStep.measure m ∉ o := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hoff : ∀ off, x ∈ offsetsPart σ i o [] ty a true off →
        ∃ n r, x.path = n :: r ∧ Reach σ (a.at? [n]) e r ∧ x.value = (a.at? [n]).bind fun c => c.at? r := by
      intro off hy
      cases off with
      | none => exact (hno _ rfl (List.mem_singleton.1 hy)).elim
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact (hno _ rfl h).elim
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
          exact hindex o _ ho hj
    cases s' with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact (hno _ rfl hx).elim
    | field f =>
      rw [observePath] at hx
      simp only [hfield f, List.mem_singleton] at hx
      exact (hno _ rfl hx).elim
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [observePath] at hx
        simp only [hv, List.mem_singleton] at hx
        exact (hno _ rfl hx).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath] at hx
          simp only [hv, hf, List.mem_singleton] at hx
          exact (hno _ rfl hx).elim
        | some y =>
          obtain ⟨k, el⟩ := y
          have hp : (((some a).bind Owned.tag?).isSome && indexIn u vs == (some a).bind Owned.tag?) = false :=
            hpay a u f vs k el hv hf
          rw [observePath] at hx
          simp only [hv, hf, hp, Bool.false_eq_true, ite_false, List.mem_singleton] at hx
          exact (hno _ rfl hx).elim
    | measure m => exact absurd List.mem_cons_self (hm m)
    | index z => exact hindex o z ho hx
    | every =>
      rw [observe_every_range] at hx
      rcases List.mem_cons.1 hx with h | h
      · exact (hno _ rfl h).elim
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
        exact hindex o _ ho hj
    | group sel =>
      by_cases hs : ∃ lo hi, sel = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hs
        rw [observe_interval] at hx
        exact hoff _ hx
      · rw [observe_group_range i sel o [] ty a fun lo hi h => hs ⟨lo, hi, h⟩] at hx
        exact hoff _ hx

end Writes
end StateProof
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.StateProof.Writes
theorem words_eq {D D' : List ObservedPart} {m m' : ObservedPart} {R R' : List ObservedPart}
    (hD : ∀ x ∈ D, x.descriptor = true) (hD' : ∀ x ∈ D', x.descriptor = true)
    (hm : m.descriptor = false)
    (hm' : m'.descriptor = false) (h : D ++ m :: R = D' ++ m' :: R') : D = D' ∧ m = m' ∧ R = R' :=
  split_desc _ _ _ _ _ _ hD hD' hm hm' h
end Kernel.StateProof.Writes
