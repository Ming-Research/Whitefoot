module

public import Whitefoot.StateProof.Writes.Observations

/-!
# Two contents alike at each observed part are observed alike

An observation reads a content at the parts it lists: the shapes of the
values above each part, the value of a part it ends at or of a word of a
layout, and the shape of a part it only passes (`Alike`). So where a second
content is alike at each part a first one's observation lists, the second's
observation is the first's (`observe_alike`), and so for the elements of a
range, whose number is the range's own (`observe_alike_range`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallWrites

open Writes

variable {σ : StateSetting}

/-- Whether two contents are alike as far as an observed part reads them: of
the length an element is looked up by, both admit the position or neither
does. -/
def Alike (A B : Option Owned) (part : ObservedPart) : Prop :=
  (∀ y : Path, y <+: part.path → (part.lookup.isSome = true → y ≠ part.path) → shapeAt A y = shapeAt B y) ∧
    (part.lookup = none → part.prefixOnly = false →
      (A.bind fun x => x.at? part.path) = B.bind fun x => x.at? part.path) ∧
    ∀ z b, part.lookup = some (z, b) →
      lengthAdmits (A.bind fun x => x.at? part.path) z = lengthAdmits (B.bind fun x => x.at? part.path) z

theorem Alike.symm {A B : Option Owned} {part : ObservedPart} (h : Alike A B part) : Alike B A part :=
  ⟨fun y hy hn => (h.1 y hy hn).symm, fun hl hp => (h.2.1 hl hp).symm, fun z b hl => (h.2.2 z b hl).symm⟩

theorem not_marked {part : ObservedPart} (hl : part.lookup = none) {P : Prop} (h : part.lookup.isSome = true) : P := by
  rw [hl] at h
  cases h

theorem alike_of_partAlike {A B : Option Owned} {part : ObservedPart} (h : partAlike A B part = true) :
    Alike A B part := by
  unfold partAlike at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have strict : ∀ y : Path, y <+: part.path → y ≠ part.path → shapeAt A y = shapeAt B y := by
    intro y hy he
    have hlt : y.length < part.path.length := by
      rcases Nat.lt_or_ge y.length part.path.length with h3 | h3
      · exact h3
      · exact absurd (hy.eq_of_length (Nat.le_antisymm hy.length_le h3)) he
    have h3 : (Kernel.shapeAt A (part.path.take y.length) == Kernel.shapeAt B (part.path.take y.length)) = true :=
      List.all_eq_true.1 h1 y.length (List.mem_range.2 hlt)
    rw [← List.prefix_iff_eq_take.1 hy] at h3
    exact beq_iff_eq.1 h3
  cases hl : part.lookup with
  | some k =>
    obtain ⟨z, b⟩ := k
    rw [hl] at h2
    refine ⟨fun y hy hn => strict y hy (hn (by rw [hl]; rfl)), fun h => ?_, fun z' b' h => ?_⟩
    · rw [hl] at h
      cases h
    · rw [hl] at h
      cases h
      exact beq_iff_eq.1 h2
  | none =>
    rw [hl] at h2
    have hv : part.prefixOnly = false → (A.bind fun x => x.at? part.path) = B.bind fun x => x.at? part.path := by
      intro hp
      dsimp only at h2
      rw [hp] at h2
      exact of_decide_eq_true h2
    refine ⟨fun y hy _ => ?_, fun _ => hv, fun z b h => ?_⟩
    · by_cases he : y = part.path
      · rw [he]
        cases hp : part.prefixOnly with
        | true =>
          dsimp only at h2
          rw [hp] at h2
          exact beq_iff_eq.1 h2
        | false =>
          unfold Kernel.shapeAt
          rw [hv hp]
      · exact strict y hy he
    · rw [hl] at h
      cases h

/-- A value with parts is no length. -/
theorem admits_shape {w : Owned} {x : Path} (h : (Kernel.shapeAt (some w) x).join.isSome = true) (z : Int) :
    lengthAdmits (w.at? x) z = false := by
  unfold Kernel.shapeAt at h
  rw [Option.bind_some] at h
  cases hx : w.at? x with
  | none => rfl
  | some v =>
    rw [hx] at h
    cases v with
    | agg _ _ _ => rfl
    | keyed _ => rfl
    | _ => cases h

/-- Nothing lies below a length. -/
theorem admits_above {w v : Owned} {x t : Path} (h : w.at? (x ++ t) = some v) (ht : t ≠ []) (z : Int) :
    lengthAdmits (w.at? x) z = false := by
  rw [rel_at?_append] at h
  cases hx : w.at? x with
  | none => rfl
  | some y =>
    rw [hx] at h
    cases y with
    | int _ _ _ =>
      cases t with
      | nil => exact absurd rfl ht
      | cons k t => simp [Owned.at?] at h
    | _ => rfl

theorem shape_parts {a b : Owned} (h : a.shape = b.shape) : a.tag? = b.tag? ∧ a.partCount = b.partCount := by
  cases a <;> cases b <;> simp_all [Owned.shape, Owned.tag?, Owned.partCount]

theorem shape_tag {a : Owned} (h : a.shape.isSome = true) : ∃ t, a.tag? = some t := by
  cases a with
  | agg _ t _ => exact ⟨t, rfl⟩
  | _ => cases h

theorem at_append (w : Option Owned) (p q : Path) :
    (w.bind fun x => x.at? (p ++ q)) = (w.bind fun x => x.at? p).bind fun x => x.at? q := by
  cases w with
  | none => rfl
  | some w => exact rel_at?_append w p q

/-- Alike layout words give one layout. -/
theorem words_alike (laws : StateLaws σ) {A B : Option Owned} {base : Path} {ty : σ.Ty} {a b : Owned}
    (hA : (A.bind fun x => x.at? base) = some a) (hB : (B.bind fun x => x.at? base) = some b)
    (hs : a.shape = b.shape) (q : LayoutQuery)
    (H : ∀ x ∈ layoutWords σ false base ty (some a) q, Alike A B x) :
    SameLayout σ ty a b q ∧ layoutWords σ false base ty (some b) q = layoutWords σ false base ty (some a) q := by
  rw [layoutWords_list] at H
  obtain ⟨hl, hw⟩ := layout_listed laws (shape_parts hs).1 (shape_parts hs).2 (q := q) (ty := ty) (b := b) (a := a) (by
    intro p hp
    obtain ⟨_, g1, g2⟩ := H _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    dsimp only at g1 g2
    rw [at_append, at_append, hA, hB] at g1 g2
    cases h0 : lookupOf σ ty a q p with
    | none =>
      have hv : a.at? p = b.at? p := g1 h0 rfl
      exact ⟨(lookupOf_same laws ty b a q p hv.symm).trans h0, listedValue_same laws ty b a q p hv.symm⟩
    | some k =>
      rw [← h0]
      exact lookupOf_admits laws ty a b q p h0 (g2 k.1 k.2 h0))
  exact ⟨hl, hw base⟩

/-- One index of a value, at the content under it. -/
theorem index_alike (laws : StateLaws σ) (i : String → Option Int) {o : ObservationPath} {A B : Option Owned}
    {base : Path} {ty : σ.Ty} {a b : Owned} (hA : (A.bind fun x => x.at? base) = some a)
    (hB : (B.bind fun x => x.at? base) = some b) (hs : a.shape = b.shape)
    (under : ∀ (q : Path) (el : σ.Ty),
      (∀ part ∈ observePath σ i o (base ++ q) el (a.at? q) false, Alike A B part) →
      observePath σ i o (base ++ q) el (b.at? q) false = observePath σ i o (base ++ q) el (a.at? q) false)
    (z : Int) (H : ∀ part ∈ observePath σ i (.index z :: o) base ty (some a) false, Alike A B part) :
    observePath σ i (.index z :: o) base ty (some b) false =
      observePath σ i (.index z :: o) base ty (some a) false := by
  cases he : σ.element ty with
  | none => rw [step_index_none i z o base ty _ _ he, step_index_none i z o base ty _ _ he]
  | some el =>
    rw [observe_index i z o base ty el a he] at H
    rw [observe_index i z o base ty el a he, observe_index i z o base ty el b he]
    obtain ⟨hl, hw⟩ := words_alike laws hA hB hs (ty := ty) (.slot z) fun x hx => H x (List.mem_append_left _ hx)
    have hslot : σ.slot ty a z = σ.slot ty b z := hl.2
    have hw' : slotWords σ base ty b z = slotWords σ base ty a z := hw
    rw [hw', ← hslot]
    cases hk : σ.slot ty a z with
    | none => rfl
    | some k =>
      rw [hk] at H
      dsimp only at H ⊢
      rw [under _ el fun part hp => H part (List.mem_append_right _ (List.mem_cons_of_mem _ hp))]

theorem flat_congr {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flat_congr l.1 fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **Contents alike at each part one observes** are observed alike. -/
theorem observe_alike (laws : StateLaws σ) (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path)
    (ty : σ.Ty) {A B : Option Owned},
    (∀ part ∈ observePath σ i o base ty (A.bind fun x => x.at? base) false, Alike A B part) →
    observePath σ i o base ty (B.bind fun x => x.at? base) false =
      observePath σ i o base ty (A.bind fun x => x.at? base) false := by
  intro o
  induction o with
  | nil =>
    intro base ty A B H
    rw [observe_nil] at H
    have h := (H _ List.mem_cons_self).2.1 rfl rfl
    dsimp only at h
    rw [h]
  | cons s o ih =>
    intro base ty A B H
    obtain ⟨part, hm, hl, r, hr⟩ := observe_head i (s :: o) base ty (A.bind fun x => x.at? base)
    have hsh : shapeAt A base = shapeAt B base := (H part hm).1 base ⟨r, hr.symm⟩ (not_marked hl)
    unfold shapeAt at hsh
    have under : ∀ (q : Path) (el : σ.Ty),
        (∀ part ∈ observePath σ i o (base ++ q) el ((A.bind fun x => x.at? base).bind fun x => x.at? q) false,
          Alike A B part) →
        observePath σ i o (base ++ q) el ((B.bind fun x => x.at? base).bind fun x => x.at? q) false =
          observePath σ i o (base ++ q) el ((A.bind fun x => x.at? base).bind fun x => x.at? q) false := by
      intro q el h
      rw [← at_append] at h
      rw [← at_append, ← at_append]
      exact ih (base ++ q) el h
    clear hm hr hl
    cases hA : (A.bind fun x => x.at? base) with
    | none =>
      rw [hA] at hsh
      cases hB : (B.bind fun x => x.at? base) with
      | none => rfl
      | some b =>
        rw [hB] at hsh
        cases hsh
    | some a =>
      rw [hA] at hsh
      cases hB : (B.bind fun x => x.at? base) with
      | none =>
        rw [hB] at hsh
        cases hsh
      | some b =>
        rw [hB] at hsh
        have hs : a.shape = b.shape := Option.some.inj hsh
        obtain ⟨htag, _⟩ := shape_parts hs
        rw [hA, hB] at under
        rw [hA] at H
        have under' : ∀ (q : Path) (el : σ.Ty),
            (∀ part ∈ observePath σ i o (base ++ q) el (a.at? q) false, Alike A B part) →
            observePath σ i o (base ++ q) el (b.at? q) false = observePath σ i o (base ++ q) el (a.at? q) false := under
        have hindex := fun z => index_alike laws i (o := o) (ty := ty) hA hB hs under' z
        have hwords := words_alike laws hA hB hs (ty := ty)
        have hoffsets : ∀ l : Option (List Nat × Option Nat), (∀ part ∈ offsetsPart σ i o base ty a false l, Alike A B part) →
            offsetsPart σ i o base ty b false l = offsetsPart σ i o base ty a false l := by
          intro l hl
          cases l with
          | none => rfl
          | some l =>
            unfold offsetsPart at hl ⊢
            dsimp only at hl ⊢
            rw [flat_congr l.1 fun j hj => hindex (Int.ofNat j) fun part hp =>
              hl part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hj, hp⟩))]
        have hstored : ∀ k, (∀ part ∈ storedParts σ i o base ty (some a) false k, Alike A B part) →
            storedParts σ i o base ty (some b) false k = storedParts σ i o base ty (some a) false k := by
          intro k hk
          cases he : σ.element ty with
          | none => rw [stored_none i o base ty _ _ k he, stored_none i o base ty _ _ k he]
          | some el =>
            rw [stored_whole i o base ty el a k he] at hk
            rw [stored_whole i o base ty el b k he, stored_whole i o base ty el a k he]
            exact congrArg (List.cons _) (under' _ el fun part hp => hk part (List.mem_cons_of_mem _ hp))
        have hslots : ∀ l : Option (List Nat × Option Nat), (∀ part ∈ slotsPart σ i o base ty a l, Alike A B part) →
            slotsPart σ i o base ty b l = slotsPart σ i o base ty a l := by
          intro l hl
          cases l with
          | none => rfl
          | some l =>
            exact congrArg (List.cons _) (flat_congr l.1 fun k hk => hstored k fun part hp =>
              hl part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, hk, hp⟩)))
        cases s with
        | missing => rw [observe_missing, observe_missing]
        | field f =>
          cases hf : σ.field ty f with
          | none =>
            rw [observePath, observePath]
            simp only [hf]
          | some e =>
            rw [observe_field i f o base ty e.2 e.1 _ hf] at H
            rw [observe_field i f o base ty e.2 e.1 _ hf, observe_field i f o base ty e.2 e.1 _ hf]
            exact under' [e.1] e.2 H
        | payload u f =>
          have ht : (some b).bind Owned.tag? = (some a).bind Owned.tag? := htag.symm
          cases hv : σ.variants ty with
          | none =>
            rw [observePath, observePath]
            simp only [hv]
            rw [ht]
          | some vs =>
            cases hf : σ.payloadField ty u f with
            | none =>
              rw [observePath, observePath]
              simp only [hv, hf]
              rw [ht]
            | some e =>
              rw [observe_payload i u f o base ty e.2 e.1 vs _ hv hf] at H
              rw [observe_payload i u f o base ty e.2 e.1 vs _ hv hf, observe_payload i u f o base ty e.2 e.1 vs _ hv hf, ht]
              by_cases hc : (((some a).bind Owned.tag?).isSome && indexIn u vs == (some a).bind Owned.tag?) = true
              · rw [ite_eq_left hc] at H
                rw [ite_eq_left hc, ite_eq_left hc]
                exact congrArg (List.cons _) (under' [e.1] e.2 fun part hp => H part (List.mem_cons_of_mem _ hp))
              · rw [ite_eq_right hc, ite_eq_right hc]
        | measure m =>
          rw [observe_measure] at H
          rw [observe_measure, observe_measure]
          obtain ⟨hl, hw⟩ := hwords (.measure m) fun x hx => H x (List.mem_append_left _ hx)
          have hl' : σ.measurePath ty a m = σ.measurePath ty b m ∧ σ.measure ty m a = σ.measure ty m b := hl.2
          rw [hw, ← hl'.1, ← hl'.2]
        | index z => exact hindex z H
        | every =>
          rw [observe_every] at H
          rw [observe_every, observe_every]
          obtain ⟨hl, hw⟩ := hwords (.measure "len") fun x hx => H x (List.mem_append_left _ hx)
          have hl' : σ.measurePath ty a "len" = σ.measurePath ty b "len" ∧ σ.measure ty "len" a = σ.measure ty "len" b :=
            hl.2
          rw [hw, ← hl'.2, flat_congr _ fun j hj => hindex (Int.ofNat j) fun part hp =>
            H part (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hj, hp⟩)))]
        | group sel picks =>
          by_cases hi : ∃ lo hi, sel = .interval lo hi
          · obtain ⟨lo, hi, rfl⟩ := hi
            rw [observe_interval] at H
            rw [observe_interval, observe_interval]
            exact hoffsets _ H
          · have hi' : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi' h => hi ⟨lo, hi', h⟩
            rw [observe_group i sel picks o base ty _ hi'] at H
            rw [observe_group i sel picks o base ty _ hi', observe_group i sel picks o base ty _ hi']
            obtain ⟨hl, hw⟩ := hwords (.group i sel) fun x hx => H x (List.mem_append_left _ hx)
            have hl' : σ.rowSlots ty a sel i = σ.rowSlots ty b sel i := group_slots hl
            rw [hw, ← hl', hslots _ fun x hx => H x (List.mem_append_right _ hx)]

/-- An observation of a whole content. -/
theorem observe_alike_whole (laws : StateLaws σ) (i : String → Option Int) (o : ObservationPath) (ty : σ.Ty)
    {A B : Option Owned} (H : ∀ part ∈ observePath σ i o [] ty A false, Alike A B part) :
    observePath σ i o [] ty B false = observePath σ i o [] ty A false := by
  have h := observe_alike laws i o [] ty (A := A) (B := B)
  rw [bind_at_nil, bind_at_nil] at h
  exact h H

/-- The elements of a range alike at each part one observes are observed
alike, where they are as many. -/
theorem observe_alike_range (laws : StateLaws σ) (i : String → Option Int) (o : ObservationPath) {ty el : σ.Ty}
    (he : σ.element ty = some el) {a b : Owned} (hs : a.shape = b.shape)
    (H : ∀ part ∈ observePath σ i o [] ty (some a) true, part.path ≠ [] → Alike (some a) (some b) part) :
    observePath σ i o [] ty (some b) true = observePath σ i o [] ty (some a) true := by
  obtain ⟨htag, hcount⟩ := shape_parts hs
  have under : ∀ (rest : ObservationPath) (k : Nat) (el : σ.Ty),
      (∀ part ∈ observePath σ i rest [k] el (a.at? [k]) false, part.path ≠ [] → Alike (some a) (some b) part) →
      observePath σ i rest [k] el (b.at? [k]) false = observePath σ i rest [k] el (a.at? [k]) false := by
    intro rest k el h
    refine observe_alike laws i rest [k] el (A := some a) (B := some b) fun part hp => h part hp fun hn => ?_
    have h1 := observe_prefix i rest [k] el (a.at? [k]) part hp
    rw [hn] at h1
    exact absurd (List.prefix_nil.1 h1) (List.cons_ne_nil _ _)
  cases o with
  | nil =>
    rw [observe_elements i [] ty el a he] at H
    rw [observe_elements i [] ty el a he, observe_elements i [] ty el b he, ← hcount]
    apply List.map_congr_left
    intro k hk
    have h := (H _ (List.mem_map.2 ⟨k, hk, rfl⟩) (List.cons_ne_nil _ _)).2.1 rfl rfl
    have h' : a.at? [k] = b.at? [k] := h
    rw [h']
  | cons s o =>
    have hindex : ∀ z, (∀ part ∈ observePath σ i (.index z :: o) [] ty (some a) true, part.path ≠ [] →
        Alike (some a) (some b) part) →
        observePath σ i (.index z :: o) [] ty (some b) true = observePath σ i (.index z :: o) [] ty (some a) true := by
      intro z h
      rw [observe_slot i z o [] ty el a he] at h
      rw [observe_slot i z o [] ty el a he, observe_slot i z o [] ty el b he, ← hcount]
      by_cases hc : 0 ≤ z ∧ z.toNat < a.partCount
      · rw [ite_eq_left hc] at h
        rw [ite_eq_left hc]
        dsimp only at h ⊢
        exact congrArg (List.cons _) (under o z.toNat el fun part hp => h part (List.mem_cons_of_mem _ hp))
      · rw [ite_eq_right hc]
    have hoffsets : ∀ l : Option (List Nat × Option Nat), (∀ part ∈ offsetsPart σ i o [] ty a true l, part.path ≠ [] →
        Alike (some a) (some b) part) → offsetsPart σ i o [] ty b true l = offsetsPart σ i o [] ty a true l := by
      intro l hl
      cases l with
      | none => rfl
      | some l =>
        unfold offsetsPart at hl ⊢
        dsimp only at hl ⊢
        rw [flat_congr l.1 fun j hj => hindex (Int.ofNat j) fun part hp =>
          hl part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hj, hp⟩))]
    obtain ⟨hfield, hpay⟩ := range_steps laws he
    cases s with
    | missing => rw [observe_missing, observe_missing]
    | field f =>
      rw [observePath, observePath]
      simp only [hfield f]
    | payload u f =>
      have ht : (some b).bind Owned.tag? = (some a).bind Owned.tag? := htag.symm
      rw [observePath, observePath]
      dsimp only
      rw [ht]
      cases hv : σ.variants ty with
      | none => rfl
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none => rfl
        | some e =>
          have hn : (((some a).bind Owned.tag?).isSome && indexIn u vs == (some a).bind Owned.tag?) = false :=
            hpay a u f vs e.1 e.2 hv hf
          simp only [hn, Bool.false_eq_true, ↓reduceIte]
    | measure m =>
      rw [observe_measure_range, observe_measure_range, hcount]
    | index z => exact hindex z H
    | every =>
      rw [observe_every_range] at H
      rw [observe_every_range, observe_every_range, ← hcount, flat_congr _ fun j hj => hindex (Int.ofNat j) fun part hp =>
        H part (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, hj, hp⟩))]
    | group sel picks =>
      by_cases hi : ∃ lo hi, sel = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := hi
        rw [observe_interval] at H
        rw [observe_interval, observe_interval]
        exact hoffsets _ H
      · have hi' : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi' h => hi ⟨lo, hi', h⟩
        rw [observe_group_range i sel picks o [] ty _ hi'] at H
        rw [observe_group_range i sel picks o [] ty _ hi', observe_group_range i sel picks o [] ty _ hi',
          ← laws.projection_row_slots ty el a b sel i he hcount]
        exact hoffsets _ H

/-- An observation that shows contents at the place it starts from takes no
step. -/
theorem terminal_whole (laws : StateLaws σ) (i : String → Option Int) : ∀ (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned), ∀ x ∈ observePath σ i o base ty w false, x.support = false → x.path = base → o = []
  | [], _, _, _, _, _, _, _ => rfl
  | s :: o, base, ty, w, x, hx, hsup, hpath => by
    exfalso
    have hno : ∀ y : ObservedPart, y.support = true → x = y → False := by
      intro y hy he
      rw [he, hy] at hsup
      cases hsup
    have hbelow : ∀ (t : Path) (el : σ.Ty) (w' : Option Owned), t ≠ [] →
        x ∈ observePath σ i o (base ++ t) el w' false → False := by
      intro t el w' ht h
      have h1 := observe_prefix i o _ _ _ x h
      rw [hpath] at h1
      have h2 := h1.length_le
      rw [List.length_append] at h2
      have h3 := List.length_pos_iff.2 ht
      omega
    have hindex : ∀ z a, x ∈ observePath σ i (.index z :: o) base ty (some a) false → False := by
      intro z a hy
      cases he : σ.element ty with
      | none =>
        rw [step_index_none i z o base ty _ _ he, List.mem_singleton] at hy
        exact hno _ rfl hy
      | some el =>
        rw [observe_index i z o base ty el a he] at hy
        rcases List.mem_append.1 hy with h | h
        · exact hno x (layoutWords_marks base ty a (.slot z) x h).2 rfl
        · cases hk : σ.slot ty a z with
          | none =>
            rw [hk] at h
            exact hno _ rfl (List.mem_singleton.1 h)
          | some k =>
            rw [hk] at h
            rcases List.mem_cons.1 h with h | h
            · exact hno _ rfl h
            · exact hbelow _ _ _ (slotPath_ne_nil _ _) h
    have hoff : ∀ a off, x ∈ offsetsPart σ i o base ty a false off → False := by
      intro a off hy
      cases off with
      | none => exact hno _ rfl (List.mem_singleton.1 hy)
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact hno _ rfl h
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
          exact hindex _ a hj
    have hslots : ∀ a ks, x ∈ slotsPart σ i o base ty a ks → False := by
      intro a ks hy
      cases ks with
      | none => exact hno _ rfl (List.mem_singleton.1 hy)
      | some l =>
        rcases List.mem_cons.1 hy with h | h
        · exact hno _ rfl h
        · obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
          cases he : σ.element ty with
          | none =>
            rw [stored_none i o base ty _ _ _ he, List.mem_singleton] at hk
            exact hno _ rfl hk
          | some el =>
            rw [stored_whole i o base ty el a k he] at hk
            rcases List.mem_cons.1 hk with h | h
            · exact hno _ rfl h
            · exact hbelow _ _ _ (slotPath_ne_nil _ _) h
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact hno _ rfl hx
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [observePath] at hx
        simp only [hf, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some e =>
        rw [observe_field i f o base ty e.2 e.1 w hf] at hx
        split at hx
        · exact hbelow _ _ _ (List.cons_ne_nil _ _) hx
        · exact hno _ rfl (List.mem_singleton.1 hx)
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [observePath] at hx
        simp only [hv, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [observePath] at hx
          simp only [hv, hf, List.mem_singleton] at hx
          exact hno _ rfl hx
        | some e =>
          rw [observe_payload i u f o base ty e.2 e.1 vs w hv hf] at hx
          rcases List.mem_cons.1 hx with h | h
          · exact hno _ rfl h
          · split at h
            · exact hbelow _ _ _ (List.cons_ne_nil _ _) h
            · cases h
    | index z =>
      cases w with
      | none =>
        rw [observe_index_none, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some a => exact hindex z a hx
    | measure m =>
      cases w with
      | none =>
        rw [step_measure] at hx
        rcases List.mem_append.1 hx with h | h
        · exact nomatch (show x ∈ ([] : List ObservedPart) from h)
        · exact hno _ rfl (List.mem_singleton.1 h)
      | some a =>
        rw [observe_measure] at hx
        rcases List.mem_append.1 hx with h | h
        · exact hno x (layoutWords_marks base ty a _ x h).2 rfl
        · have e := List.mem_singleton.1 h
          cases hq : σ.measurePath ty a m with
          | none =>
            rw [hq] at e
            exact hno _ rfl e
          | some q =>
            rw [hq] at e
            have h1 : base ++ q = base := (congrArg ObservedPart.path e).symm.trans hpath
            have h2 := congrArg List.length h1
            rw [List.length_append] at h2
            have h3 : q = [] := List.length_eq_zero_iff.1 (by omega)
            exact laws.measure_inside ty a m (by rw [hq, h3])
    | every =>
      cases w with
      | none =>
        simp only [observePath] at hx
        rcases List.mem_cons.1 (show x ∈ _ :: List.flatMap _ (List.range 0) from hx) with h | h
        · exact hno _ rfl h
        · cases h
      | some a =>
        rw [observe_every] at hx
        rcases List.mem_append.1 hx with h | h
        · exact hno x (layoutWords_marks base ty a _ x h).2 rfl
        · rcases List.mem_cons.1 h with h | h
          · exact hno _ rfl h
          · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
            exact hindex _ a hj
    | group sel picks =>
      cases w with
      | none =>
        rw [observe_group_none, List.mem_singleton] at hx
        exact hno _ rfl hx
      | some a =>
        by_cases hs : ∃ lo hi, sel = .interval lo hi
        · obtain ⟨lo, hi, rfl⟩ := hs
          rw [observe_interval] at hx
          exact hoff a _ hx
        · rw [observe_group i sel picks o base ty a fun lo hi h => hs ⟨lo, hi, h⟩] at hx
          rcases List.mem_append.1 hx with h | h
          · exact hno x (layoutWords_marks base ty a _ x h).2 rfl
          · exact hslots a _ h

end CallWrites
end StateProof
end Kernel
