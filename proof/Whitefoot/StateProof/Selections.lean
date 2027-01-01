module

public import Whitefoot.StateProof.Growing

/-!
# The value a referent read takes from a state (shared by pieces 4b and 9b)

`State.mapSelections` and `State.mapAlternatives` give a referent read its
value: a read of the version of the root its reference's path names, a
projection of it, or an input of its own. Piece 4b (#1689) uses them for the
names a point reads, and piece 9b for the arguments of a call. This file
proves once what the value holds: the content the reference selects in the
store the read asks for. The lemmas hold for any entry and current stores and
name no call. Those that say what a map holds take any frame, which only gives
the independent inputs their contents.

## Following an observation

A formal's version agrees with the store at its observations alone, so a read
of the version finds what the store holds where one of those observations
follows the read's path (`Follows`). Two contents with the same observation
along a path have the same part at the path's end (`follows_walk`), and so do
two contents a range selects (`follows_slot`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

open Growing

variable {σ : StateSetting}

/-- An observation follows a path: its steps are the path's, each subscript
the integer `idx` gives, as far as the observation goes. A missing position
follows a subscript, and no typed observation reaches one. -/
inductive Follows (idx : String → Option Int) : ObservationPath → SPath → Prop
  | whole (path : SPath) : Follows idx [] path
  | field {o : ObservationPath} {path : SPath} (f : String) :
      Follows idx o path → Follows idx (.field f :: o) (.field f :: path)
  | payload {o : ObservationPath} {path : SPath} (u f : String) :
      Follows idx o path → Follows idx (.payload u f :: o) (.payload u f :: path)
  | index {o : ObservationPath} {path : SPath} {x : String} {z : Int} :
      idx x = some z → Follows idx o path → Follows idx (.index z :: o) (.index x :: path)
  | missing {o : ObservationPath} {path : SPath} {x : String} :
      Follows idx (.missing :: o) (.index x :: path)

/-! ### The observation of one step -/

/-- The mark of a step that selects nothing. -/
def absentPart (base : Path) : ObservedPart := { path := base, support := true }

/-- The layout words an indexed step depends on. -/
def slotWords (σ : StateSetting) (base : Path) (ty : σ.Ty) (a : Owned) (z : Int) : List ObservedPart :=
  (layoutPaths σ ty a (.slot z)).map fun p =>
    { path := base ++ p, value := listedValue σ ty a (.slot z) p, support := true, descriptor := true,
      lookup := lookupOf σ ty a (.slot z) p }

theorem observe_nil (i : String → Option Int) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    observePath σ i [] base ty w false =
      [{ path := base, value := w, typed := w.all fun x => typedHeld σ (.owned x) ty }] := by
  first
    | rfl
    | (unfold observePath; rfl)

theorem observe_field (i : String → Option Int) (f : String) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (k : Nat) (w : Option Owned) (h : σ.field ty f = some (k, el)) :
    observePath σ i (.field f :: o) base ty w false =
      if w.isSome then observePath σ i o (base ++ [k]) el (w.bind fun x => x.at? [k]) false
      else [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem observe_payload (i : String → Option Int) (u f : String) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (k : Nat) (vs : List String) (w : Option Owned) (hv : σ.variants ty = some vs)
    (h : σ.payloadField ty u f = some (k, el)) :
    observePath σ i (.payload u f :: o) base ty w false =
      { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat } ::
        (if ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) = true
          then observePath σ i o (base ++ [k]) el (w.bind fun x => x.at? [k]) false else []) := by
  rw [observePath]
  simp only [h, hv]
  split <;> rfl

theorem observe_index_none (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (projected : Bool) :
    observePath σ i (.index z :: o) base ty none projected = [absentPart base] := by
  rw [observePath]
  rfl

theorem observe_index (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (a : Owned) (h : σ.element ty = some el) :
    observePath σ i (.index z :: o) base ty (some a) false =
      slotWords σ base ty a z ++ (match σ.slot ty a z with
        | some k => { absentPart base with number := some (Int.ofNat k) } ::
            observePath σ i o (base ++ σ.toRelSetting.slotPath ty k) el
              (a.at? (σ.toRelSetting.slotPath ty k)) false
        | none => [absentPart base]) := by
  rw [observePath]
  simp only [h]
  rfl

theorem observe_slot (i : String → Option Int) (z : Int) (o : ObservationPath) (base : Path)
    (ty el : σ.Ty) (a : Owned) (h : σ.element ty = some el) :
    observePath σ i (.index z :: o) base ty (some a) true =
      match (if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none) with
      | some k => { absentPart base with number := some (Int.ofNat k) } ::
          observePath σ i o (base ++ [k]) el (a.at? [k]) false
      | none => [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

/-- What a row's selector lists of the element at the slot `k` it names. -/
def storedParts (σ : StateSetting) (i : String → Option Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) (k : Nat) : List ObservedPart :=
  match σ.element ty with
  | none => [absentPart base]
  | some el =>
    match (w.bind fun a => if projected then (if k < a.partCount then some k else none) else some k) with
    | some k => { absentPart base with number := some (Int.ofNat k) } ::
        observePath σ i o (base ++ (if projected then [k] else σ.toRelSetting.slotPath ty k)) el
          (w.bind fun a => a.at? (if projected then [k] else σ.toRelSetting.slotPath ty k)) false
    | none => [absentPart base]

/-- What a group lists of the element at one of its positions: an interval's
is a subscript, any other selector's a slot. -/
def selectedParts (σ : StateSetting) (i : String → Option Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) (sel : SRowSelection) (k : Nat) : List ObservedPart :=
  match sel with
  | .interval .. => observePath σ i (.index (Int.ofNat k) :: o) base ty w projected
  | _ => storedParts σ i o base ty w projected k

theorem stored_none (i : String → Option Int) (o : ObservationPath) (base : Path) (ty : σ.Ty)
    (w : Option Owned) (projected : Bool) (k : Nat) (h : σ.element ty = none) :
    storedParts σ i o base ty w projected k = [absentPart base] := by
  unfold storedParts
  rw [h]

theorem stored_whole (i : String → Option Int) (o : ObservationPath) (base : Path) (ty el : σ.Ty)
    (a : Owned) (k : Nat) (h : σ.element ty = some el) :
    storedParts σ i o base ty (some a) false k =
      { absentPart base with number := some (Int.ofNat k) } ::
        observePath σ i o (base ++ σ.toRelSetting.slotPath ty k) el (a.at? (σ.toRelSetting.slotPath ty k)) false := by
  unfold storedParts
  rw [h]
  rfl

theorem stored_slot (i : String → Option Int) (o : ObservationPath) (base : Path) (ty el : σ.Ty) (a : Owned)
    (k : Nat) (h : σ.element ty = some el) :
    storedParts σ i o base ty (some a) true k =
      if k < a.partCount then
        { absentPart base with number := some (Int.ofNat k) } ::
          observePath σ i o (base ++ [k]) el (a.at? [k]) false
      else [absentPart base] := by
  unfold storedParts
  rw [h]
  by_cases hc : k < a.partCount
  · rw [ite_eq_left hc]
    simp only [Option.bind_some, ite_eq_left hc, ↓reduceIte] <;> rfl
  · rw [ite_eq_right hc]
    simp only [Option.bind_some, ite_eq_right hc, ↓reduceIte] <;> rfl

theorem stored_range (i : String → Option Int) (o : ObservationPath) (ty el : σ.Ty) (a : Owned) (k : Nat)
    (h : σ.element ty = some el) :
    storedParts σ i o [] ty (some a) true k =
      if k < a.partCount then
        { absentPart [] with number := some (Int.ofNat k) } :: observePath σ i o [k] el (a.at? [k]) false
      else [absentPart []] :=
  stored_slot i o [] ty el a k h

theorem observe_missing (i : String → Option Int) (o : ObservationPath) (base : Path)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ i (.missing :: o) base ty w projected = [{ absentPart base with typed := false }] := by
  rw [observePath]
  rfl

theorem observe_elements (i : String → Option Int) (base : Path) (ty el : σ.Ty) (a : Owned)
    (h : σ.element ty = some el) :
    observePath σ i [] base ty (some a) true =
      (List.range a.partCount).map fun k =>
        { path := base ++ [k], value := a.at? [k],
          typed := (a.at? [k]).all fun x => typedHeld σ (.owned x) el } := by
  rw [observePath]
  · rfl
  · exact h

theorem observe_elements_none (i : String → Option Int) (base : Path) (ty : σ.Ty) :
    observePath σ i [] base ty none true = [{ path := base, typed := false }] := by
  rw [observePath]
  · rfl
  · intro _ _ _ h
    cases h

/-! ### One step of an observation, at any content -/

/-- The words of the layout a query reads, as an observation lists them. -/
def layoutWords (σ : StateSetting) (projected : Bool) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (q : LayoutQuery) : List ObservedPart :=
  match w with
  | none => []
  | some a =>
    if projected then [] else
      (layoutPaths σ ty a q).map fun p =>
        { path := base ++ p, value := listedValue σ ty a q p, support := true, descriptor := true,
          lookup := lookupOf σ ty a q p }

/-- A word is taken of two contents alike where they hold one value there. -/
theorem lookupOf_same (laws : StateLaws σ) (ty : σ.Ty) (a b : Owned) (q : LayoutQuery) (p : Path)
    (h : a.at? p = b.at? p) : lookupOf σ ty a q p = lookupOf σ ty b q p := by
  cases q with
  | slot z =>
    unfold lookupOf
    dsimp only
    rw [laws.measure_path ty "len" a b, h]
  | segment z =>
    unfold lookupOf
    dsimp only
    rw [laws.measure_path ty "len" a b, h]
  | measure _ => rfl
  | rowSlots _ => rfl

theorem listedValue_same (laws : StateLaws σ) (ty : σ.Ty) (a b : Owned) (q : LayoutQuery) (p : Path)
    (h : a.at? p = b.at? p) : listedValue σ ty a q p = listedValue σ ty b q p := by
  unfold listedValue
  rw [lookupOf_same laws ty a b q p h, h]

/-- Of the length an element or a segment is looked up by, a content that admits the
position where the other does lists the same. -/
theorem lookupOf_admits (laws : StateLaws σ) (ty : σ.Ty) (a b : Owned) (q : LayoutQuery) (p : Path) {z : Int}
    {y : Bool} (hl : lookupOf σ ty a q p = some (z, y)) (h : lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z) :
    lookupOf σ ty b q p = lookupOf σ ty a q p ∧ listedValue σ ty b q p = listedValue σ ty a q p := by
  cases q with
  | slot k =>
    have hk : σ.measurePath ty a "len" = some p ∧ k = z := by
      by_cases hm : σ.measurePath ty a "len" = some p
      · have e1 : lookupOf σ ty a (.slot k) p = some (k, lengthAdmits (a.at? p) k) := ite_eq_left hm
        rw [e1] at hl
        exact ⟨hm, congrArg Prod.fst (Option.some.inj hl)⟩
      · rw [show lookupOf σ ty a (.slot k) p = none from ite_eq_right hm] at hl
        cases hl
    obtain ⟨hm, rfl⟩ := hk
    have e1 : lookupOf σ ty a (.slot k) p = some (k, lengthAdmits (a.at? p) k) := ite_eq_left hm
    have e2 : lookupOf σ ty b (.slot k) p = some (k, lengthAdmits (b.at? p) k) :=
      ite_eq_left ((laws.measure_path ty "len" b a).trans hm)
    refine ⟨by rw [e1, e2, h], ?_⟩
    unfold listedValue
    rw [e1, e2]
    rfl
  | segment k =>
    have hk : σ.measurePath ty a "len" = some p ∧ k = z := by
      by_cases hm : σ.measurePath ty a "len" = some p
      · have e1 : lookupOf σ ty a (.segment k) p = some (k, lengthAdmits (a.at? p) k) := ite_eq_left hm
        rw [e1] at hl
        exact ⟨hm, congrArg Prod.fst (Option.some.inj hl)⟩
      · rw [show lookupOf σ ty a (.segment k) p = none from ite_eq_right hm] at hl
        cases hl
    obtain ⟨hm, rfl⟩ := hk
    have e1 : lookupOf σ ty a (.segment k) p = some (k, lengthAdmits (a.at? p) k) := ite_eq_left hm
    have e2 : lookupOf σ ty b (.segment k) p = some (k, lengthAdmits (b.at? p) k) :=
      ite_eq_left ((laws.measure_path ty "len" b a).trans hm)
    refine ⟨by rw [e1, e2, h], ?_⟩
    unfold listedValue
    rw [e1, e2]
    rfl
  | measure _ => cases hl
  | rowSlots _ => cases hl

/-- What a lookup lists of a length says whether the length admits the
position. -/
theorem lookupOf_bit {ty : σ.Ty} {a : Owned} {q : LayoutQuery} {p : Path} {z : Int} {y : Bool}
    (hl : lookupOf σ ty a q p = some (z, y)) : lengthAdmits (a.at? p) z = y := by
  cases q with
  | slot k =>
    by_cases hm : σ.measurePath ty a "len" = some p
    · have e1 : lookupOf σ ty a (.slot k) p = some (k, lengthAdmits (a.at? p) k) := ite_eq_left hm
      rw [e1] at hl
      cases hl
      rfl
    · rw [show lookupOf σ ty a (.slot k) p = none from ite_eq_right hm] at hl
      cases hl
  | segment k =>
    by_cases hm : σ.measurePath ty a "len" = some p
    · have e1 : lookupOf σ ty a (.segment k) p = some (k, lengthAdmits (a.at? p) k) := ite_eq_left hm
      rw [e1] at hl
      cases hl
      rfl
    · rw [show lookupOf σ ty a (.segment k) p = none from ite_eq_right hm] at hl
      cases hl
  | measure _ => cases hl
  | rowSlots _ => cases hl

/-- A word a lookup does not mark is listed whole. -/
theorem listedValue_whole {ty : σ.Ty} {a : Owned} {q : LayoutQuery} {p : Path} (hl : lookupOf σ ty a q p = none) :
    listedValue σ ty a q p = a.at? p := by
  unfold listedValue
  rw [hl]
  rfl

/-- Two contents of one tag and one number of parts, of whose layout words a
query lists the same, answer the query alike. -/
theorem layout_listed (laws : StateLaws σ) {ty : σ.Ty} {a b : Owned} {q : LayoutQuery} (ht : a.tag? = b.tag?)
    (hc : a.partCount = b.partCount) (h : ∀ p ∈ layoutPaths σ ty a q, lookupOf σ ty b q p = lookupOf σ ty a q p ∧
      listedValue σ ty b q p = listedValue σ ty a q p) :
    SameLayout σ ty a b q ∧
      ∀ base, layoutWords σ false base ty (some b) q = layoutWords σ false base ty (some a) q := by
  have hs : SameLayout σ ty a b q := by
    cases q with
    | slot z =>
      refine laws.slot_admitted ty a b z ht hc (fun p hl => ?_) fun p hp hl => ?_
      · have hp : p ∈ layoutPaths σ ty a (.slot z) := by
          unfold layoutPaths
          dsimp only
          rw [hl]
          exact List.mem_append_left _ List.mem_cons_self
        have e1 : lookupOf σ ty a (.slot z) p = some (z, lengthAdmits (a.at? p) z) := ite_eq_left hl
        have e2 : lookupOf σ ty b (.slot z) p = some (z, lengthAdmits (b.at? p) z) :=
          ite_eq_left ((laws.measure_path ty "len" b a).trans hl)
        have h1 := (h p hp).1
        rw [e1, e2] at h1
        exact (congrArg Prod.snd (Option.some.inj h1)).symm
      · have e1 : lookupOf σ ty a (.slot z) p = none := ite_eq_right hl
        have e2 : lookupOf σ ty b (.slot z) p = none :=
          ite_eq_right fun e => hl ((laws.measure_path ty "len" a b).trans e)
        have h2 := (h p hp).2
        unfold listedValue at h2
        rw [e1, e2] at h2
        exact h2.symm
    | segment z =>
      refine laws.segment_admitted ty a b z ht hc (fun p hl => ?_) fun p hp hl => ?_
      · have hp : p ∈ layoutPaths σ ty a (.segment z) := by
          unfold layoutPaths
          dsimp only
          rw [hl]
          exact List.mem_append_left _ List.mem_cons_self
        have e1 : lookupOf σ ty a (.segment z) p = some (z, lengthAdmits (a.at? p) z) := ite_eq_left hl
        have e2 : lookupOf σ ty b (.segment z) p = some (z, lengthAdmits (b.at? p) z) :=
          ite_eq_left ((laws.measure_path ty "len" b a).trans hl)
        have h1 := (h p hp).1
        rw [e1, e2] at h1
        exact (congrArg Prod.snd (Option.some.inj h1)).symm
      · have e1 : lookupOf σ ty a (.segment z) p = none := ite_eq_right hl
        have e2 : lookupOf σ ty b (.segment z) p = none :=
          ite_eq_right fun e => hl ((laws.measure_path ty "len" a b).trans e)
        have h2 := (h p hp).2
        unfold listedValue at h2
        rw [e1, e2] at h2
        exact h2.symm
    | measure m => exact laws.layout_stable ty a b _ ht hc fun p hp => ((h p hp).2).symm
    | rowSlots sel => exact laws.layout_stable ty a b _ ht hc fun p hp => ((h p hp).2).symm
  refine ⟨hs, fun base => ?_⟩
  show (layoutPaths σ ty b q).map _ = (layoutPaths σ ty a q).map _
  rw [← hs.1]
  exact List.map_congr_left fun p hp => by rw [(h p hp).1, (h p hp).2]

/-- The slot a position selects. -/
def slotOf (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (w : Option Owned) (z : Int) : Option Nat :=
  w.bind fun a =>
    if projected then
      if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none
    else σ.slot ty a z

/-- The slot a selector names, where a projection has it. -/
def storedOf (projected : Bool) (w : Option Owned) (k : Nat) : Option Nat :=
  w.bind fun a => if projected then (if k < a.partCount then some k else none) else some k

/-- The path of a slot. -/
def slotAt (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (k : Nat) : Path :=
  if projected then [k] else σ.toRelSetting.slotPath ty k

/-- The number of elements of a content. -/
def countOf (σ : StateSetting) (projected : Bool) (ty : σ.Ty) (w : Option Owned) : Option Int :=
  w.bind fun a => if projected then some (Int.ofNat a.partCount) else σ.measure ty "len" a

/-- The positions a selector gives: an interval's offsets, any other
selector's slots. -/
def positionsOf (σ : StateSetting) (idx : String → Option Int) (projected : Bool) (ty : σ.Ty) (w : Option Owned)
    (sel : SRowSelection) : Option (List Nat) :=
  w.bind fun a => match sel with
    | .interval lo hi => intervalOffsets idx lo hi
    | _ => σ.rowSlots (if projected then σ.projectionTy ty else ty) a sel idx

/-- Two contents that answer a selector's query alike have the same slots of
it. -/
theorem group_slots {idx : String → Option Int} {sel : SRowSelection} {ty : σ.Ty} {a b : Owned}
    (h : SameLayout σ ty a b (.group idx sel)) : σ.rowSlots ty a sel idx = σ.rowSlots ty b sel idx := by
  cases sel with
  | segment x =>
    cases hx : idx x with
    | none =>
      have e : LayoutQuery.group idx (.segment x) = .rowSlots (.segment x) := by simp only [LayoutQuery.group, hx]
      rw [e] at h
      exact h.2 idx
    | some z =>
      have e : LayoutQuery.group idx (.segment x) = .segment z := by simp only [LayoutQuery.group, hx]
      rw [e] at h
      exact h.2 x idx hx
  | _ => exact h.2 idx

/-- The layout words a selector reads: an interval's positions read none. -/
def positionWords (σ : StateSetting) (idx : String → Option Int) (projected : Bool) (base : Path) (ty : σ.Ty)
    (w : Option Owned) (sel : SRowSelection) : List ObservedPart :=
  match sel with
  | .interval .. => []
  | _ => layoutWords σ projected base ty w (.group idx sel)

/-- What follows the layout words of an index: the slot's mark and what lies
below it, or the mark of no slot. -/
def slotTail (base : Path) (s : Option Nat) (child : Nat → List ObservedPart) : List ObservedPart :=
  match s with
  | some k => { absentPart base with number := some (Int.ofNat k) } :: child k
  | none => [absentPart base]

section Steps

variable (idx : String → Option Int)

theorem step_index (z : Int) (o : ObservationPath) (base : Path) (ty el : σ.Ty) (w : Option Owned)
    (projected : Bool) (h : σ.element ty = some el) :
    observePath σ idx (.index z :: o) base ty w projected =
      layoutWords σ projected base ty w (.slot z) ++
        slotTail base (slotOf σ projected ty w z) fun k =>
          observePath σ idx o (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
            false := by
  cases w with
  | none =>
    rw [observe_index_none]
    rfl
  | some a =>
    cases projected with
    | false =>
      rw [observe_index idx z o base ty el a h]
      rfl
    | true =>
      rw [observe_slot idx z o base ty el a h]
      rfl

theorem step_index_none (z : Int) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) (h : σ.element ty = none) :
    observePath σ idx (.index z :: o) base ty w projected = [absentPart base] := by
  rw [observePath]
  cases w with
  | none => rfl
  | some a =>
    simp only [h]
    rfl

theorem step_field (f : String) (o : ObservationPath) (base : Path) (ty el : σ.Ty) (k : Nat) (w : Option Owned)
    (projected : Bool) (h : σ.field ty f = some (k, el)) :
    observePath σ idx (.field f :: o) base ty w projected =
      if w.isSome then observePath σ idx o (base ++ [k]) el (w.bind fun a => a.at? [k]) false
      else [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem step_field_none (f : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) (h : σ.field ty f = none) :
    observePath σ idx (.field f :: o) base ty w projected = [absentPart base] := by
  rw [observePath]
  simp only [h]
  rfl

theorem step_payload (u f : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) :
    observePath σ idx (.payload u f :: o) base ty w projected =
      { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat } ::
        (match σ.variants ty, σ.payloadField ty u f with
          | some vs, some (k, el) =>
            if ((w.bind Owned.tag?).isSome && indexIn u vs == w.bind Owned.tag?) = true
              then observePath σ idx o (base ++ [k]) el (w.bind fun a => a.at? [k]) false else []
          | _, _ => []) := by
  rw [observePath]
  cases σ.variants ty with
  | none => rfl
  | some vs =>
    cases σ.payloadField ty u f with
    | none => rfl
    | some r =>
      dsimp only
      split <;> rfl

theorem step_measure (m : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    observePath σ idx (.measure m :: o) base ty w false =
      layoutWords σ false base ty w (.measure m) ++
        [{ path := base ++ (w.bind fun a => σ.measurePath ty a m).getD [], number := w.bind (σ.measure ty m),
           support := (w.bind fun a => σ.measurePath ty a m).isNone,
           backed := (w.bind fun a => σ.measurePath ty a m).isSome }] := by
  rw [observePath]
  rfl

theorem step_length (m : String) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) :
    observePath σ idx (.measure m :: o) base ty w true =
      [{ absentPart base with number := w.map fun a => Int.ofNat a.partCount, backed := false,
                              typed := m == "len" }] := by
  rw [observePath]
  rfl

theorem step_every (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool) :
    observePath σ idx (.every :: o) base ty w projected =
      layoutWords σ projected base ty w (.measure "len") ++
        ({ absentPart base with number := countOf σ projected ty w } ::
          (List.range ((countOf σ projected ty w).getD 0).toNat).flatMap fun k =>
            observePath σ idx (.index (Int.ofNat k) :: o) base ty w projected) := by
  first
    | rfl
    | (simp only [observePath]; rfl)

theorem step_group (sel : SRowSelection) (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned)
    (projected : Bool) :
    observePath σ idx (.group sel :: o) base ty w projected =
      positionWords σ idx projected base ty w sel ++
        (match positionsOf σ idx projected ty w sel with
          | none => [{ absentPart base with typed := false }]
          | some ks => absentPart base :: ks.flatMap fun k => selectedParts σ idx o base ty w projected sel k) := by
  first
    | rfl
    | (cases sel <;> first
        | rfl
        | (simp only [observePath]; rfl)
        | (rw [observePath]
           simp only [positionWords, positionsOf, selectedParts, storedParts, absentPart]
           rfl))

end Steps

/-- An observation begins at or below the place it starts from. -/
theorem follows_head {idx i : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Follows idx o path) : ∀ (base : Path) (ty : σ.Ty) (w : Option Owned),
      ∃ part rest, observePath σ i o base ty w false = part :: rest ∧ base <+: part.path := by
  induction h with
  | whole path =>
    intro base ty w
    exact ⟨_, _, observe_nil i base ty w, List.prefix_refl _⟩
  | field f _ ih =>
    intro base ty w
    cases hf : σ.field ty f with
    | none =>
      refine ⟨absentPart base, [], ?_, List.prefix_refl _⟩
      rw [observePath]
      simp only [hf]
      rfl
    | some r =>
      obtain ⟨k, el⟩ := r
      rw [observe_field i f _ base ty el k w hf]
      split
      · obtain ⟨part, rest, he, hp⟩ := ih (base ++ [k]) el (w.bind fun x => x.at? [k])
        exact ⟨part, rest, he, (List.prefix_append base [k]).trans hp⟩
      · exact ⟨_, _, rfl, List.prefix_refl _⟩
  | payload u f _ ih =>
    intro base ty w
    cases hv : σ.variants ty with
    | none =>
      refine ⟨{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat }, [], ?_, List.prefix_refl base⟩
      rw [observePath]
      simp only [hv]
      rfl
    | some vs =>
      cases hf : σ.payloadField ty u f with
      | none =>
        refine ⟨{ absentPart base with number := (w.bind Owned.tag?).map Int.ofNat }, [], ?_,
          List.prefix_refl base⟩
        rw [observePath]
        simp only [hv, hf]
        rfl
      | some r =>
        obtain ⟨k, el⟩ := r
        exact ⟨_, _, observe_payload i u f _ base ty el k vs w hv hf, List.prefix_refl _⟩
  | index hz _ ih =>
    intro base ty w
    cases w with
    | none => exact ⟨_, _, observe_index_none i _ _ base ty false, List.prefix_refl _⟩
    | some a =>
      cases he : σ.element ty with
      | none =>
        refine ⟨absentPart base, [], ?_, List.prefix_refl _⟩
        rw [observePath]
        simp only [he]
        rfl
      | some el =>
        rw [observe_index i _ _ base ty el a he]
        unfold slotWords
        cases layoutPaths σ ty a (.slot _) with
        | cons p ps => exact ⟨_, _, rfl, List.prefix_append _ _⟩
        | nil =>
          rw [List.map_nil, List.nil_append]
          split
          · exact ⟨_, _, rfl, List.prefix_refl _⟩
          · exact ⟨_, _, rfl, List.prefix_refl _⟩
  | missing =>
    intro base ty w
    exact ⟨_, _, observe_missing i _ base ty w false, List.prefix_refl _⟩

/-- Two lists of layout words, each followed by a mark that is none, agree
only where the marks and what follows them do. -/
theorem words_split : ∀ (D D' : List ObservedPart) {m m' : ObservedPart} {R R' : List ObservedPart},
    (∀ x ∈ D, x.descriptor = true) → (∀ x ∈ D', x.descriptor = true) →
    m.descriptor = false → m'.descriptor = false →
    D ++ m :: R = D' ++ m' :: R' → m = m' ∧ R = R'
  | [], [], _, _, _, _, _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact h
  | [], y :: D', m, _, _, _, _, hD', hm, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hy := hD' y List.mem_cons_self
    rw [← h.1, hm] at hy
    cases hy
  | x :: D, [], _, m', _, _, hD, _, _, hm', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hx := hD x List.mem_cons_self
    rw [h.1, hm'] at hx
    cases hx
  | x :: D, y :: D', _, _, _, _, hD, hD', hm, hm', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact words_split D D' (fun z hz => hD z (List.mem_cons_of_mem _ hz))
      (fun z hz => hD' z (List.mem_cons_of_mem _ hz)) hm hm' h.2

theorem slotWords_descriptor (base : Path) (ty : σ.Ty) (a : Owned) (z : Int) :
    ∀ x ∈ slotWords σ base ty a z, x.descriptor = true := by
  intro x hx
  obtain ⟨p, _, he⟩ := List.mem_map.1 hx
  rw [← he]

theorem not_below (base : Path) (k : Nat) (rest : Path) : ¬ (base ++ k :: rest) <+: base := by
  intro h
  have := h.length_le
  simp only [List.length_append, List.length_cons] at this
  omega

theorem at_cons (w : Owned) (k : Nat) (q : Path) : w.at? (k :: q) = (w.at? [k]).bind fun c => c.at? q :=
  rel_at?_append w [k] q

/-! ### Reading along an observation -/

/-- Where two contents have one observation along a path, each part of it
typed, and the path selects a value in the first, it selects that value at
that place in the second. Its type follows from the first whole
observation on the path and the setting’s law for parts. -/
theorem follows_walk_typed {idx i : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Follows idx o path) : ∀ (base : Path) (ty : σ.Ty) (W : Owned) (W' : Option Owned) (q : Path)
      (ty' : σ.Ty) (u : Owned),
      observePath σ i o base ty (some W) false = observePath σ i o base ty W' false →
      (∀ part ∈ observePath σ i o base ty (some W) false, part.typed = true) →
      walkPath σ idx W ty path = some (q, ty') → W.at? q = some u →
      ∃ V, W' = some V ∧ walkPath σ idx V ty path = some (q, ty') ∧ V.at? q = some u ∧
        (StateLaws σ → σ.typed u ty' = true) := by
  induction h with
  | whole path =>
    intro base ty W W' q ty' u heq ht hw hu
    rw [observe_nil, observe_nil] at heq
    have hv : some W = W' := congrArg ObservedPart.value (List.cons.inj heq).1
    rw [observe_nil] at ht
    have typed : typedHeld σ (.owned W) ty = true := ht _ List.mem_cons_self
    exact ⟨W, hv.symm, hw, hu, fun laws =>
      laws.parts idx W ty path q ty' u (Bool.and_eq_true_iff.mp typed).2 hw hu⟩
  | @field o path f _ ih =>
    intro base ty W W' q ty' u heq ht hw hu
    simp only [walkPath] at hw
    cases hf : σ.field ty f with
    | none => rw [hf] at hw; cases hw
    | some r =>
      obtain ⟨k, el⟩ := r
      rw [hf] at hw
      dsimp only at hw
      rw [observe_field i f o base ty el k _ hf] at heq ht
      rw [observe_field i f o base ty el k _ hf] at heq
      simp only [Option.isSome_some, ite_true, Option.bind_some] at heq ht
      cases ha : W.at? [k] with
      | none =>
        rw [ha] at hw
        dsimp only at hw
        split at hw
        · cases hw
          rw [ha] at hu
          cases hu
        · cases hw
      | some w1 =>
        rw [ha] at hw heq ht
        obtain ⟨⟨q1, t1⟩, hw1, he⟩ := Option.map_eq_some_iff.1 hw
        cases he
        rw [at_cons, ha] at hu
        cases W' with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at heq
          obtain ⟨part, rest, hh, hp⟩ := follows_head (σ := σ) (i := i) ‹Follows idx o path› (base ++ [k]) el (some w1)
          rw [hh] at heq
          rw [(List.cons.inj heq).1] at hp
          exact absurd hp (not_below base k [])
        | some V =>
          simp only [Option.isSome_some, ite_true, Option.bind_some] at heq
          obtain ⟨V1, hV1, hwV, huV, typed⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 t1 u heq ht hw1 hu
          refine ⟨V, rfl, ?_, ?_, typed⟩
          · simp only [walkPath, hf, hV1, hwV, Option.map_some]
          · rw [at_cons, hV1]
            exact huV
  | @payload o path vn f _ ih =>
    intro base ty W W' q ty' u heq ht hw hu
    simp only [walkPath] at hw
    cases hv : σ.variants ty with
    | none => rw [hv] at hw; cases hw
    | some vs =>
      cases hf : σ.payloadField ty vn f with
      | none => rw [hv, hf] at hw; cases hw
      | some r =>
        obtain ⟨k, el⟩ := r
        rw [hv, hf] at hw
        dsimp only at hw
        rw [observe_payload i vn f o base ty el k vs _ hv hf] at heq ht
        rw [observe_payload i vn f o base ty el k vs _ hv hf] at heq
        obtain ⟨hhead, htail⟩ := List.cons.inj heq
        have hn : ((some W).bind Owned.tag?).map Int.ofNat = (W'.bind Owned.tag?).map Int.ofNat :=
          congrArg ObservedPart.number hhead
        simp only [Option.bind_some] at hn htail ht
        cases hc : (W.tag?.isSome && indexIn vn vs == W.tag?) with
        | false => rw [hc] at hw; cases hw
        | true =>
          rw [hc] at hw htail ht
          simp only [ite_true] at hw htail ht
          obtain ⟨t, htag⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 hc).1
          have hW' : W'.bind Owned.tag? = W.tag? := by
            rw [htag] at hn ⊢
            cases hb : W'.bind Owned.tag? with
            | none => rw [hb] at hn; cases hn
            | some t' =>
              rw [hb] at hn
              simp only [Option.map_some, Option.some.injEq] at hn
              rw [Int.ofNat.inj hn]
          cases W' with
          | none => rw [htag] at hW'; cases hW'
          | some V =>
            simp only [Option.bind_some] at hW' htail
            rw [hW', hc] at htail
            simp only [ite_true] at htail
            cases ha : W.at? [k] with
            | none =>
              rw [ha] at hw
              dsimp only at hw
              split at hw
              · cases hw
                rw [ha] at hu
                cases hu
              · cases hw
            | some w1 =>
              rw [ha] at hw htail ht
              obtain ⟨⟨q1, t1⟩, hw1, he⟩ := Option.map_eq_some_iff.1 hw
              cases he
              rw [at_cons, ha] at hu
              obtain ⟨V1, hV1, hwV, huV, typed⟩ := ih (base ++ [k]) el w1 (V.at? [k]) q1 t1 u htail
                (fun part hp => ht part (List.mem_cons_of_mem _ hp)) hw1 hu
              refine ⟨V, rfl, ?_, ?_, typed⟩
              · simp only [walkPath, hv, hf, hW', hc, ite_true, hV1, hwV, Option.map_some]
              · rw [at_cons, hV1]
                exact huV
  | @index o path x z hz _ ih =>
    intro base ty W W' q ty' u heq ht hw hu
    simp only [walkPath] at hw
    cases he : σ.element ty with
    | none => rw [he] at hw; cases hw
    | some el =>
      rw [he, hz] at hw
      dsimp only at hw
      cases hs : σ.slot ty W z with
      | none => rw [hs] at hw; cases hw
      | some k =>
        rw [hs] at hw
        dsimp only at hw
        rw [observe_index i z o base ty el W he, hs] at heq ht
        dsimp only at heq ht
        cases W' with
        | none =>
          rw [observe_index_none] at heq
          have := words_split _ [] (slotWords_descriptor base ty W z) (fun _ h => nomatch h) rfl rfl
            (heq.trans (List.nil_append _).symm)
          exact nomatch congrArg ObservedPart.number this.1
        | some V =>
          rw [observe_index i z o base ty el V he] at heq
          cases hs' : σ.slot ty V z with
          | none =>
            rw [hs'] at heq
            have := words_split _ _ (slotWords_descriptor base ty W z) (slotWords_descriptor base ty V z)
              rfl rfl heq
            exact nomatch congrArg ObservedPart.number this.1
          | some k' =>
            rw [hs'] at heq
            obtain ⟨hm, htail⟩ := words_split _ _ (slotWords_descriptor base ty W z)
              (slotWords_descriptor base ty V z) rfl rfl heq
            have hk : k = k' := Int.ofNat.inj (Option.some.inj (congrArg ObservedPart.number hm))
            subst hk
            cases ha : W.at? (σ.toRelSetting.slotPath ty k) with
            | none =>
              rw [ha] at hw
              dsimp only at hw
              split at hw
              · cases hw
                rw [ha] at hu
                cases hu
              · cases hw
            | some w1 =>
              rw [ha] at hw htail ht
              obtain ⟨⟨q1, t1⟩, hw1, he'⟩ := Option.map_eq_some_iff.1 hw
              cases he'
              rw [rel_at?_append, ha] at hu
              obtain ⟨V1, hV1, hwV, huV, typed⟩ := ih (base ++ σ.toRelSetting.slotPath ty k) el w1 _ q1 t1 u htail
                (fun part hp => ht part (List.mem_append_right _ (List.mem_cons_of_mem _ hp))) hw1 hu
              refine ⟨V, rfl, ?_, ?_, typed⟩
              · simp only [walkPath, he, hz, hs', hV1, hwV, Option.map_some]
              · rw [rel_at?_append, hV1]
                exact huV
  | missing =>
    intro base ty W W' q ty' u _ ht _ _
    rw [observe_missing] at ht
    exact nomatch ht _ List.mem_cons_self

/-- Where two contents have one observation along a path, each part of it
typed, and the path selects a value in the first, it selects that value at
that place in the second. -/
theorem follows_walk {idx i : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Follows idx o path) : ∀ (base : Path) (ty : σ.Ty) (W : Owned) (W' : Option Owned) (q : Path)
      (ty' : σ.Ty) (u : Owned),
      observePath σ i o base ty (some W) false = observePath σ i o base ty W' false →
      (∀ part ∈ observePath σ i o base ty (some W) false, part.typed = true) →
      walkPath σ idx W ty path = some (q, ty') → W.at? q = some u →
      ∃ V, W' = some V ∧ walkPath σ idx V ty path = some (q, ty') ∧ V.at? q = some u := by
  intro base ty W W' q ty' u eq typed walk found
  obtain ⟨V, value, steps, part, _⟩ := follows_walk_typed h base ty W W' q ty' u eq typed walk found
  exact ⟨V, value, steps, part⟩

/-- `follows_walk` for the elements a range selects: the first step is an
offset of the capture. -/
theorem follows_slot {idx i : String → Option Int} {o : ObservationPath} {x : String} {z : Int} {rest : SPath}
    (h : Follows idx o (.index x :: rest)) (hz : idx x = some z) (hz0 : 0 ≤ z) {ty el ty' : σ.Ty}
    (he : σ.element ty = some el) {P c u : Owned} {W' : Option Owned} {q : Path}
    (hn : z.toNat < P.partCount) (hc : P.at? [z.toNat] = some c)
    (heq : observePath σ i o [] ty (some P) true = observePath σ i o [] ty W' true)
    (ht : ∀ part ∈ observePath σ i o [] ty (some P) true, part.typed = true)
    (hw : walkPath σ idx c el rest = some (q, ty')) (hu : c.at? q = some u) :
    ∃ V c', W' = some V ∧ V.at? [z.toNat] = some c' ∧ walkPath σ idx c' el rest = some (q, ty') ∧
      c'.at? q = some u := by
  cases h with
  | whole =>
    rw [observe_elements i [] ty el P he] at heq ht
    cases W' with
    | none =>
      rw [observe_elements_none] at heq
      rw [heq] at ht
      exact nomatch ht _ List.mem_cons_self
    | some V =>
      rw [observe_elements i [] ty el V he] at heq
      have hg := congrArg (fun l => (l[z.toNat]?).map ObservedPart.value) heq
      have hlen := congrArg List.length heq
      simp only [List.length_map, List.length_range] at hlen
      have hn' : z.toNat < V.partCount := by omega
      simp only [List.getElem?_map, List.getElem?_range hn, List.getElem?_range hn', Option.map_some,
        Option.some.injEq] at hg
      exact ⟨V, c, rfl, hg ▸ hc, hw, hu⟩
  | @index o' _ _ z' hz' hf =>
    rw [hz] at hz'
    cases hz'
    rw [observe_slot i z o' [] ty el P he, ite_eq_left ⟨hz0, hn⟩] at heq ht
    dsimp only at heq ht
    cases W' with
    | none =>
      rw [observe_index_none] at heq
      exact nomatch congrArg ObservedPart.number (List.cons.inj heq).1
    | some V =>
      rw [observe_slot i z o' [] ty el V he] at heq
      by_cases hr : 0 ≤ z ∧ z.toNat < V.partCount
      · rw [ite_eq_left hr] at heq
        have htail := (List.cons.inj heq).2
        rw [hc] at htail ht
        obtain ⟨c', hc', hw', hu'⟩ := follows_walk hf _ el c _ q ty' u htail
          (fun part hp => ht part (List.mem_cons_of_mem _ hp)) hw hu
        exact ⟨V, c', rfl, hc', hw', hu'⟩
      · rw [ite_eq_right hr] at heq
        exact nomatch congrArg ObservedPart.number (List.cons.inj heq).1
  | missing =>
    rw [observe_missing] at ht
    exact nomatch ht _ List.mem_cons_self

/-! ### An observation of a path a clause or a row names

`State.versionRead` admits a path where a row entry covers it or a clause
reads it. In either case one of the formal's regions follows the path. -/

/-- One step of an observation is a step of a path. -/
def SameStep (idx : String → Option Int) : ObservationStep → SStep → Prop
  | .field f, .field g => f = g
  | .payload v f, .payload u g => v = u ∧ f = g
  | .index z, .index x => idx x = some z
  | .missing, .index _ => True
  | _, _ => False

/-- An observation of the whole of a path, step by step. -/
inductive Along (idx : String → Option Int) : ObservationPath → SPath → Prop
  | nil : Along idx [] []
  | cons {s : ObservationStep} {t : SStep} {o : ObservationPath} {path : SPath} :
      SameStep idx s t → Along idx o path → Along idx (s :: o) (t :: path)

theorem Along.snoc {idx : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Along idx o path) {s : ObservationStep} {t : SStep} (hs : SameStep idx s t) :
    Along idx (o ++ [s]) (path ++ [t]) := by
  induction h with
  | nil => exact .cons hs .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem Along.follows {idx : String → Option Int} {o : ObservationPath} {path : SPath}
    (h : Along idx o path) : Follows idx o path := by
  induction h with
  | nil => exact .whole []
  | @cons s t o path h1 _ ih =>
    cases s <;> cases t <;> simp only [SameStep] at h1
    · subst h1
      exact .field _ ih
    · obtain ⟨rfl, rfl⟩ := h1
      exact .payload _ _ ih
    · exact .index h1 ih
    · exact .missing

/-- The integer an index of a clause has in a frozen frame is the one a
matching subscript has, where it has one. -/
def IndexAgrees (st : State σ) (eval : Term → Option Int) (idx : String → Option Int) : Prop :=
  ∀ (y : String) (e : Term), st.positionMatches y e = true → ∀ z, eval e = some z → idx y = some z

theorem sameStep_position {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) {y : String} {e : Term} (h : st.positionMatches y e = true) :
    SameStep idx (((eval e).map ObservationStep.index).getD .missing) (.index y) := by
  cases he : eval e with
  | none => exact True.intro
  | some z => exact hi y e h z he

theorem sameStep_kept {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) {y : String} {e : Term} (h : st.positionMatches y e = true) :
    SameStep idx (keptStep eval e) (.index y) := by
  have plain : e.direct = true ∧ e.norm = e := by
    unfold State.positionMatches at h
    split at h
    · exact ⟨rfl, by first | rfl | simp [Term.norm, Term.normAt]⟩
    · exact ⟨rfl, by first | rfl | simp [Term.norm, Term.normAt]⟩
    · cases h
  have same := sameStep_position hi h
  unfold keptStep
  rw [plain.2]
  cases he : eval e with
  | none =>
    simp only [plain.1, ↓reduceIte]
    exact True.intro
  | some z =>
    rw [he] at same
    exact same

theorem matches_along {st : State σ} {kept : Term → Bool} {eval : Term → Option Int}
    {idx : String → Option Int} (hi : IndexAgrees st eval idx) :
    ∀ (steps : List SStep) (t : Term), State.pathNames.matchesSteps st kept t steps = true →
      Along idx (t.observation fun i =>
        if kept i then keptStep eval i else .every) steps.reverse := by
  intro steps
  induction steps with
  | nil =>
    intro t h
    cases t with
    | deref t => exact .nil
    | _ => simp [State.pathNames.matchesSteps] at h
  | cons s steps ih =>
    intro t h
    cases t with
    | field t f =>
      cases s with
      | field g =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [List.reverse_cons]
        exact (ih t h).snoc rfl
      | payload _ _ => simp [State.pathNames.matchesSteps] at h
      | index _ => simp [State.pathNames.matchesSteps] at h
    | payload t v f =>
      cases s with
      | payload u g =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        rw [List.reverse_cons]
        exact (ih t h).snoc ⟨rfl, rfl⟩
      | field _ => simp [State.pathNames.matchesSteps] at h
      | index _ => simp [State.pathNames.matchesSteps] at h
    | index t i =>
      cases s with
      | index y =>
        simp only [State.pathNames.matchesSteps, Bool.and_eq_true] at h
        obtain ⟨⟨hk, hp⟩, h⟩ := h
        rw [List.reverse_cons]
        refine (ih t h).snoc ?_
        dsimp only
        rw [ite_eq_left hk]
        exact sameStep_kept hi hp
      | field _ => simp [State.pathNames.matchesSteps] at h
      | payload _ _ => simp [State.pathNames.matchesSteps] at h
    | _ => simp [State.pathNames.matchesSteps] at h

theorem rowCovers_follows {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) :
    ∀ (row path : SPath), st.rowCovers row path = true →
      Follows idx (row.map fun s => match s with
        | .field f => ObservationStep.field f
        | .payload v f => .payload v f
        | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing) path
  | [], path, _ => .whole path
  | s :: row, [], h => by simp [State.rowCovers] at h
  | s :: row, t :: path, h => by
    cases s with
    | index x =>
      cases t with
      | index y =>
        simp only [State.rowCovers, Bool.and_eq_true] at h
        have ih := rowCovers_follows hi row path h.2
        have hs := sameStep_position hi h.1
        rw [List.map_cons]
        dsimp only
        cases he : eval (.name x) with
        | none => exact .missing
        | some z =>
          rw [he] at hs
          exact .index hs ih
      | field _ => simp [State.rowCovers] at h
      | payload _ _ => simp [State.rowCovers] at h
    | field f =>
      cases t with
      | field g =>
        simp only [State.rowCovers, Bool.and_eq_true, beq_iff_eq, SStep.field.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact .field _ (rowCovers_follows hi row path h)
      | index _ => simp [State.rowCovers] at h
      | payload _ _ => simp [State.rowCovers] at h
    | payload v f =>
      cases t with
      | payload u g =>
        simp only [State.rowCovers, Bool.and_eq_true, beq_iff_eq, SStep.payload.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        exact .payload _ _ (rowCovers_follows hi row path h)
      | index _ => simp [State.rowCovers] at h
      | field _ => simp [State.rowCovers] at h

/-- A path a formal's version is read along is followed by one of the
regions its current observations have. -/
theorem versionRead_follows {st : State σ} {eval : Term → Option Int} {idx : String → Option Int}
    (hi : IndexAgrees st eval idx) {root : String} {path : SPath} {d : FormalReads}
    (hd : st.formal? root = some d) (h : st.versionRead root path = true) :
    ∃ o ∈ d.regions σ eval false, Follows idx o path := by
  unfold State.versionRead at h
  rw [hd] at h
  dsimp only at h
  have clause : ∀ (req : Bool) (u : ReadUse),
      (u.selection == some false && st.pathNames (u.keepPosition σ d req) path u.term) = true →
      Follows idx (u.region σ d req eval) path := by
    intro req u hu
    rw [Bool.and_eq_true] at hu
    have := (matches_along hi path.reverse u.term hu.2).follows
    rw [List.reverse_reverse] at this
    exact this
  have sel : ∀ (u : ReadUse) (b : Bool), (u.selection == some false && b) = true →
      (false || u.selection == some false) = true := by
    intro u b hu
    rw [Bool.and_eq_true] at hu
    rw [hu.1]
    rfl
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨row, hrow, hc⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true] at hc
    refine ⟨row.region eval, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hrow)), ?_⟩
    have hf := rowCovers_follows hi _ _ hc.2
    have hw : row.selection = .whole := beq_iff_eq.1 hc.1
    unfold RowRegion.region
    rw [hw]
    dsimp only
    rw [List.append_nil, ← List.map_append]
    exact hf
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
      exact ⟨u.region σ d true eval, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hu, sel u _ hc⟩))), clause true u hc⟩
    · obtain ⟨u, hu, hc⟩ := List.any_eq_true.1 h
      exact ⟨u.region σ d false eval, List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.2 ⟨hu, sel u _ hc⟩)), clause false u hc⟩

/-- A name in the frozen frame of a formal's arguments gives the integer its
entry version holds, or, where it is no parameter and no constant, none. -/
theorem frozen_name {st : State σ} {entry : Store} {memo : List (String × Option Held)} {d : FormalReads}
    {x : String} (hx : σ.constant x = none) {z : Int} (h : frozenIndex st entry memo d (.name x) = some z) :
    contentIndex memo (entryVerName x) = some z := by
  unfold frozenIndex at h
  dsimp only at h
  unfold evalInt at h
  simp only [evalVal, List.lookup_nil] at h
  split at h
  · next e he =>
    have hm := List.mem_of_find?_eq_some he
    have hname : e.name = x := by simpa using List.find?_some he
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.1 hm
    split at hy
    · next ty hh _ hc =>
      cases hy
      dsimp only at hname h
      subst hname
      unfold contentIndex contentValue
      rw [hc]
      cases hh with
      | owned w =>
        cases w <;> simp_all [Val.ofOwned, Val.asInt]
      | _ => simp at h
    · cases hy
  · simp [constRead, hx] at h

/-- The integer a matching subscript stands for by its node: a literal's, or
that of the version the node reads whole. -/
def matchIndex (st : State σ) (memo : List (String × Option Held)) (y : String) : Option Int :=
  match st.node? (st.canon y) with
  | some ⟨_, .val (.lit (.int _ _ i)), _⟩ => some i
  | some ⟨_, .val (.read ver []), _⟩ => contentIndex memo ver
  | _ => contentIndex memo y

theorem matchIndex_agrees (st s : State σ) (entry : Store) (memo : List (String × Option Held))
    (d : FormalReads) : IndexAgrees st (frozenIndex s entry memo d) (matchIndex st memo) := by
  intro y e h z hz
  unfold State.positionMatches at h
  unfold matchIndex
  split at h
  · next hn =>
    rw [hn]
    dsimp only
    rw [beq_iff_eq.1 h]
    simpa [frozenIndex, evalInt, evalVal, Val.asInt] using hz
  · next hn =>
    rw [hn]
    dsimp only
    rw [Bool.and_eq_true] at h
    rw [beq_iff_eq.1 h.1]
    exact frozen_name (Option.isNone_iff_eq_none.1 h.2) hz
  · cases h

/-- A subscript that has an integer content has the integer its node
stands for. -/
theorem matchIndex_of_content {st s : State σ} {v : SValuation} {y : String} {z : Int} (hw : s.WellFormed = true)
    (hy : st.canon y = y) (hn : st.node? y = s.node? y)
    (h : contentIndex (evalAll σ v s) y = some z) : matchIndex st (evalAll σ v s) y = some z := by
  unfold matchIndex
  rw [hy, hn]
  have hval : ∀ {nm : String} {sv : SVal} {ty : σ.Ty}, s.node? y = some ⟨nm, .val sv, ty⟩ →
      ∀ {w : Owned}, contentIn (evalAll σ v s) y = some (.owned w) →
        nodeContent σ v (evalAll σ v s) s.tyOf ⟨nm, .val sv, ty⟩ = some (.owned w) := by
    intro nm sv ty hf w hc
    have hname : nm = y := by simpa using List.find?_some hf
    subst hname
    exact val_content hw (List.mem_of_find?_eq_some hf) rfl hc
  have hcont : ∃ b sg, contentIn (evalAll σ v s) y = some (.owned (.int b sg z)) := by
    unfold contentIndex at h
    split at h
    · next b sg z' hv =>
      cases h
      exact ⟨b, sg, contentValue_some hv⟩
    · cases h
  obtain ⟨b, sg, hc⟩ := hcont
  split
  · next hf =>
    have h1 := hval hf hc
    simp only [nodeContent, Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at h1
    rw [h1.2.2]
  · next hf =>
    have h1 := hval hf hc
    have h2 : contentIn (evalAll σ v s) _ = some (.owned (.int b sg z)) := h1
    unfold contentIndex
    rw [contentValue_of h2]
  · exact h

/-- A path that is walked has an integer for each of its subscripts. -/
theorem walk_indexed {idx : String → Option Int} :
    ∀ (path : SPath) (w : Owned) (ty : σ.Ty) (r : Path × σ.Ty), walkPath σ idx w ty path = some r →
      ∀ x ∈ path.subscripts, ∃ z, idx x = some z
  | [], _, _, _, _, x, hx => by cases hx
  | .field f :: rest, w, ty, r, h, x, hx => by
    change x ∈ SPath.subscripts rest at hx
    simp only [walkPath] at h
    split at h
    · split at h
      · obtain ⟨r', h', _⟩ := Option.map_eq_some_iff.1 h
        exact walk_indexed rest _ _ r' h' x hx
      · split at h
        · next hr =>
          rw [Bool.and_eq_true, List.isEmpty_iff] at hr
          rw [hr.1] at hx
          cases hx
        · cases h
    · cases h
  | .payload vn f :: rest, w, ty, r, h, x, hx => by
    change x ∈ SPath.subscripts rest at hx
    simp only [walkPath] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨r', h', _⟩ := Option.map_eq_some_iff.1 h
          exact walk_indexed rest _ _ r' h' x hx
        · split at h
          · next hr =>
            rw [Bool.and_eq_true, List.isEmpty_iff] at hr
            rw [hr.1] at hx
            cases hx
          · cases h
      · cases h
    · cases h
  | .index y :: rest, w, ty, r, h, x, hx => by
    change x ∈ y :: SPath.subscripts rest at hx
    simp only [walkPath] at h
    split at h
    · next z _ hz =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, hz⟩
      · split at h
        · split at h
          · obtain ⟨r', h', _⟩ := Option.map_eq_some_iff.1 h
            exact walk_indexed rest _ _ r' h' x hx
          · split at h
            · next hr =>
              rw [Bool.and_eq_true, List.isEmpty_iff] at hr
              rw [hr.1] at hx
              cases hx
            · cases h
        · cases h
    · cases h

/-! ### What a version holds along a reference's path

A version of a root stands for a store at the root's place (`VersionOf`): an
ordinary root's is what the store holds there, and a formal's agrees with
what its capture selects at the formal's observations, or, for the version at
entry, holds all of it. -/

/-- A version of a root stands for the store `S`, in the contents of a
state's nodes: the whole of it where `whole` says so, else as
`RootAgreement` compares it. -/
def VersionOf (s : State σ) (memo : List (String × Option Held)) (entry S : Store) (root ver : String)
    (p : Place) (whole : Bool) : Prop :=
  match s.formal? root with
  | none => S.get? p = contentIn memo ver
  | some d => ∃ h ty, contentIn memo d.capture = some h ∧ s.tyOf ver = some ty ∧
      captureTyped σ ty d.mode entry p h = true ∧
      if whole then contentValue memo ver = captureContents S h
      else
        observedEach s d memo entry ty (captureContents S h) = observedEach s d memo entry ty (contentValue memo ver) ∧
          (∀ ps ∈ observedEach s d memo entry ty (captureContents S h), ∀ part ∈ ps, part.typed = true) ∧
          (∀ b es ks, h = .range b es ks → ∃ V, contentValue memo ver = some V ∧ V.partCount = es.length) ∧
          ((∀ b es ks, h ≠ .range b es ks) → observedEach s d memo entry ty (captureContents S h) ≠ [] →
            (contentValue memo ver).isSome = (captureContents S h).isSome ∧
            ∀ V, contentValue memo ver = some V → inTypeRange σ (.owned V) ty = true)

theorem versionOf_of_agreement (hl : StateLaws σ) {s : State σ} {memo : List (String × Option Held)}
    {entry S : Store} {root ver : String} {p : Place} (h : RootAgreement s memo entry S root ver p) :
    VersionOf s memo entry S root ver p false := by
  unfold RootAgreement at h
  unfold VersionOf
  cases hf : s.formal? root with
  | none =>
    rw [hf] at h
    exact h.1
  | some d =>
    rw [hf] at h
    dsimp only at h ⊢
    unfold formalAgreement at h
    dsimp only at h
    split at h
    · next hc ty cur hh hty hcur =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hsame⟩, _⟩, hcap⟩, _⟩, hlen⟩, htyped⟩, hobs⟩ := h
      have hct : ty = cur := hl.same_ty _ _ hsame
      subst hct
      refine ⟨hc, ty, hh, hcur, hcap, hobs, htyped, ?_, ?_⟩
      · rintro b es ks rfl
        dsimp only at hlen
        cases hv : contentValue memo ver with
        | none => rw [hv] at hlen; cases hlen
        | some V => rw [hv] at hlen; exact ⟨V, rfl, beq_iff_eq.1 hlen⟩
      · intro hnr hne
        have hlen' : ((observedEach s d memo entry ty (captureContents S hc)).isEmpty ||
            ((contentValue memo ver).isSome == (captureContents S hc).isSome &&
              (contentValue memo ver).all (fun w => inTypeRange σ (.owned w) ty) &&
              (captureContents S hc).all (fun w => inTypeRange σ (.owned w) ty))) = true := by
          cases hc with
          | range b es ks => exact absurd rfl (hnr b es ks)
          | ref _ => exact hlen
          | owned _ => exact hlen
        obtain ⟨h1, h2, _⟩ := plainClause_iff.1 hlen' hne
        refine ⟨h1, fun V hV => ?_⟩
        rw [hV] at h2
        exact h2
    · cases h

/-- The observation of one region is the same in the version and in what the
capture selects. -/
theorem region_agrees {s : State σ} {d : FormalReads} {memo : List (String × Option Held)} {entry : Store}
    {ty : σ.Ty} {w w' : Option Owned} {o : ObservationPath}
    (ho : o ∈ d.regions σ (frozenIndex s entry memo d) false)
    (heq : observedEach s d memo entry ty w = observedEach s d memo entry ty w')
    (ht : ∀ ps ∈ observedEach s d memo entry ty w, ∀ part ∈ ps, part.typed = true) :
    observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty w d.mode.isSome =
        observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty w' d.mode.isSome ∧
      ∀ part ∈ observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty w d.mode.isSome,
        part.typed = true := by
  refine ⟨?_, ht _ (List.mem_map_of_mem ho)⟩
  exact List.map_inj_left.1 heq o ho

theorem projection_of_formal {s : State σ} {root : String} {d : FormalReads} (hf : s.formal? root = some d) :
    s.projectionOf root = if d.mode.isSome then some d.capture else none := by
  unfold State.projectionOf
  rw [hf]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases d.mode <;> rfl

/-- The place a path below the root's own place names, by the walk of what
the store holds there. -/
theorem selected_ref {S : Store} {idx : String → Option Int} {ty : σ.Ty} {p q : Place} {ks : List Place} {path : SPath}
    (h : selectedPlace σ S idx ty (.ref p ks) path = some q) {u : Owned} (hu : ownedAt S q = some u) :
    ∃ W r ty', ownedAt S p = some W ∧ q = ⟨p.root, p.path ++ r⟩ ∧ walkPath σ idx W ty path = some (r, ty') ∧
      W.at? r = some u := by
  unfold selectedPlace at h
  dsimp only at h
  split at h
  · next he =>
    cases h
    rw [List.isEmpty_iff] at he
    subst he
    exact ⟨u, [], ty, hu, by rw [List.append_nil], rfl, by simp [Owned.at?]⟩
  · cases hW : ownedAt S p with
    | none => rw [hW] at h; cases h
    | some W =>
      rw [hW] at h
      cases hr : walkPath σ idx W ty path with
      | none =>
        simp only [Option.bind_eq_bind, Option.bind_some, hr, Option.bind_none] at h
        cases h
      | some r =>
        obtain ⟨r, ty'⟩ := r
        simp only [Option.bind_eq_bind, Option.bind_some, hr] at h
        cases h
        rw [ownedAt_suffix, hW] at hu
        exact ⟨W, r, ty', rfl, rfl, hr, hu⟩

/-- The version of a root with no projection: it holds what the store holds at
the root's place, or, as a formal's may, only has the store's parts at the
formal's current observations. -/
theorem version_below {s : State σ} {memo : List (String × Option Held)} {entry S : Store} {root ver : String}
    {p : Place} {whole : Bool} {ty : σ.Ty} (hver : VersionOf s memo entry S root ver p whole)
    (hty : s.tyOf ver = some ty) (hproj : s.projectionOf root = none) :
    contentValue memo ver = ownedAt S p ∨
      whole = false ∧ ∃ d, s.formal? root = some d ∧ ∀ o ∈ d.regions σ (frozenIndex s entry memo d) false,
        observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (ownedAt S p) false =
            observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (contentValue memo ver) false ∧
          ∀ part ∈ observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (ownedAt S p) false,
            part.typed = true := by
  unfold VersionOf at hver
  cases hf : s.formal? root with
  | none =>
    rw [hf] at hver
    have hget : S.get? p = contentIn memo ver := hver
    left
    unfold contentValue ownedAt
    cases hc : contentIn memo ver with
    | none => simp only [hget.trans hc]
    | some h => cases h <;> simp only [hget.trans hc]
  | some d =>
    rw [hf] at hver
    obtain ⟨h, ty', _, hty', hcap, hrest⟩ := hver
    rw [hty] at hty'
    cases hty'
    have hmode : d.mode = none := by
      rw [projection_of_formal hf] at hproj
      cases hm : d.mode with
      | none => rfl
      | some _ => rw [hm] at hproj; cases hproj
    have hh : ∃ ks, h = .ref p ks := by
      unfold captureTyped at hcap
      rw [hmode] at hcap
      cases h with
      | ref q' sel =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcap
        exact ⟨sel, by rw [hcap.1.2]⟩
      | range _ _ => simp at hcap
      | owned _ => cases hcap
    obtain ⟨ks, rfl⟩ := hh
    cases whole with
    | true =>
      rw [ite_eq_left rfl] at hrest
      exact Or.inl hrest
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hrest
      obtain ⟨hobs, htyped, _⟩ := hrest
      refine Or.inr ⟨rfl, d, rfl, fun o ho => ?_⟩
      obtain ⟨h1, h2⟩ := region_agrees ho hobs htyped
      rw [hmode] at h1 h2
      exact ⟨h1, h2⟩

/-- Below a root with no projection, a version holds at the place a path
names what the store holds there. -/
theorem version_at {t s : State σ} {v : SValuation} {entry S : Store} {root ver : String} {p q : Place}
    {path : SPath} {whole : Bool} {baseTy : σ.Ty} {u : Owned} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hproj : s.projectionOf root = none) (hformal : t.formal? root = s.formal? root)
    (hread : whole = true ∨ t.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, t.canon y = y ∧ t.node? y = s.node? y)
    (hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) baseTy (.ref p) path = some q)
    (hu : ownedAt S q = some u) :
    ∃ V r ty', contentValue (evalAll σ v s) ver = some V ∧ q = ⟨p.root, p.path ++ r⟩ ∧
      walkPath σ (contentIndex (evalAll σ v s)) V baseTy path = some (r, ty') ∧ V.at? r = some u := by
  obtain ⟨W, r, ty', hW, hq, hwalk, hat⟩ := selected_ref hsel hu
  rcases version_below hver hty hproj with hwh | ⟨hwf, d, hf, hag⟩
  · exact ⟨W, r, ty', hwh.trans hW, hq, hwalk, hat⟩
  rcases hread with hwh | hread
  · rw [hwf] at hwh; cases hwh
  have hidx : ∀ x ∈ path.subscripts,
      contentIndex (evalAll σ v s) x = matchIndex t (evalAll σ v s) x := by
    intro x hx
    obtain ⟨z, hz⟩ := walk_indexed path W baseTy _ hwalk x hx
    obtain ⟨h1, h2⟩ := hcanon x hx
    rw [hz, matchIndex_of_content hw h1 h2 hz]
  obtain ⟨o, ho, hfollow⟩ := versionRead_follows
    (matchIndex_agrees t s entry (evalAll σ v s) d) (hformal.trans hf) hread
  obtain ⟨h1, h2⟩ := hag o ho
  rw [hW] at h1 h2
  rw [walkPath_congr W baseTy path hidx] at hwalk
  obtain ⟨V, hV, hwV, haV⟩ := follows_walk hfollow [] baseTy W _ r ty' u h1 h2 hwalk hat
  refine ⟨V, r, ty', hV, hq, ?_, haV⟩
  rw [walkPath_congr V baseTy path hidx]
  exact hwV

/-- The other direction of `version_at`: what a version holds along a path it
may be read along, the store holds at the place the path takes. -/
theorem version_held {s : State σ} {v : SValuation} {entry S : Store} {root ver : String} {p : Place}
    {path : SPath} {baseTy ty' : σ.Ty} {V u : Owned} {r : Path} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p false) (hty : s.tyOf ver = some baseTy)
    (hproj : s.projectionOf root = none) (hread : s.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, s.canon y = y) (hV : contentValue (evalAll σ v s) ver = some V)
    (hwalk : walkPath σ (contentIndex (evalAll σ v s)) V baseTy path = some (r, ty')) (hu : V.at? r = some u) :
    ownedAt S ⟨p.root, p.path ++ r⟩ = some u := by
  rw [ownedAt_suffix]
  suffices h : ∃ W, ownedAt S p = some W ∧ W.at? r = some u by
    obtain ⟨W, h1, h2⟩ := h
    rw [h1]
    exact h2
  rcases version_below hver hty hproj with h | ⟨_, d, hf, hag⟩
  · exact ⟨V, h.symm.trans hV, hu⟩
  have hidx : ∀ x ∈ path.subscripts,
      contentIndex (evalAll σ v s) x = matchIndex s (evalAll σ v s) x := by
    intro x hx
    obtain ⟨z, hz⟩ := walk_indexed path V baseTy _ hwalk x hx
    rw [hz, matchIndex_of_content hw (hcanon x hx) rfl hz]
  obtain ⟨o, ho, hfollow⟩ := versionRead_follows (matchIndex_agrees s s entry (evalAll σ v s) d) hf hread
  obtain ⟨h1, h2⟩ := hag o ho
  rw [hV] at h1
  rw [h1] at h2
  rw [walkPath_congr V baseTy path hidx] at hwalk
  obtain ⟨W, hW, _, hat⟩ := follows_walk hfollow [] baseTy V _ r ty' u h1.symm h2 hwalk hu
  exact ⟨W, hW, hat⟩

/-! ### What a version of a projected root holds -/

theorem idxOf_nodup : ∀ {es : List Place} {i : Nat} {q : Place}, es.Nodup → es[i]? = some q → es.idxOf q = i
  | [], _, _, _, h => by simp at h
  | e :: es, 0, q, _, h => by
    have : e = q := by simpa using h
    subst this
    simp
  | e :: es, i + 1, q, hn, h => by
    have hq : es[i]? = some q := by simpa using h
    have hne : e ≠ q := fun he => (List.nodup_cons.1 hn).1 (he ▸ List.mem_of_getElem? hq)
    have hb : (e == q) = false := beq_eq_false_iff_ne.2 hne
    rw [List.idxOf_cons, hb, ite_eq_right Bool.false_ne_true, idxOf_nodup (List.nodup_cons.1 hn).2 hq]

/-- A covered place is the covering one followed by the rest of its path. -/
theorem covers_split {b q : Place} (h : b.covers q = true) : ∃ r, q = ⟨b.root, b.path ++ r⟩ := by
  obtain ⟨br, bp⟩ := b
  obtain ⟨qr, qp⟩ := q
  unfold Place.covers at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h
  obtain ⟨rfl, r, rfl⟩ := h
  exact ⟨r, rfl⟩

theorem covers_append (b : Place) (r : Path) : b.covers ⟨b.root, b.path ++ r⟩ = true := by
  unfold Place.covers
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  exact ⟨by first | trivial | rfl, r, rfl⟩

theorem versionPath_plain {src : RangeSource} (hs : src.projection = none) (b : Place) (parent : Option Held)
    (r : Path) : src.versionPath (some b) parent ⟨b.root, b.path ++ r⟩ = some r := by
  unfold RangeSource.versionPath
  rw [hs]
  simp [covers_append, guard]

theorem option_failure {α : Type} : (failure : Option α) = none := rfl

/-- The place a path names in the elements a range holds. -/
theorem selected_range {S : Store} {idx : String → Option Int} {ty : σ.Ty} {q : Place} {b : RunBase} {es : List Place}
    {ks : List Place} {path : SPath} (h : selectedPlace σ S idx ty (.range b es ks) path = some q) {u : Owned}
    (hu : ownedAt S q = some u) :
    ∃ x rest z el q0 c r ty', path = .index x :: rest ∧ idx x = some z ∧ 0 ≤ z ∧ σ.element ty = some el ∧
      es[z.toNat]? = some q0 ∧ ownedAt S q0 = some c ∧ walkPath σ idx c el rest = some (r, ty') ∧
      c.at? r = some u ∧ q = ⟨q0.root, q0.path ++ r⟩ := by
  cases path with
  | nil => simp [selectedPlace] at h
  | cons step rest =>
    cases step with
    | field _ => simp [selectedPlace] at h
    | payload _ _ => simp [selectedPlace] at h
    | index x =>
      cases hz : idx x with
      | none => simp [selectedPlace, hz] at h
      | some z =>
        by_cases h0 : 0 ≤ z
        · cases hel : σ.element ty with
          | none => simp [selectedPlace, hz, hel, guard] at h
          | some el =>
            cases hq : es[z.toNat]? with
            | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq] at h
            | some q0 =>
              cases rest with
              | nil =>
                have : q0 = q := by simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h
                subst this
                exact ⟨x, [], z, el, q0, u, [], el, rfl, hz, h0, rfl, hq, hu, rfl, by simp [Owned.at?],
                  by rw [List.append_nil]⟩
              | cons t rest =>
                cases hc : ownedAt S q0 with
                | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc] at h
                | some c =>
                  cases hw : walkPath σ idx c el (t :: rest) with
                  | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc, hw] at h
                  | some r =>
                    obtain ⟨r, ty'⟩ := r
                    have hqq : (⟨q0.root, q0.path ++ r⟩ : Place) = q := by
                      simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq, hc, hw] using h
                    subst hqq
                    rw [ownedAt_suffix, hc] at hu
                    exact ⟨x, t :: rest, z, el, q0, c, r, ty', rfl, hz, h0, rfl, hq, hc, hw, hu, rfl⟩
        · simp [selectedPlace, hz, h0, guard, option_failure] at h

/-- The path `q` of a version leads to `p` from the root's place `base`, or
from the element of the capture `parent` that it starts with. -/
def LandsFrom (projection : Option String) (base : Option Place) (parent : Option Held) (p : Place) (q : Path) :
    Prop :=
  match projection with
  | none => ∃ b, base = some b ∧ p = ⟨b.root, b.path ++ q⟩
  | some _ => ∃ b es ks i e tail, parent = some (.range b es ks) ∧ es[i]? = some e ∧ q = i :: tail ∧
      p = ⟨e.root, e.path ++ tail⟩

theorem LandsFrom.append {projection : Option String} {base : Option Place} {parent : Option Held} {p : Place}
    {q : Path} (h : LandsFrom projection base parent p q) (t : Path) :
    LandsFrom projection base parent ⟨p.root, p.path ++ t⟩ (q ++ t) := by
  cases projection with
  | none =>
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨b, hb, by rw [List.append_assoc]⟩
  | some _ =>
    obtain ⟨b, es, ks, i, e, tail, hp, he, rfl, rfl⟩ := h
    exact ⟨b, es, ks, i, e, tail ++ t, hp, he, rfl, by rw [List.append_assoc]⟩

theorem versionPath_lands {src : RangeSource} {base : Option Place} {parent : Option Held} {p : Place} {q : Path}
    (h : src.versionPath base parent p = some q) : LandsFrom src.projection base parent p q := by
  cases hp : src.projection with
  | none =>
    cases base with
    | none => simp [RangeSource.versionPath, hp] at h
    | some b =>
      cases hc : b.covers p with
      | false => simp [RangeSource.versionPath, hp, hc, guard, option_failure] at h
      | true =>
        obtain ⟨r, rfl⟩ := covers_split hc
        rw [versionPath_plain hp] at h
        cases h
        exact ⟨b, rfl, rfl⟩
  | some c =>
    cases parent with
    | none => simp [RangeSource.versionPath, hp] at h
    | some x =>
      cases x with
      | owned _ => simp [RangeSource.versionPath, hp] at h
      | ref _ _ => simp [RangeSource.versionPath, hp] at h
      | range b es ks =>
        cases hf : es.find? (fun q => q.covers p) with
        | none => simp [RangeSource.versionPath, hp, hf] at h
        | some e =>
          have h1 : some (es.idxOf e :: p.path.drop e.path.length) = some q := by
            simpa [RangeSource.versionPath, hp, hf] using h
          have hm : e ∈ es := List.mem_of_find?_eq_some hf
          have hi : es.idxOf e < es.length := List.idxOf_lt_length_iff.2 hm
          have hc : e.covers p = true := by simpa using List.find?_some hf
          obtain ⟨r, rfl⟩ := covers_split hc
          refine ⟨b, es, ks, es.idxOf e, e, r, rfl, ?_, ?_, rfl⟩
          · rw [List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
          · rw [← Option.some.inj h1, List.drop_left]

/-- Two places that cover one place overlap. -/
theorem overlaps_of_common {e f q : Place} (h : e.covers q = true) (h' : f.covers q = true) :
    e.overlaps f = true := by
  obtain ⟨er, ep⟩ := e
  obtain ⟨fr, fp⟩ := f
  obtain ⟨qr, qp⟩ := q
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  subst h1
  subst h3
  simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isPrefixOf_iff_prefix]
  rcases List.prefix_or_prefix_of_prefix h2 h4 with h | h
  · exact Or.inl ⟨by first | trivial | rfl, h⟩
  · exact Or.inr ⟨by first | trivial | rfl, h⟩

/-- At most one element of a run covers a place. -/
theorem placesApart_index : ∀ {es : List Place} {i j : Nat} {e f q : Place}, placesApart es = true →
    es[i]? = some e → es[j]? = some f → e.covers q = true → f.covers q = true → i = j
  | [], _, _, _, _, _, _, hi, _, _, _ => by simp at hi
  | p :: ps, i, j, e, f, q, h, hi, hj, he, hf => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (show (ps.all (fun q => !p.overlaps q) && placesApart ps) = true from h)
    have apart : ∀ {g : Place} {k : Nat}, ps[k]? = some g → p.covers q = true → g.covers q = true → False := by
      intro g k hk hp hg
      have h3 := List.all_eq_true.1 h1 g (List.mem_of_getElem? hk)
      rw [overlaps_of_common hp hg] at h3
      cases h3
    cases i with
    | zero =>
      have hpe : p = e := by simpa using hi
      subst hpe
      cases j with
      | zero => rfl
      | succ j => exact (apart (k := j) (by simpa using hj) he hf).elim
    | succ i =>
      cases j with
      | zero =>
        have hpf : p = f := by simpa using hj
        subst hpf
        exact (apart (k := i) (by simpa using hi) hf he).elim
      | succ j => exact congrArg (· + 1) (placesApart_index h2 (by simpa using hi) (by simpa using hj) he hf)

/-- An element of a projected root's capture has the slot it is listed at. -/
theorem versionPath_projected {src : RangeSource} {c : String} (hs : src.projection = some c) (base : Option Place)
    {q : Place} {b : RunBase} {es : List Place} {ks : List Place} {i : Nat} (ha : placesApart es = true) (hq : es[i]? = some q) :
    src.versionPath base (some (.range b es ks)) q = some [i] := by
  have hc : q.covers q = true := by
    have h := covers_append q []
    rwa [List.append_nil] at h
  have hf : es.find? (fun e => e.covers q) = some q := by
    cases h : es.find? (fun e => e.covers q) with
    | none => exact absurd hc (List.find?_eq_none.1 h q (List.mem_of_getElem? hq))
    | some e =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some h)
      have hji := placesApart_index ha hj hq (by simpa using List.find?_some h) hc
      rw [hji, hq] at hj
      exact hj.symm
  unfold RangeSource.versionPath
  rw [hs]
  simp [hf, idxOf_nodup (placesApart_nodup ha) hq]

/-- The address of a reference's own place, where the version has a part. -/
theorem placeAddress_whole {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent : Option Held} {q : Place} {ty : Option σ.Ty} {el : σ.Ty} {V u : Owned} {k : Path}
    (hk : src.versionPath base parent q = some k) (ht : ty.bind σ.referent = some el) (hu : V.at? k = some u) :
    src.placeAddress σ idx base parent q ty (some V) [] = some (q, k) := by
  have hg : (k.isEmpty || (V.setAt k none).isSome) = true := by
    cases k with
    | nil => rfl
    | cons i r => exact setAt_of_at (List.cons_ne_nil i r) hu
  unfold RangeSource.placeAddress
  rw [hk, ht]
  show ((guard ((k.isEmpty || (V.setAt k none).isSome) = true) : Option Unit).bind fun _ => some (q, k)) = _
  unfold guard
  rw [ite_eq_left hg]
  rfl

/-- The address a range's source gives a path, where the version holds the
element the path begins from. -/
theorem address_of {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent : Option Held}
    {q0 : Place} {b : RunBase} {es ks : List Place} {refTy : Option σ.Ty} {ty el ty' : σ.Ty} {V c : Owned} {x : String}
    {rest : SPath} {z : Int} {k r : Path} (hz : idx x = some z) (h0 : 0 ≤ z) (hq : es[z.toNat]? = some q0)
    (hrel : src.versionPath base parent q0 = some k) (hr : refTy.bind σ.referent = some ty)
    (hel : σ.element ty = some el) (hk : rest = [] → k ≠ []) (hc : V.at? k = some c)
    (hw : walkPath σ idx c el rest = some (r, ty')) :
    src.address σ idx base parent (some (.range b es ks)) refTy (some V) (.index x :: rest) =
      some (⟨q0.root, q0.path ++ r⟩, k ++ r) := by
  cases rest with
  | nil =>
    have hr0 : r = [] := by
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hw
      exact hw.1.symm
    subst hr0
    rw [List.append_nil, List.append_nil]
    simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, setAt_of_at (hk rfl) hc]
  | cons t rest =>
    simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, hc, hw]

/-- The version of a projected root: its capture is a range, whose elements
the version lists in the capture's order. -/
theorem versionOf_projected {s : State σ} {memo : List (String × Option Held)} {entry S : Store}
    {root ver : String} {p : Place} {whole : Bool} {d : FormalReads} {ty : σ.Ty}
    (hver : VersionOf s memo entry S root ver p whole) (hf : s.formal? root = some d) (hm : d.mode.isSome = true)
    (hty : s.tyOf ver = some ty) :
    ∃ keyed es ks el V, contentIn memo d.capture = some (.range ⟨p, keyed⟩ es ks) ∧ es.Nodup ∧ σ.element ty = some el ∧
      contentValue memo ver = some V ∧
      (V = projectRange S es ∨ whole = false ∧ ∀ o ∈ d.regions σ (frozenIndex s entry memo d) false,
        observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (some (projectRange S es)) true =
            observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty (some V) true ∧
          ∀ part ∈ observePath σ (fun x => frozenIndex s entry memo d (.name x)) o [] ty
            (some (projectRange S es)) true, part.typed = true) := by
  unfold VersionOf at hver
  rw [hf] at hver
  obtain ⟨h, ty0, hh, hty0, hcap, hrest⟩ := hver
  rw [hty] at hty0
  cases hty0
  unfold captureTyped at hcap
  cases h with
  | owned _ => cases hcap
  | ref _ =>
    simp only [Bool.and_eq_true] at hcap
    cases hmo : d.mode with
    | none => rw [hmo] at hm; cases hm
    | some _ => rw [hmo] at hcap; exact nomatch hcap.1.1
  | range b es ks =>
    obtain ⟨b, keyed⟩ := b
    simp only [Bool.and_eq_true, beq_iff_eq] at hcap
    obtain ⟨⟨⟨⟨_, rfl⟩, hn⟩, -⟩, hel⟩ := hcap
    replace hn := placesApart_nodup hn
    cases he : σ.element ty with
    | none => rw [he] at hel; cases hel
    | some el =>
      cases whole with
      | true =>
        rw [ite_eq_left rfl] at hrest
        exact ⟨keyed, es, ks, el, _, hh, hn, rfl, hrest, Or.inl rfl⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hrest
        obtain ⟨hobs, htyped, hsome, _⟩ := hrest
        obtain ⟨V, hV, _⟩ := hsome _ _ _ rfl
        refine ⟨keyed, es, ks, el, V, hh, hn, rfl, hV, Or.inr ⟨rfl, fun o ho => ?_⟩⟩
        obtain ⟨h1, h2⟩ := region_agrees ho hobs htyped
        rw [hm, hV] at h1
        rw [hm] at h2
        exact ⟨h1, h2⟩

/-- The elements of a projected root's capture lie apart. -/
theorem versionOf_apart {s : State σ} {memo : List (String × Option Held)} {entry S : Store}
    {root ver : String} {p : Place} {b : RunBase} {es ks : List Place} {whole : Bool} {d : FormalReads}
    (hver : VersionOf s memo entry S root ver p whole) (hf : s.formal? root = some d)
    (hh : contentIn memo d.capture = some (.range b es ks)) : placesApart es = true := by
  unfold VersionOf at hver
  rw [hf] at hver
  obtain ⟨h, ty0, hh0, _, hcap, _⟩ := hver
  rw [hh] at hh0
  cases hh0
  unfold captureTyped at hcap
  simp only [Bool.and_eq_true] at hcap
  exact hcap.1.1.2

theorem projectRange_get (S : Store) (es : List Place) (i : Nat) :
    (projectRange S es).at? [i] = es[i]?.bind (ownedAt S) := by
  rw [projectRange_at]
  congr 1
  funext q
  rw [List.append_nil]

/-- A read of a projected root's version, at the slot its path begins from,
gives what the store holds at the place the path names. -/
theorem version_slot {t s : State σ} {v : SValuation} {entry S : Store} {root ver ref : String} {p q : Place}
    {parent : Held} {path : SPath} {whole : Bool} {baseTy : σ.Ty} {u : Owned} {d : FormalReads}
    {refTy : Option σ.Ty} {base : Option Place} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hf : s.formal? root = some d) (hm : d.mode.isSome = true) (hformal : t.formal? root = s.formal? root)
    (hread : whole = true ∨ t.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, t.canon y = y ∧ t.node? y = s.node? y)
    (hparent : contentIn (evalAll σ v s) d.capture = some parent) (hr : refTy.bind σ.referent = some baseTy)
    (hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) baseTy parent path = some q)
    (hu : ownedAt S q = some u) :
    ∃ V r, contentValue (evalAll σ v s) ver = some V ∧
      (⟨root, ref, some d.capture, []⟩ : RangeSource).address σ (contentIndex (evalAll σ v s)) base (some parent)
        (some parent) refTy (some V) path = some (q, r) ∧ V.at? r = some u := by
  obtain ⟨_, es, ks, el, V, hh, hn, hel, hV, hag⟩ := versionOf_projected hver hf hm hty
  rw [hh] at hparent
  cases hparent
  obtain ⟨x, rest, z, el', q0, c, r, ty', rfl, hz, h0, hel', hq, hc, hwalk, hat, rfl⟩ := selected_range hsel hu
  rw [hel] at hel'
  cases hel'
  have hP : (projectRange S es).at? [z.toNat] = some c := by
    rw [projectRange_get, hq]
    exact hc
  suffices hs : ∃ c', V.at? [z.toNat] = some c' ∧
      walkPath σ (contentIndex (evalAll σ v s)) c' el rest = some (r, ty') ∧ c'.at? r = some u by
    obtain ⟨c', h1, h2, h3⟩ := hs
    refine ⟨V, [z.toNat] ++ r, hV, address_of hz h0 hq (versionPath_projected rfl base (versionOf_apart hver hf hh) hq) hr hel
      (fun _ => List.cons_ne_nil _ _) h1 h2, ?_⟩
    rw [List.singleton_append, at_cons, h1]
    exact h3
  rcases hag with rfl | ⟨hwf, hag⟩
  · exact ⟨c, hP, hwalk, hat⟩
  · rcases hread with hwh | hread
    · rw [hwf] at hwh; cases hwh
    · have hidx : ∀ y ∈ SPath.subscripts (.index x :: rest), ∀ k, contentIndex (evalAll σ v s) y = some k →
          matchIndex t (evalAll σ v s) y = some k := by
        intro y hy k hk
        obtain ⟨h1, h2⟩ := hcanon y hy
        exact matchIndex_of_content hw h1 h2 hk
      have hrest : ∀ y ∈ SPath.subscripts rest,
          contentIndex (evalAll σ v s) y = matchIndex t (evalAll σ v s) y := by
        intro y hy
        obtain ⟨k, hk⟩ := walk_indexed rest c el _ hwalk y hy
        rw [hk, hidx y (List.mem_cons_of_mem x hy) k hk]
      obtain ⟨o, ho, hfollow⟩ := versionRead_follows
        (matchIndex_agrees t s entry (evalAll σ v s) d) (hformal.trans hf) hread
      obtain ⟨h1, h2⟩ := hag o ho
      rw [walkPath_congr c el rest hrest] at hwalk
      have hlt : z.toNat < (projectRange S es).partCount := by
        rw [projectRange_count]
        rcases Nat.lt_or_ge z.toNat es.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hq
          cases hq
      obtain ⟨V', c', hV', hc', hw', hat'⟩ := follows_slot hfollow (hidx x List.mem_cons_self z hz) h0 hel hlt hP
        h1 h2 hwalk hat
      cases hV'
      refine ⟨c', hc', ?_, hat'⟩
      rw [walkPath_congr c' el rest hrest]
      exact hw'

/-- What the address of a projected source is made of, where the version holds
something there: the slot its path begins from and the walk below it. -/
theorem address_slot {src : RangeSource} {c : String} (hs : src.projection = some c) {idx : String → Option Int}
    {base : Option Place} {q : Place} {b : RunBase} {es ks : List Place} {refTy : Option σ.Ty} {ty el : σ.Ty} {V u : Owned}
    {path : SPath} {k : Path} (ha : placesApart es = true) (hr : refTy.bind σ.referent = some ty)
    (hel : σ.element ty = some el)
    (h : src.address σ idx base (some (.range b es ks)) (some (.range b es ks)) refTy (some V) path = some (q, k))
    (hu : V.at? k = some u) :
    ∃ x rest z q0 c' r ty', path = .index x :: rest ∧ idx x = some z ∧ 0 ≤ z ∧ es[z.toNat]? = some q0 ∧
      V.at? [z.toNat] = some c' ∧ walkPath σ idx c' el rest = some (r, ty') ∧ c'.at? r = some u ∧
      k = [z.toNat] ++ r ∧ q = ⟨q0.root, q0.path ++ r⟩ := by
  cases path with
  | nil => simp [RangeSource.address, RangeSource.elementAddress] at h
  | cons step rest =>
    cases step with
    | field _ => simp [RangeSource.address, RangeSource.elementAddress] at h
    | payload _ _ => simp [RangeSource.address, RangeSource.elementAddress] at h
    | index x =>
      cases hz : idx x with
      | none => simp [RangeSource.address, RangeSource.elementAddress, hz] at h
      | some z =>
        by_cases h0 : 0 ≤ z
        · cases hq : es[z.toNat]? with
          | none => simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq] at h
          | some q0 =>
            have hrel := versionPath_projected hs base (b := b) (ks := ks) ha hq
            cases rest with
            | nil =>
              have h1 : q0 = q ∧ [z.toNat] = k := by
                cases hg : (V.setAt [z.toNat] none).isSome with
                | true => simpa [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, hg] using h
                | false =>
                  simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, hg, option_failure] at h
              obtain ⟨rfl, rfl⟩ := h1
              exact ⟨x, [], z, q0, u, [], el, rfl, hz, h0, hq, hu, rfl, by simp [Owned.at?], rfl,
                by rw [List.append_nil]⟩
            | cons t rest =>
              cases hc : V.at? [z.toNat] with
              | none => simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, hc] at h
              | some c' =>
                cases hw : walkPath σ idx c' el (t :: rest) with
                | none => simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, hc, hw] at h
                | some r =>
                  obtain ⟨r, ty'⟩ := r
                  have h1 : (⟨q0.root, q0.path ++ r⟩ : Place) = q ∧ [z.toNat] ++ r = k := by
                    simpa [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, derefStep, hq, hrel, hr, hel, hc, hw] using h
                  obtain ⟨rfl, rfl⟩ := h1
                  rw [List.singleton_append, at_cons, hc] at hu
                  exact ⟨x, t :: rest, z, q0, c', r, ty', rfl, hz, h0, hq, hc, hw, hu, rfl, rfl⟩
        · simp [RangeSource.address, RangeSource.elementAddress, hz, h0, guard, option_failure] at h

/-- Two typed versions that one observation cannot tell apart both hold the
slot its path selects. -/
theorem follows_count {idx i : String → Option Int} {o : ObservationPath} {x : String} {z : Int} {rest : SPath}
    (h : Follows idx o (.index x :: rest)) (hz : idx x = some z) (hz0 : 0 ≤ z) {ty el : σ.Ty}
    (he : σ.element ty = some el) {P V : Owned} (hn : z.toNat < P.partCount)
    (heq : observePath σ i o [] ty (some P) true = observePath σ i o [] ty (some V) true)
    (ht : ∀ part ∈ observePath σ i o [] ty (some P) true, part.typed = true) : z.toNat < V.partCount := by
  cases h with
  | whole =>
    rw [observe_elements i [] ty el P he, observe_elements i [] ty el V he] at heq
    have hlen := congrArg List.length heq
    simp only [List.length_map, List.length_range] at hlen
    omega
  | @index o' _ _ z' hz' hf =>
    rw [hz] at hz'
    cases hz'
    rw [observe_slot i z o' [] ty el P he, ite_eq_left ⟨hz0, hn⟩] at heq
    dsimp only at heq
    rw [observe_slot i z o' [] ty el V he] at heq
    by_cases hr : 0 ≤ z ∧ z.toNat < V.partCount
    · exact hr.2
    · rw [ite_eq_right hr] at heq
      exact nomatch congrArg ObservedPart.number (List.cons.inj heq).1
  | missing =>
    rw [observe_missing] at ht
    exact nomatch ht _ List.mem_cons_self

/-- The other direction of `version_slot`: what a projected root's version
holds along a path it may be read along, the store holds at the address the
path takes. -/
theorem slot_held {s : State σ} {v : SValuation} {entry S : Store} {root ver ref : String} {p q : Place}
    {parent : Held} {path : SPath} {baseTy : σ.Ty} {V u : Owned} {d : FormalReads} {refTy : Option σ.Ty}
    {base : Option Place} {k : Path} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p false) (hty : s.tyOf ver = some baseTy)
    (hf : s.formal? root = some d) (hm : d.mode.isSome = true) (hread : s.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, s.canon y = y) (hr : refTy.bind σ.referent = some baseTy)
    (hparent : contentIn (evalAll σ v s) d.capture = some parent)
    (hV : contentValue (evalAll σ v s) ver = some V)
    (haddr : (⟨root, ref, some d.capture, []⟩ : RangeSource).address σ (contentIndex (evalAll σ v s)) base
      (some parent) (some parent) refTy (some V) path = some (q, k)) (hu : V.at? k = some u) :
    ownedAt S q = some u := by
  obtain ⟨_, es, ks, el, V', hh, hn, hel, hV', hag⟩ := versionOf_projected hver hf hm hty
  rw [hh] at hparent
  cases hparent
  obtain rfl : V = V' := Option.some.inj (hV.symm.trans hV')
  obtain ⟨x, rest, z, q0, c, r, ty', rfl, hz, h0, hq, hc, hwalk, hat, _, rfl⟩ :=
    address_slot rfl (versionOf_apart hver hf hh) hr hel haddr hu
  have hP : (projectRange S es).at? [z.toNat] = ownedAt S q0 := by
    rw [projectRange_get, hq]
    rfl
  rw [ownedAt_suffix]
  suffices h : ∃ c', ownedAt S q0 = some c' ∧ c'.at? r = some u by
    obtain ⟨c', h1, h2⟩ := h
    rw [h1]
    exact h2
  rcases hag with hag | ⟨_, hag⟩
  · rw [hag] at hc
    exact ⟨c, hP.symm.trans hc, hat⟩
  have hidx : ∀ y ∈ SPath.subscripts (.index x :: rest), ∀ k, contentIndex (evalAll σ v s) y = some k →
      matchIndex s (evalAll σ v s) y = some k :=
    fun y hy k hk => matchIndex_of_content hw (hcanon y hy) rfl hk
  have hrest : ∀ y ∈ SPath.subscripts rest,
      contentIndex (evalAll σ v s) y = matchIndex s (evalAll σ v s) y := by
    intro y hy
    obtain ⟨k, hk⟩ := walk_indexed rest c el _ hwalk y hy
    rw [hk, hidx y (List.mem_cons_of_mem x hy) k hk]
  obtain ⟨o, ho, hfollow⟩ := versionRead_follows (matchIndex_agrees s s entry (evalAll σ v s) d) hf hread
  obtain ⟨h1, h2⟩ := hag o ho
  have hlt : z.toNat < V.partCount := by
    refine follows_count hfollow (hidx x List.mem_cons_self z hz) h0 hel (P := projectRange S es) ?_ h1 h2
    rw [projectRange_count]
    rcases Nat.lt_or_ge z.toNat es.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hq
      cases hq
  rw [h1] at h2
  rw [walkPath_congr c el rest hrest] at hwalk
  obtain ⟨_, c', hW, hc', _, hat'⟩ := follows_slot hfollow (hidx x List.mem_cons_self z hz) h0 hel hlt hc
    h1.symm h2 hwalk hat
  cases hW
  exact ⟨c', hP.symm.trans hc', hat'⟩

/-! ### The private vector of a range -/

theorem mapM_some {α β γ : Type} {f : α → Option β} {g : β → γ} {k : α → γ} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, f a = some b ∧ g b = k a) → ∃ bs, l.mapM f = some bs ∧ bs.map g = l.map k
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, h1, h2⟩ := h a List.mem_cons_self
    obtain ⟨bs, h3, h4⟩ := mapM_some l fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨b :: bs, ?_, by rw [List.map_cons, List.map_cons, h2, h4]⟩
    rw [List.mapM_cons, h1, h3]
    rfl

/-- The projection of a version is the private vector of what the range
selects in a store, where the version holds each element at the path its
source gives. -/
theorem contents_of {src : RangeSource} {base : Option Place} {parent : Option Held} {b : RunBase}
    {es : List Place} {ks : List Place} {V : Owned} {S : Store}
    (h : ∀ (i : Nat) (q : Place), es[i]? = some q → ∃ r, src.versionPath base parent q = some r ∧ V.at? r = ownedAt S q) :
    src.contents base parent (some (.range b es ks)) (some V) = some (projectRange S es) := by
  obtain ⟨ps, h1, h2⟩ := mapM_some (f := fun i => do
      let some (.inl p) := derefStep (.range b es ks) (.index i) | none
      src.versionPath base parent p) (g := fun p => V.at? p) (k := fun i => es[i]?.bind (ownedAt S))
    (List.range es.length) (by
      intro i hi
      have hlt : i < es.length := List.mem_range.1 hi
      obtain ⟨r, h1, h2⟩ := h i es[i] (List.getElem?_eq_getElem hlt)
      refine ⟨r, ?_, ?_⟩
      · simp only [derefStep, List.getElem?_eq_getElem hlt, Option.map_some]
        exact h1
      · rw [h2, List.getElem?_eq_getElem hlt]
        rfl)
  have h3 : (List.range es.length).map (fun i => es[i]?.bind (ownedAt S)) = es.map (ownedAt S) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    rcases Nat.lt_or_ge i es.length with hi | hi
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
      simp [List.getElem?_eq_getElem hi]
    · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none hi]
      rfl
  unfold RangeSource.contents
  have hlen : derefStep (.range b es ks) .len = some (.inr es.length) := rfl
  simp only [Option.bind_eq_bind, Option.bind_some, hlen]
  refine (congrArg (fun o => Option.bind o fun paths =>
    some (Owned.agg false 0 (Parts.ofList (paths.map fun p => V.at? p)))) h1).trans ?_
  simp only [Option.bind_some, projectRange, projectSlots]
  rw [h2, h3]

theorem follows_nil {idx : String → Option Int} {o : ObservationPath} (h : Follows idx o []) : o = [] := by
  cases h
  rfl

/-- A projected root's version, read whole, holds the captured elements in
order. -/
theorem whole_slots {t s : State σ} {v : SValuation} {entry S : Store} {root ver : String} {p : Place} {b : RunBase}
    {whole : Bool} {baseTy : σ.Ty} {d : FormalReads} {fs ls : List Place} {U : Owned}
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hf : s.formal? root = some d) (hm : d.mode.isSome = true) (hformal : t.formal? root = s.formal? root)
    (hread : whole = true ∨ t.versionRead root [] = true)
    (hcap : contentIn (evalAll σ v s) d.capture = some (.range b fs ls))
    (hU : contentValue (evalAll σ v s) ver = some U) :
    ∀ (i : Nat) (q : Place), fs[i]? = some q → U.at? [i] = ownedAt S q := by
  obtain ⟨_, es, ks, el, V, hh, hn, hel, hV, hag⟩ := versionOf_projected hver hf hm hty
  rw [hh] at hcap
  cases hcap
  rw [hV] at hU
  cases hU
  intro i q hq
  have hP : (projectRange S fs).at? [i] = ownedAt S q := by rw [projectRange_get, hq]; rfl
  rcases hag with rfl | ⟨hwf, hag⟩
  · exact hP
  · rcases hread with hwh | hread
    · rw [hwf] at hwh; cases hwh
    · obtain ⟨o, ho, hfollow⟩ := versionRead_follows
        (matchIndex_agrees t s entry (evalAll σ v s) d) (hformal.trans hf) hread
      cases follows_nil hfollow
      obtain ⟨h1, _⟩ := hag [] ho
      rw [observe_elements _ [] baseTy el _ hel, observe_elements _ [] baseTy el _ hel] at h1
      have hlen := congrArg List.length h1
      simp only [List.length_map, List.length_range] at hlen
      have hlt : i < (projectRange S fs).partCount := by
        rw [projectRange_count]
        rcases Nat.lt_or_ge i fs.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hq
          cases hq
      have hlt' : i < U.partCount := by omega
      have hg := congrArg (fun l => (l[i]?).map ObservedPart.value) h1
      simp only [List.getElem?_map, List.getElem?_range hlt, List.getElem?_range hlt', Option.map_some,
        Option.some.injEq] at hg
      rw [← hg, hP]

theorem projection_formal {s : State σ} {root c : String} (h : s.projectionOf root = some c) :
    ∃ d, s.formal? root = some d ∧ d.mode.isSome = true ∧ c = d.capture := by
  cases hf : s.formal? root with
  | none =>
    unfold State.projectionOf at h
    rw [hf] at h
    cases h
  | some d =>
    rw [projection_of_formal hf] at h
    split at h
    · next hm => exact ⟨d, rfl, hm, (Option.some.inj h).symm⟩
    · cases h

/-- The place a target's path names: the root's own for no path. -/
def KnownAt (σ : StateSetting) (memo : List (String × Option Held)) (S : Store) (p : Place) (baseTy : σ.Ty)
    (parent : Held) (path : SPath) (q0 : Place) : Prop :=
  path = [] ∧ q0 = p ∨ path ≠ [] ∧ selectedPlace σ S (contentIndex memo) baseTy parent path = some q0

theorem KnownAt.selected {memo : List (String × Option Held)} {S : Store} {p q0 : Place} {baseTy : σ.Ty}
    {path : SPath} (h : KnownAt σ memo S p baseTy (.ref p) path q0) :
    selectedPlace σ S (contentIndex memo) baseTy (.ref p) path = some q0 := by
  rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩
  · rw [h1]
    exact congrArg some h2.symm
  · exact h2

/-- What a place at or below the one a target's path names is in a store: one
the root's version has at a path of its own. -/
def PlaceBelow (memo : List (String × Option Held)) (S : Store) (proj : Option String) (p : Place)
    (baseTy : σ.Ty) (t : RefTarget) (q : Place) : Prop :=
  ∃ parent, parentIn memo proj p = some parent ∧
    (∃ q0, KnownAt σ memo S p baseTy parent t.path q0 ∧ q0.covers q = true) ∧
    ∀ r, ((⟨t.root, r, proj, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome = true

/-- What a run of a place's elements is in a store: an array at or below the
place its path names and its elements in it, no element twice. A run of a
projected root is one of the elements that root's own reference captured, or
of the array one of them is or has, which the store then holds. -/
def RunAt (memo : List (String × Option Held)) (S : Store) (proj : Option String) (p : Place)
    (baseTy target : σ.Ty) (t : RefTarget) (b : Place) (es : List Place) : Prop :=
  es.Nodup ∧ (σ.element target).isSome = true ∧
    ∃ parent, parentIn memo proj p = some parent ∧
      (∃ q0, KnownAt σ memo S p baseTy parent t.path q0 ∧ q0.covers b = true) ∧
      (t.path ≠ [] ∨ proj = none → ∃ u, ownedAt S b = some u) ∧
      ∀ q ∈ es, b.covers q = true ∧
        ∀ r, ((⟨t.root, r, proj, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome = true

/-- What a version holds at a place below the one its target's path names,
where the read of that path is known. -/
theorem saved_place {t s : State σ} {v : SValuation} {entry S : Store} {root ver ref : String} {p q q0 : Place}
    {parent : Held} {path : SPath} {whole : Bool} {baseTy : σ.Ty} {u : Owned} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hformal : t.formal? root = s.formal? root) (hread : whole = true ∨ t.versionRead root path = true)
    (hcanon : ∀ y ∈ path.subscripts, t.canon y = y ∧ t.node? y = s.node? y)
    (hbase : ∀ c, s.projectionOf root = some c → (s.tyOf c).bind σ.referent = some baseTy)
    (hpar : parentIn (evalAll σ v s) (s.projectionOf root) p = some parent)
    (hk0 : KnownAt σ (evalAll σ v s) S p baseTy parent path q0) (hcov : q0.covers q = true)
    (hin : ((⟨root, ref, s.projectionOf root, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome = true)
    (hu : ownedAt S q = some u) :
    ∃ V k, contentValue (evalAll σ v s) ver = some V ∧
      (⟨root, ref, s.projectionOf root, []⟩ : RangeSource).versionPath (some p)
        ((s.projectionOf root).bind (contentIn (evalAll σ v s))) q = some k ∧ V.at? k = some u := by
  obtain ⟨m, rfl⟩ := covers_split hcov
  obtain ⟨u0, hu0, hat0⟩ := Option.bind_eq_some_iff.1 ((ownedAt_suffix S q0 m).symm.trans hu)
  cases hproj : s.projectionOf root with
  | none =>
    rw [hproj] at hpar
    have hpe : parent = .ref p := (Option.some.inj hpar).symm
    subst hpe
    obtain ⟨V, r, _, hV, hq0, _, hat⟩ := version_at hw hver hty hproj hformal hread hcanon hk0.selected hu0
    subst hq0
    refine ⟨V, r ++ m, hV, ?_, ?_⟩
    · have h1 := versionPath_plain (src := ⟨root, ref, none, []⟩) rfl p none (r ++ m)
      rw [← List.append_assoc] at h1
      exact h1
    · rw [rel_at?_append, hat]
      exact hat0
  | some c =>
    obtain ⟨d, hf, hm, rfl⟩ := projection_formal hproj
    have hr := hbase _ hproj
    rw [hproj] at hpar hin
    obtain ⟨_, es, ks, el, V, hh, hn, hel, hV, _⟩ := versionOf_projected hver hf hm hty
    have hap := versionOf_apart hver hf hh
    change contentIn (evalAll σ v s) d.capture = some parent at hpar
    rw [hh] at hpar
    cases hpar
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hin
    have hk' : (⟨root, ref, some d.capture, []⟩ : RangeSource).versionPath (some p)
        ((some d.capture).bind (contentIn (evalAll σ v s))) ⟨q0.root, q0.path ++ m⟩ = some k := by
      show RangeSource.versionPath _ _ (contentIn (evalAll σ v s) d.capture) _ = _
      rw [hh]
      exact hk
    refine ⟨V, k, hV, hk', ?_⟩
    obtain ⟨b', es', ks', i, e, tail, he1, hei, rfl, hq⟩ := versionPath_lands hk
    cases he1
    rcases hk0 with ⟨hp0, rfl⟩ | ⟨_, hsel⟩
    · rw [hp0] at hread
      rw [at_cons, whole_slots hver hty hf hm hformal hread hh hV i e hei]
      rw [hq, ownedAt_suffix] at hu
      exact hu
    · obtain ⟨V', r, hV', haddr, hat⟩ := version_slot (ref := d.capture) (base := some p) hw hver hty hf hm hformal
        hread hcanon hh hr hsel hu0
      rw [hV] at hV'
      cases hV'
      obtain ⟨x, rest, z, e', c, r', ty', _, _, _, he', hc, _, hat', _, hq0⟩ := address_slot rfl hap hr hel haddr hat
      subst hq0
      have hlt : z.toNat = i := by
        refine placesApart_index hap he' hei (q := ⟨e'.root, e'.path ++ r' ++ m⟩) ?_ ?_
        · rw [List.append_assoc]
          exact covers_append e' (r' ++ m)
        · have hq' : (⟨e'.root, e'.path ++ r' ++ m⟩ : Place) = ⟨e.root, e.path ++ tail⟩ := hq
          rw [hq']
          exact covers_append e tail
      subst hlt
      rw [he'] at hei
      cases hei
      have hpath : e.path ++ r' ++ m = e.path ++ tail := congrArg Place.path hq
      rw [List.append_assoc] at hpath
      have htail := List.append_cancel_left hpath
      rw [at_cons, hc, ← htail]
      show c.at? (r' ++ m) = some u
      rw [rel_at?_append, hat']
      exact hat0

/-- A version read along the path of a run's place holds each element of the
run where the store does. -/
theorem run_held {t s : State σ} {v : SValuation} {entry S : Store} {tg : RefTarget} {ver : String} {p b : Place}
    {whole : Bool} {baseTy target : σ.Ty} {es : List Place} (hw : s.WellFormed = true)
    (hver : VersionOf s (evalAll σ v s) entry S tg.root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hformal : t.formal? tg.root = s.formal? tg.root)
    (hread : whole = true ∨ t.versionRead tg.root tg.path = true)
    (hcanon : ∀ y ∈ tg.path.subscripts, t.canon y = y ∧ t.node? y = s.node? y)
    (hbase : ∀ c, s.projectionOf tg.root = some c → (s.tyOf c).bind σ.referent = some baseTy)
    (hrun : RunAt (evalAll σ v s) S (s.projectionOf tg.root) p baseTy target tg b es) (ref : String) :
    ∃ V, contentValue (evalAll σ v s) ver = some V ∧ ∀ q ∈ es, ∃ r,
      (⟨tg.root, ref, s.projectionOf tg.root, []⟩ : RangeSource).versionPath (some p)
        ((s.projectionOf tg.root).bind (contentIn (evalAll σ v s))) q = some r ∧
      V.at? r = ownedAt S q ∧ (q ≠ b → r ≠ []) := by
  obtain ⟨_, _, parent, hpar, harr, hheld, hin⟩ := hrun
  cases hproj : s.projectionOf tg.root with
  | none =>
    obtain ⟨u, hu⟩ := hheld (.inr hproj)
    rw [hproj] at hpar
    have hpe : parent = .ref p := (Option.some.inj hpar).symm
    subst hpe
    obtain ⟨q0, hk0, hcov⟩ := harr
    obtain ⟨m, rfl⟩ := covers_split hcov
    obtain ⟨u0, hu0, hat0⟩ := Option.bind_eq_some_iff.1 ((ownedAt_suffix S q0 m).symm.trans hu)
    obtain ⟨V, r0, ty', hV, rfl, _, hr0⟩ := version_at hw hver hty hproj hformal hread hcanon hk0.selected hu0
    have hat : V.at? (r0 ++ m) = some u := by
      rw [rel_at?_append, hr0]
      exact hat0
    refine ⟨V, hV, fun q hq => ?_⟩
    obtain ⟨k, hk⟩ := covers_split (hin q hq).1
    refine ⟨r0 ++ m ++ k, ?_, ?_, fun hne h0 => hne ?_⟩
    · rw [hk]
      dsimp only
      rw [List.append_assoc p.path, List.append_assoc p.path]
      exact versionPath_plain rfl p _ (r0 ++ m ++ k)
    · rw [hk, ownedAt_suffix, hu, rel_at?_append, hat]
    · obtain ⟨_, h2⟩ := List.append_eq_nil_iff.1 h0
      rw [hk, h2, List.append_nil]
  | some c =>
    rw [hproj] at hpar hin
    obtain ⟨d, hf, hm, rfl⟩ := projection_formal hproj
    have hpar' := hpar
    change contentIn (evalAll σ v s) d.capture = some parent at hpar'
    obtain ⟨keyed, es0, ks, el, V, hh, hn, hel, hV, hag⟩ := versionOf_projected hver hf hm hty
    rw [hh] at hpar'
    cases hpar'
    refine ⟨V, hV, fun q hq => ?_⟩
    obtain ⟨h2, h3⟩ := hin q hq
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h3 ref)
    obtain ⟨_, _, _, i, e, tail, he, hei, rfl, hqe⟩ := versionPath_lands hk
    cases he
    refine ⟨i :: tail, ?_, ?_, fun _ => List.cons_ne_nil _ _⟩
    · rw [Option.bind_some, hh]
      exact hk
    · by_cases hp0 : tg.path = []
      · rw [hp0] at hread
        rw [at_cons, whole_slots hver hty hf hm hformal hread hh hV i e hei, hqe, ownedAt_suffix]
      · obtain ⟨u, hu⟩ := hheld (.inl hp0)
        obtain ⟨q0, hk0, hcov⟩ := harr
        have hap := versionOf_apart hver hf hh
        -- The array lies below the captured element its path starts at.
        obtain ⟨j, e', hj, hje⟩ : ∃ (j : Nat) (e' : Place), es0[j]? = some e' ∧ e'.covers b = true := by
          rcases hk0 with ⟨h, _⟩ | ⟨_, hsel⟩
          · exact absurd h hp0
          · obtain ⟨m, hm0⟩ := covers_split hcov
            have hu' := hu
            rw [hm0, ownedAt_suffix] at hu'
            obtain ⟨u0, hu0, _⟩ := Option.bind_eq_some_iff.1 hu'
            obtain ⟨_, _, z, _, e', _, r, _, _, _, _, _, he', _, _, _, hq0⟩ := selected_range hsel hu0
            refine ⟨z.toNat, e', he', ?_⟩
            rw [hm0, hq0]
            dsimp only
            rw [List.append_assoc]
            exact covers_append e' (r ++ m)
        have hinb : ((⟨tg.root, ref, some d.capture, []⟩ : RangeSource).versionPath (some p)
            (some (.range ⟨p, keyed⟩ es0 ks)) b).isSome = true := by
          have found : (es0.find? fun x => x.covers b).isSome = true :=
            List.find?_isSome.2 ⟨e', List.mem_of_getElem? hj, hje⟩
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 found
          simp [RangeSource.versionPath, hx]
        obtain ⟨V', k, hV', hkb, hat⟩ := saved_place (ref := ref) hw hver hty hformal hread hcanon hbase
          (by rw [hproj]; exact hpar) hk0 hcov (by rw [hproj]; exact hinb) hu
        rw [hV] at hV'
        cases hV'
        rw [hproj] at hkb
        obtain ⟨_, _, _, i', e'', tail', he2, hei', rfl, hbe⟩ := versionPath_lands
          (show (⟨tg.root, ref, some d.capture, []⟩ : RangeSource).versionPath (some p)
            (contentIn (evalAll σ v s) d.capture) b = some k from hkb)
        rw [hh] at he2
        cases he2
        obtain ⟨m, hqb⟩ := covers_split h2
        have hq2 : q = ⟨e''.root, e''.path ++ (tail' ++ m)⟩ := by
          rw [hqb, hbe]
          simp only [List.append_assoc]
        have hii : i' = i := placesApart_index hap hei' hei (q := q)
          (by rw [hq2]; exact covers_append e'' (tail' ++ m)) (by rw [hqe]; exact covers_append e tail)
        subst hii
        rw [hei'] at hei
        cases hei
        have htail : tail = tail' ++ m :=
          List.append_cancel_left (congrArg Place.path (hqe.symm.trans hq2))
        rw [htail, ← List.cons_append, rel_at?_append, hat, hqb, ownedAt_suffix, hu]

/-- A read of a version at an element of a run gives what the store holds at
the place the path names below that element. -/
theorem element_slot {src : RangeSource} {S : Store} {idx : String → Option Int} {base : Option Place}
    {parent : Option Held} {runTy : σ.Ty} {refTy : Option σ.Ty} {q : Place} {b : RunBase} {es ks : List Place} {path : SPath}
    {V u : Owned} (hr : refTy.bind σ.referent = some runTy)
    (hsel : selectedPlace σ S idx runTy (.range b es ks) path = some q) (hne : b ≠ q) (hu : ownedAt S q = some u)
    (hV : ∀ q ∈ es, ∃ r, src.versionPath base parent q = some r ∧ V.at? r = ownedAt S q ∧ (q ≠ b → r ≠ [])) :
    ∃ k, src.address σ idx base parent (some (.range b es ks)) refTy (some V) path = some (q, k) ∧
      V.at? k = some u := by
  obtain ⟨x, rest, z, el, q0, c, r, ty', rfl, hz, h0, hel, hq0, hc, hwalk, hat, hq⟩ := selected_range hsel hu
  obtain ⟨k, hrel, hk, hkne⟩ := hV q0 (List.mem_of_getElem? hq0)
  refine ⟨k ++ r, ?_, ?_⟩
  · rw [hq]
    refine address_of hz h0 hq0 hrel hr hel (fun h => hkne fun he => hne ?_) (hk.trans hc) hwalk
    subst h
    have hr0 : r = [] := by
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hwalk
      exact hwalk.1.symm
    rw [hq, hr0, List.append_nil]
    exact he.symm
  · rw [rel_at?_append, hk, hc]
    exact hat

/-- A path below a reference to one place, whose own place the version has at
`k`. -/
theorem placeAddress_of {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent : Option Held} {q : Place} {ty : Option σ.Ty} {el ty' : σ.Ty} {V c : Owned} {k r : Path} {path : SPath}
    (hk : src.versionPath base parent q = some k) (ht : ty.bind σ.referent = some el) (hc : V.at? k = some c)
    (hw : walkPath σ idx c el path = some (r, ty')) :
    src.placeAddress σ idx base parent q ty (some V) path = some (⟨q.root, q.path ++ r⟩, k ++ r) := by
  cases path with
  | nil =>
    have hr0 : r = [] := by
      simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hw
      exact hw.1.symm
    subst hr0
    rw [List.append_nil, List.append_nil]
    exact placeAddress_whole hk ht hc
  | cons t rest =>
    simp [RangeSource.placeAddress, hk, ht, hc, hw]


/-! ### States that only grow

Each step of the selection code adds nodes, names for new reads, and type
facts, and changes nothing the state had. All contents below are those of
one later state, so a claim about a step's node is stated once. -/

/-- A state grew into another: its nodes, names and facts are kept, and the
later aliases name nothing the first state names. -/
structure Grow (t s : State σ) : Prop where
  nodes : ∃ new, s.nodes = new ++ t.nodes
  kept : Kept t s
  aliases : ∃ new, s.aliases = new ++ t.aliases ∧ ∀ a ∈ new, t.has a.1 = false ∧ t.aliases.lookup a.1 = none
  facts : ∀ f ∈ t.facts, f ∈ s.facts

theorem Grow.refl (t : State σ) : Grow t t :=
  ⟨⟨[], rfl⟩, Kept.refl t, ⟨[], rfl, fun _ h => nomatch h⟩, fun _ h => h⟩

theorem Grow.mem {t s : State σ} (h : Grow t s) : ∀ n ∈ t.nodes, n ∈ s.nodes := by
  obtain ⟨new, hn⟩ := h.nodes
  intro n hm
  rw [hn]
  exact List.mem_append_right _ hm

theorem Grow.has {t s : State σ} (h : Grow t s) {y : String} (hy : t.has y = true) : s.has y = true :=
  has_of_sub h.mem hy

theorem Grow.trans {a b c : State σ} (h1 : Grow a b) (h2 : Grow b c) : Grow a c := by
  obtain ⟨n1, e1⟩ := h1.nodes
  obtain ⟨n2, e2⟩ := h2.nodes
  obtain ⟨a1, f1, g1⟩ := h1.aliases
  obtain ⟨a2, f2, g2⟩ := h2.aliases
  refine ⟨⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩, h1.kept.trans h2.kept,
    ⟨a2 ++ a1, by rw [f2, f1, List.append_assoc], fun x hx => ?_⟩, fun f hf => h2.facts f (h1.facts f hf)⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨g3, g4⟩ := g2 x hx
    constructor
    · cases hh : a.has x.1
      · rfl
      · rw [h1.has hh] at g3
        cases g3
    · rw [f1, List.lookup_append] at g4
      exact (Option.or_eq_none_iff.1 g4).2
  · exact g1 x hx

theorem Grow.distinct {t s : State σ} (h : Grow t s) (hs : noRepeat (s.nodes.map (·.name)) = true) :
    noRepeat (t.nodes.map (·.name)) = true := by
  obtain ⟨new, hn⟩ := h.nodes
  rw [hn, List.map_append] at hs
  exact noRepeat_suffix _ hs

theorem Grow.node? {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) {y : String}
    (hy : t.has y = true) : s.node? y = t.node? y := by
  obtain ⟨n, hn, rfl⟩ := node_of_has hy
  rw [node?_of_mem (wf_parts hw).1 (h.mem n hn), node?_of_mem (h.distinct (wf_parts hw).1) hn]

theorem Grow.tyOf {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) {y : String}
    (hy : t.has y = true) : s.tyOf y = t.tyOf y := by
  unfold State.tyOf
  rw [h.node? hw hy]

theorem Grow.canon {t s : State σ} (h : Grow t s) {y : String}
    (hy : t.has y = true ∨ (t.aliases.lookup y).isSome = true) : s.canon y = t.canon y := by
  obtain ⟨new, he, hn⟩ := h.aliases
  unfold State.canon
  rw [he, List.lookup_append]
  cases hl : new.lookup y with
  | none => rfl
  | some z =>
    obtain ⟨h1, h2⟩ := hn _ (mem_of_lookup _ hl)
    dsimp only at h1 h2
    rcases hy with hy | hy
    · rw [h1] at hy; cases hy
    · rw [h2] at hy; cases hy

/-- A node's name stands for itself in every state that grew into a
well-formed one. -/
theorem Grow.canon_self {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) {y : String}
    (hy : t.has y = true) : t.canon y = y := by
  rw [← h.canon (Or.inl hy)]
  exact canon_of_has hw (h.has hy)

theorem Grow.readable {t s : State σ} (h : Grow t s) (hw : s.WellFormed = true) : Readable t := by
  refine ⟨fun n hn => h.canon_self hw (has_of_mem hn), fun ver nm y ty hv => ?_, h.distinct (wf_parts hw).1⟩
  obtain ⟨new, hn⟩ := h.nodes
  have hmem := List.mem_of_find?_eq_some hv
  have hold : ∀ ns : List (SNode σ), readsOlder (new ++ ns) = true → readsOlder ns = true := by
    clear hn
    induction new with
    | nil => exact fun _ h => h
    | cons a new ih => exact fun ns h => ih ns (readsOlder_cons h).2
  have hr := (wf_parts hw).2.1
  rw [hn] at hr
  obtain ⟨m, hm, hmy⟩ := readsOlder_mem _ (hold _ hr) _ hmem y List.mem_cons_self
  obtain ⟨m', hm', hname, sv, hk⟩ := wf_value hw (h.mem _ hmem)
  have : m' = m := by
    have h1 := node?_of_mem (wf_parts hw).1 hm'
    have h2 := node?_of_mem (wf_parts hw).1 (h.mem _ hm)
    rw [hname] at h1
    rw [hmy, h1] at h2
    exact Option.some.inj h2
  subst this
  exact ⟨m', hm, hmy, sv, hk⟩

/-- What a name for a new node must be. -/
def NameFree (t : State σ) (name : String) : Prop :=
  t.has name = false → t.aliases.lookup name = none ∧ ∀ x, name ≠ entryVerName x

theorem nameFree_unused (t : State σ) {base : String} (extra : List String) {c : Char} {cs : List Char}
    (hb : base.toList = c :: cs) (hc : c ≠ 'e') : NameFree t (t.unused base extra) :=
  fun _ => ⟨(unused_apart t base extra).2.2, unused_ne_entry t extra hb hc⟩

theorem grow_addNode {t : State σ} {name : String} (h : NameFree t name) (k : NodeKind) (ty : σ.Ty) :
    Grow t (t.addNode name k ty) := by
  unfold State.addNode
  split
  · exact Grow.refl t
  · next hh =>
    have hh : t.has name = false := by simpa using hh
    refine ⟨⟨[_], rfl⟩, ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩, ⟨[], rfl, fun _ h => nomatch h⟩, fun _ h => h⟩
    obtain ⟨n, hn, hname⟩ := node_of_has hx
    rcases List.mem_cons.1 hn with rfl | hn
    · exact absurd hname ((h hh).2 x)
    · rw [← hname]
      exact has_of_mem hn

theorem grow_addFact (t : State σ) (id : String) (c : Cond) (st : Stated) (src : FactSource)
    (route : Option (String × String)) : Grow t (t.addFact id c st src route) := by
  refine ⟨⟨[], ?_⟩, addFact_kept t id c st src route, ⟨[], ?_, fun _ h => nomatch h⟩, fun f hf => ?_⟩
  · unfold State.addFact; split <;> rfl
  · unfold State.addFact; split <;> rfl
  · unfold State.addFact
    split
    · exact hf
    · exact List.mem_append_left _ hf

theorem grow_foldl {α : Type} {g : State σ → α → State σ} (hg : ∀ t x, Grow t (g t x)) :
    ∀ (l : List α) (t : State σ), Grow t (l.foldl g t)
  | [], t => Grow.refl t
  | x :: l, t => (hg t x).trans (grow_foldl hg l (g t x))

theorem grow_addTypeFacts (t : State σ) (site x : String) (ty : σ.Ty) : Grow t (t.addTypeFacts site x ty) :=
  grow_foldl (fun t _ => grow_addFact t _ _ _ _ _) _ t

theorem grow_addValue {t : State σ} {name : String} (h : NameFree t name) (sv : SVal) (ty : σ.Ty) :
    Grow t (t.addValue name sv ty) := by
  unfold State.addValue
  split
  · exact Grow.refl t
  · exact (grow_addNode h _ ty).trans (grow_addTypeFacts _ _ _ _)

theorem grow_alias {t : State σ} {name : String} (h : NameFree t name) (x : String) : Grow t (t.alias name x) := by
  by_cases hc : (name == x || t.has name) = true
  · have he : t.alias name x = t := ite_eq_left hc
    rw [he]
    exact Grow.refl t
  · have he : t.alias name x = { t with aliases := (name, t.canon x) :: t.aliases } := ite_eq_right hc
    have hk := alias_kept t name x
    rw [he] at hk ⊢
    have hh : t.has name = false := by
      cases hq : t.has name
      · rfl
      · rw [hq, Bool.or_true] at hc
        exact absurd rfl hc
    refine ⟨⟨[], rfl⟩, hk, ⟨[_], rfl, fun a ha => ?_⟩, fun _ h => h⟩
    cases List.mem_singleton.1 ha
    exact ⟨hh, (h hh).1⟩

theorem grow_readVer {t : State σ} {name : String} (h : NameFree t name) (ver : String) (path : SPath) :
    Grow t (t.readVer name ver path) := by
  rw [readVer_eq]
  split
  · exact Grow.refl t
  · split
    · exact (grow_alias h _).trans (grow_addTypeFacts _ _ _ _)
    · exact grow_addValue h _ _

/-! ### The value a selection's node has -/

/-- A name is a value of a state with an owned content and a type. -/
structure Holds1 (s : State σ) (v : SValuation) (y : String) (w : Owned) (ty : σ.Ty) : Prop where
  node : ∃ n ∈ s.nodes, n.name = y ∧ n.ty = ty ∧ ∃ sv, n.kind = .val sv
  content : contentIn (evalAll σ v s) y = some (.owned w)

/-- A fact of the type of a value that has a content. -/
def TypeFactHolds (s : State σ) (v : SValuation) (fact : Fact) : Prop :=
  ∃ n ∈ s.nodes, (∃ sv, n.kind = .val sv) ∧ (contentIn (evalAll σ v s) n.name).isSome = true ∧
    fact.stated ∈ typeFacts σ n.name n.ty

theorem holds1_of_node {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {n : SNode σ}
    (hn : n ∈ s.nodes) {sv : SVal} (hk : n.kind = .val sv) {w : Owned}
    (hc : nodeContent σ v (evalAll σ v s) s.tyOf n = some (.owned w))
    (hr : inTypeRange σ (.owned w) n.ty = true) : Holds1 s v n.name w n.ty := by
  refine ⟨⟨n, hn, rfl, rfl, sv, hk⟩, ?_⟩
  rw [node_content hw v hn, evalNode_val hk, hc]
  exact filter_some_of hr

/-- A node added under a new name is a node of every later state. -/
theorem addNode_mem {t s : State σ} {name : String} {k : NodeKind} {ty : σ.Ty} (hh : t.has name = false)
    (hg : Grow (t.addNode name k ty) s) : (⟨name, k, ty⟩ : SNode σ) ∈ s.nodes := by
  apply hg.mem
  unfold State.addNode
  rw [ite_eq_right (by rw [hh]; exact Bool.false_ne_true)]
  exact List.mem_cons_self

/-- A read of a version along a walked path. -/
theorem readContent_of {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {ver : String}
    {path : SPath} {V u : Owned} {r : Path} {ty ty' : σ.Ty} (hV : contentValue memo ver = some V)
    (hty : tyOf ver = some ty) (hw : walkPath σ (contentIndex memo) V ty path = some (r, ty'))
    (hu : V.at? r = some u) : readContent σ memo tyOf ver path = some (.owned u) := by
  unfold readContent
  cases path with
  | nil =>
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, _⟩ := hw
    simp only [Owned.at?, Option.some.injEq] at hu
    subst hu
    exact contentValue_some hV
  | cons t rest => simp [hV, hty, hw, hu]

theorem readContent_parts {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {ver : String}
    {path : SPath} {u : Owned} {ty : σ.Ty} (hty : tyOf ver = some ty)
    (h : readContent σ memo tyOf ver path = some (.owned u)) :
    ∃ V r ty', contentValue memo ver = some V ∧ walkPath σ (contentIndex memo) V ty path = some (r, ty') ∧
      V.at? r = some u := by
  cases path with
  | nil => exact ⟨u, [], ty, contentValue_of h, rfl, by simp [Owned.at?]⟩
  | cons t rest =>
    unfold readContent at h
    cases hV : contentValue memo ver with
    | none => simp [hV] at h
    | some V =>
      cases hr : walkPath σ (contentIndex memo) V ty (t :: rest) with
      | none => simp [hV, hty, hr] at h
      | some r =>
        obtain ⟨r, ty'⟩ := r
        exact ⟨V, r, ty', rfl, hr, by simpa [hV, hty, hr] using h⟩

theorem holdsRead_value (hl : StateLaws σ) {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {ver : String} {p : SPath}
    {n : SNode σ} (hn : n ∈ s.nodes) (hk : ∃ sv, n.kind = .val sv) (h : HoldsRead s ver p n) {w : Owned}
    (hc : readContent σ (evalAll σ v s) s.tyOf ver p = some (.owned w))
    (hr : inTypeRange σ (.owned w) n.ty = true) : Holds1 s v n.name w n.ty := by
  obtain ⟨sv, hk⟩ := hk
  have read : ∀ {u : String} {q : SPath}, n.kind = .val (.read u q) →
      readContent σ (evalAll σ v s) s.tyOf u q = some (.owned w) → Holds1 s v n.name w n.ty := by
    intro u q h h1
    refine holds1_of_node hw hn h ?_ hr
    unfold nodeContent
    rw [h]
    exact h1
  by_cases hp : p = []
  case neg =>
    have hV : (contentValue (evalAll σ v s) ver).isSome = true := by
      obtain ⟨t, rest, rfl⟩ := List.exists_cons_of_ne_nil hp
      unfold readContent at hc
      cases hV : contentValue (evalAll σ v s) ver with
      | none => simp [hV] at hc
      | some _ => rfl
    rcases holdsRead_link hl hw v h hp hV with ⟨u, q, h1, h2⟩ | h1
    · exact read h1 (h2.symm.trans hc)
    · rw [hc] at h1
      obtain ⟨w', h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
      cases h3
      exact ⟨⟨n, hn, rfl, rfl, sv, hk⟩, contentValue_some h2⟩
  subst hp
  rcases h.whole_cases rfl with h | ⟨m, hm, hname, hmk⟩
  · exact read h hc
  · refine ⟨⟨n, hn, rfl, rfl, sv, hk⟩, ?_⟩
    have h1 : contentIn (evalAll σ v s) ver = some (.owned w) := hc
    rw [← hname, node_content hw v hm] at h1
    unfold evalNode nodeContent at h1
    rw [hmk] at h1
    exact h1

/-- What a name a read is given must be: new, or that of the same read. -/
def ReadName (t : State σ) (name ver : String) (path : SPath) : Prop :=
  (t.has name = false ∧ t.aliases.lookup name = none ∧ ∀ x, name ≠ entryVerName x) ∨
    ∃ n ∈ t.nodes, n.name = name ∧ n.kind = .val (.read ver path)

theorem ReadName.free {t : State σ} {name ver : String} {path : SPath} (h : ReadName t name ver path) :
    NameFree t name := by
  intro hh
  rcases h with ⟨_, h⟩ | ⟨n, hn, rfl, _⟩
  · exact h
  · rw [has_of_mem hn] at hh
    cases hh

/-- The value a read of a version names holds the version's content along the
path, and the facts the read adds are of the type of a value with it. -/
theorem readVer_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {name ver : String} {path : SPath} (hg : Grow (t.readVer name ver path) s) (hname : ReadName t name ver path)
    (hver : t.has ver = true) (hpath : ∀ y ∈ path.subscripts, t.has y = true) {ty : σ.Ty}
    (hty : (s.tyOf ver).bind (fun b => pathTy σ b path) = some ty) {w : Owned}
    (hc : readContent σ (evalAll σ v s) s.tyOf ver path = some (.owned w))
    (hr : inTypeRange σ (.owned w) ty = true) :
    Holds1 s v ((t.readVer name ver path).canon name) w ty ∧
      ∀ f ∈ (t.readVer name ver path).facts, f ∈ t.facts ∨ TypeFactHolds s v f := by
  have h0 : Grow t s := (grow_readVer hname.free ver path).trans hg
  have hR := h0.readable hw
  have hcp : path.canonical t.canon = path := canonical_self path fun y hy => h0.canon_self hw (hpath y hy)
  have hty' : (t.tyOf ver).bind (fun b => pathTy σ b (path.canonical t.canon)) = some ty := by
    rw [hcp, ← h0.tyOf hw hver]
    exact hty
  have older : ∀ x, olderRead t ver path ty = some x → ∃ n ∈ s.nodes, n.name = x ∧ n.ty = ty ∧
      Holds1 s v x w ty := by
    intro x hx
    obtain ⟨n, hn, rfl, ht, hk, hread⟩ := olderRead_spec hl hR hx
    subst ht
    exact ⟨n, h0.mem n hn, rfl, rfl, holdsRead_value hl hw (h0.mem n hn) hk (holdsRead_sub h0.mem hread) hc hr⟩
  have fact : ∀ {x : String}, Holds1 s v x w ty → ∀ f : Fact, f.stated ∈ typeFacts σ x ty → TypeFactHolds s v f := by
    rintro x ⟨⟨n, hn, rfl, rfl, hk⟩, hcx⟩ f hf
    exact ⟨n, hn, hk, by rw [hcx]; rfl, hf⟩
  rcases hname with ⟨hhas, hal, hne⟩ | ⟨n, hn, rfl, hk⟩
  · obtain ⟨n, hn, hnn, hnt, hk, hread⟩ := readVer_found hl hR hhas hal hty'
    rw [hcp] at hread
    subst hnt
    have hv : Holds1 s v n.name w n.ty := holdsRead_value hl hw (hg.mem n hn) hk (holdsRead_sub hg.mem hread) hc hr
    rw [← hnn]
    refine ⟨hv, fun f hf => ?_⟩
    rcases (readVer_spec hl hR hhas hal hne ver path).facts f hf with h | ⟨n', hn', _, hname', hf'⟩
    · exact Or.inl h
    · have : n' = n := by
        have h1 := node?_of_mem (wf_parts hw).1 (hg.mem _ hn')
        have h2 := node?_of_mem (wf_parts hw).1 (hg.mem _ hn)
        rw [hname', ← hnn, h2] at h1
        exact (Option.some.inj h1).symm
      subst this
      exact Or.inr (fact hv f hf')
  · have hmem := h0.mem n hn
    have hnt : n.ty = ty := by
      have hkinds : s.nodeKinds = true := by
        have hw' := hw
        unfold State.WellFormed at hw'
        simp only [Bool.and_eq_true] at hw'
        exact hw'.2.1.1.1
      unfold State.nodeKinds at hkinds
      rw [Bool.and_eq_true] at hkinds
      have h1 := List.all_eq_true.1 hkinds.2 n hmem
      rw [hk] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [hty] at h2
      exact (hl.same_ty _ _ h2).symm
    have hv : Holds1 s v n.name w ty := by
      rw [← hnt] at hr ⊢
      exact holdsRead_value hl hw hmem ⟨_, hk⟩ (.read hk) hc hr
    have hh : t.has n.name = true := has_of_mem hn
    have hcan : (t.readVer n.name ver path).canon n.name = n.name :=
      hg.canon_self hw ((grow_readVer (fun h => by rw [hh] at h; cases h) ver path).has hh)
    rw [hcan]
    refine ⟨hv, fun f hf => ?_⟩
    rw [readVer_eq, hty'] at hf
    dsimp only at hf
    rw [hcp] at hf
    cases ho : olderRead t ver path ty with
    | none =>
      rw [ho] at hf
      dsimp only at hf
      unfold State.addValue at hf
      rw [ite_eq_left hh] at hf
      exact Or.inl hf
    | some x =>
      rw [ho] at hf
      dsimp only at hf
      obtain ⟨n', hn', hname', _, hv'⟩ := older x ho
      rcases addTypeFacts_mem _ _ _ _ hf with h | ⟨_, _, _, h⟩
      · rw [alias_facts] at h
        exact Or.inl h
      · exact Or.inr (fact hv' f h)

/-! ### One leg of a selection

`State.mapLeg` gives a referent read its value in one of seven ways: the
range's capture, for a read of its length alone; an input of its own; the
range's projection of the root's version; the place a saved reference has in
the root's version; a slot of a projected root's version; a read under a name of its own; and the version's shared read. The
lemmas below take the content of each from the store the read asks for, by
the place the reference's one path names (`SourceAt`). -/

/-- What a reference's one path names in a store: for a reference to one place
the place its path selects, of the read's type, below its root, a place a
header saved, or one below what its parent refers to, an element of a run or
one place; and for a range the run. The check `targetAt` in the terms of one
version's type. -/
def SourceAt (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (S : Store) (proj : Option String)
    (p : Place) (baseTy target : σ.Ty) (t : RefTarget) : Held → Prop
  | .ref q selectors =>
    (t.capture = .plain ∧ (∃ ty', pathTy σ baseTy t.path = some ty' ∧ σ.sameTy target ty' = true) ∧
      ∃ parent, parentIn memo proj p = some parent ∧
        selectedPlace σ S (contentIndex memo) baseTy parent t.path = some q) ∨
    (t.capture.isSaved = true ∧ t.capture.isRun = false ∧ t.entriesLength = false ∧ PlaceBelow memo S proj p baseTy t q) ∨
    (t.entriesLength = true ∧ t.capture ≠ .plain ∧ t.capture.isRun = false ∧
      σ.sameTy target (σ.int 64 false) = true ∧
      ∃ parent, parentIn memo proj p = some parent ∧
        (if t.path.isEmpty then some p else selectedPlace σ S (contentIndex memo) baseTy parent t.path).any
          (numberAt σ S proj.isSome t.path.isEmpty parent (pathTy σ baseTy t.path) (.ref q selectors) q) = true) ∨
    ∃ par below held ty, t.capture = .element par below ∧ t.entriesLength = false ∧ contentIn memo par = some held ∧
      (tyOf par).bind σ.referent = some ty ∧
      (∃ ty', pathTy σ ty below = some ty' ∧ σ.sameTy target ty' = true) ∧
      selectedPlace σ S (contentIndex memo) ty held below = some q ∧
      ((∃ b es ks, held = .range b es ks ∧ RunAt memo S proj p baseTy ty t b es ∧ b ≠ q) ∨
        ∃ q' ks, held = .ref q' ks ∧ PlaceBelow memo S proj p baseTy t q')
  | .range b es _ => t.capture.isRun = true ∧ RunAt memo S proj p baseTy target t b es
  | .owned _ => False

theorem SourceAt.ref_kind {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {S : Store}
    {proj : Option String} {p q : Place} {ks : List Place} {baseTy target : σ.Ty} {t : RefTarget}
    (h : SourceAt memo tyOf S proj p baseTy target t (.ref q ks)) : t.capture.isRun = false := by
  rcases h with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
  · rw [h]
    rfl
  · exact h
  · exact h
  · rw [h]
    rfl

/-- The name a leg gives a read of a version. -/
def legKey (t : State σ) (activation : Bool) (name ver : String) (path : SPath) : String :=
  if activation then t.readKey ver path else t.unused name

theorem nameFree_prefix (t : State σ) (pre name : String)
    (hp : (match pre.toList with | c :: _ => c != 'e' | [] => false) = true) :
    NameFree t (t.unused (pre ++ name)) := by
  cases hl : pre.toList with
  | nil => rw [hl] at hp; cases hp
  | cons c cs =>
    rw [hl] at hp
    exact nameFree_unused t [] (c := c) (cs := cs ++ name.toList)
      (by rw [String.toList_append, hl]; rfl) (by simpa using hp)

theorem mapLeg_grow {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget} {target : σ.Ty}
    {atEntry activation : Bool} {ver name : String} (hk : NameFree t (legKey t activation name ver tg.path)) :
    Grow t (t.mapLeg m x ref tg target atEntry activation ver name).1 ∧
      ∃ new, (t.mapLeg m x ref tg target atEntry activation ver name).2.1 =
        { m with inputs := new ++ m.inputs } := by
  unfold legKey at hk
  unfold State.mapLeg
  dsimp only
  generalize (if activation = true then t.readKey ver tg.path else t.unused name) = key at hk ⊢
  split
  · exact ⟨Grow.refl t, [], rfl⟩
  · split
    · exact ⟨Grow.refl t, [], rfl⟩
    · split
      · exact ⟨grow_addNode (nameFree_prefix t "observation " name (by decide)) _ _, [_], rfl⟩
      · split
        · exact ⟨grow_addNode (nameFree_prefix t "projection " name (by decide)) _ _, [], rfl⟩
        · split
          · exact ⟨grow_addNode (nameFree_prefix t "slot " name (by decide)) _ _, [], rfl⟩
          · split
            · exact ⟨grow_addNode (nameFree_prefix t "slot " name (by decide)) _ _, [], rfl⟩
            · split
              · exact ⟨grow_addNode (nameFree_prefix t "selection " name (by decide)) _ _, [], rfl⟩
              · exact ⟨grow_readVer hk _ _, [], rfl⟩

theorem versionRead_none {t : State σ} {root : String} (path : SPath) (h : t.formal? root = none) :
    t.versionRead root path = true := by
  unfold State.versionRead
  rw [h]

theorem positionMatches_congr {t s : State σ} {x y : String} (h : t.node? (t.canon x) = s.node? (s.canon y))
    (e : Term) : t.positionMatches x e = s.positionMatches y e := by
  unfold State.positionMatches
  rw [h]

theorem matchesSteps_congr {t s : State σ} {f : String → String} {kept : Term → Bool} :
    ∀ (steps : SPath) (e : Term),
      (∀ y ∈ steps.subscripts, ∀ i, t.positionMatches (f y) i = s.positionMatches y i) →
      State.pathNames.matchesSteps t kept e (steps.canonical f) = State.pathNames.matchesSteps s kept e steps := by
  intro steps
  induction steps with
  | nil =>
    intro e _
    cases e with
    | deref b => cases b <;> simp [SPath.canonical, State.pathNames.matchesSteps]
    | _ => simp [SPath.canonical, State.pathNames.matchesSteps]
  | cons step steps ih =>
    intro e h
    cases step with
    | field g =>
      have ih' := fun e => ih e h
      show State.pathNames.matchesSteps t kept e (.field g :: SPath.canonical steps f) = _
      cases e <;> simp [State.pathNames.matchesSteps, ih']
    | payload u g =>
      have ih' := fun e => ih e h
      show State.pathNames.matchesSteps t kept e (.payload u g :: SPath.canonical steps f) = _
      cases e <;> simp [State.pathNames.matchesSteps, ih']
    | index x =>
      have ih' := fun e => ih e fun y hy => h y (List.mem_cons_of_mem x hy)
      have hx := h x List.mem_cons_self
      show State.pathNames.matchesSteps t kept e (.index (f x) :: SPath.canonical steps f) = _
      cases e <;> simp [State.pathNames.matchesSteps, ih', hx]

theorem rowCovers_congr {t s : State σ} {f : String → String} : ∀ (row path : SPath),
    (∀ y ∈ path.subscripts, ∀ i, t.positionMatches (f y) i = s.positionMatches y i) →
    t.rowCovers row (path.canonical f) = s.rowCovers row path
  | [], path, _ => by simp [State.rowCovers]
  | r :: row, [], _ => by simp [SPath.canonical, State.rowCovers]
  | r :: row, .field g :: path, h => by
    have ih := rowCovers_congr row path h
    show t.rowCovers (r :: row) (.field g :: SPath.canonical path f) = _
    cases r <;> simp [State.rowCovers, ih]
  | r :: row, .payload u g :: path, h => by
    have ih := rowCovers_congr row path h
    show t.rowCovers (r :: row) (.payload u g :: SPath.canonical path f) = _
    cases r <;> simp [State.rowCovers, ih]
  | r :: row, .index x :: path, h => by
    have ih := rowCovers_congr row path fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx := h x List.mem_cons_self
    show t.rowCovers (r :: row) (.index (f x) :: SPath.canonical path f) = _
    cases r with
    | index _ => simp [State.rowCovers, ih, hx]
    | field g =>
      have apart : ∀ y, (SStep.field g == SStep.index y) = false :=
        fun _ => beq_eq_false_iff_ne.2 nofun
      simp [State.rowCovers, apart]
    | payload u g =>
      have apart : ∀ y, (SStep.payload u g == SStep.index y) = false :=
        fun _ => beq_eq_false_iff_ne.2 nofun
      simp [State.rowCovers, apart]

/-- Whether a path is a read of a formal's version turns only on the formal
and on the positions the path's subscripts match. -/
theorem versionRead_congr {t s : State σ} {f : String → String} {root : String} {path : SPath}
    (hf : t.formal? root = s.formal? root)
    (h : ∀ y ∈ path.subscripts, ∀ i, t.positionMatches (f y) i = s.positionMatches y i) :
    t.versionRead root (path.canonical f) = s.versionRead root path := by
  have h1 : ∀ row, t.rowCovers row (path.canonical f) = s.rowCovers row path :=
    fun row => rowCovers_congr row path h
  have h2 : ∀ kept e, t.pathNames kept (path.canonical f) e = s.pathNames kept path e := by
    intro kept e
    have hr : (path.canonical f).reverse = SPath.canonical path.reverse f := List.map_reverse.symm
    unfold State.pathNames
    rw [hr]
    refine matchesSteps_congr _ e fun y hy => h y ?_
    unfold SPath.subscripts at hy ⊢
    rw [List.mem_filterMap] at hy ⊢
    obtain ⟨step, hs, hm⟩ := hy
    exact ⟨step, List.mem_reverse.1 hs, hm⟩
  unfold State.versionRead
  rw [hf]
  cases s.formal? root with
  | none => rfl
  | some d => simp only [h1, h2]

/-- Why a leg may read a version: the version is the activation's entry
version, a row or a clause covers the path, or the selection is a formal's
own, whole, and not a saved place. -/
theorem known_cases {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget} {atEntry activation : Bool}
    {ver : String} (h : t.knownSelection m x ref tg atEntry activation ver = true) :
    (activation = true ∧ atEntry = true ∧ ver = entryVerName tg.root ∧ (t.formal? tg.root).isSome = true) ∨
      t.versionRead tg.root tg.path = true ∨
      activation = true ∧ tg.path = [] ∧ (tg.capture == .plain || tg.capture.isRun) = true := by
  unfold State.knownSelection at h
  split at h
  · next hf => exact Or.inr (Or.inl (versionRead_none _ hf))
  · next d hf =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact Or.inl ⟨hc.1.2, hc.1.1, hc.2, by rw [hf]; rfl⟩
    · split at h
      · next hr => exact Or.inr (Or.inl hr)
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        exact Or.inr (Or.inr ⟨h.1.1.1.1.2, h.1.2, h.1.1.1.1.1⟩)

theorem inRange_projection (hl : StateLaws σ) {ty : σ.Ty} (h : (σ.element ty).isSome = true) (w : Held) :
    inTypeRange σ w (σ.projectionTy ty) = true := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨_, h1, h2, _⟩ := hl.projection_slots ty el he
  unfold inTypeRange
  rw [h1, h2]

/-- What the lemmas on a leg ask: the store the read asks for, the version the
leg reads and the place the reference names in the store. `P` is what a caller
shows of a formal's own whole selection, which a version may hold in part. -/
structure LegSource (t s : State σ) (v : SValuation) (entry S : Store) (m : ReadMap) (x ref : String)
    (tg : RefTarget) (target : σ.Ty) (atEntry activation : Bool) (ver : String) (h : Held) (W : Owned)
    (P : Owned → Prop) where
  p : Place
  whole : Bool
  baseTy : σ.Ty
  place : v.place tg.root = some p
  version : VersionOf s (evalAll σ v s) entry S tg.root ver p whole
  type : s.tyOf ver = some baseTy
  capture : contentIn (evalAll σ v s) (t.canon ref) = some h
  refTy : (s.tyOf (t.canon ref)).bind σ.referent = some target
  content : captureContents S h = some W
  source : SourceAt (evalAll σ v s) s.tyOf S (s.projectionOf tg.root) p baseTy target tg h
  typed : ∀ q ks, h = .ref q ks → typedHeld σ (.owned W) target = true
  reads : ∀ y ∈ tg.path.subscripts, t.has y = true
  taken : ∀ y ∈ tg.capture.operands, t.has y = true
  base : ∀ c, s.projectionOf tg.root = some c → t.has c = true ∧ (s.tyOf c).bind σ.referent = some baseTy
  entered : activation = true → atEntry = true → ver = entryVerName tg.root →
    (t.formal? tg.root).isSome = true → whole = true
  own : activation = true → tg.path = [] → whole = false → t.versionRead tg.root tg.path = false →
    t.knownSelection m x ref tg atEntry activation ver = true → ∃ W', P W' ∧
      (tg.capture.isRun = false → readContent σ (evalAll σ v s) s.tyOf ver tg.path = some (.owned W') ∧
        inTypeRange σ (.owned W') target = true) ∧
      (tg.capture.isRun = true → (⟨tg.root, t.canon ref, s.projectionOf tg.root, []⟩ : RangeSource).contents (v.place tg.root)
        ((s.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (some h)
        (contentValue (evalAll σ v s) ver) = some W')

/-- What a version holds at the place a plain path names. -/
theorem LegSource.at_place {t s : State σ} {v : SValuation} {entry S : Store} {m : ReadMap} {x ref : String}
    {tg : RefTarget} {target : σ.Ty} {atEntry activation : Bool} {ver : String} {h : Held} {W : Owned}
    {P : Owned → Prop} (hs : LegSource t s v entry S m x ref tg target atEntry activation ver h W P)
    (hw : s.WellFormed = true) (h0 : Grow t s) (hread : hs.whole = true ∨ t.versionRead tg.root tg.path = true)
    (hproj : s.projectionOf tg.root = none) {q : Place} {u : Owned}
    (hsel : selectedPlace σ S (contentIndex (evalAll σ v s)) hs.baseTy (.ref hs.p) tg.path = some q)
    (hu : ownedAt S q = some u) :
    ∃ V r ty', contentValue (evalAll σ v s) ver = some V ∧ q = ⟨hs.p.root, hs.p.path ++ r⟩ ∧
      walkPath σ (contentIndex (evalAll σ v s)) V hs.baseTy tg.path = some (r, ty') ∧ V.at? r = some u :=
  version_at hw hs.version hs.type hproj (h0.kept.formal? _).symm hread
    (fun y hy => ⟨h0.canon_self hw (hs.reads y hy), (h0.node? hw (hs.reads y hy)).symm⟩) hsel hu

/-- The projection a range's leg makes of the version. -/
theorem LegSource.projected {t s : State σ} {v : SValuation} {entry S : Store} {m : ReadMap} {x ref : String}
    {tg : RefTarget} {target : σ.Ty} {atEntry activation : Bool} {ver : String} {h : Held} {W : Owned}
    {P : Owned → Prop} (hs : LegSource t s v entry S m x ref tg target atEntry activation ver h W P)
    (hw : s.WellFormed = true) (h0 : Grow t s) (hcap : tg.capture.isRun = true)
    (hknown : t.knownSelection m x ref tg atEntry activation ver = true) :
    ∃ W', (W' = W ∨ P W') ∧
      (⟨tg.root, t.canon ref, s.projectionOf tg.root, []⟩ : RangeSource).contents (v.place tg.root)
        ((s.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (some h)
        (contentValue (evalAll σ v s) ver) = some W' := by
  have hcase : (hs.whole = true ∨ t.versionRead tg.root tg.path = true) ∨
      activation = true ∧ tg.path = [] ∧ hs.whole = false ∧ t.versionRead tg.root tg.path = false := by
    cases hwh : hs.whole with
    | true => exact Or.inl (Or.inl rfl)
    | false =>
      cases hr : t.versionRead tg.root tg.path with
      | true => exact Or.inl (Or.inr rfl)
      | false =>
        rcases known_cases hknown with ⟨h1, h2, h3, h4⟩ | h1 | ⟨h1, h2, _⟩
        · rw [hs.entered h1 h2 h3 h4] at hwh; cases hwh
        · rw [hr] at h1; cases h1
        · exact Or.inr ⟨h1, h2, rfl, rfl⟩
  rcases hcase with hread | ⟨h1, h2, h3, h4⟩
  rotate_left
  · obtain ⟨W', hP, _, hc⟩ := hs.own h1 h2 h3 h4 hknown
    exact ⟨W', Or.inr hP, hc hcap⟩
  refine ⟨W, Or.inl rfl, ?_⟩
  have hsrc := hs.source
  have hcont := hs.content
  cases h with
  | owned _ => exact hsrc.elim
  | ref _ => rw [hsrc.ref_kind] at hcap; cases hcap
  | range b es =>
    have hW : W = projectRange S es := (Option.some.inj hcont).symm
    obtain ⟨V, hV, hq⟩ := run_held hw hs.version hs.type (h0.kept.formal? _).symm hread
      (fun y hy => ⟨h0.canon_self hw (hs.reads y hy), (h0.node? hw (hs.reads y hy)).symm⟩)
      (fun c hc => (hs.base c hc).2) hsrc.2 (t.canon ref)
    rw [hW, hs.place, hV]
    apply contents_of
    intro i q hi
    obtain ⟨r, h1, h2, _⟩ := hq q (List.mem_of_getElem? hi)
    exact ⟨r, h1, h2⟩

/-- **One leg.** The facts a leg adds are of the type of a value with a
content, and the value it gives a read holds what the reference selects in the
store the read asks for, at the read's type. A read of a range's length alone
takes the capture itself. -/
theorem mapLeg_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {entry S : Store} {f : RelFrame σ.toRelSetting} {m : ReadMap} {x ref : String} {tg : RefTarget}
    {target : σ.Ty} {atEntry activation : Bool} {ver name : String} {h : Held} {W : Owned} {P : Owned → Prop}
    (hk : ReadName t (legKey t activation name ver tg.path) ver tg.path)
    (hg : Grow (t.mapLeg m x ref tg target atEntry activation ver name).1 s)
    (hown : ∀ i ∈ (t.mapLeg m x ref tg target atEntry activation ver name).2.1.inputs,
      v.own i.name = i.content σ f)
    (hinput : ∀ n, (⟨n, x, atEntry⟩ : ReadInput).content σ f = some (.owned W))
    (hs : LegSource t s v entry S m x ref tg target atEntry activation ver h W P) :
    (∀ fact ∈ (t.mapLeg m x ref tg target atEntry activation ver name).1.facts,
      fact ∈ t.facts ∨ TypeFactHolds s v fact) ∧
    ∀ y, (t.mapLeg m x ref tg target atEntry activation ver name).2.2 = some y →
      (tg.capture.isRun = true ∧ ∃ us ∈ m.requested x atEntry, ∀ u ∈ us, ∃ b, u.term = .measure (.deref b) "len") ∨
        ∃ W', (W' = W ∨ P W') ∧
          Holds1 s v y W' (if tg.capture.isRun then σ.projectionTy target else target) := by
  have h0 : Grow t s := (mapLeg_grow hk.free).1.trans hg
  have hprojt : t.projectionOf tg.root = s.projectionOf tg.root := (h0.kept.projectionOf _).symm
  have hformt : t.formal? tg.root = s.formal? tg.root := (h0.kept.formal? _).symm
  unfold legKey at hk
  unfold State.mapLeg at hg hown ⊢
  dsimp only at hg hown ⊢
  generalize (if activation = true then t.readKey ver tg.path else t.unused name) = key at hk hg hown ⊢

  split at hg
  · next c1 =>
    rw [ite_eq_left c1]
    exact ⟨fun _ hf => Or.inl hf, fun _ h => nomatch h⟩
  next c1 =>
  rw [ite_eq_right c1] at hown ⊢
  have hver : t.has ver = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at c1
    exact has_of_isVer c1.2
  split at hg
  · next c2 =>
    rw [ite_eq_left c2]
    refine ⟨fun _ hf => Or.inl hf, fun y _ => Or.inl ?_⟩
    rw [Bool.and_eq_true] at c2
    refine ⟨c2.1, ?_⟩
    have h2 := c2.2
    cases hus : m.requested x atEntry with
    | none => rw [hus] at h2; cases h2
    | some us =>
    rw [hus] at h2
    have hall : us.all _ = true := h2
    refine ⟨us, rfl, fun u hu => ?_⟩
    have h1 := List.all_eq_true.1 hall u hu
    split at h1
    · next b hb => exact ⟨b, hb⟩
    · cases h1
  next c2 =>
  rw [ite_eq_right c2] at hown ⊢
  split at hg
  · next c3 =>
    rw [ite_eq_left c3] at hown ⊢
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
    cases hy
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    refine holds1_of_node hw hmem rfl ((hown _ List.mem_cons_self).trans (hinput _)) ?_
    show inTypeRange σ (.owned W) (if _ then _ else _) = true
    split
    · next hc =>
      have hel : (σ.element target).isSome = true := by
        have hsrc := hs.source
        cases h with
        | owned _ => exact hsrc.elim
        | ref q => rw [hsrc.ref_kind] at hc; cases hc
        | range _ _ => exact hsrc.2.2.1
      exact inRange_projection hl hel _
    · next hc =>
      have hsrc := hs.source
      cases h with
      | owned _ => exact hsrc.elim
      | ref q => exact inTypeRange_of_typedHeld (hs.typed q _ rfl)
      | range _ _ => exact absurd hsrc.1 hc
  next c3 =>
  rw [ite_eq_right c3] at hown ⊢
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at c3
  obtain ⟨⟨hnumber, hknown⟩, htyck⟩ := c3
  clear hown
  split at hg
  · next c4 =>
    rw [ite_eq_left c4]
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ?_⟩
    cases hy
    obtain ⟨W', hW', hc⟩ := hs.projected hw h0 c4 hknown
    refine ⟨W', hW', ?_⟩
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    have hel : (σ.element target).isSome = true := by
      have hsrc := hs.source
      cases h with
      | owned _ => exact hsrc.elim
      | ref q => rw [hsrc.ref_kind] at c4; cases c4
      | range _ _ => exact hsrc.2.2.1
    rw [ite_eq_left c4]
    have hr : inTypeRange σ (.owned W') (σ.projectionTy target) = true := inRange_projection hl hel _
    refine holds1_of_node hw hmem rfl ?_ hr
    show Option.map Held.owned (RangeSource.contents ⟨tg.root, t.canon ref, t.projectionOf tg.root, []⟩ (v.place tg.root)
      ((t.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (contentIn (evalAll σ v s) (t.canon ref))
      (contentValue (evalAll σ v s) ver)) = _
    rw [hprojt, hs.capture, hc]
    rfl
  next c4 =>
  rw [ite_eq_right c4]
  have hrunf : tg.capture.isRun = false := by simpa using c4
  have hty : (if tg.capture.isRun = true then σ.projectionTy target else target) = target := ite_eq_right c4
  rw [hty]
  split at hg
  · next c5 =>
    rw [ite_eq_left c5]
    have hnp : tg.capture ≠ .plain := by simpa using c5
    have hsrc := hs.source
    cases h with
    | owned _ => exact hsrc.elim
    | range _ _ => exact absurd hsrc.1 c4
    | ref q ks =>
    have hread : hs.whole = true ∨ t.versionRead tg.root tg.path = true := by
      rcases known_cases hknown with ⟨h1, h2, h3, h4⟩ | h1 | ⟨_, _, h1⟩
      · exact Or.inl (hs.entered h1 h2 h3 h4)
      · exact Or.inr h1
      · rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
        · exact absurd (beq_iff_eq.1 h1) hnp
        · exact absurd h1 c4
    have hcan : ∀ y ∈ tg.path.subscripts, t.canon y = y ∧ t.node? y = s.node? y :=
      fun y hy => ⟨h0.canon_self hw (hs.reads y hy), (h0.node? hw (hs.reads y hy)).symm⟩
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
    cases hy
    have hu : ownedAt S q = some W := hs.content
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    refine holds1_of_node hw hmem rfl ?_ (inTypeRange_of_typedHeld (hs.typed q ks rfl))
    rcases hsrc with ⟨hp, _⟩ | ⟨hsv, _, _, parent, hpar, ⟨q0, hk0, hcov⟩, hin⟩ | ⟨hn, _⟩ |
        ⟨par, below, held, srcTy, hcap, _, hheld, hsrcTy, _, hsel, hdisj⟩
    · exact absurd hp hnp
    · obtain ⟨V, k, hV, hk, hat⟩ := saved_place (ref := t.canon ref) hw hs.version hs.type hformt hread hcan
        (fun c hc => (hs.base c hc).2) hpar hk0 hcov (hin _) hu
      have hsb : tg.capture.source ref = ref ∧ tg.capture.below = [] := by
        cases hc : tg.capture with
        | saved _ => exact ⟨rfl, rfl⟩
        | _ => rw [hc] at hsv; cases hsv
      have hsrc : t.rangeSource tg.root ref = ⟨tg.root, t.canon ref, s.projectionOf tg.root, []⟩ := by
        unfold State.rangeSource
        rw [hprojt]
      rw [hsb.1, hsb.2, hsrc]
      simp only [nodeContent, RangeSource.read, hV, hs.place, Option.bind_eq_bind, Option.bind_some, hs.capture,
        RangeSource.address, placeAddress_whole hk hs.refTy hat, hat, Option.map_some]
    · exact absurd hn hnumber
    · have hself : t.canon par = par := h0.canon_self hw (hs.taken par (by
        rw [hcap]
        exact List.mem_append_right _ List.mem_cons_self))
      have hsrc : t.rangeSource tg.root (tg.capture.source ref) = ⟨tg.root, par, s.projectionOf tg.root, []⟩ := by
        rw [hcap]
        show (⟨tg.root, t.canon par, t.projectionOf tg.root, []⟩ : RangeSource) = _
        rw [hself, hprojt]
      have hbelow : tg.capture.below = below := by rw [hcap]; rfl
      rw [hsrc, hbelow]
      rcases hdisj with ⟨b, es, ks', rfl, hrun, hne⟩ | ⟨q', ks', rfl, parent, hpar, ⟨q0, hk0, hcov⟩, hin⟩
      · obtain ⟨V, hV, hq⟩ := run_held hw hs.version hs.type hformt hread hcan (fun c hc => (hs.base c hc).2)
          hrun par
        obtain ⟨k, haddr, hat⟩ := element_slot (src := ⟨tg.root, par, s.projectionOf tg.root, []⟩)
          (refTy := s.tyOf par) hsrcTy hsel hne hu hq
        simp only [nodeContent, RangeSource.read, hV, hs.place, Option.bind_eq_bind, Option.bind_some, hheld, haddr,
          hat, Option.map_some]
      · obtain ⟨c, r, ty', hc, rfl, hwalk, hcr⟩ := selected_ref hsel hu
        obtain ⟨V, k, hV, hk, hat⟩ := saved_place (ref := par) hw hs.version hs.type hformt hread hcan
          (fun c hc => (hs.base c hc).2) hpar hk0 hcov (hin _) hc
        have hkr : V.at? (k ++ r) = some W := by
          rw [rel_at?_append, hat]
          exact hcr
        simp only [nodeContent, RangeSource.read, hV, hs.place, Option.bind_eq_bind, Option.bind_some, hheld,
          RangeSource.address, placeAddress_of hk hsrcTy hat hwalk, hkr, Option.map_some]
  next c5 =>
  rw [ite_eq_right c5]
  have hcap : tg.capture = .plain := by simpa using c5
  have hsrc := hs.source
  cases h with
  | owned _ => exact hsrc.elim
  | range _ _ => exact absurd hsrc.1 c4
  | ref q =>
  have hu : ownedAt S q = some W := hs.content
  have hrange : inTypeRange σ (.owned W) target = true := inTypeRange_of_typedHeld (hs.typed q _ rfl)
  have hcan : ∀ y ∈ tg.path.subscripts, t.canon y = y ∧ t.node? y = s.node? y :=
    fun y hy => ⟨h0.canon_self hw (hs.reads y hy), (h0.node? hw (hs.reads y hy)).symm⟩
  have hread : (hs.whole = true ∨ t.versionRead tg.root tg.path = true) ∨
      activation = true ∧ tg.path = [] ∧ hs.whole = false ∧ t.versionRead tg.root tg.path = false := by
    cases hwh : hs.whole with
    | true => exact Or.inl (Or.inl rfl)
    | false =>
      cases hr : t.versionRead tg.root tg.path with
      | true => exact Or.inl (Or.inr rfl)
      | false =>
        rcases known_cases hknown with ⟨h1, h2, h3, h4⟩ | h1 | ⟨h1, h2, _⟩
        · rw [hs.entered h1 h2 h3 h4] at hwh; cases hwh
        · rw [hr] at h1; cases h1
        · exact Or.inr ⟨h1, h2, rfl, rfl⟩
  have hsrc : (∃ ty', pathTy σ hs.baseTy tg.path = some ty' ∧ σ.sameTy target ty' = true) ∧
      ∃ parent, parentIn (evalAll σ v s) (s.projectionOf tg.root) hs.p = some parent ∧
        selectedPlace σ S (contentIndex (evalAll σ v s)) hs.baseTy parent tg.path = some q := by
    rcases hsrc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, h, _⟩
    · exact h
    · rw [hcap] at h; cases h
    · exact absurd hcap hn
    · rw [hcap] at h; cases h
  obtain ⟨⟨ty', hpt, hsame⟩, parent, hpar, hsel⟩ := hsrc
  have ht' : ty' = target := (hl.same_ty _ _ hsame).symm
  subst ht'
  split at hg
  · next base hbase =>
    simp only
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
    cases hy
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    rw [hprojt] at hbase
    rw [hbase] at hpar
    change contentIn (evalAll σ v s) base = some parent at hpar
    obtain ⟨d, hf, hm, rfl⟩ := projection_formal hbase
    obtain ⟨hhb, hrt⟩ := hs.base _ hbase
    have hread' : hs.whole = true ∨ t.versionRead tg.root tg.path = true := by
      rcases hread with h | ⟨_, h, _⟩
      · exact h
      · rw [h] at hsel
        obtain ⟨_, es, _, _, _, hh, _⟩ := versionOf_projected hs.version hf hm hs.type
        rw [hh] at hpar
        cases hpar
        exact nomatch hsel
    obtain ⟨V, r, hV, haddr, hat⟩ := version_slot (ref := d.capture) (base := some hs.p) hw hs.version hs.type hf hm
      hformt hread' hcan hpar hrt hsel hu
    refine holds1_of_node hw hmem rfl ?_ hrange
    have hsrc : t.rangeSource tg.root d.capture = ⟨tg.root, d.capture, some d.capture, []⟩ := by
      unfold State.rangeSource
      rw [h0.canon_self hw hhb, hprojt, hbase]
    rw [hsrc]
    simp only [nodeContent, RangeSource.read, hV, hs.place, Option.bind_eq_bind, Option.bind_some, hpar, haddr, hat,
      Option.map_some]
  next hbase =>
  have hbase' : s.projectionOf tg.root = none := by
    cases hb : s.projectionOf tg.root with
    | none => rfl
    | some c => exact absurd (hprojt.trans hb) (hbase c)
  have hbt : t.projectionOf tg.root = none := hprojt.trans hbase'
  try simp only [hbt]
  rw [hbase'] at hpar
  have hpe : parent = .ref hs.p := (Option.some.inj hpar).symm
  subst hpe
  split at hg
  · next c6 =>
    rw [ite_eq_left c6]
    refine ⟨fun _ hf => Or.inl (by rwa [addNode_facts] at hf), fun y hy => Or.inr ?_⟩
    cases hy
    have hmem := addNode_mem (unused_apart t _ []).2.1 hg
    rcases hread with hread | ⟨h1, h2, h3, h4⟩
    · obtain ⟨V, r, ty1, hV, _, hwalk, hat⟩ := hs.at_place hw h0 hread hbase' hsel hu
      exact ⟨W, Or.inl rfl, holds1_of_node hw hmem rfl (readContent_of hV hs.type hwalk hat) hrange⟩
    · obtain ⟨W', hP, hc, _⟩ := hs.own h1 h2 h3 h4 hknown
      exact ⟨W', Or.inr hP, holds1_of_node hw hmem rfl (hc hrunf).1 (hc hrunf).2⟩
  next c6 =>
  rw [ite_eq_right c6]
  have hread' : hs.whole = true ∨ t.versionRead tg.root tg.path = true := by
    simp only [Bool.and_eq_true, not_and, Bool.not_eq_true', Bool.not_eq_false] at c6
    cases hf : t.formal? tg.root with
    | none => exact Or.inr (versionRead_none _ hf)
    | some d => exact Or.inr (c6 (by rw [hf]; rfl))
  obtain ⟨V, r, ty1, hV, _, hwalk, hat⟩ := hs.at_place hw h0 hread' hbase' hsel hu
  obtain ⟨h1, h2⟩ := readVer_value hl hw hg hk hver hs.reads (ty := ty') (by
    rw [hs.type]
    exact hpt) (readContent_of hV hs.type hwalk hat) hrange
  refine ⟨h2, fun y hy => Or.inr ⟨W, Or.inl rfl, ?_⟩⟩
  cases hy
  exact h1

/-! ### The guard of a selection -/

theorem Holds1.range {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {y : String} {w : Owned}
    {ty : σ.Ty} (h : Holds1 s v y w ty) : inTypeRange σ (.owned w) ty = true := by
  obtain ⟨⟨n, hn, rfl, rfl, sv, hk⟩, hc⟩ := h
  rw [node_content hw v hn, evalNode_val hk] at hc
  cases ho : nodeContent σ v (evalAll σ v s) s.tyOf n with
  | none => rw [ho] at hc; cases hc
  | some a =>
    rw [ho, Option.filter_some] at hc
    split at hc
    · next hr =>
      cases hc
      exact hr
    · cases hc

theorem Holds1.tyOf {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {y : String} {w : Owned}
    {ty : σ.Ty} (h : Holds1 s v y w ty) : s.tyOf y = some ty := by
  obtain ⟨⟨n, hn, rfl, rfl, _⟩, _⟩ := h
  exact tyOf_of_mem (wf_parts hw).1 hn

theorem guardRead_grow (t : State σ) (ts : List RefTarget) (src : Option String) :
    Grow t (t.guardRead ts src).1 := by
  unfold State.guardRead
  split
  · exact Grow.refl t
  · exact Grow.refl t
  · exact grow_addNode (nameFree_prefix t "guarded " _ (by decide)) _ _

theorem guardRead_facts (t : State σ) (ts : List RefTarget) (src : Option String) :
    (t.guardRead ts src).1.facts = t.facts := by
  unfold State.guardRead
  split
  · rfl
  · rfl
  · exact addNode_facts _ _ _ _

theorem guardRead_none (t : State σ) (ts : List RefTarget) : (t.guardRead ts none).2 = none := by
  rw [guardRead_unread]

/-- A guarded read of a value the active choice selects is that value. -/
theorem guardRead_value {t s : State σ} (hw : s.WellFormed = true) {v : SValuation} {ts : List RefTarget}
    {x : String} (hg : Grow (t.guardRead ts (some x)).1 s) (ha : ts = [] ∨ activeChoice v (evalAll σ v s) ts = true)
    {w : Owned} {ty : σ.Ty} (hx : Holds1 s v x w ty) :
    ∀ y, (t.guardRead ts (some x)).2 = some y → Holds1 s v y w ty := by
  intro y hy
  have h0 := (guardRead_grow t ts (some x)).trans hg
  unfold State.guardRead at hg hy
  cases ts with
  | nil =>
    cases hy
    exact hx
  | cons a ts =>
    simp only [Option.bind_some] at hg hy
    cases ht : t.tyOf x with
    | none =>
      rw [ht] at hy
      cases hy
    | some ty' =>
      rw [ht] at hg hy
      cases hy
      have hh : t.has x = true := by
        unfold State.tyOf at ht
        cases hn : t.node? x with
        | none => rw [hn] at ht; cases ht
        | some _ => exact has_of_node? hn
      have hty : ty' = ty := by
        have h1 := hx.tyOf hw
        rw [h0.tyOf hw hh, ht] at h1
        exact Option.some.inj h1
      subst hty
      have hmem := addNode_mem (unused_apart t _ []).2.1 hg
      refine holds1_of_node hw hmem rfl ?_ (hx.range hw)
      rcases ha with h | h
      · cases h
      · show (if activeChoice v (evalAll σ v s) (a :: ts) = true then contentIn (evalAll σ v s) x else none) = _
        rw [ite_eq_left h]
        exact hx.content

theorem guardRead_some {t : State σ} {ts : List RefTarget} {x : String} (hx : t.has x = true) :
    ((t.guardRead ts (some x)).2).isSome = true := by
  unfold State.guardRead
  cases ts with
  | nil => rfl
  | cons a ts =>
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hx
    have ht : t.tyOf x = some n.ty := by
      unfold State.tyOf
      rw [hn]
      rfl
    simp only [Option.bind_some, ht]
    rfl

theorem active_single {v : SValuation} {memo : List (String × Option Held)} {t : RefTarget}
    (h : t.selected v memo = true) : activeChoice v memo [t] = true := by
  unfold activeChoice
  rw [List.filter_cons, ite_eq_left h]
  rfl

/-! ### The two legs of a selection -/

/-- Every use a leg is asked for reads a range's length. -/
def LengthOnly (m : ReadMap) (x : String) (atEntry : Bool) : Prop :=
  ∃ us ∈ m.requested x atEntry, ∀ u ∈ us, ∃ b, u.term = .measure (.deref b) "len"

/-- What the map's value `o` for a leg holds: the content `W` the reference
selects, or one `P` a caller shows of a formal's own whole selection. -/
def LegHolds (s : State σ) (v : SValuation) (m : ReadMap) (x : String) (target : σ.Ty) (range atEntry : Bool)
    (W : Owned) (P : Owned → Prop) (o : Option String) : Prop :=
  ∀ y, o = some y → (range = true ∧ LengthOnly m x atEntry) ∨
    ∃ W', (W' = W ∨ P W') ∧ Holds1 s v y W' (if range then σ.projectionTy target else target)

/-- What the map says of the selection's length: a range's, and nothing for a
plain reference. -/
def LengthHolds (s : State σ) (v : SValuation) (m : ReadMap) (x : String) : Held → Prop
  | .range _ es _ => ((m.deref x).isSome = true ∨ (m.entryDeref x).isSome = true) →
      ∃ z, m.length x = some z ∧ Holds1 s v z (.int 64 false (Int.ofNat es.length)) (σ.int 64 false)
  | _ => m.length x = none

/-- Two maps that differ at most in the referents and lengths of `x` and in
their inputs. -/
structure MapGrow (m m' : ReadMap) (x : String) : Prop where
  name : m'.name = m.name
  requests : m'.requests = m.requests
  shadowed : m'.shadowed = m.shadowed
  inputs : ∃ new, m'.inputs = new ++ m.inputs
  deref : ∀ y, y ≠ x → m'.deref y = m.deref y
  entryDeref : ∀ y, y ≠ x → m'.entryDeref y = m.entryDeref y
  length : ∀ y, y ≠ x → m'.length y = m.length y
  parts : m'.parts = m.parts

theorem MapGrow.refl (m : ReadMap) (x : String) : MapGrow m m x :=
  ⟨rfl, rfl, rfl, ⟨[], rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

/-- What a selection asks of the store for one leg: nothing where no use is
asked for, else its source in every state the leg may be made in. -/
def LegOk (t s : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting) (entry : Store) (m : ReadMap)
    (x ref : String) (tg : RefTarget) (target : σ.Ty) (atEntry activation : Bool) (ver name : String) (h : Held)
    (W : Owned) (P : Owned → Prop) : Prop :=
  ¬(tg.capture.isRun = true ∧ LengthOnly m x atEntry) →
  m.requested x atEntry = some [] ∨
    ∃ S, (∀ n, (⟨n, x, atEntry⟩ : ReadInput).content σ f = some (.owned W)) ∧
      ∀ t' new, Grow t t' → Grow t' s → ReadName t' (legKey t' activation name ver tg.path) ver tg.path ∧
        Nonempty (LegSource t' s v entry S { m with inputs := new } x ref tg target atEntry activation ver h W P)

theorem mapLeg_unused {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget} {target : σ.Ty}
    {atEntry activation : Bool} {ver name : String} (h : m.requested x atEntry = some []) :
    t.mapLeg m x ref tg target atEntry activation ver name = (t, m, none) := by
  unfold State.mapLeg
  dsimp only
  rw [h]
  rfl

/-- One leg of a selection, asked for or not. -/
theorem leg_holds (hl : StateLaws σ) {t t1 s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {f : RelFrame σ.toRelSetting} {entry : Store} {m m1 : ReadMap} {x ref : String} {tg : RefTarget}
    {target : σ.Ty} {atEntry activation : Bool} {ver name : String} {h : Held} {W : Owned} {P : Owned → Prop}
    (hok : LegOk t s v f entry m x ref tg target atEntry activation ver name h W P) (h01 : Grow t t1) {new}
    (hm : m1 = { m with inputs := new }) (hk : NameFree t1 (legKey t1 activation name ver tg.path))
    (hg : Grow (t1.mapLeg m1 x ref tg target atEntry activation ver name).1 s)
    (hown : ∀ i ∈ (t1.mapLeg m1 x ref tg target atEntry activation ver name).2.1.inputs,
      v.own i.name = i.content σ f) :
    (∀ fact ∈ (t1.mapLeg m1 x ref tg target atEntry activation ver name).1.facts,
      fact ∈ t1.facts ∨ TypeFactHolds s v fact) ∧
    LegHolds s v m x target tg.capture.isRun atEntry W P
      (t1.mapLeg m1 x ref tg target atEntry activation ver name).2.2 := by
  subst hm
  by_cases count : tg.capture.isRun = true ∧ LengthOnly m x atEntry
  · refine ⟨?_, fun _ _ => Or.inl count⟩
    obtain ⟨run, us, requested, each⟩ := count
    have lengths : us.all (fun u => match u.term with
        | .measure (.deref _) "len" => true
        | _ => false) = true := by
      apply List.all_eq_true.mpr
      intro u hu
      obtain ⟨b, eq⟩ := each u hu
      rw [eq]
      rfl
    have req : ReadMap.requested { m with inputs := new } x atEntry = some us := requested
    unfold State.mapLeg
    dsimp only
    split
    · exact fun _ h => Or.inl h
    · rw [req, run, Option.any_some]
      split
      · exact fun _ h => Or.inl h
      · next no => exact absurd lengths no
  rcases hok count with h0 | ⟨S, hin, hsrc⟩
  · rw [mapLeg_unused (m := { m with inputs := new }) h0]
    exact ⟨fun _ h => Or.inl h, fun _ h => nomatch h⟩
  · obtain ⟨h1, ⟨h2⟩⟩ := hsrc t1 new h01 ((mapLeg_grow hk).1.trans hg)
    obtain ⟨h3, h4⟩ := mapLeg_value hl hw h1 hg hown hin h2
    refine ⟨h3, fun y hy => ?_⟩
    rcases h4 y hy with ⟨h5, h6⟩ | h5
    · exact Or.inl ⟨h5, h6⟩
    · exact Or.inr h5

/-! ### The length of a run

`State.lengthNode` gives the one value that is a run's length: a node of the
state, older or new, whose content is the number of elements the reference
holds. -/

theorem lengthNode_grow (t : State σ) (ref : String) : Grow t (t.lengthNode ref).1 := by
  unfold State.lengthNode
  dsimp only
  split
  · exact Grow.refl t
  · exact grow_addNode (nameFree_prefix t "length " ref (by decide)) _ _

theorem lengthNode_facts (t : State σ) (ref : String) : (t.lengthNode ref).1.facts = t.facts := by
  unfold State.lengthNode
  dsimp only
  split
  · rfl
  · exact addNode_facts _ _ _ _

theorem lengthNode_mem (hl : StateLaws σ) (t : State σ) (ref : String) :
    (⟨(t.lengthNode ref).2, .val (.extent (t.canon ref)), σ.int 64 false⟩ : SNode σ) ∈ (t.lengthNode ref).1.nodes := by
  unfold State.lengthNode
  dsimp only
  split
  · next m h =>
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    dsimp only
    rw [hl.same_ty _ _ hp.2, ← hp.1]
    exact hm
  · dsimp only
    rw [addNode_nodes _ _ _ _ (unused_apart t ("length " ++ ref) []).2.1]
    exact List.mem_cons_self

theorem lengthNode_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {ref : String} {b : RunBase} {es : List Place} {ks : List Place} (hg : Grow (t.lengthNode ref).1 s)
    (hc : contentIn (evalAll σ v s) (t.canon ref) = some (.range b es ks))
    (hr : inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true) :
    Holds1 s v (t.lengthNode ref).2 (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) := by
  refine holds1_of_node hw (hg.mem _ (lengthNode_mem hl t ref)) rfl ?_ hr
  simp [nodeContent, hc, derefStep]

/-- The length `State.mapSelections` reads, with its type's facts. -/
def lengthRead (t : State σ) (ref : String) : State σ × Option String :=
  ((t.lengthNode ref).1.addTypeFacts (t.lengthNode ref).2 (t.lengthNode ref).2 (σ.int 64 false),
    some (t.lengthNode ref).2)

theorem lengthRead_typed (t : State σ) (ref : String) : Grow (t.lengthNode ref).1 (lengthRead t ref).1 :=
  grow_addTypeFacts _ _ _ _

theorem lengthRead_grow (t : State σ) (ref : String) : Grow t (lengthRead t ref).1 :=
  (lengthNode_grow t ref).trans (lengthRead_typed t ref)

theorem lengthRead_facts {t s : State σ} {v : SValuation} {ref : String} {w : Owned}
    (hv : Holds1 s v (t.lengthNode ref).2 w (σ.int 64 false)) :
    ∀ f ∈ (lengthRead t ref).1.facts, f ∈ t.facts ∨ TypeFactHolds s v f := by
  intro f hf
  rcases addTypeFacts_mem _ _ _ _ hf with h | ⟨_, _, _, h⟩
  · rw [lengthNode_facts] at h
    exact Or.inl h
  · obtain ⟨⟨n, hn, h1, h2, hk⟩, hc⟩ := hv
    rw [← h1, ← h2] at h
    exact Or.inr ⟨n, hn, hk, by rw [h1, hc]; rfl, h⟩

/-- The steps of `State.mapSelections` in order. -/
theorem mapSelections_eq {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget}
    {entry : Option (String × String)} {name : String} {activation : Bool} {ver : String} {target : σ.Ty}
    (hr : t.rootVer tg.root = some ver) (ht : (t.tyOf (t.canon ref)).bind σ.referent = some target) :
    t.mapSelections m x ref tg entry name activation =
      let l1 := t.mapLeg m x ref tg target false activation ver name
      let l2 := match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2
      let l3 : State σ × Option String :=
        if !tg.capture.isRun || (l1.2.2.isNone && l2.2.2.isNone) then (l2.1, none)
        else lengthRead l2.1 ref
      let gs := if tg.choice.isNone && tg.cond.isEmpty then [] else [tg]
      let c := l3.1.guardRead gs l1.2.2
      let i := c.1.guardRead gs l2.2.2
      let n := i.1.guardRead gs l3.2
      (n.1, { l2.2.1 with
        deref := fun y => if y == x then c.2 else l2.2.1.deref y
        entryDeref := fun y => if y == x then i.2 else l2.2.1.entryDeref y
        length := fun y => if y == x then n.2 else l2.2.1.length y }) := by
  unfold State.mapSelections
  rw [hr, ht]
  cases entry <;> dsimp only <;> split <;> rfl

theorem addValue_facts_typed {t s : State σ} {v : SValuation} {name : String} {sv : SVal} {w : Owned} {ty : σ.Ty}
    (hv : Holds1 s v name w ty) : ∀ f ∈ (t.addValue name sv ty).facts, f ∈ t.facts ∨ TypeFactHolds s v f := by
  intro f hf
  rcases addValue_facts_mem t name sv ty hf with h | ⟨_, _, _, h⟩
  · exact Or.inl h
  · obtain ⟨⟨n, hn, rfl, rfl, hk⟩, hc⟩ := hv
    exact Or.inr ⟨n, hn, hk, by rw [hc]; rfl, h⟩

theorem LegHolds.guarded {t s : State σ} (hw : s.WellFormed = true) {v : SValuation} {m : ReadMap} {x : String}
    {target : σ.Ty} {range atEntry : Bool} {W : Owned} {P : Owned → Prop} {o : Option String}
    (h : LegHolds s v m x target range atEntry W P o) {ts : List RefTarget} (hg : Grow (t.guardRead ts o).1 s)
    (ha : ts = [] ∨ activeChoice v (evalAll σ v s) ts = true) :
    LegHolds s v m x target range atEntry W P (t.guardRead ts o).2 := by
  intro y hy
  cases o with
  | none => rw [guardRead_none] at hy; cases hy
  | some z =>
    rcases h z rfl with h | ⟨W', h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨W', h1, guardRead_value hw hg ha h2 y hy⟩

/-- `State.mapSelections` only adds to a state and to the map's referents of
one name. -/
theorem mapSelections_grow {t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget}
    {entry : Option (String × String)} {name : String} {activation : Bool}
    (hk : ∀ t' ver, Grow t t' → t.rootVer tg.root = some ver → NameFree t' (legKey t' activation name ver tg.path))
    (hke : ∀ t', Grow t t' → ∀ e, entry = some e → NameFree t' (legKey t' activation e.2 e.1 tg.path)) :
    Grow t (t.mapSelections m x ref tg entry name activation).1 ∧
      MapGrow m (t.mapSelections m x ref tg entry name activation).2 x := by
  cases hr : t.rootVer tg.root with
  | none =>
    unfold State.mapSelections
    rw [hr]
    exact ⟨Grow.refl t, MapGrow.refl m x⟩
  | some ver =>
  cases ht : (t.tyOf (t.canon ref)).bind σ.referent with
  | none =>
    unfold State.mapSelections
    rw [hr, ht]
    exact ⟨Grow.refl t, MapGrow.refl m x⟩
  | some target =>
  rw [mapSelections_eq hr ht]
  obtain ⟨g1, n1, e1⟩ := mapLeg_grow (m := m) (x := x) (ref := ref) (target := target) (atEntry := false)
    (hk t ver (Grow.refl t) hr)
  dsimp only
  generalize t.mapLeg m x ref tg target false activation ver name = l1 at g1 e1 ⊢
  have h2 : ∀ l2, l2 = (match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2) →
      Grow l1.1 l2.1 ∧ ∃ new, l2.2.1 = { m with inputs := new ++ m.inputs } := by
    rintro l2 rfl
    cases entry with
    | none => exact ⟨Grow.refl _, n1, e1⟩
    | some e =>
      obtain ⟨g2, n2, e2⟩ := mapLeg_grow (m := l1.2.1) (x := x) (ref := ref) (target := target) (atEntry := true)
        (hke l1.1 g1 e rfl)
      refine ⟨g2, n2 ++ n1, ?_⟩
      dsimp only
      rw [e2, e1, List.append_assoc]
  generalize hl2 : (match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2) = l2
  obtain ⟨g2, n2, e2⟩ := h2 l2 hl2.symm
  have g3 : ∀ l3 : State σ × Option String, l3 =
      (if (!tg.capture.isRun || (l1.2.2.isNone && l2.2.2.isNone)) = true then (l2.1, none)
        else lengthRead l2.1 ref) → Grow l2.1 l3.1 := by
    rintro l3 rfl
    split
    · exact Grow.refl _
    · exact lengthRead_grow l2.1 ref
  refine ⟨((g1.trans g2).trans (g3 _ rfl)).trans (((guardRead_grow _ _ _).trans (guardRead_grow _ _ _)).trans
    (guardRead_grow _ _ _)), ?_⟩
  rw [e2]
  have hne : ∀ {y : String}, y ≠ x → (y == x) = false := fun h => beq_eq_false_iff_ne.2 h
  exact ⟨rfl, rfl, rfl, ⟨n2, rfl⟩, fun y h => by dsimp only; rw [hne h]; rfl,
    fun y h => by dsimp only; rw [hne h]; rfl, fun y h => by dsimp only; rw [hne h]; rfl, rfl⟩

/-- **A selection of one path.** The facts `State.mapSelections` adds are of
the types of values with contents, and the value the map gives each leg, and
the length, hold what the reference selects in the store that leg reads. -/
theorem mapSelections_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {f : RelFrame σ.toRelSetting} {store : Store} {m : ReadMap} {x ref : String} {tg : RefTarget}
    {entry : Option (String × String)} {name : String} {activation : Bool} {ver : String} {target : σ.Ty}
    {h : Held} {W : Bool → Owned} {P : Bool → Owned → Prop}
    (hr : t.rootVer tg.root = some ver) (ht : (t.tyOf (t.canon ref)).bind σ.referent = some target)
    (hk : ∀ t', Grow t t' → NameFree t' (legKey t' activation name ver tg.path))
    (hke : ∀ t', Grow t t' → ∀ e, entry = some e → NameFree t' (legKey t' activation e.2 e.1 tg.path))
    (hg : Grow (t.mapSelections m x ref tg entry name activation).1 s)
    (hown : ∀ i ∈ (t.mapSelections m x ref tg entry name activation).2.inputs, v.own i.name = i.content σ f)
    (hnow : LegOk t s v f store m x ref tg target false activation ver name h (W false) (P false))
    (hentry : ∀ e, entry = some e → LegOk t s v f store m x ref tg target true activation e.1 e.2 h (W true) (P true))
    (hsel : tg.selected v (evalAll σ v s) = true)
    (hcap : contentIn (evalAll σ v s) (t.canon ref) = some h)
    (href : t.has ref = true ∨ (t.aliases.lookup ref).isSome = true)
    (hkind : tg.capture.isRun = true ↔ ∃ b es ks, h = .range b es ks)
    (hlen : ∀ b es ks, h = .range b es ks →
      inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true) :
    (∀ fact ∈ (t.mapSelections m x ref tg entry name activation).1.facts, fact ∈ t.facts ∨ TypeFactHolds s v fact) ∧
    LegHolds s v m x target tg.capture.isRun false (W false) (P false)
      ((t.mapSelections m x ref tg entry name activation).2.deref x) ∧
    LegHolds s v m x target tg.capture.isRun true (W true) (P true)
      ((t.mapSelections m x ref tg entry name activation).2.entryDeref x) ∧
    LengthHolds s v (t.mapSelections m x ref tg entry name activation).2 x h := by
  rw [mapSelections_eq hr ht] at hg hown ⊢
  obtain ⟨g1, n1, e1⟩ := mapLeg_grow (m := m) (x := x) (ref := ref) (target := target) (atEntry := false)
    (hk t (Grow.refl t))
  have v1 := fun hg' hown' => leg_holds hl hw hnow (Grow.refl t) (new := m.inputs) (m1 := m) rfl
    (hk t (Grow.refl t)) hg' hown'
  dsimp only at hg hown ⊢
  generalize t.mapLeg m x ref tg target false activation ver name = l1 at g1 e1 v1 hg hown ⊢
  have h2 : ∀ l2, l2 = (match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2) →
      Grow l1.1 l2.1 ∧ (∀ i ∈ l1.2.1.inputs, i ∈ l2.2.1.inputs) ∧
      (Grow l2.1 s → (∀ i ∈ l2.2.1.inputs, v.own i.name = i.content σ f) →
        (∀ fact ∈ l2.1.facts, fact ∈ l1.1.facts ∨ TypeFactHolds s v fact) ∧
        LegHolds s v m x target tg.capture.isRun true (W true) (P true) l2.2.2) := by
    rintro l2 rfl
    cases entry with
    | none => exact ⟨Grow.refl _, fun _ h => h, fun _ _ => ⟨fun _ h => Or.inl h, fun _ h => nomatch h⟩⟩
    | some e =>
      obtain ⟨g2, n2, e2⟩ := mapLeg_grow (m := l1.2.1) (x := x) (ref := ref) (target := target) (atEntry := true)
        (hke l1.1 g1 e rfl)
      refine ⟨g2, fun i hi => ?_, fun hg' hown' =>
        leg_holds hl hw (hentry e rfl) g1 (new := n1 ++ m.inputs) e1 (hke l1.1 g1 e rfl) hg' hown'⟩
      dsimp only
      rw [e2]
      exact List.mem_append_right _ hi
  generalize hl2 : (match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2) = l2 at hg hown ⊢
  obtain ⟨g2, i2, v2⟩ := h2 l2 hl2.symm
  have h3 : ∀ l3 : State σ × Option String, l3 =
      (if (!tg.capture.isRun || (l1.2.2.isNone && l2.2.2.isNone)) = true then (l2.1, none)
        else lengthRead l2.1 ref) → Grow l2.1 l3.1 ∧
      (Grow l3.1 s → (∀ fact ∈ l3.1.facts, fact ∈ l2.1.facts ∨ TypeFactHolds s v fact) ∧
        (tg.capture.isRun = false → l3.2 = none) ∧ ∀ b es ks, h = .range b es ks →
          (l1.2.2.isSome = true ∨ l2.2.2.isSome = true) → ∃ z, l3.2 = some z ∧ l3.1.has z = true ∧
            Holds1 s v z (.int 64 false (Int.ofNat es.length)) (σ.int 64 false)) := by
    rintro l3 rfl
    split
    · next hc =>
      refine ⟨Grow.refl _, fun _ => ⟨fun _ h => Or.inl h, fun _ => rfl, fun b es ks he hsome => ?_⟩⟩
      have hnp := hkind.2 ⟨b, es, ks, he⟩
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · rw [hnp] at hc; cases hc
      · rw [Bool.and_eq_true] at hc
        rcases hsome with h | h
        · rw [← Option.not_isNone, hc.1] at h; cases h
        · rw [← Option.not_isNone, hc.2] at h; cases h
    · next hc =>
      have hnp : tg.capture.isRun = true := by
        cases hp : tg.capture.isRun with
        | true => rfl
        | false => rw [hp] at hc; exact absurd rfl hc
      refine ⟨lengthRead_grow l2.1 ref, fun hgs => ?_⟩
      have hcan : l2.1.canon ref = t.canon ref := (g1.trans g2).canon href
      have hval : ∀ b es ks, h = .range b es ks → Holds1 s v (l2.1.lengthNode ref).2
          (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) := fun b es ks he =>
        lengthNode_value hl hw ((lengthRead_typed l2.1 ref).trans hgs) (by rw [hcan, hcap, he]) (hlen b es ks he)
      refine ⟨?_, fun hp => (by rw [hnp] at hp; cases hp), fun b es ks he _ => ⟨_, rfl, ?_, hval b es ks he⟩⟩
      · obtain ⟨b, es, ks, he⟩ := hkind.1 hnp
        exact lengthRead_facts (hval b es ks he)
      · exact (lengthRead_typed l2.1 ref).has (has_of_mem (lengthNode_mem hl l2.1 ref))
  generalize hl3 : (if (!tg.capture.isRun || (l1.2.2.isNone && l2.2.2.isNone)) = true then (l2.1, none)
        else lengthRead l2.1 ref) = l3 at hg hown ⊢
  obtain ⟨g3, v3⟩ := h3 l3 hl3.symm
  have ha : (if (tg.choice.isNone && tg.cond.isEmpty) = true then [] else [tg]) = [] ∨
      activeChoice v (evalAll σ v s) (if (tg.choice.isNone && tg.cond.isEmpty) = true then [] else [tg]) = true := by
    split
    · exact Or.inl rfl
    · exact Or.inr (active_single hsel)
  generalize (if (tg.choice.isNone && tg.cond.isEmpty) = true then [] else [tg]) = gs at ha hg hown ⊢
  have gc := guardRead_grow l3.1 gs l1.2.2
  have fc := guardRead_facts l3.1 gs l1.2.2
  have vc := fun hL hg' => LegHolds.guarded (t := l3.1) (o := l1.2.2) (range := tg.capture.isRun)
    (atEntry := false) (m := m) (x := x) (target := target) (W := W false) (P := P false) hw hL (ts := gs) hg' ha
  have nc := guardRead_none l3.1 gs
  generalize hc : l3.1.guardRead gs l1.2.2 = c at gc fc vc hg hown ⊢
  have gi := guardRead_grow c.1 gs l2.2.2
  have fi := guardRead_facts c.1 gs l2.2.2
  have vi := fun hL hg' => LegHolds.guarded (t := c.1) (o := l2.2.2) (range := tg.capture.isRun)
    (atEntry := true) (m := m) (x := x) (target := target) (W := W true) (P := P true) hw hL (ts := gs) hg' ha
  have ni := guardRead_none c.1 gs
  generalize hi : c.1.guardRead gs l2.2.2 = i at gi fi vi hg hown ⊢
  have gn := guardRead_grow i.1 gs l3.2
  have fn := guardRead_facts i.1 gs l3.2
  have s3 := gi.trans (gn.trans hg)
  have s2 := gc.trans s3
  have s1 := g3.trans s2
  obtain ⟨f1, u1⟩ := v1 (g2.trans s1) (fun j hj => hown j (i2 j hj))
  obtain ⟨f2, u2⟩ := v2 s1 hown
  obtain ⟨f3, p3, r3⟩ := v3 s2
  have self : (x == x) = true := beq_self_eq_true x
  refine ⟨fun fact hf => ?_, ?_, ?_, ?_⟩
  · rw [fn, fi, fc] at hf
    rcases f3 fact hf with hf | hf
    · rcases f2 fact hf with hf | hf
      · exact f1 fact hf
      · exact Or.inr hf
    · exact Or.inr hf
  · rw [self, ite_eq_left rfl]
    exact vc u1 s3
  · rw [self, ite_eq_left rfl]
    exact vi u2 (gn.trans hg)
  · have plainCase : tg.capture.isRun = false → (if (x == x) = true then (i.1.guardRead gs l3.2).2
        else l2.2.1.length x) = none := by
      intro hp
      rw [self, ite_eq_left rfl, p3 hp]
      exact guardRead_none _ _
    have notRange : (∀ b es ks, h ≠ .range b es ks) → tg.capture.isRun = false := by
      intro hn
      cases hp : tg.capture.isRun with
      | false => rfl
      | true =>
        obtain ⟨b, es, ks, he⟩ := hkind.1 hp
        exact absurd he (hn b es ks)
    cases h with
    | owned _ => exact plainCase (notRange fun _ _ _ h => nomatch h)
    | ref _ => exact plainCase (notRange fun _ _ _ h => nomatch h)
    | range b es ks =>
      intro hsome
      dsimp only at hsome ⊢
      rw [self, ite_eq_left rfl, ite_eq_left rfl] at hsome
      have hsome' : l1.2.2.isSome = true ∨ l2.2.2.isSome = true := by
        rcases hsome with h | h
        · left
          cases ho : l1.2.2 with
          | some _ => rfl
          | none =>
            rw [ho] at hc
            rw [← hc, nc] at h
            cases h
        · right
          cases ho : l2.2.2 with
          | some _ => rfl
          | none =>
            rw [ho] at hi
            rw [← hi, ni] at h
            cases h
      obtain ⟨z, hz, hhas, hval⟩ := r3 b es ks rfl hsome'
      rw [self, ite_eq_left rfl]
      rw [hz] at hg ⊢
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
        (guardRead_some (ts := gs) ((gc.trans gi).has hhas))
      exact ⟨y, hy, guardRead_value hw hg ha hval y hy⟩

/-! ### A selection of several paths

`State.mapAlternatives` reads each path's version where all of them are known,
and otherwise gives the leg an input of its own, guarded by the paths. Either
way its value holds the content the reference selects wherever one path is the
active one. -/

theorem mapAlternatives_eq {t : State σ} {m : ReadMap} {x ref : String} {entryVers : String → Option String}
    {target : σ.Ty} (ha : t.hasAlternatives ref = true)
    (ht : (t.tyOf (t.canon ref)).bind σ.referent = some target) :
    t.mapAlternatives m x ref entryVers =
      let ts := t.targetsOf t.nodes.length ref
      let isRange := ts.all (·.capture.isRun)
      let ty := if isRange then σ.projectionTy target else target
      let a := alternativeStep t ts x ref ty entryVers (alternativeStep t ts x ref ty entryVers (t, m) false) true
      if !isRange || ((a.2.deref x).isNone && (a.2.entryDeref x).isNone) then a
      else
        let n := a.1.lengthNode ref
        let g := n.1.guardRead ts (some n.2)
        (g.1, { a.2 with length := fun y => if y == x then g.2 else a.2.length y }) := by
  unfold State.mapAlternatives
  rw [ht, ha]
  rfl

/-- The map one leg of `State.mapAlternatives` gives. -/
def alternativeMap (m : ReadMap) (x name : String) (atEntry known : Bool) : ReadMap :=
  { m with
    inputs := if known then m.inputs else ⟨name, x, atEntry⟩ :: m.inputs
    deref := if atEntry then m.deref else fun y => if y == x then some name else m.deref y
    entryDeref := if atEntry then fun y => if y == x then some name else m.entryDeref y else m.entryDeref }

theorem alternativeMap_inputs (m : ReadMap) (x name : String) (atEntry known : Bool) :
    ∃ new, (alternativeMap m x name atEntry known).inputs = new ++ m.inputs := by
  cases known
  · exact ⟨[_], rfl⟩
  · exact ⟨[], rfl⟩

/-- The versions a leg reads. -/
abbrev legVers (t : State σ) (entryVers : String → Option String) (atEntry : Bool) : String → Option String :=
  if atEntry then entryVers else t.rootVer

/-- A leg is left out, or adds one value: a read of the paths' versions, or an
input guarded by the paths. -/
theorem alternativeStep_cases (t : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool) :
    alternativeStep t ts x ref ty entryVers acc atEntry = acc ∨
      alternativeStep t ts x ref ty entryVers acc atEntry =
          (acc.1.addNode (acc.1.unused ("observation " ++ ref))
              (.val (t.alternativeVal (t.partsKnown acc.2 x atEntry) ts (legVers t entryVers atEntry) ty)) ty,
            alternativeMap acc.2 x (acc.1.unused ("observation " ++ ref)) atEntry
              (t.alternativeReads (t.partsKnown acc.2 x atEntry) ts (legVers t entryVers atEntry) ty).isSome) ∧
        (acc.2.requested x atEntry).any List.isEmpty = false := by
  obtain ⟨s, m⟩ := acc
  cases atEntry with
  | true =>
    by_cases hc : ((m.requested x true).any List.isEmpty ||
        !ts.all (fun u => (entryVers u.root).any t.isVer)) = true
    · exact Or.inl (ite_eq_left hc)
    · refine Or.inr ⟨ite_eq_right hc, ?_⟩
      cases hq : (m.requested x true).any List.isEmpty
      · rfl
      · rw [hq, Bool.true_or] at hc
        exact absurd rfl hc
  | false =>
    by_cases hc : ((m.requested x false).any List.isEmpty ||
        !ts.all (fun u => (t.rootVer u.root).any t.isVer)) = true
    · exact Or.inl (ite_eq_left hc)
    · refine Or.inr ⟨ite_eq_right hc, ?_⟩
      cases hq : (m.requested x false).any List.isEmpty
      · rfl
      · rw [hq, Bool.true_or] at hc
        exact absurd rfl hc

theorem alternativeStep_grow (t : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool) :
    Grow acc.1 (alternativeStep t ts x ref ty entryVers acc atEntry).1 ∧
      MapGrow acc.2 (alternativeStep t ts x ref ty entryVers acc atEntry).2 x ∧
      (alternativeStep t ts x ref ty entryVers acc atEntry).1.facts = acc.1.facts ∧
      (alternativeStep t ts x ref ty entryVers acc atEntry).2.length = acc.2.length ∧
      (atEntry = true → (alternativeStep t ts x ref ty entryVers acc atEntry).2.deref = acc.2.deref) ∧
      (atEntry = false → (alternativeStep t ts x ref ty entryVers acc atEntry).2.entryDeref = acc.2.entryDeref) := by
  rcases alternativeStep_cases t ts x ref ty entryVers acc atEntry with h | ⟨h, _⟩
  · rw [h]
    exact ⟨Grow.refl _, MapGrow.refl _ _, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · rw [h]
    have hne : ∀ {y : String}, y ≠ x → ¬ (y == x) = true := fun h h' => h (beq_iff_eq.1 h')
    refine ⟨grow_addNode (nameFree_prefix acc.1 "observation " ref (by decide)) _ _,
      ⟨rfl, rfl, rfl, alternativeMap_inputs _ _ _ _ _, fun y hy => ?_, fun y hy => ?_, fun _ _ => rfl, rfl⟩,
      addNode_facts _ _ _ _, rfl, fun hb => ?_, fun hb => ?_⟩
    · cases atEntry
      · exact ite_eq_right (hne hy)
      · rfl
    · cases atEntry
      · rfl
      · exact ite_eq_right (hne hy)
    · cases hb
      rfl
    · cases hb
      rfl

/-- What the version of the selected path holds there is `W`, where the read of
that path is known. -/
def TargetRead (t s : State σ) (v : SValuation) (ts : List RefTarget) (version : String → Option String) (W : Owned) : Prop :=
  ∀ u ∈ ts, u.selected v (evalAll σ v s) = true → ∀ ver, version u.root = some ver → u.capture = .plain →
    t.projectionOf u.root = none → t.versionRead u.root u.path = true →
    readContent σ (evalAll σ v s) s.tyOf ver u.path = some (.owned W)

/-- Where the version of the selected path has the parts the clauses ask, and not
all, what it holds there is one `P` a caller shows of it. -/
def PartRead (t s : State σ) (v : SValuation) (m : ReadMap) (x : String) (atEntry : Bool) (ts : List RefTarget)
    (version : String → Option String) (ty : σ.Ty) (P : Owned → Prop) : Prop :=
  ∀ u ∈ ts, u.selected v (evalAll σ v s) = true → ∀ ver, version u.root = some ver → u.capture = .plain →
    t.projectionOf u.root = none → t.versionRead u.root u.path = false → t.partsKnown m x atEntry u = true →
    ∃ W', P W' ∧ readContent σ (evalAll σ v s) s.tyOf ver u.path = some (.owned W') ∧
      inTypeRange σ (.owned W') ty = true

theorem partsKnown_same {t : State σ} {m m' : ReadMap} {x : String} (h : MapGrow m m' x) (atEntry : Bool) :
    t.partsKnown m' x atEntry = t.partsKnown m x atEntry := by
  funext u
  unfold State.partsKnown ReadMap.requested
  rw [h.parts, h.requests]

theorem partsKnown_entry {t : State σ} {m : ReadMap} {x : String} {u : RefTarget} :
    t.partsKnown m x true u = false := by
  unfold State.partsKnown
  simp

/-- A read of versions through the one selected path is the read of its version. -/
theorem refRead_single {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {name : String} {ty : σ.Ty} {ts : List RefTarget} {g : RefTarget → String} {u : RefTarget}
    (h : ts.filter (RefTarget.selected v memo) = [u]) :
    nodeContent σ v memo tyOf
      ⟨name, .val (.refRead (ts.map fun t => ⟨t, g t, t.path, "", none⟩) { root := "" }), ty⟩ =
      readContent σ memo tyOf (g u) u.path := by
  have hs : (RefRead.selected (RefSelection.origin { root := "" } v.took) v memo ∘
      fun t : RefTarget => (⟨t, g t, t.path, "", none⟩ : RefRead)) = RefTarget.selected v memo := by
    funext t
    show ((some "" : Option String) == some "" && t.selected v memo) = _
    rw [beq_self_eq_true, Bool.true_and]
  have hf : (ts.map fun t => (⟨t, g t, t.path, "", none⟩ : RefRead)).filter
      (RefRead.selected (RefSelection.origin { root := "" } v.took) v memo) = [⟨u, g u, u.path, "", none⟩] := by
    rw [List.filter_map, hs, h]
    rfl
  unfold nodeContent
  dsimp only
  rw [hf] <;> rfl

theorem alternativeStep_value {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {f : RelFrame σ.toRelSetting} {ts : List RefTarget} {x ref : String} {ty : σ.Ty}
    {entryVers : String → Option String} {acc : State σ × ReadMap} {atEntry : Bool} {W : Owned} {P : Owned → Prop}
    (hg : Grow (alternativeStep t ts x ref ty entryVers acc atEntry).1 s)
    (hown : ∀ i ∈ (alternativeStep t ts x ref ty entryVers acc atEntry).2.inputs, v.own i.name = i.content σ f)
    (hin : acc.2.requested x atEntry = some [] ∨
      (∀ n, (⟨n, x, atEntry⟩ : ReadInput).content σ f = some (.owned W)) ∧ inTypeRange σ (.owned W) ty = true ∧
        TargetRead t s v ts (legVers t entryVers atEntry) W ∧
        PartRead t s v acc.2 x atEntry ts (legVers t entryVers atEntry) ty P)
    (ha : activeChoice v (evalAll σ v s) ts = true)
    (hnone : (if atEntry then acc.2.entryDeref x else acc.2.deref x) = none) :
    ∀ y, (if atEntry then (alternativeStep t ts x ref ty entryVers acc atEntry).2.entryDeref x
      else (alternativeStep t ts x ref ty entryVers acc atEntry).2.deref x) = some y →
      ∃ W', (W' = W ∨ P W') ∧ Holds1 s v y W' ty := by
  intro y hy
  rcases alternativeStep_cases t ts x ref ty entryVers acc atEntry with h | ⟨h, hne⟩
  · rw [h, hnone] at hy
    cases hy
  · rw [h] at hg hown hy
    have hself : (x == x) = true := beq_self_eq_true x
    have hyy : y = acc.1.unused ("observation " ++ ref) := by
      cases atEntry with
      | true =>
        have h1 : (if (x == x) = true then some (acc.1.unused ("observation " ++ ref)) else acc.2.entryDeref x) =
          some y := hy
        rw [ite_eq_left hself] at h1
        exact (Option.some.inj h1).symm
      | false =>
        have h1 : (if (x == x) = true then some (acc.1.unused ("observation " ++ ref)) else acc.2.deref x) =
          some y := hy
        rw [ite_eq_left hself] at h1
        exact (Option.some.inj h1).symm
    subst hyy
    rcases hin with h0 | ⟨hin, hr, hread, hpart⟩
    · rw [h0] at hne
      cases hne
    · have hmem := addNode_mem (unused_apart acc.1 _ []).2.1 hg
      generalize legVers t entryVers atEntry = version at hown hread hpart hmem
      generalize hkn : t.partsKnown acc.2 x atEntry = known at hown hmem
      cases hk : t.alternativeReads known ts version ty with
      | none =>
        refine ⟨W, Or.inl rfl, holds1_of_node hw hmem rfl ?_ hr⟩
        rw [hk] at hown
        rw [show t.alternativeVal known ts version ty = .guarded ts none by unfold State.alternativeVal; rw [hk]]
        show (if activeChoice v (evalAll σ v s) ts = true then v.own (acc.1.unused ("observation " ++ ref)) else none) = _
        rw [ite_eq_left ha]
        exact (hown ⟨acc.1.unused ("observation " ++ ref), x, atEntry⟩ List.mem_cons_self).trans (hin _)
      | some reads =>
        rw [show t.alternativeVal known ts version ty = .refRead reads { root := "" } by
          unfold State.alternativeVal; rw [hk]] at hmem
        unfold State.alternativeReads at hk
        split at hk
        · next hall =>
          cases hk
          obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 (beq_iff_eq.1 ha)
          have hmu : u ∈ ts.filter (RefTarget.selected v (evalAll σ v s)) := by
            rw [hu]
            exact List.mem_singleton.2 rfl
          obtain ⟨hm, hs⟩ := List.mem_filter.1 hmu
          have h1 := List.all_eq_true.1 hall u hm
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h1
          obtain ⟨⟨⟨hplain, hproj⟩, hvr⟩, hty⟩ := h1
          cases hv : version u.root with
          | none => rw [hv] at hty; cases hty
          | some ver =>
            have content : ∀ W', readContent σ (evalAll σ v s) s.tyOf ver u.path = some (.owned W') →
                inTypeRange σ (.owned W') ty = true →
                Holds1 s v (acc.1.unused ("observation " ++ ref)) W' ty := fun W' h1 h2 =>
              holds1_of_node hw hmem rfl (by
                rw [refRead_single (g := fun t => (version t.root).getD "") hu, hv]
                exact h1) h2
            cases hwhole : t.versionRead u.root u.path with
            | true => exact ⟨W, Or.inl rfl, content W (hread u hm hs ver hv hplain hproj hwhole) hr⟩
            | false =>
              rw [hwhole, Bool.false_or] at hvr
              obtain ⟨W', h1, h2, h3⟩ := hpart u hm hs ver hv hplain hproj hwhole ((congrFun hkn u).trans hvr)
              exact ⟨W', Or.inr h1, content W' h2 h3⟩
        · cases hk

theorem mapAlternatives_grow (t : State σ) (m : ReadMap) (x ref : String) (entryVers : String → Option String) :
    Grow t (t.mapAlternatives m x ref entryVers).1 ∧ MapGrow m (t.mapAlternatives m x ref entryVers).2 x := by
  cases ha : t.hasAlternatives ref with
  | false =>
    unfold State.mapAlternatives
    rw [ha]
    exact ⟨Grow.refl t, MapGrow.refl m x⟩
  | true =>
  cases ht : (t.tyOf (t.canon ref)).bind σ.referent with
  | none =>
    unfold State.mapAlternatives
    rw [ha, ht]
    exact ⟨Grow.refl t, MapGrow.refl m x⟩
  | some target =>
  rw [mapAlternatives_eq ha ht]
  dsimp only
  generalize (if (t.targetsOf t.nodes.length ref).all (·.capture.isRun) = true then σ.projectionTy target
    else target) = ty
  generalize t.targetsOf t.nodes.length ref = ts
  obtain ⟨g1, m1, _⟩ := alternativeStep_grow t ts x ref ty entryVers (t, m) false
  generalize alternativeStep t ts x ref ty entryVers (t, m) false = a1 at g1 m1 ⊢
  obtain ⟨g2, m2, _⟩ := alternativeStep_grow t ts x ref ty entryVers a1 true
  generalize alternativeStep t ts x ref ty entryVers a1 true = a at g2 m2 ⊢
  have m3 : MapGrow m a.2 x := by
    obtain ⟨n1, e1⟩ := m1.inputs
    obtain ⟨n2, e2⟩ := m2.inputs
    exact ⟨m2.name.trans m1.name, m2.requests.trans m1.requests, m2.shadowed.trans m1.shadowed,
      ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩, fun y h => (m2.deref y h).trans (m1.deref y h),
      fun y h => (m2.entryDeref y h).trans (m1.entryDeref y h), fun y h => (m2.length y h).trans (m1.length y h),
      m2.parts.trans m1.parts⟩
  split
  · exact ⟨g1.trans g2, m3⟩
  · refine ⟨(g1.trans g2).trans ((lengthNode_grow a.1 ref).trans
      (guardRead_grow _ _ _)), m3.name, m3.requests, m3.shadowed, m3.inputs, m3.deref, m3.entryDeref, fun y h => ?_, m3.parts⟩
    have hne : (y == x) = false := beq_eq_false_iff_ne.2 h
    dsimp only
    rw [hne]
    exact m3.length y h

/-- **A selection of several paths**: as `mapSelections_value`, for the map
`State.mapAlternatives` gives where one of the reference's paths is active. -/
theorem mapAlternatives_value (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {f : RelFrame σ.toRelSetting} {m : ReadMap} {x ref : String} {entryVers : String → Option String}
    {target : σ.Ty} {h : Held} {W : Bool → Owned} {P : Bool → Owned → Prop}
    (ht : (t.tyOf (t.canon ref)).bind σ.referent = some target)
    (hg : Grow (t.mapAlternatives m x ref entryVers).1 s)
    (hown : ∀ i ∈ (t.mapAlternatives m x ref entryVers).2.inputs, v.own i.name = i.content σ f)
    (hin : ∀ b, ¬((∃ base es ks, h = .range base es ks) ∧ LengthOnly m x b) →
      m.requested x b = some [] ∨
      (∀ n, (⟨n, x, b⟩ : ReadInput).content σ f = some (.owned (W b))) ∧
        ((∀ b' es ks, h ≠ .range b' es ks) → inTypeRange σ (.owned (W b)) target = true) ∧
        (t.hasAlternatives ref = true →
          TargetRead t s v (t.targetsOf t.nodes.length ref) (legVers t entryVers b) (W b) ∧
          (b = false → PartRead t s v m x false (t.targetsOf t.nodes.length ref) (legVers t entryVers false) target (P false))))
    (ha : t.hasAlternatives ref = true → activeChoice v (evalAll σ v s) (t.targetsOf t.nodes.length ref) = true)
    (hcap : contentIn (evalAll σ v s) (t.canon ref) = some h)
    (href : t.has ref = true ∨ (t.aliases.lookup ref).isSome = true)
    (hkind : t.hasAlternatives ref = true →
      ((t.targetsOf t.nodes.length ref).all (·.capture.isRun) = true ↔ ∃ b es ks, h = .range b es ks))
    (hel : ∀ b es ks, h = .range b es ks → (σ.element target).isSome = true ∧
      inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true)
    (hnone : m.deref x = none ∧ m.entryDeref x = none ∧ m.length x = none) :
    (∀ fact ∈ (t.mapAlternatives m x ref entryVers).1.facts, fact ∈ t.facts ∨ TypeFactHolds s v fact) ∧
    ∃ range : Bool, (range = true ↔ ∃ b es ks, h = .range b es ks) ∧
    LegHolds s v m x target range false (W false) (P false) ((t.mapAlternatives m x ref entryVers).2.deref x) ∧
    LegHolds s v m x target range true (W true) (P true) ((t.mapAlternatives m x ref entryVers).2.entryDeref x) ∧
    LengthHolds s v (t.mapAlternatives m x ref entryVers).2 x h := by
  cases hal : t.hasAlternatives ref with
  | false =>
    have he : t.mapAlternatives m x ref entryVers = (t, m) := by
      unfold State.mapAlternatives
      rw [hal]
      rfl
    rw [he]
    refine ⟨fun _ h => Or.inl h, match h with | .range _ _ _ => true | _ => false, ?_, ?_, ?_, ?_⟩
    · cases h <;> simp
    · intro y hy; rw [hnone.1] at hy; cases hy
    · intro y hy; rw [hnone.2.1] at hy; cases hy
    · cases h with
      | range _ _ =>
        intro hs
        rw [hnone.1, hnone.2.1] at hs
        rcases hs with h | h <;> cases h
      | _ => exact hnone.2.2
  | true =>
  have ha := ha hal
  have hkind := hkind hal
  rw [mapAlternatives_eq hal ht] at hg hown ⊢
  dsimp only at hg hown ⊢
  have hin := fun b physical => (hin b physical).imp_right fun h => (⟨h.1, h.2.1, h.2.2 hal⟩ : _ ∧ _ ∧ _)
  generalize hts : t.targetsOf t.nodes.length ref = ts at hin ha hkind hg hown ⊢
  have hone : ts.all (·.capture.isRun) = true → ∀ u ∈ ts, u.capture ≠ .plain := fun h u hu e => by
    have h1 : u.capture.isRun = true := List.all_eq_true.1 h u hu
    rw [e] at h1
    cases h1
  generalize ts.all (·.capture.isRun) = range at hkind hg hown hone ⊢
  have hrt : ∀ b, ¬(range = true ∧ LengthOnly m x b) → m.requested x b = some [] ∨ (∀ n, (⟨n, x, b⟩ : ReadInput).content σ f = some (.owned (W b))) ∧
      inTypeRange σ (.owned (W b)) (if range = true then σ.projectionTy target else target) = true ∧
        TargetRead t s v ts (legVers t entryVers b) (W b) ∧
        (b = false → PartRead t s v m x false ts (legVers t entryVers false)
          (if range = true then σ.projectionTy target else target) (P false)) := by
    intro b physical
    rcases hin b (fun c => physical ⟨hkind.2 c.1, c.2⟩) with h0 | ⟨h1, h2, h3⟩
    · exact Or.inl h0
    · refine Or.inr ⟨h1, ?_, h3.1, fun hb u hu hs ver hv hplain hproj hvr hk => ?_⟩
      rotate_left
      · rw [ite_eq_right fun hr => hone hr u hu hplain]
        exact h3.2 hb u hu hs ver hv hplain hproj hvr hk
      split
      · next hr =>
        obtain ⟨b', es, ks, he⟩ := hkind.1 hr
        exact inRange_projection hl (hel b' es ks he).1 _
      · next hr => exact h2 fun b' es ks he => hr (hkind.2 ⟨b', es, ks, he⟩)
  obtain ⟨g1, m1, f1, l1, _, e1⟩ := alternativeStep_grow t ts x ref
    (if range = true then σ.projectionTy target else target) entryVers (t, m) false
  have v1 := fun (physical : ¬(range = true ∧ LengthOnly m x false)) hg' hown' => alternativeStep_value (t := t) (acc := (t, m)) (atEntry := false) (entryVers := entryVers)
    (ref := ref) (f := f) hw hg' hown' (P := P false)
    ((hrt false physical).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 rfl⟩) ha hnone.1
  generalize alternativeStep t ts x ref (if range = true then σ.projectionTy target else target) entryVers (t, m)
    false = a1 at g1 m1 f1 l1 e1 v1 hg hown ⊢
  obtain ⟨g2, m2, f2, l2, d2, _⟩ := alternativeStep_grow t ts x ref
    (if range = true then σ.projectionTy target else target) entryVers a1 true
  have v2 := fun (physical : ¬(range = true ∧ LengthOnly m x true)) hg' hown' => alternativeStep_value (t := t) (acc := a1) (atEntry := true) (entryVers := entryVers)
    (ref := ref) (f := f) (W := W true) (P := P true) hw hg' hown' (by
      have hq : a1.2.requested x true = m.requested x true := by
        unfold ReadMap.requested
        rw [m1.requests]
      rw [hq]
      exact (hrt true physical).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1, fun u _ _ _ _ _ _ _ hk => by
        rw [partsKnown_entry] at hk
        cases hk⟩) ha (by
      show a1.2.entryDeref x = none
      rw [e1 rfl]
      exact hnone.2.1)
  generalize alternativeStep t ts x ref (if range = true then σ.projectionTy target else target) entryVers a1
    true = a at g2 m2 f2 l2 d2 v2 hg hown ⊢
  obtain ⟨n2, i2⟩ := m2.inputs
  have legs : Grow a.1 s → (∀ i ∈ a.2.inputs, v.own i.name = i.content σ f) →
      LegHolds s v m x target range false (W false) (P false) (a.2.deref x) ∧
      LegHolds s v m x target range true (W true) (P true) (a.2.entryDeref x) := by
    intro hg' hown'
    constructor
    · intro y hy
      by_cases count : range = true ∧ LengthOnly m x false
      · exact Or.inl count
      rw [d2 rfl] at hy
      exact Or.inr (v1 count (g2.trans hg')
        (fun i hi => hown' i (by rw [i2]; exact List.mem_append_right _ hi)) y hy)
    · intro y hy
      by_cases count : range = true ∧ LengthOnly m x true
      · exact Or.inl count
      exact Or.inr (v2 count hg' hown' y hy)
  have hfacts : a.1.facts = t.facts := f2.trans f1
  have hlen0 : a.2.length x = none := by rw [l2, l1]; exact hnone.2.2
  split at hg
  · next hc =>
    rw [ite_eq_left hc] at hown ⊢
    obtain ⟨u1, u2⟩ := legs hg hown
    refine ⟨fun fact hf => Or.inl (by rwa [hfacts] at hf), range, hkind, u1, u2, ?_⟩
    cases h with
    | range b es ks =>
      intro hs
      rw [hkind.2 ⟨b, es, ks, rfl⟩] at hc
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
      rcases hs with h | h
      · rw [← Option.not_isNone, hc.1] at h; cases h
      · rw [← Option.not_isNone, hc.2] at h; cases h
    | _ => exact hlen0
  · next hc =>
    rw [ite_eq_right hc] at hown ⊢
    have g3 := guardRead_grow (a.1.lengthNode ref).1 ts (some (a.1.lengthNode ref).2)
    have g4 := lengthNode_grow a.1 ref
    obtain ⟨u1, u2⟩ := legs (g4.trans (g3.trans hg)) hown
    refine ⟨fun fact hf => Or.inl ?_, range, hkind, u1, u2, ?_⟩
    · rw [guardRead_facts, lengthNode_facts, hfacts] at hf
      exact hf
    · have hrange : range = true := by
        cases range
        · exact absurd rfl hc
        · rfl
      obtain ⟨b, es, ks, rfl⟩ := hkind.1 hrange
      intro _
      have hcan : a.1.canon ref = t.canon ref := (g1.trans g2).canon href
      have hval := lengthNode_value hl hw (g3.trans hg) (by rw [hcan, hcap]) (hel b es ks rfl).2
      have hhas : (a.1.lengthNode ref).1.has (a.1.lengthNode ref).2 = true := has_of_mem (lengthNode_mem hl a.1 ref)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (guardRead_some (ts := ts) hhas)
      refine ⟨y, ?_, guardRead_value hw hg (Or.inr ha) hval y hy⟩
      dsimp only
      rw [beq_self_eq_true x, ite_eq_left rfl]
      exact hy

/-! ### A reference's paths in a state that grew -/

/-- A path of a reference is one a node of the state stores: its subscripts
and its operands are among the node's reads. -/
theorem targets_node {t : State σ} {holds : Cond → Bool} : ∀ (n : Nat) (x : String) (tg : RefTarget),
    tg ∈ t.targetsVia holds n x → ∃ k ∈ t.nodes, ∀ y ∈ tg.path.subscripts ++ tg.operands, y ∈ k.reads
  | 0, _, _, h => by simp [State.targetsVia] at h
  | n + 1, x, tg, h => by
    unfold State.targetsVia at h
    split at h
    · cases h
    · next node hnode =>
      have hm := List.mem_of_find?_eq_some hnode
      have step : ∀ (c : Cond) (y : String), tg ∈ (if (!holds c) = true then [] else
          if c.isEmpty = true then t.targetsVia holds n y
          else (t.targetsVia holds n y).map fun u => { u with cond := c ++ u.cond }) →
          ∃ k ∈ t.nodes, ∀ y ∈ tg.path.subscripts ++ tg.operands, y ∈ k.reads := by
        intro c y hy
        split at hy
        · cases hy
        · split at hy
          · exact targets_node n y tg hy
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
            exact targets_node n y u hu
      have stored : ∀ ts : List RefTarget, tg ∈ ts →
          ∀ y ∈ tg.path.subscripts ++ tg.operands,
            y ∈ ts.flatMap fun u => u.ver :: (u.path.subscripts ++ u.operands) := by
        intro ts ht y hy
        exact List.mem_flatMap.2 ⟨tg, ht, List.mem_cons_of_mem _ hy⟩
      obtain ⟨nm, kind, ty⟩ := node
      unfold State.targetInputs at h
      dsimp only at h
      split at h
      · next ts => exact ⟨_, hm, stored ts h⟩
      · next ts => exact ⟨_, hm, stored ts h⟩
      · exact step _ _ h
      · exact step _ _ h
      · exact step _ _ h
      · obtain ⟨⟨y, i⟩, _, hy⟩ := List.mem_flatMap.1 h
        exact step _ _ hy
      · cases h

theorem flatMap_same {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_same l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The paths of a node depend on it and older nodes alone, so a later state
gives it the paths the first state gives, whatever fuel each search has above
the node's place. -/
theorem targets_same {t s : State σ} {holds : Cond → Bool}
    (hnode : ∀ y, t.has y = true → s.node? y = t.node? y)
    (hcanon : ∀ y, t.has y = true → t.canon y = y ∧ s.canon y = y)
    (hdis : noRepeat (t.nodes.map (·.name)) = true) (hold : readsOlder t.nodes = true) :
    ∀ (d : Nat) (pre : List (SNode σ)) (node : SNode σ) (older : List (SNode σ)),
      t.nodes = pre ++ node :: older → older.length < d → ∀ n n', older.length < n → older.length < n' →
        t.targetsVia holds n node.name = s.targetsVia holds n' node.name
  | 0, _, _, _, _, hd, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | d + 1, pre, node, older, hns, hd, n, n', hn, hn' => by
    have hm : node ∈ t.nodes := by rw [hns]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    have hh := has_of_mem hm
    obtain ⟨c1, c2⟩ := hcanon node.name hh
    have hsuf : ∀ (a b : List (SNode σ)), readsOlder (a ++ b) = true → readsOlder b = true := by
      intro a
      induction a with
      | nil => exact fun _ h => h
      | cons x a ih => exact fun b h => ih b (readsOlder_cons h).2
    have hreads : ∀ y ∈ node.reads, ∃ m ∈ older, m.name = y := by
      rw [hns] at hold
      exact (readsOlder_cons (hsuf pre _ hold)).1
    have reach : ∀ y ∈ node.reads, t.targetsVia holds n y = s.targetsVia holds n' y := by
      intro y hy
      obtain ⟨m, hmo, rfl⟩ := hreads y hy
      obtain ⟨p2, o2, ho⟩ := List.append_of_mem hmo
      have hlen : o2.length < older.length := by
        rw [ho, List.length_append, List.length_cons]
        omega
      exact targets_same hnode hcanon hdis hold d (pre ++ node :: p2) m o2
        (by simp [hns, ho]) (by omega) n n' (by omega) (by omega)
    unfold State.targetsVia
    rw [c1, c2, hnode _ hh, node?_of_mem hdis hm]
    dsimp only
    have follow : ∀ (c : Cond) (y : String), y ∈ node.reads →
        (if (!holds c) = true then [] else if c.isEmpty = true then t.targetsVia holds n y
          else (t.targetsVia holds n y).map fun u => { u with cond := c ++ u.cond }) =
        (if (!holds c) = true then [] else if c.isEmpty = true then s.targetsVia holds n' y
          else (s.targetsVia holds n' y).map fun u => { u with cond := c ++ u.cond }) := by
      intro c y hy
      rw [reach y hy]
    obtain ⟨nm, kind, ty⟩ := node
    unfold State.targetInputs
    dsimp only
    split
    · rfl
    · rfl
    · exact follow _ _ List.mem_cons_self
    · exact follow _ _ List.mem_cons_self
    · exact follow _ _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · apply flatMap_same
      rintro ⟨y, i⟩ hy
      exact follow _ _ (mem_of_mem_zipIdx hy)
    · rfl

/-- A reference of a state has the same paths in a state that grew from it. -/
theorem targets_grow {t s : State σ} (hw : t.WellFormed = true)
    (hnode : ∀ y, t.has y = true → s.node? y = t.node? y) (hself : ∀ y, t.has y = true → s.canon y = y)
    (hlen : t.nodes.length ≤ s.nodes.length) {x : String} (hx : t.has (t.canon x) = true)
    (hc : s.canon x = t.canon x) :
    s.targetsOf s.nodes.length x = t.targetsOf t.nodes.length x := by
  obtain ⟨node, hm, hname⟩ := node_of_has hx
  obtain ⟨pre, older, hns⟩ := List.append_of_mem hm
  have hcan : ∀ y, t.has y = true → t.canon y = y ∧ s.canon y = y := by
    intro y hy
    refine ⟨?_, hself y hy⟩
    obtain ⟨n, hn, rfl⟩ := node_of_has hy
    exact wf_canon hw n hn
  have hl : older.length < t.nodes.length := by rw [hns]; simp; omega
  have h := targets_same (holds := fun _ => true) hnode hcan (wf_parts hw).1 (wf_parts hw).2.1 (older.length + 1)
    pre node older hns (Nat.lt_succ_self _) t.nodes.length s.nodes.length hl (by omega)
  have via : ∀ (u : State σ) (n : Nat) (y : String), u.canon (u.canon y) = u.canon y →
      u.targetsVia (fun _ => true) n (u.canon y) = u.targetsVia (fun _ => true) n y := by
    intro u n y hu
    cases n with
    | zero => rfl
    | succ n =>
      unfold State.targetsVia
      rw [hu]
  unfold State.targetsOf
  rw [← via t _ x (hcan _ hx).1, ← via s _ x (by rw [hc]; exact (hcan _ hx).2), hc, ← hname, h]

/-! ### The place a reference names, in a later state's contents -/

theorem selectedPlace_congr {S : Store} {idx idx' : String → Option Int} {ty : σ.Ty} {h : Held} {path : SPath}
    (hi : ∀ x ∈ path.subscripts, idx x = idx' x) :
    selectedPlace σ S idx ty h path = selectedPlace σ S idx' ty h path := by
  unfold selectedPlace
  cases h with
  | owned _ => rfl
  | ref p =>
    dsimp only
    split
    · rfl
    · have : ∀ w : Owned, walkPath σ idx w ty path = walkPath σ idx' w ty path :=
        fun w => walkPath_congr w ty path hi
      simp only [this]
  | range b es =>
    cases path with
    | nil => rfl
    | cons st rest =>
      cases st with
      | field _ => rfl
      | payload _ _ => rfl
      | index x =>
        have hx : idx x = idx' x := hi x List.mem_cons_self
        have hr : ∀ (w : Owned) (el : σ.Ty), walkPath σ idx w el rest = walkPath σ idx' w el rest :=
          fun w el => walkPath_congr w el rest fun y hy => hi y (List.mem_cons_of_mem _ hy)
        dsimp only
        simp only [hx, hr]

theorem leadsTo_covers {c : Capture} {q0 b : Place} (h : c.leadsTo q0 b = true) : q0.covers b = true := by
  unfold Capture.leadsTo at h
  split at h <;> first
    | exact h
    | (have he : q0 = b := by simpa using h
       subst he
       have h1 := covers_append q0 []
       rw [List.append_nil] at h1
       exact h1)

theorem option_any_mono {α : Type} {f g : α → Bool} (h : ∀ x, f x = true → g x = true) :
    ∀ {o : Option α}, o.any f = true → o.any g = true
  | none, ho => ho
  | some x, ho => h x ho

theorem knownAt_of {idx : String → Option Int} {memo' : List (String × Option Held)} {S : Store} {p b : Place} {baseTy : σ.Ty}
    {parent : Held} {path : SPath} (hmemo : ∀ y ∈ path.subscripts, idx y = contentIndex memo' y)
    (h : (if path.isEmpty then some p else selectedPlace σ S idx baseTy parent path).any (·.covers b) =
      true) : ∃ q0, KnownAt σ memo' S p baseTy parent path q0 ∧ q0.covers b = true := by
  by_cases he : path = []
  · subst he
    exact ⟨p, Or.inl ⟨rfl, rfl⟩, h⟩
  · have he' : ¬ path.isEmpty = true := fun h => he (List.isEmpty_iff.1 h)
    rw [ite_eq_right he'] at h
    cases hs : selectedPlace σ S idx baseTy parent path with
    | none => rw [hs] at h; cases h
    | some q0 =>
      rw [hs] at h
      exact ⟨q0, Or.inr ⟨he, (selectedPlace_congr hmemo).symm.trans hs⟩, h⟩

/-- `RunAt` from the check `targetAt` makes of a run. -/
theorem runAt_of {memo : List (String × Option Held)} {idx : String → Option Int} {S : Store} {proj : Option String}
    {p b : Place} {parent : Held} {baseTy target : σ.Ty} {tg : RefTarget} {es : List Place} {r0 : String}
    (hmemo : ∀ y ∈ tg.path.subscripts, idx y = contentIndex memo y) (hpar : parentIn memo proj p = some parent)
    (h : (decide es.Nodup && (σ.element target).isSome &&
      (if tg.path.isEmpty then some p else selectedPlace σ S idx baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
      ((tg.path.isEmpty && proj.isSome) || (ownedAt S b).isSome) &&
      es.all fun q => b.covers q &&
        ((⟨tg.root, r0, proj, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome) = true) :
    RunAt memo S proj p baseTy target tg b es := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hheld : tg.path ≠ [] ∨ proj = none → ∃ u, ownedAt S b = some u := by
    intro hn
    rcases Bool.or_eq_true_iff.1 h5 with h | h
    · obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
      rcases hn with hn | hn
      · exact absurd (List.isEmpty_iff.1 h) hn
      · rw [hn] at h'
        cases h'
    · exact Option.isSome_iff_exists.1 h
  exact ⟨h2, h3, parent, hpar, knownAt_of hmemo (option_any_mono (fun _ => leadsTo_covers) h4), hheld,
    fun q hq => ⟨(h6 q hq).1, fun r => (h6 q hq).2⟩⟩

/-- `targetAt` in the terms `SourceAt` uses, in the contents of any state that
agrees on what the path reads. -/
theorem sourceAt_of_targetAt {t : State σ} {v v' : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {S : Store} {tg : RefTarget} {h : Held} {target : σ.Ty}
    (ha : targetAt σ t v S tg h target = true)
    (hmemo : ∀ y ∈ tg.path.subscripts, contentIndex (evalAll σ v t) y = contentIndex memo y)
    (htaken : ∀ y ∈ tg.capture.operands, contentIn (evalAll σ v t) y = contentIn memo y ∧ t.tyOf y = tyOf y)
    (hproj : ∀ c, t.projectionOf tg.root = some c → contentIn (evalAll σ v t) c = contentIn memo c)
    (hplace : v'.place = v.place) :
    ∃ p ver baseTy, v'.place tg.root = some p ∧ t.rootVer tg.root = some ver ∧ t.isVer ver = true ∧
      t.tyOf ver = some baseTy ∧ SourceAt memo tyOf S (t.projectionOf tg.root) p baseTy target tg h := by
  unfold targetAt at ha
  cases hp : v.place tg.root with
  | none => simp [hp] at ha
  | some p =>
  cases hr : t.rootVer tg.root with
  | none => simp [hp, hr] at ha
  | some ver =>
  cases hv : t.isVer ver with
  | false => simp [hp, hr, hv] at ha
  | true =>
  cases hty : t.tyOf ver with
  | none => simp [hp, hr, hv, hty] at ha
  | some baseTy =>
  have hsrc : t.rangeSource tg.root "" = ⟨tg.root, t.canon "", t.projectionOf tg.root, []⟩ := rfl
  rw [hsrc] at ha
  generalize hq : t.projectionOf tg.root = proj at ha hproj ⊢
  cases hb : parentIn (evalAll σ v t) proj p with
  | none => simp [hp, hr, hv, hty, hb] at ha
  | some parent =>
  have hpar : parentIn memo proj p = some parent := by
    cases proj with
    | none => exact hb
    | some c => exact (hproj c rfl).symm.trans hb
  refine ⟨p, ver, baseTy, by rw [hplace, hp], rfl, hv, hty, ?_⟩
  cases h with
  | owned _ => simp [hp, hr, hv, hty, hb] at ha
  | ref q =>
    by_cases hpl : tg.capture = .plain
    · have ha' : ((pathTy σ baseTy tg.path).any (σ.sameTy target) &&
          selectedPlace σ S (contentIndex (evalAll σ v t)) baseTy parent tg.path == some q) = true := by
        simpa [hp, hr, hv, hty, hb, hpl] using ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ha'
      obtain ⟨h2, h3⟩ := ha'
      refine Or.inl ⟨hpl, ?_, parent, hpar, (selectedPlace_congr hmemo).symm.trans h3⟩
      cases hpt : pathTy σ baseTy tg.path with
      | none => rw [hpt] at h2; cases h2
      | some ty' => rw [hpt] at h2; exact ⟨ty', rfl, h2⟩
    cases hsv : tg.capture.isSaved with
    | true =>
      cases hn : tg.entriesLength with
      | true =>
        simp [hp, hr, hv, hty, hb, hpl, hsv, hn, selectedPlace_congr hmemo] at ha
        exact Or.inr (Or.inr (Or.inl ⟨hn, hpl, ha.1.1, ha.1.2, parent, hpar, by simpa only [List.isEmpty_iff] using ha.2⟩))
      | false =>
      have ha' : (!tg.capture.isRun &&
          (if tg.path.isEmpty then some p
            else selectedPlace σ S (contentIndex (evalAll σ v t)) baseTy parent tg.path).any (·.covers q) &&
          ((⟨tg.root, t.canon "", proj, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome) = true := by
        simpa [hp, hr, hv, hty, hb, hpl, hsv, hn] using ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha'
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha'
      exact Or.inr (Or.inl ⟨hsv, h1, hn, parent, hpar, knownAt_of hmemo h2, fun r => h3⟩)
    | false =>
      cases hc : tg.capture with
      | plain => exact absurd hc hpl
      | saved _ => rw [hc] at hsv; cases hsv
      | element par below =>
        cases hrt : (t.tyOf par).bind σ.referent with
        | none => simp [hp, hr, hv, hty, hb, hc, hrt, Capture.isSaved] at ha
        | some srcTy =>
        cases hrun : contentIn (evalAll σ v t) par with
        | none => simp [hp, hr, hv, hty, hb, hc, hrun, hrt, Capture.isSaved] at ha
        | some g =>
        cases hn : tg.entriesLength with
        | true =>
          simp [hp, hr, hv, hty, hb, hc, hrun, hrt, hn, Capture.isSaved, selectedPlace_congr hmemo] at ha
          exact Or.inr (Or.inr (Or.inl ⟨hn, hpl, by rw [hc]; rfl, ha.1.2, parent, hpar, by simpa only [List.isEmpty_iff] using ha.2⟩))
        | false =>
        have ha' : ((pathTy σ srcTy below).any (σ.sameTy target) &&
            selectedPlace σ S (contentIndex (evalAll σ v t)) srcTy g below == some q &&
            (match (generalizing := false) g with
              | .range b es _ => (decide es.Nodup && (σ.element srcTy).isSome &&
                  (if tg.path.isEmpty then some p
                    else selectedPlace σ S (contentIndex (evalAll σ v t)) baseTy parent tg.path).any
                      ((Capture.element par below).leadsTo · b) &&
                  ((tg.path.isEmpty && proj.isSome) || (ownedAt S b).isSome) &&
                  es.all fun q => b.covers q &&
                    ((⟨tg.root, t.canon "", proj, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome) && b != q
              | .ref q' _ => (if tg.path.isEmpty then some p
                    else selectedPlace σ S (contentIndex (evalAll σ v t)) baseTy parent tg.path).any (·.covers q') &&
                  ((⟨tg.root, t.canon "", proj, []⟩ : RangeSource).versionPath (some p) (some parent) q').isSome
              | _ => false)) = true := by
          cases g <;> simp [hp, hr, hv, hty, hb, hc, hrun, hrt, hn, Capture.isSaved] at ha ⊢ <;> exact ha
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at ha'
        obtain ⟨⟨h1, h2⟩, h3⟩ := ha'
        have hdisj : (∃ b es ks, g = .range b es ks ∧ RunAt memo S proj p baseTy srcTy tg b es ∧ b ≠ q) ∨
            ∃ q' ks, g = .ref q' ks ∧ PlaceBelow memo S proj p baseTy tg q' := by
          cases g with
          | owned _ => cases h3
          | ref q' ks =>
            obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
            exact Or.inr ⟨q', ks, rfl, parent, hpar, knownAt_of hmemo h4, fun r => h5⟩
          | range b es ks =>
            obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
            rw [← hc] at h4
            exact Or.inl ⟨b, es, ks, rfl, runAt_of hmemo hpar h4, bne_iff_ne.1 h5⟩
        rw [hc] at htaken
        have hself := htaken par (List.mem_append_right _ List.mem_cons_self)
        have hbelow : ∀ y ∈ SPath.subscripts below,
            contentIndex (evalAll σ v t) y = contentIndex memo y := fun y hy => by
          unfold contentIndex contentValue
          rw [(htaken y (List.mem_append_left _ hy)).1]
        refine Or.inr (Or.inr (Or.inr ⟨par, below, g, srcTy, hc, hn, hself.1.symm.trans hrun, ?_, ?_,
          (selectedPlace_congr hbelow).symm.trans h2, hdisj⟩))
        · rw [← hself.2]
          exact hrt
        · cases hpt : pathTy σ srcTy below with
          | none => rw [hpt] at h1; cases h1
          | some ty' => rw [hpt] at h1; exact ⟨ty', rfl, h1⟩
      | _ => simp [hp, hr, hv, hty, hb, hc, Capture.isSaved] at ha
  | range b es =>
    have ha' : (tg.capture.isRun && (decide es.Nodup && (σ.element target).isSome &&
        (if tg.path.isEmpty then some p
          else selectedPlace σ S (contentIndex (evalAll σ v t)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
        ((tg.path.isEmpty && proj.isSome) || (ownedAt S b).isSome) &&
        es.all fun q => b.covers q &&
          ((⟨tg.root, t.canon "", proj, []⟩ : RangeSource).versionPath (some p) (some parent) q).isSome)) = true := by
      simpa [hp, hr, hv, hty, hb] using ha
    rw [Bool.and_eq_true] at ha'
    exact ⟨ha'.1, runAt_of hmemo hpar ha'.2⟩

/-! ### The inputs a selection adds

Each input a map names is a node of its own, made under a name no node has,
so a batch over the inputs gives each its own content. -/

/-- The inputs `is` of a map over `t`: no two have one name, and each names a
node of `t` that `t0`, the state the reads began from, does not have. -/
structure InputsOf (t0 t : State σ) (is : List ReadInput) : Prop where
  distinct : (is.map (·.name)).Nodup
  new : ∀ i ∈ is, t.has i.name = true ∧ t0.has i.name = false

theorem InputsOf.nil (t0 t : State σ) : InputsOf t0 t [] := ⟨List.nodup_nil, fun _ h => nomatch h⟩

theorem InputsOf.grow {t0 t t' : State σ} {is : List ReadInput} (h : InputsOf t0 t is) (hg : Grow t t') :
    InputsOf t0 t' is :=
  ⟨h.distinct, fun i hi => ⟨hg.has (h.new i hi).1, (h.new i hi).2⟩⟩

theorem InputsOf.add {t0 t : State σ} {is : List ReadInput} (h : InputsOf t0 t is) (h0 : Grow t0 t)
    (base x : String) (b : Bool) (k : NodeKind) (ty : σ.Ty) :
    InputsOf t0 (t.addNode (t.unused base) k ty) (⟨t.unused base, x, b⟩ :: is) := by
  have hf : t.has (t.unused base) = false := (unused_apart t base []).2.1
  refine ⟨?_, ?_⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.distinct⟩
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
    have he' : i.name = t.unused base := he
    have hh := (h.new i hi).1
    rw [he', hf] at hh
    cases hh
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨has_of_node? (addNode_node?_self t (t.unused base) k ty hf), ?_⟩
      show t0.has (t.unused base) = false
      cases hq : t0.has (t.unused base) with
      | false => rfl
      | true =>
        have hh := h0.has hq
        rw [hf] at hh
        cases hh
    · refine ⟨has_of_sub (st := t) (fun n hn => ?_) (h.new i hi).1, (h.new i hi).2⟩
      rw [addNode_nodes t _ k ty hf]
      exact List.mem_cons_of_mem _ hn

theorem mapLeg_inputs {t0 t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget} {target : σ.Ty}
    {atEntry activation : Bool} {ver name : String} (hk : NameFree t (legKey t activation name ver tg.path))
    (h0 : Grow t0 t) (h : InputsOf t0 t m.inputs) :
    InputsOf t0 (t.mapLeg m x ref tg target atEntry activation ver name).1
      (t.mapLeg m x ref tg target atEntry activation ver name).2.1.inputs := by
  have hg := (mapLeg_grow (m := m) (x := x) (ref := ref) (target := target) (atEntry := atEntry) hk).1
  revert hg
  unfold State.mapLeg
  dsimp only
  split
  · exact fun _ => h
  · split
    · exact fun _ => h
    · split
      · exact fun _ => h.add h0 _ _ _ _ _
      · split
        · exact fun hg => h.grow hg
        · split
          · exact fun hg => h.grow hg
          · split
            · exact fun hg => h.grow hg
            · split
              · exact fun hg => h.grow hg
              · exact fun hg => h.grow hg

theorem mapSelections_inputs {t0 t : State σ} {m : ReadMap} {x ref : String} {tg : RefTarget}
    {entry : Option (String × String)} {name : String} {activation : Bool}
    (hk : ∀ t' ver, Grow t t' → t.rootVer tg.root = some ver → NameFree t' (legKey t' activation name ver tg.path))
    (hke : ∀ t', Grow t t' → ∀ e, entry = some e → NameFree t' (legKey t' activation e.2 e.1 tg.path))
    (h0 : Grow t0 t) (h : InputsOf t0 t m.inputs) :
    InputsOf t0 (t.mapSelections m x ref tg entry name activation).1
      (t.mapSelections m x ref tg entry name activation).2.inputs := by
  cases hr : t.rootVer tg.root with
  | none =>
    unfold State.mapSelections
    rw [hr]
    exact h
  | some ver =>
  cases ht : (t.tyOf (t.canon ref)).bind σ.referent with
  | none =>
    unfold State.mapSelections
    rw [hr, ht]
    exact h
  | some target =>
  rw [mapSelections_eq hr ht]
  have h1 := mapLeg_inputs (x := x) (ref := ref) (target := target) (atEntry := false)
    (hk t ver (Grow.refl t) hr) h0 h
  obtain ⟨g1, _⟩ := mapLeg_grow (m := m) (x := x) (ref := ref) (target := target) (atEntry := false)
    (hk t ver (Grow.refl t) hr)
  dsimp only
  generalize t.mapLeg m x ref tg target false activation ver name = l1 at g1 h1 ⊢
  have h2 : ∀ l2, l2 = (match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2) →
      InputsOf t0 l2.1 l2.2.1.inputs := by
    rintro l2 rfl
    cases entry with
    | none => exact h1
    | some e => exact mapLeg_inputs (hke l1.1 g1 e rfl) (h0.trans g1) h1
  generalize hl2 : (match entry with
        | none => (l1.1, l1.2.1, none)
        | some e => l1.1.mapLeg l1.2.1 x ref tg target true activation e.1 e.2) = l2
  have h2 := h2 l2 hl2.symm
  have g3 : ∀ l3 : State σ × Option String, l3 =
      (if (!tg.capture.isRun || (l1.2.2.isNone && l2.2.2.isNone)) = true then (l2.1, none)
        else lengthRead l2.1 ref) → Grow l2.1 l3.1 := by
    rintro l3 rfl
    split
    · exact Grow.refl _
    · exact lengthRead_grow l2.1 ref
  exact (h2.grow (g3 _ rfl)).grow (((guardRead_grow _ _ _).trans (guardRead_grow _ _ _)).trans
    (guardRead_grow _ _ _))

theorem alternativeStep_inputs {t0 : State σ} (t : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool)
    (h0 : Grow t0 acc.1) (h : InputsOf t0 acc.1 acc.2.inputs) :
    InputsOf t0 (alternativeStep t ts x ref ty entryVers acc atEntry).1
      (alternativeStep t ts x ref ty entryVers acc atEntry).2.inputs := by
  rcases alternativeStep_cases t ts x ref ty entryVers acc atEntry with e | ⟨e, _⟩
  · rw [e]
    exact h
  · rw [e]
    cases (t.alternativeReads (t.partsKnown acc.2 x atEntry) ts (legVers t entryVers atEntry) ty).isSome with
    | false => exact h.add h0 _ _ _ _ _
    | true => exact h.grow (grow_addNode (nameFree_prefix acc.1 "observation " ref (by decide)) _ _)

theorem mapAlternatives_inputs {t0 : State σ} (t : State σ) (m : ReadMap) (x ref : String)
    (entryVers : String → Option String) (h0 : Grow t0 t) (h : InputsOf t0 t m.inputs) :
    InputsOf t0 (t.mapAlternatives m x ref entryVers).1 (t.mapAlternatives m x ref entryVers).2.inputs := by
  cases ha : t.hasAlternatives ref with
  | false =>
    unfold State.mapAlternatives
    rw [ha]
    exact h
  | true =>
  cases ht : (t.tyOf (t.canon ref)).bind σ.referent with
  | none =>
    unfold State.mapAlternatives
    rw [ha, ht]
    exact h
  | some target =>
  rw [mapAlternatives_eq ha ht]
  dsimp only
  generalize (if (t.targetsOf t.nodes.length ref).all (·.capture.isRun) = true then σ.projectionTy target
    else target) = ty
  generalize t.targetsOf t.nodes.length ref = ts
  obtain ⟨g1, _⟩ := alternativeStep_grow t ts x ref ty entryVers (t, m) false
  have h1 := alternativeStep_inputs t ts x ref ty entryVers (t, m) false h0 h
  generalize alternativeStep t ts x ref ty entryVers (t, m) false = a1 at g1 h1 ⊢
  have h2 := alternativeStep_inputs t ts x ref ty entryVers a1 true (h0.trans g1) h1
  generalize alternativeStep t ts x ref ty entryVers a1 true = a at h2 ⊢
  split
  · exact h2
  · exact (h2.grow (lengthNode_grow a.1 ref)).grow
      (guardRead_grow _ _ _)

theorem lookup_inputs (g : ReadInput → Option Held) : ∀ (is : List ReadInput), (is.map (·.name)).Nodup →
    ∀ i ∈ is, (is.map fun i => (i.name, g i)).lookup i.name = some (g i)
  | [], _, _, h => nomatch h
  | j :: is, hd, i, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [beq_self_eq_true]
    · have hne : (i.name == j.name) = false :=
        beq_eq_false_iff_ne.2 fun he => hd.1 (List.mem_map.2 ⟨i, h, he⟩)
      rw [hne]
      exact lookup_inputs g is hd.2 i h

/-- The batch of a map gives each of its inputs that input's content. -/
theorem batch_lookup {t0 t : State σ} {m : ReadMap} (h : InputsOf t0 t m.inputs) (f : RelFrame σ.toRelSetting)
    {i : ReadInput} (hi : i ∈ m.inputs) : (m.batch σ f).lookup i.name = some (i.content σ f) :=
  lookup_inputs (fun i => i.content σ f) m.inputs h.distinct i hi

/-- The batch of a map gives no node of the state the reads began from. -/
theorem batch_lookup_none {t0 t : State σ} {m : ReadMap} (h : InputsOf t0 t m.inputs)
    (f : RelFrame σ.toRelSetting) {y : String} (hy : t0.has y = true) : (m.batch σ f).lookup y = none :=
  batch_fresh f (fun i hi => (h.new i hi).2) hy

/-! ### The reads a clause requests

Pieces 4b and 9b take a clause's reads from one map. The lemmas below say what
a referent read finds there, for a frame of either: the reads one leg is asked
for, what the frame holds for them, and that the value the map gives agrees
with it. -/

theorem named_of_readsVal {st : State σ} {y : String} (h : st.readsVal y = true) :
    st.has y = true ∨ (st.aliases.lookup y).isSome = true := by
  have h1 := has_of_isVal (show st.isVal (st.canon y) = true from h)
  unfold State.canon at h1
  cases hl : st.aliases.lookup y with
  | none =>
    rw [hl] at h1
    exact Or.inl h1
  | some z => exact Or.inr rfl

/-- The requested reads of one referent in one store. -/
def reqs (R : List ReadUse) (p : String) (a : Bool) : List ReadUse :=
  R.filter fun u => u.root == p && u.selection == some a

theorem requested_eq {m : ReadMap} {R : List ReadUse} (h : m.requests = some R) (p : String) (a : Bool) :
    m.requested p a = some (reqs R p a) := by
  unfold ReadMap.requested
  rw [h]
  rfl

theorem mem_reqs {R : List ReadUse} {p : String} {a : Bool} {u : ReadUse} :
    u ∈ reqs R p a ↔ u ∈ R ∧ u.root = p ∧ u.selection = some a := by
  unfold reqs
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

/-- What `ReadUse.available` says of the read of a referent. -/
theorem available_selection {f : RelFrame σ.toRelSetting} {u : ReadUse} {a : Bool} (hs : u.selection = some a)
    (h : u.available σ f) :
    ∃ e ty w, f.lookup u.root = some e ∧ σ.refValid f.history e.root = true ∧
      σ.referent e.ty = some ty ∧ captureContents (if a then f.entry else f.now) e.held = some w ∧
      (match e.held with
       | .ref _ _ => typedHeld σ (.owned w) ty = true
       | .range b es _ => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
          (∀ p ∈ es, ((if a then f.entry else f.now).get? p).isSome =
            (ownedAt (if a then f.entry else f.now) p).isSome) ∧ (σ.element ty).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False) ∧
      underBinders σ.toRelSetting (fun env =>
        (observePath σ (fun _ => none) (u.term.observation fun t =>
          ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing) [] ty (some w)
          (match e.held with | .range .. => true | _ => false)).all
            (fun p => p.support || p.typed) = true) f u.scope := by
  unfold ReadUse.available at h
  rw [hs] at h
  obtain ⟨e, ty, w, he, hv, hty, hw, hsh, hub⟩ := h
  refine ⟨e, ty, w, he, hv, hty, hw, ?_, hub⟩
  cases hh : e.held with
  | range b es ks =>
    simp only [hh] at hsh ⊢
    exact ⟨hsh.1, hsh.2.1, hsh.2.2.1.owned, hsh.2.2.1.element, hsh.2.2.2⟩
  | ref p ks => simpa only [hh] using hsh
  | _ => simp only [hh] at hsh

/-- The capture a range formal's root is read through has a reference type to
the root's own type. -/
theorem formal_base (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {memo : List (String × Option Held)} {entry now : Store} {root ver c : String} {p : Place} {baseTy : σ.Ty}
    (ha : RootAgreement st memo entry now root ver p) (hc : st.projectionOf root = some c)
    (hty : st.tyOf ver = some baseTy) :
    st.has c = true ∧ (st.tyOf c).bind σ.referent = some baseTy := by
  obtain ⟨d, hd, _, rfl⟩ := projection_formal hc
  have hk := known_of_formal hd
  refine ⟨has_of_isVal (wf_known hw _ hk).2, ?_⟩
  have h1 : (((st.tyOf d.capture).bind σ.referent).any fun ty =>
      (st.tyOf (entryVerName root)).any (σ.sameTy ty)) = true := by
    have hb := hw
    unfold State.WellFormed at hb
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    have h := hb.2.2.2.2 _ hk
    first
      | exact h.2
      | exact (Bool.and_eq_true_iff.1 h).2
  unfold RootAgreement at ha
  rw [hd] at ha
  dsimp only at ha
  unfold formalAgreement at ha
  dsimp only at ha
  split at ha
  · next hh ty cur _ he hcur =>
    simp only [Bool.and_eq_true] at ha
    have hsame := ha.1.1.1.1.1.1.2
    have hct : ty = cur := hl.same_ty _ _ hsame
    rw [hty] at hcur
    cases hcur
    subst hct
    cases hr : (st.tyOf d.capture).bind σ.referent with
    | none => rw [hr] at h1; cases h1
    | some ty2 =>
      rw [hr, he] at h1
      have h2 : σ.sameTy ty2 ty = true := h1
      rw [hl.same_ty _ _ h2]
  · cases ha

theorem kind_of_source {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {T : Store}
    {proj : Option String} {p : Place} {baseTy target : σ.Ty} {tg : RefTarget} {h : Held}
    (hs : SourceAt memo tyOf T proj p baseTy target tg h) :
    tg.capture.isRun = true ↔ ∃ b es ks, h = .range b es ks := by
  cases h with
  | owned _ => cases hs
  | ref q =>
    refine ⟨fun hc => ?_, ?_⟩
    · rw [hs.ref_kind] at hc
      cases hc
    · rintro ⟨_, _, _, he⟩
      cases he
  | range b es ks => exact ⟨fun _ => ⟨b, es, ks, rfl⟩, fun _ => hs.1⟩

/-- The contents a leg of a capture reads. -/
def readW (S : Bool → Store) (h : Held) (a : Bool) : Owned :=
  (captureContents (S a) h).getD (.int 8 false 0)

theorem single_eq {st : State σ} {r : String} {tg : RefTarget} (h : st.singleTarget r = some tg) :
    st.targetsOf st.nodes.length r = [tg] := by
  unfold State.singleTarget at h
  split at h
  · next t he =>
    cases h
    exact he
  · cases h

/-- The paths of a reference the reads treat as alternatives are all of one
kind. -/
theorem alternatives_same {st : State σ} {r : String} (h : st.hasAlternatives r = true) :
    ∀ x ∈ st.targetsOf st.nodes.length r, ∀ y ∈ st.targetsOf st.nodes.length r,
      x.capture.isRun = y.capture.isRun := by
  unfold State.hasAlternatives at h
  split at h
  · next t u ts he =>
    rw [he]
    have hall : ∀ x ∈ t :: u :: ts, x.capture.isRun = t.capture.isRun := by
      intro x hx
      have h1 := List.all_eq_true.1 h x hx
      rw [Bool.and_eq_true] at h1
      exact beq_iff_eq.1 h1.2
    intro x hx y hy
    rw [hall x hx, hall y hy]
  · cases h

/-- What the map gives a reference whose capture is `h`: each leg's value
holds what the capture selects in that leg's store, and the length is the
capture's. `P` is what a caller shows of each leg's value read from a formal's
own whole selection (`LegHolds`). -/
def Mapped (s : State σ) (w : SValuation) (S : Bool → Store) (m : ReadMap) (p : String) (h : Held)
    (target : σ.Ty) (P : Bool → Owned → Prop) : Prop :=
  ∃ range : Bool, (range = true ↔ ∃ b es ks, h = .range b es ks) ∧
    LegHolds s w m p target range false (readW S h false) (P false) (m.deref p) ∧
    LegHolds s w m p target range true (readW S h true) (P true) (m.entryDeref p) ∧
    LengthHolds s w m p h

/-- The two names of a plain reference in the return map denote the
actual windows when both captures succeeded. This statement is about
the mapped values, including private observations, not the root version. -/
theorem Mapped.plain_windows {s : State σ} {w : SValuation} {S : Bool → Store}
    {m : ReadMap} {p before after : String} {z : Place} {ks : List Place}
    {ty : σ.Ty} {a b : Owned}
    (mapped : Mapped s w S m p (.ref z ks) ty (fun _ _ => False))
    (entry : m.entryDeref p = some before) (current : m.deref p = some after)
    (old : captureContents (S true) (.ref z ks) = some a)
    (now : captureContents (S false) (.ref z ks) = some b) :
    m.length p = none ∧ Holds1 s w before a ty ∧ Holds1 s w after b ty := by
  obtain ⟨range, kind, post, pre, len⟩ := mapped
  cases range with
  | true =>
    obtain ⟨_, _, _, eq⟩ := kind.mp rfl
    cases eq
  | false =>
    refine ⟨len, ?_, ?_⟩
    · rcases pre before entry with h | ⟨x, hx, held⟩
      · cases h.1
      · have same := hx.resolve_right id
        simp only [readW, old, Option.getD_some] at same
        exact same ▸ held
    · rcases post after current with h | ⟨x, hx, held⟩
      · cases h.1
      · have same := hx.resolve_right id
        simp only [readW, now, Option.getD_some] at same
        exact same ▸ held

theorem legHolds_requests {s : State σ} {w : SValuation} {m m' : ReadMap} (h : m'.requests = m.requests)
    {p : String} {target : σ.Ty} {range a : Bool} {W : Owned} {P : Owned → Prop} {o : Option String}
    (hh : LegHolds s w m p target range a W P o) : LegHolds s w m' p target range a W P o := by
  unfold LegHolds LengthOnly ReadMap.requested at hh ⊢
  rw [h]
  exact hh

theorem Mapped.later {s : State σ} {w : SValuation} {S : Bool → Store} {m m' : ReadMap} {p : String} {h : Held}
    {target : σ.Ty} {P : Bool → Owned → Prop} (hh : Mapped s w S m p h target P) (h1 : m'.requests = m.requests)
    (h2 : m'.deref p = m.deref p) (h3 : m'.entryDeref p = m.entryDeref p) (h4 : m'.length p = m.length p) :
    Mapped s w S m' p h target P := by
  obtain ⟨range, hr, hc, hi, hl⟩ := hh
  refine ⟨range, hr, ?_, ?_, ?_⟩
  · rw [h2]
    exact legHolds_requests h1 hc
  · rw [h3]
    exact legHolds_requests h1 hi
  · unfold LengthHolds at hl ⊢
    rw [h2, h3, h4]
    exact hl

theorem underBinders_mono {τ : RelSetting} {P Q : RelFrame τ → Prop} (h : ∀ f, P f → Q f) :
    ∀ (bs : List Binder) (f : RelFrame τ), underBinders τ P f bs → underBinders τ Q f bs
  | [], f, hp => h f hp
  | _ :: bs, _, hp => fun lo hi h1 h2 z h3 h4 => underBinders_mono h bs _ (hp lo hi h1 h2 z h3 h4)

/-- The frame of a state's values binds a value with a content to it. -/
theorem value_lookup {s : State σ} (hs : s.WellFormed = true) {w : SValuation} {n : SNode σ} (hn : n ∈ s.nodes)
    {sv : SVal} (hk : n.kind = .val sv) {h : Held} (hc : contentIn (evalAll σ w s) n.name = some h)
    (entry now : Store) (history : σ.History) :
    ∃ e, (frameOf σ s (evalAll σ w s) entry now history).lookup n.name = some e ∧ e.held = h ∧ e.ty = n.ty := by
  refine ⟨{ name := n.name, root := .binding ([], 0) n.name, held := h, ty := n.ty }, ?_, rfl, rfl⟩
  rw [frame_lookup _ _ _ _ (wf_parts hs).1, node?_of_mem (wf_parts hs).1 hn]
  show frameEntry σ (evalAll σ w s) n = _
  unfold frameEntry frameHeld
  rw [hk, hc]
  rfl

theorem holds1_lookup {s : State σ} (hs : s.WellFormed = true) {w : SValuation} {y : String} {W : Owned}
    {ty : σ.Ty} (h : Holds1 s w y W ty) (entry now : Store) (history : σ.History) :
    ∃ e, (frameOf σ s (evalAll σ w s) entry now history).lookup y = some e ∧ e.held = .owned W ∧ e.ty = ty := by
  obtain ⟨⟨n, hn, rfl, rfl, sv, hk⟩, hc⟩ := h
  exact value_lookup hs hn hk hc entry now history

theorem ownedAt_get {T : Store} {q : Place} {W : Owned} (h : ownedAt T q = some W) :
    T.get? q = some (.owned W) := by
  unfold ownedAt at h
  split at h
  · next w hw =>
    cases h
    exact hw
  · cases h

theorem measureLen (t : Term) :
    (∃ b, t = .measure (.deref b) "len") ∨ ∀ b, t ≠ .measure (.deref b) "len" := by
  by_cases h : ∃ b, t = .measure (.deref b) "len"
  · exact Or.inl h
  · exact Or.inr fun b hb => h ⟨b, hb⟩

/-- What a mapped selection reads: the leg's value, or the length. -/
theorem mapped_selection {u : ReadUse} {m : ReadMap} {a : Bool} {y : String} (hs : u.selection = some a)
    (h : u.mapped m = some y) :
    ∃ y0, (if a then m.entryDeref u.root else m.deref u.root) = some y0 ∧
      ((m.length u.root = none ∧ y = y0) ∨ ∃ z, m.length u.root = some z ∧
        ((y = z ∧ ∃ b, u.term = .measure (.deref b) "len") ∨
          (y = y0 ∧ u.term.belowSlot = true ∧ ∀ b, u.term ≠ .measure (.deref b) "len"))) := by
  unfold ReadUse.mapped at h
  rw [hs] at h
  have h' : (guard (m.requests.all fun us => us.any (ReadUse.same u)) : Option Unit).bind (fun _ =>
      (if a then m.entryDeref u.root else m.deref u.root).bind fun y =>
        match m.length u.root, u.term with
        | none, _ => some y
        | some n, .measure (.deref _) "len" => some n
        | some _, t => if t.belowSlot then some y else none) = some y := by
    cases a <;> exact h
  obtain ⟨_, _, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨y0, h0, h1⟩ := Option.bind_eq_some_iff.1 h'
  refine ⟨y0, h0, ?_⟩
  cases hz : m.length u.root with
  | none =>
    rw [hz] at h1
    left
    exact ⟨rfl, by simpa using h1.symm⟩
  | some z =>
    rw [hz] at h1
    right
    refine ⟨z, rfl, ?_⟩
    rcases measureLen u.term with ⟨b, hb⟩ | hb
    · rw [hb] at h1
      exact Or.inl ⟨by simpa using h1.symm, b, hb⟩
    · right
      have h2 : (if u.term.belowSlot = true then some y0 else none) = some y := by
        generalize u.term = t at h1 hb ⊢
        split at h1
        · next he => cases he
        · next b _ => exact absurd rfl (hb b)
        · exact h1
      cases hq : u.term.belowSlot with
      | false =>
        rw [hq] at h2
        cases h2
      | true =>
        rw [hq] at h2
        exact ⟨(Option.some.inj h2).symm, rfl, hb⟩

/-- **A referent read agrees**: its value in the state of the reads holds what
the source frame reads through the reference. Where the value is a formal's
own whole selection, which its version may hold in part, a caller shows of it
(`P`) that this read finds in it what the store holds. -/
theorem selection_agrees {s : State σ} (hs : s.WellFormed = true) {w : SValuation} {S : Bool → Store}
    {f : RelFrame σ.toRelSetting} {m : ReadMap} {R : List ReadUse} (hreq : m.requests = some R)
    {u : ReadUse} (hu : u ∈ R) {a : Bool} (hsel : u.selection = some a) {y : String} (hy : u.mapped m = some y)
    {h : Held} {W : Owned} {target : σ.Ty} (hW : captureContents (S a) h = some W)
    (hmatch : match (generalizing := false) h with
       | .ref _ _ => typedHeld σ (.owned W) target = true
       | .range b es _ => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
          (∀ p ∈ es, ((S a).get? p).isSome = (ownedAt (S a) p).isSome) ∧ (σ.element target).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False)
    (hbind : underBinders σ.toRelSetting (fun env =>
        (observePath σ (fun _ => none) (u.term.observation fun t =>
          ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing) [] target (some W)
          (match (generalizing := false) h with | .range .. => true | _ => false)).all
            (fun p => p.support || p.typed) = true) f u.scope)
    {P : Bool → Owned → Prop} (M : Mapped s w S m u.root h target P)
    (hP : ∀ W', P a W' →
      u.sameObservation σ target f W W' (match (generalizing := false) h with | .range .. => true | _ => false) ∧
        ∀ b es ks, h = .range b es ks → ∃ ps : Parts, W' = .agg false 0 ps ∧ ps.length = es.length)
    (entry now : Store) (history : σ.History) :
    ∃ e, (frameOf σ s (evalAll σ w s) entry now history).lookup y = some e ∧
      u.selectionAgrees σ m f (S a) target h e := by
  obtain ⟨range, hr, hc, hi, hlen⟩ := M
  obtain ⟨y0, h0, hcase⟩ := mapped_selection hsel hy
  have hWW : readW S h a = W := by
    unfold readW
    rw [hW]
    rfl
  have hleg : (range = true ∧ LengthOnly m u.root a) ∨ ∃ W', (W' = W ∨ P a W') ∧
      Holds1 s w y0 W' (if range then σ.projectionTy target else target) := by
    have hq : (range = true ∧ LengthOnly m u.root a) ∨ ∃ W', (W' = readW S h a ∨ P a W') ∧
        Holds1 s w y0 W' (if range then σ.projectionTy target else target) := by
      cases a with
      | true => exact hi y0 h0
      | false => exact hc y0 h0
    rcases hq with hq | ⟨W', h1 | h1, h2⟩
    · exact Or.inl hq
    · exact Or.inr ⟨W', Or.inl (h1.trans hWW), h2⟩
    · exact Or.inr ⟨W', Or.inr h1, h2⟩
  cases h with
  | owned _ => cases hmatch
  | ref q =>
    have hno : range = false := by
      cases range with
      | false => rfl
      | true =>
        obtain ⟨_, _, _, he⟩ := hr.1 rfl
        cases he
    have hlen' : m.length u.root = none := hlen
    have hyy : y = y0 := by
      rcases hcase with ⟨_, h1⟩ | ⟨z, h1, _⟩
      · exact h1
      · rw [hlen'] at h1
        cases h1
    subst hyy
    rw [hno] at hleg
    rcases hleg with ⟨h1, _⟩ | ⟨W', hW', H⟩
    · cases h1
    · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs H entry now history
      refine ⟨e, h1, hlen', h3, W, W', ownedAt_get hW, h2, ?_⟩
      rcases hW' with rfl | hW'
      · exact underBinders_mono (fun env h => ⟨h, rfl⟩) _ _ hbind
      · exact (hP W' hW').1
  | range b es ks =>
    have hyes : range = true := hr.2 ⟨b, es, ks, rfl⟩
    obtain ⟨hnd, _, hplaces, hel, _⟩ := hmatch
    have hsome : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
      cases a with
      | true =>
        right
        have h1 : m.entryDeref u.root = some y0 := h0
        rw [h1]
        rfl
      | false =>
        left
        have h1 : m.deref u.root = some y0 := h0
        rw [h1]
        rfl
    obtain ⟨z, hz, Hz⟩ := (show ((m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true) →
      ∃ z, m.length u.root = some z ∧
        Holds1 s w z (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) from hlen) hsome
    have hzs : (m.length u.root).isSome = true := by
      rw [hz]
      rfl
    rcases hcase with ⟨h1, _⟩ | ⟨z', h1, hcase⟩
    · rw [hz] at h1
      cases h1
    · rw [hz] at h1
      cases h1
      rcases hcase with ⟨rfl, bb, hb⟩ | ⟨rfl, hbelow, hb⟩
      · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs Hz entry now history
        refine ⟨e, h1, hel, hzs, ?_⟩
        rw [hb]
        exact ⟨h3, h2⟩
      · rw [hyes] at hleg
        rcases hleg with ⟨_, us, hus, hall⟩ | ⟨W', hW', H⟩
        · rw [requested_eq hreq] at hus
          cases hus
          obtain ⟨bb, h1⟩ := hall u (mem_reqs.2 ⟨hu, rfl, hsel⟩)
          exact absurd h1 (hb bb)
        · cases hW
          obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs H entry now history
          refine ⟨e, h1, hel, hzs, ?_⟩
          have hB : es.Nodup ∧ (∀ p ∈ es, ((S a).get? p).isSome = (ownedAt (S a) p).isSome) ∧
              u.term.belowSlot = true ∧ e.ty = σ.projectionTy target ∧
              ∃ ps : Parts, e.held = .owned (.agg false 0 ps) ∧ ps.length = es.length ∧
                u.sameObservation σ target f (projectRange (S a) es) (.agg false 0 ps) true := by
            rcases hW' with rfl | hW'
            · exact ⟨hnd, hplaces, hbelow, h3, projectSlots (S a) es, h2, projectRange_count (S a) es,
                underBinders_mono (fun env h => ⟨h, rfl⟩) _ _ hbind⟩
            · obtain ⟨hsame, hshape⟩ := hP W' hW'
              obtain ⟨ps, rfl, hps⟩ := hshape b es ks rfl
              exact ⟨hnd, hplaces, hbelow, h3, ps, h2, hps, hsame⟩
          split
          · next bb ht => exact absurd ht (hb bb)
          · exact hB

/-- What `Stated.checkedValues` asks of each read of a clause it rewrites. -/
theorem checked_reads {m : ReadMap} {c body : Stated} {avoid : List String}
    (h : c.checkedValues σ m avoid = some body) : ∀ u ∈ c.readUses, (u.mapped m).isSome = true ∨
      u.selection = none ∧ m.shadowed u.root = false ∧ (σ.constant u.root).isSome = true := by
  unfold Stated.checkedValues at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, h2, _⟩ := h
  have hg : (c.readUses.all fun u => (u.mapped m).isSome ||
      (u.selection.isNone && !m.shadowed u.root && (σ.constant u.root).isSome)) = true := by
    cases hq : (c.readUses.all fun u => (u.mapped m).isSome ||
      (u.selection.isNone && !m.shadowed u.root && (σ.constant u.root).isSome)) with
    | true => rfl
    | false =>
      rw [hq] at h2
      simp [guard] at h2
  intro u hu
  have h3 := List.all_eq_true.1 hg u hu
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h3
  rcases h3 with h3 | ⟨⟨h3, h4⟩, h5⟩
  · exact Or.inl h3
  · refine Or.inr ⟨Option.isNone_iff_eq_none.1 h3, ?_, h5⟩
    cases hq : m.shadowed u.root with
    | false => rfl
    | true => rw [hq] at h4; cases h4

theorem supply_took (v : SValuation) (batch : List (String × Option Held)) : (v.supply batch).took = v.took := rfl

theorem supply_place (v : SValuation) (batch : List (String × Option Held)) : (v.supply batch).place = v.place :=
  rfl

/-! ## The states around the reads -/

/-- How a state `st`, a state `b` the reads are made from and the state `s` of
the reads stand under the valuation `w` of the last: the nodes of `st` hold
what they held under `v`, and each placed root's version in `st` and in `b` agrees
with the stores `S true` and `S false`. At a call `st` is the state before it
and `b` the one after its writes; at a point the two are one state and the
stores one store. -/
structure Around (st b s : State σ) (v w : SValuation) (entry : Store) (S : Bool → Store) : Prop where
  wf : st.WellFormed = true
  wf' : s.WellFormed = true
  grow : Grow b s
  sub : ∀ n ∈ st.nodes, n ∈ b.nodes
  length : st.nodes.length ≤ b.nodes.length
  aliases : b.aliases = st.aliases
  names : s.names = st.names
  known : s.known = st.known
  content : ∀ y, st.has y = true → contentIn (evalAll σ w s) y = contentIn (evalAll σ v st) y
  took : w.took = v.took
  place : w.place = v.place
  types : ∀ r, (b.rootVer r).bind b.tyOf = (st.rootVer r).bind st.tyOf
  before : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
    VersionOf s (evalAll σ w s) entry (S true) r ver p false
  after : ∀ r ver, b.rootVer r = some ver → ∀ p, v.place r = some p →
    VersionOf s (evalAll σ w s) entry (S false) r ver p false
  base : ∀ r ver baseTy c, st.rootVer r = some ver → st.tyOf ver = some baseTy → st.projectionOf r = some c →
    st.has c = true ∧ (st.tyOf c).bind σ.referent = some baseTy

section Around

variable {st b s : State σ} {v w : SValuation} {entry : Store} {S : Bool → Store}

theorem Around.has (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) {y : String}
    (hy : st.has y = true) : t.has y = true := hg.has (has_of_sub C.sub hy)

theorem Around.node (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) (hs : Grow t s) {y : String}
    (hy : st.has y = true) : t.node? y = st.node? y := by
  rw [← hs.node? C.wf' (C.has hg hy)]
  exact node?_cases C.wf C.wf' (fun n hn => C.grow.mem n (C.sub n hn)) (Or.inl hy)

theorem Around.tyOf (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) (hs : Grow t s) {y : String}
    (hy : st.has y = true) : t.tyOf y = st.tyOf y := by
  unfold State.tyOf
  rw [C.node hg hs hy]

theorem Around.canon (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) {y : String}
    (hy : st.has y = true ∨ (st.aliases.lookup y).isSome = true) : t.canon y = st.canon y := by
  rw [hg.canon, canon_of_aliases C.aliases]
  rcases hy with hy | hy
  · exact Or.inl (has_of_sub C.sub hy)
  · rw [C.aliases]
    exact Or.inr hy

theorem Around.projectionOf (C : Around st b s v w entry S) (r : String) :
    s.projectionOf r = st.projectionOf r := by
  unfold State.projectionOf State.formal?
  rw [C.known, C.names]

theorem Around.targets (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) (hs : Grow t s) {r : String}
    (hr : st.readsVal r = true) : t.targetsOf t.nodes.length r = st.targetsOf st.nodes.length r := by
  refine targets_grow C.wf (fun y hy => C.node hg hs hy) (fun y hy => ?_) ?_ (has_of_isVal hr)
    (C.canon hg (named_of_readsVal hr))
  · obtain ⟨n, hn, rfl⟩ := node_of_has hy
    rw [C.canon hg (Or.inl hy)]
    exact wf_canon C.wf n hn
  · obtain ⟨new, he⟩ := hg.nodes
    rw [he, List.length_append]
    exact Nat.le_trans C.length (Nat.le_add_left _ _)

theorem Around.path_has (C : Around st b s v w entry S) {r : String} {tg : RefTarget}
    (hm : tg ∈ st.targetsOf st.nodes.length r) :
    ∀ y ∈ tg.path.subscripts ++ tg.operands, st.has y = true := by
  obtain ⟨k, hk, hy⟩ := targets_node (t := st) (holds := fun _ => true) st.nodes.length r tg hm
  intro y h
  obtain ⟨m, hm, rfl⟩ := readsOlder_mem _ (wf_parts C.wf).2.1 k hk y (hy y h)
  exact has_of_mem hm

theorem Around.selected (C : Around st b s v w entry S) {r : String} {tg : RefTarget}
    (hm : tg ∈ st.targetsOf st.nodes.length r) :
    tg.selected w (evalAll σ w s) = tg.selected v (evalAll σ v st) := by
  unfold RefTarget.selected SValuation.holds
  rw [C.took, choiceHolds_congr tg.choice fun x hx =>
    C.content x (C.path_has hm x (List.mem_append_right _ (List.mem_append_right _ hx)))]

/-- The path a reference takes in the state before the call names, in the
state of the reads, the places its capture holds. -/
theorem Around.source (C : Around st b s v w entry S) {r : String} {tg : RefTarget} {T : Store} {h : Held}
    {target : σ.Ty} (hm : tg ∈ st.targetsOf st.nodes.length r) (ha : targetAt σ st v T tg h target = true) :
    ∃ p ver baseTy, v.place tg.root = some p ∧ st.rootVer tg.root = some ver ∧ st.tyOf ver = some baseTy ∧
      SourceAt (evalAll σ w s) s.tyOf T (s.projectionOf tg.root) p baseTy target tg h := by
  obtain ⟨p, ver, baseTy, h1, h2, _, h3, h4⟩ := sourceAt_of_targetAt (v' := w) (memo := evalAll σ w s)
    (tyOf := s.tyOf) ha
    (fun y hy => by
      unfold contentIndex contentValue
      rw [C.content y (C.path_has hm y (List.mem_append_left _ hy))])
    (fun y hy => by
      have hh := C.path_has hm y (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy)))
      exact ⟨(C.content y hh).symm, (C.tyOf C.grow (Grow.refl s) hh).symm⟩)
    (fun c hc => by
      obtain ⟨d, hd, _, rfl⟩ := projection_formal hc
      exact (C.content _ (has_of_isVal (wf_known C.wf _ (known_of_formal hd)).2)).symm)
    C.place
  rw [C.place] at h1
  exact ⟨p, ver, baseTy, h1, h2, h3, by rw [C.projectionOf]; exact h4⟩

/-- What a version of a place's root holds at the path of the target a
reference takes is what the reference selects, where the read is known. -/
theorem Around.target_read (C : Around st b s v w entry S) {t : State σ} (hbt : Grow b t) (hts : Grow t s)
    {r ver : String} {tg : RefTarget} {T : Store} {h : Held} {target baseTy : σ.Ty} {p : Place} {whole : Bool} {W : Owned}
    (hm : tg ∈ st.targetsOf st.nodes.length r)
    (hV : VersionOf s (evalAll σ w s) entry T tg.root ver p whole) (hty : s.tyOf ver = some baseTy)
    (hSA : SourceAt (evalAll σ w s) s.tyOf T (s.projectionOf tg.root) p baseTy target tg h)
    (hW : captureContents T h = some W) (hplain : tg.capture = .plain) (hproj : t.projectionOf tg.root = none)
    (hread : t.versionRead tg.root tg.path = true) :
    readContent σ (evalAll σ w s) s.tyOf ver tg.path = some (.owned W) := by
  have hproj' : s.projectionOf tg.root = none := (hts.kept.projectionOf _).trans hproj
  cases h with
  | owned _ => exact hSA.elim
  | range _ _ _ =>
    have h1 := hSA.1
    rw [hplain] at h1
    cases h1
  | ref q ks =>
    rcases hSA with ⟨_, _, parent, hpar, hsel⟩ | ⟨hsv, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, hcap, _⟩
    · rw [hproj'] at hpar
      cases Option.some.inj hpar
      have hu : ownedAt T q = some W := hW
      have hcanon : ∀ y ∈ tg.path.subscripts, t.canon y = y ∧ t.node? y = s.node? y := by
        intro y hy
        have hh := C.has hbt (C.path_has hm y (List.mem_append_left _ hy))
        exact ⟨hts.canon_self C.wf' hh, (hts.node? C.wf' hh).symm⟩
      obtain ⟨V, k, ty', hc, _, hwalk, hat⟩ := version_at C.wf' hV hty hproj' (hts.kept.formal? _).symm
        (Or.inr hread) hcanon hsel hu
      exact readContent_of hc hty hwalk hat
    · rw [hplain] at hsv
      cases hsv
    · exact absurd hplain hn
    · rw [hplain] at hcap
      cases hcap

end Around

end StateProof
end Kernel
