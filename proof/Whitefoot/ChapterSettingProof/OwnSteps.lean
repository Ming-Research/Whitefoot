import Whitefoot.OwnProofs.WordPlaces
import Whitefoot.ChapterSettingProof.Windows
import Whitefoot.ChapterSettingProof.Parts
import Whitefoot.DescribeProof.WaysKept.Bridge

/-!
# The chapters' setting has every step chapter 7's cells have

`ChapterInput.stepsCover`: from a type of a value, each part `I.cells` gives is one
a step of the chapters' setting leads to. A type of a value is one no part of
which is a reference's run or a view of a map's entries, for no value holds a
reference [EXEC-1] (`Placeable`).
-/

namespace Kernel
namespace ChapterInput

variable {I : ChapterInput}

/-- The types a type's cells give its parts one step below. -/
def Child (tc : TypeCells Ty) (t u : Ty) : Prop :=
  u ∈ tc.fields t ∨ (∃ vs ∈ tc.variants t, u ∈ vs) ∨ tc.elem t = some u

/-- A type and those of its parts, at every depth. -/
inductive PartType (tc : TypeCells Ty) : Ty → Ty → Prop
  | here (t : Ty) : PartType tc t t
  | part {t u v : Ty} : Child tc t u → PartType tc u v → PartType tc t v

/-- No part of a type is a reference's run or a view of a map's entries. -/
def Placeable (I : ChapterInput) (t : Ty) : Prop :=
  ∀ u, PartType I.cells t u → partMode u = some (.owned u) ∧ I.cells.entryView u = none

theorem Placeable.child {t u : Ty} (ok : Placeable I t) (step : Child I.cells t u) : Placeable I u :=
  fun v part => ok v (.part step part)

open Classical in
/-- Chapter 7's type for a type of the setting, where it is one of a value. -/
noncomputable def placeTy (I : ChapterInput) : MT → Option Ty
  | .owned t => if Placeable I t then some t else none
  | _ => none

theorem placeTy_owned {t : Ty} (ok : Placeable I t) : I.placeTy (.owned t) = some t := ite_eq_left ok

theorem placeTy_spec {m : MT} {t : Ty} (h : I.placeTy m = some t) : m = .owned t ∧ Placeable I t := by
  cases m with
  | owned u =>
    unfold placeTy at h
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      exact ⟨rfl, ok⟩
    · cases h
  | _ => cases h

theorem field_of {s v : Ty} {d : Decl} {n : String} {i : Nat} {m : MT}
    (no : (rowOf I.inv s).parts ≠ .payloadFieldsOwned) (decl : I.inv.declOf s = some d)
    (idx : indexIn n (d.fields.map (·.name)) = some i) (at_ : (I.cells.fields s)[i]? = some v)
    (mode : partMode v = some m) : I.field (.owned s) n = some (i, m) := by
  unfold field
  dsimp only
  rw [ite_eq_right (by simpa using no), decl]
  simp [idx, at_, mode]

/-- Only a `Box` holds a content, and it declares it as its one field. -/
theorem content_box {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (h : (rowOf I.inv (.named id ts cs fs)).parts = .contentOwned) : id = .prelude "Box" := by
  rw [rowOf] at h
  split at h
  · rename_i r named
    unfold namedRow at named
    split at named <;> (try split at named) <;> cases named <;> first | rfl | exact absurd h (by decide)
  · split at h
    · rename_i d _
      unfold classRow at h
      split at h
      · exact absurd h (by decide)
      · split at h
        · exact absurd h (by decide)
        · split at h <;> exact absurd h (by decide)
    · exact absurd h (by decide)

theorem box_decl (program : L3.ProgramInventory I.inv) :
    ∃ d, I.inv.find? (.prelude "Box") = some d ∧ d.fields.map (·.name) = ["inner"] := by
  obtain ⟨own, eq⟩ := program
  refine ⟨{ isOpaque := true, modifier := .nocopy, tparams := [.none], fields := [{ name := "inner", ty := .param 0 }] },
    ?_, rfl⟩
  unfold Inventory.find?
  rw [eq]
  rfl

/-- A row of fields owned that is not the named row of a type is a struct's. -/
theorem fields_struct {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {d : Decl}
    (h : (rowOf I.inv (.named id ts cs fs)).parts = .fieldsOwned) (found : I.inv.find? id = some d) :
    d.kind = .struct := by
  rw [rowOf] at h
  split at h
  · rename_i r named
    unfold namedRow at named
    split at named <;> (try split at named) <;> cases named <;> exact absurd h (by decide)
  · rw [found] at h
    dsimp only at h
    unfold classRow at h
    split at h
    · exact absurd h (by decide)
    · assumption

/-- What a program's records owe the steps beside `Lawful`: a struct declares no
variant [GRAM-4]. -/
def StructsPlain (I : ChapterInput) : Prop :=
  ∀ id d, I.inv.find? id = some d → d.kind = .struct → d.variants = []

/-- A field chapter 7's cells give a type is one of the setting's. -/
theorem field_step (L : I.Lawful) {s v : Ty} {i : Nat} {tag : Option Nat} (open_ : I.cells.primitive s = false)
    (none_ : I.cells.variants s = []) (at_ : (I.cells.fields s)[i]? = some v) (mode : partMode v = some (.owned v)) :
    TypeStep I.chapterSetting tag (.owned s) [i] (.owned v) := by
  have listed : (L3.fieldTypes I.inv s)[i]? = some v := at_
  have found : ∃ n, I.field (.owned s) n = some (i, .owned v) := by
    cases s with
    | named id ts cs fs =>
      have declared : ∀ d, I.inv.find? id = some d → (rowOf I.inv (.named id ts cs fs)).parts ≠ .payloadFieldsOwned →
          i < (d.fields.map (·.name)).length → ∃ n, I.field (.owned (.named id ts cs fs)) n = some (i, .owned v) :=
        fun d decl no lt =>
          ⟨_, field_of no decl (StateProof.indexIn_getElem _ (L.fieldNames id d decl).1 i lt) at_ mode⟩
      cases parts : (rowOf I.inv (.named id ts cs fs)).parts with
      | contentOwned =>
        obtain rfl := content_box parts
        obtain ⟨d, decl, names⟩ := box_decl L.program
        refine declared d decl (by rw [parts]; decide) ?_
        rw [names]
        simp only [L3.fieldTypes, parts] at listed
        have lt := (List.getElem?_eq_some_iff.1 listed).1
        rw [List.length_take] at lt
        exact Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _)
      | fieldsOwned =>
        cases decl : I.inv.declOf (.named id ts cs fs) with
        | none => simp [L3.fieldTypes, parts, decl] at listed
        | some d =>
          refine declared d decl (by rw [parts]; decide) ?_
          simp only [L3.fieldTypes, parts, decl] at listed
          have lt := (List.getElem?_eq_some_iff.1 listed).1
          simpa using lt
      | payloadFieldsOwned =>
        have none_ : L3.payloadTypes I.inv (.named id ts cs fs) = [] := none_
        have yes : I.cells.primitive (.named id ts cs fs) = true := by
          show ((rowOf I.inv (.named id ts cs fs)).parts == .payloadFieldsOwned &&
            (L3.payloadTypes I.inv (.named id ts cs fs)).isEmpty) = true
          rw [parts, none_]
          rfl
        rw [yes] at open_
        cases open_
      | _ => simp [L3.fieldTypes, parts] at listed
    | _ =>
      unfold L3.fieldTypes at listed
      split at listed <;> first | contradiction | simp at listed
  obtain ⟨n, found⟩ := found
  exact .field n i _ found

/-- A payload field chapter 7's cells give a variant of a type is one of the
setting's. -/
theorem payload_step (L : I.Lawful) (plain : StructsPlain I) {s v : Ty} {i tag : Nat} {us : List Ty}
    (variant : (I.cells.variants s)[tag]? = some us) (at_ : us[i]? = some v) (mode : partMode v = some (.owned v)) :
    TypeStep I.chapterSetting (some tag) (.owned s) [i] (.owned v) := by
  have listed : (L3.payloadTypes I.inv s)[tag]? = some us := variant
  cases s with
  | named id ts cs fs =>
    cases decl : I.inv.declOf (.named id ts cs fs) with
    | none =>
      unfold L3.payloadTypes at listed
      rw [decl] at listed
      split at listed <;> first | contradiction | simp at listed
    | some d =>
      have found : I.inv.find? id = some d := decl
      cases parts : (rowOf I.inv (.named id ts cs fs)).parts with
      | fieldsOwned =>
        have empty := plain id d found (fields_struct parts found)
        have none_ : d.variantsByTag id = [] := by
          unfold Decl.variantsByTag
          split <;> simp [empty]
        simp [L3.payloadTypes, parts, decl, none_] at listed
      | payloadFieldsOwned =>
        simp only [L3.payloadTypes, parts, decl, List.getElem?_map] at listed
        obtain ⟨var, held, fields⟩ := Option.map_eq_some_iff.1 listed
        have tagged_ : I.tagged (.owned (.named id ts cs fs)) = some (d.variantsByTag id) := by
          unfold tagged
          simp [parts, found]
        have names : I.chapterSetting.variants (.owned (.named id ts cs fs)) =
            some ((d.variantsByTag id).map (·.name)) := by
          show (I.tagged _).map _ = _
          rw [tagged_]
          rfl
        have lt : tag < ((d.variantsByTag id).map (·.name)).length := by
          simpa using (List.getElem?_eq_some_iff.1 held).1
        have idx := StateProof.indexIn_getElem _ (ChapterInput.variants_distinct L _ _ names) tag lt
        have inside : i < (var.fields.map (·.name)).length := by
          have := (List.getElem?_eq_some_iff.1 at_).1
          rw [← fields] at this
          simpa using this
        have distinct := (L.fieldNames id d found).2 var (Decl.mem_variantsByTag (List.mem_of_getElem? held))
        have fieldIdx := StateProof.indexIn_getElem _ distinct i inside
        suffices look : I.payloadField (.owned (.named id ts cs fs)) (((d.variantsByTag id).map (·.name))[tag]'lt)
            ((var.fields.map (·.name))[i]'inside) = some (i, .owned v) from .payload _ _ _ i _ names look rfl idx
        unfold payloadField
        simp only [tagged_, Option.bind_some, idx, held, fieldIdx, variant, at_, mode, Option.map_some]
      | _ => simp [L3.payloadTypes, parts] at listed
  | _ =>
    unfold L3.payloadTypes at listed
    split at listed <;> first | contradiction | simp at listed

/-- Each step of chapter 7's cells from a type of a value is one of the setting's. -/
theorem stepsCover (L : I.Lawful) (plain : StructsPlain I) : StepsCover I.chapterSetting I.cells I.placeTy where
  parts t s v w i known open_ _ part := by
    obtain ⟨rfl, ok⟩ := placeTy_spec known
    cases w with
    | agg heap tag ps =>
      cases vs : I.cells.variants s with
      | nil =>
        have at_ : (I.cells.fields s)[i]? = some v := by simpa [partTy, vs] using part
        have below := ok.child (.inl (List.mem_of_getElem? at_))
        exact ⟨_, placeTy_owned below,
          field_step L (Bool.or_eq_false_iff.1 open_).1 vs at_ (below v (.here v)).1⟩
      | cons first more =>
        have at_ : (((I.cells.variants s)[tag]?).getD [])[i]? = some v := by simpa [partTy, vs] using part
        cases variant : (I.cells.variants s)[tag]? with
        | none => simp [variant] at at_
        | some us =>
          have at_ : us[i]? = some v := by simpa [variant] using at_
          have below := ok.child (.inr (.inl ⟨us, List.mem_of_getElem? variant, List.mem_of_getElem? at_⟩))
          exact ⟨_, placeTy_owned below, payload_step L plain variant at_ (below v (.here v)).1⟩
    | _ => cases part
  slots t s v tag k known _ elem := by
    obtain ⟨rfl, ok⟩ := placeTy_spec known
    have below := ok.child (.inr (.inr elem))
    have mode := (below v (.here v)).1
    have own := ok s (.here s)
    have path : I.chapterSetting.toRelSetting.slotPath (.owned s) k = [Layout.slots, k] := by
      show (if (MT.owned s).isRun then [] else [Layout.slots]) ++ [k] = _
      rw [(partMode_some own.1).2]
      rfl
    refine ⟨_, placeTy_owned below, ?_⟩
    rw [← path]
    cases keyed : I.cells.keyed s with
    | true =>
      refine .entry k _ ?_
      show (if I.cells.keyed s then (I.cells.elem s).bind partMode else none) = _
      rw [keyed, elem]
      exact mode
    | false =>
      refine .slot k _ ?_
      show (if I.cells.keyed s || (I.cells.entryView s).isSome then none else (I.cells.elem s).bind partMode) = _
      rw [keyed, own.2, elem]
      exact mode
  layout t := by
    show (if t.isRun then [] else [Layout.slots]) = [] ∨ (if t.isRun then [] else [Layout.slots]) = [Layout.slots]
    cases t.isRun <;> simp
  words t s z known word := by
    obtain ⟨rfl, ok⟩ := placeTy_spec known
    show (!(MT.owned s).isRun && wordPath I.cells s z) = true
    rw [(partMode_some (ok s (.here s)).1).2, Bool.not_false, Bool.true_and]
    exact word

/-- No other type of the setting has the type of a value in a place, where the map
`own` gives such a type only to the type of its values. -/
theorem placeTy_one {own : MT → Option Ty} (values : ∀ m t, own m = some t → Placeable I t → m = .owned t)
    (t u : MT) (s : Ty) (first : own t = some s) (second : I.placeTy u = some s) : t = u := by
  obtain ⟨rfl, ok⟩ := placeTy_spec second
  exact values t s first ok

theorem windowSteps (I : ChapterInput) : WindowSteps I.chapterSetting I.cells I.placeTy where
  len t _ _ path := len_word (I := I) (ty := t) path
  support t _ z p mem := by
    have words : p ∈ I.layoutWords t (.slot z) := mem
    unfold layoutWords at words
    split at words
    · cases words
    · exact headWords_word words
  physical t u a z k known selected := by
    obtain ⟨rfl, ok⟩ := placeTy_spec known
    have slot : I.slot (.owned u) a z = some k := selected
    obtain ⟨n, measure, nonneg, inside, position⟩ := slot_spec slot
    refine ⟨slotPath_stored (I := I) (partMode_some (ok u (.here u)).1).2 k, nonneg, ?_, ?_⟩
    · intro h c head cap
      rcases position with ⟨plain, eq⟩ | ⟨_, c', h', cap', head', _, eq⟩
      · exact (plain_slot plain h c _).trans eq.symm
      · cases cap.symm.trans cap'
        cases head.symm.trans head'
        exact eq.symm
    · intro window l len
      exact Nat.lt_of_lt_of_le inside (window_len window measure len)

/-! ## Descriptor words lie outside the paths of typed parts -/

private theorem word_no_fields {t : Ty} {z : Path} (word : wordPath I.cells t z = true)
    (parts : (rowOf I.inv t).parts.hasFields = true) :
    I.cells.fields t = [] ∧ I.cells.variants t = [] := by
  have empty := elem_none (I := I) parts
  obtain ⟨_, ⟨i, _, ⟨⟨e, elem, _⟩, _⟩ | ⟨_, _, fields, variants, _⟩⟩ | ⟨_, _, _, elem, _⟩⟩ :=
    wordPath_shape word
  · rw [empty] at elem
    cases elem
  · exact ⟨fields, variants⟩
  · rw [empty] at elem
    cases elem

private theorem word_slot {t : Ty} {z : Path} (word : wordPath I.cells t z = true)
    (stored : (MT.owned t).isRun = false) (k : Nat) :
    pathsApart (I.chapterSetting.toRelSetting.slotPath (.owned t) k) z = true := by
  rw [slotPath_stored stored]
  obtain ⟨_, ⟨i, rfl, ⟨_, lt⟩ | ⟨_, _, _, _, lt⟩⟩ | ⟨_, _, rfl, _⟩⟩ := wordPath_shape word
  · exact pathsApart_ne (Nat.ne_of_gt lt) _ _
  · exact pathsApart_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (by decide))) _ _
  · exact pathsApart_ne (by decide) _ _

/-- A private run has no descriptor. In stored values a descriptor
or measure is disjoint from every field, payload, slot and map entry. -/
theorem word_separate {ty : MT} {a : Owned} {z : Path}
    (word : (∃ m, I.chapterSetting.measurePath ty a m = some z) ∨ I.chapterSetting.word ty z = true) :
    z ≠ [] ∧ ∀ tag p el, TypeStep I.chapterSetting tag ty p el → pathsApart p z = true := by
  rcases word with ⟨m, measure⟩ | word
  · have path : I.measurePath ty m = some z := measure
    obtain ⟨i, rfl, _⟩ := measurePath_word path
    have slots : ∀ k, pathsApart (I.chapterSetting.toRelSetting.slotPath ty k) [i] = true := by
      intro k
      have mem : [i] ∈ I.lookupPaths ty (.measure m) := List.mem_append_left _ (Option.mem_toList.2 path)
      exact List.all_eq_true.1 (slot_apart (I := I) (ty := ty) (q := .measure m) k) _ mem
    refine ⟨by simp, fun tag p el step => ?_⟩
    cases step with
    | slot k _ _ | entry k _ _ => exact slots k
    | field f j _ field =>
      cases ty with
      | owned t =>
        have fields := (field_spec (I := I) (t := t) (f := f) (i := j) (m := el) field).1
        simp [measurePath, measureCell, fields_no_measure fields] at path
      | _ => cases path
    | payload vn f _ j _ _ payload _ _ =>
      cases ty with
      | owned t =>
        obtain ⟨_, _, _, tagged, _⟩ := payload_spec (I := I) (t := t) (vn := vn) (f := f) (i := j) (m := el) payload
        have fields : (rowOf I.inv t).parts.hasFields = true := by rw [(tagged_spec tagged).1]; rfl
        simp [measurePath, measureCell, fields_no_measure fields] at path
      | _ => cases path
  · cases ty with
    | owned t =>
      change (!(MT.owned t).isRun && wordPath I.cells t z) = true at word
      obtain ⟨stored, path⟩ := Bool.and_eq_true_iff.mp word
      simp only [Bool.not_eq_true'] at stored
      refine ⟨wordPath_ne path, fun tag p el step => ?_⟩
      cases step with
      | slot k _ _ | entry k _ _ => exact word_slot path stored k
      | field f i _ field =>
        obtain ⟨parts, _, _, found⟩ := field_spec (I := I) (t := t) (f := f) (i := i) (m := el) field
        simp [(word_no_fields path parts).1] at found
      | payload vn f _ i _ _ payload _ _ =>
        obtain ⟨_, _, _, tagged, _, _, _, found⟩ := payload_spec (I := I) (t := t) (vn := vn) (f := f) (i := i) (m := el) payload
        have fields : (rowOf I.inv t).parts.hasFields = true := by rw [(tagged_spec tagged).1]; rfl
        simp [(word_no_fields path fields).2] at found
    | _ => cases word

end ChapterInput
end Kernel
