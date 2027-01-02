module

public import Whitefoot.ChapterSetting
public import Whitefoot.ObligationProblem.TheoryProof
public import Whitefoot.StateProof.JoinParts
public import Whitefoot.TypeProof.ActualCells
public import Whitefoot.ValidityDigestProof

/-!
# The laws of the chapters' setting on types and parts

What a row of the type property table says of a type's parts and measures
decides which steps a type has (`rowOf_all`): a type with elements has neither
fields nor variants, and one with fields or variants has no measure. The laws
of `StateLaws` proved here are of `ChapterInput.chapterSetting` over every
input that is `ChapterInput.Lawful`; `Layout.lean` proves those of slots and
words.
-/

@[expose] public section


namespace Kernel

/-! ## The rows of the table -/

theorem rowOf_mem (inv : Inventory) (t : Ty) : rowOf inv t ∈ table ++ hostTable := by
  cases t with
  | named d ts cs fs =>
    rw [rowOf]
    cases named : namedRow d cs with
    | some r =>
      show r ∈ table ++ hostTable
      unfold namedRow at named
      split at named <;> (try split at named) <;> cases named <;> simp [table, hostTable]
    | none =>
      cases inv.find? d with
      | none => simp [table]
      | some decl =>
        show classRow decl ∈ table ++ hostTable
        unfold classRow
        split
        · simp [table]
        · split
          · simp [table]
          · split <;> simp [table]
  | run paged e => cases paged <;> simp [rowOf, table]
  | unit | param => simp [rowOf, table]
  | int | float =>
    unfold rowOf
    split <;> first | (simp [table]; done) | contradiction

/-- What holds of every row of the table holds of a type's. -/
theorem rowOf_all {P : TypeRow → Bool} (all : (table ++ hostTable).all P = true) (inv : Inventory) (t : Ty) :
    P (rowOf inv t) = true :=
  List.all_eq_true.1 all _ (rowOf_mem inv t)

/-- Whether a Parts cell gives a type fields, its content or payload fields. -/
def PartsCell.hasFields : PartsCell → Bool
  | .contentOwned | .fieldsOwned | .payloadFieldsOwned => true
  | _ => false

/-- Whether a Parts cell gives a type slots: its elements' or its entries'. -/
def PartsCell.hasSlots : PartsCell → Bool
  | .elementsOwned | .elementsReached | .entriesOwned | .entriesReached => true
  | _ => false

theorem fields_no_measure {inv : Inventory} {t : Ty} (h : (rowOf inv t).parts.hasFields = true) :
    measuresOf inv t = [] := by
  have all := rowOf_all (P := fun r => !r.parts.hasFields || (r.measures.filter (· != .noMeasure)).isEmpty)
    (by decide +kernel) inv t
  simp only [h, Bool.not_true, Bool.false_or] at all
  exact List.isEmpty_iff.1 all

theorem elements_len {inv : Inventory} {t : Ty} (h : (rowOf inv t).parts.hasElements = true) :
    ((measuresOf inv t).find? (·.name == "len")).isSome = true := by
  have all := rowOf_all
    (P := fun r => !r.parts.hasElements || ((r.measures.filter (· != .noMeasure)).find? (·.name == "len")).isSome)
    (by decide +kernel) inv t
  simp only [h, Bool.not_true, Bool.false_or] at all
  exact all

theorem payload_no_handle {inv : Inventory} {t : Ty} (h : (rowOf inv t).parts = .payloadFieldsOwned) :
    L3.rowHandle inv t = false := by
  have all := rowOf_all (P := fun r => !(r.parts == .payloadFieldsOwned) || !(r.release == .handle))
    (by decide +kernel) inv t
  rw [h] at all
  simpa [L3.rowHandle] using all

theorem parts_no_handle {inv : Inventory} {t : Ty}
    (h : ((rowOf inv t).parts.hasFields || (rowOf inv t).parts.hasElements) = true) : L3.rowHandle inv t = false := by
  have all := rowOf_all (P := fun r => !(r.parts.hasFields || r.parts.hasElements) || !(r.release == .handle))
    (by decide +kernel) inv t
  simp only [h, Bool.not_true, Bool.false_or] at all
  simpa [L3.rowHandle] using all

/-- Two types are compared exactly. -/
theorem MT.same_iff (a b : MT) : a.same b = true ↔ a = b := by
  cases a with
  | owned t => cases b <;> simp [MT.same, Ty.beq_iff]
  | ref k =>
    cases b with
    | ref l => cases k <;> cases l <;> simp [MT.same, Ty.beq_iff]
    | _ => cases k <;> simp [MT.same]
  | unread r => cases b <;> simp [MT.same]

/-- The least value of a type's range is at most its greatest. -/
theorem MT.range_ordered {ty : MT} {lo hi : Int} (h' : MT.range ty = some (lo, hi)) : lo ≤ hi := by
  cases ty with
  | owned t =>
    cases t with
    | int b s =>
      have pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
      cases s with
      | true =>
        have eq : (-((2 : Int) ^ (b - 1)), (2 : Int) ^ (b - 1) - 1) = (lo, hi) := Option.some.inj h'
        cases eq
        have := pos (b - 1)
        omega
      | false =>
        have eq : ((0 : Int), (2 : Int) ^ b - 1) = (lo, hi) := Option.some.inj h'
        cases eq
        have := pos b
        omega
    | _ => cases h'
  | _ => cases h'

namespace ChapterInput

open StateProof.Parts (indexIn_get)

variable {I : ChapterInput}

theorem measurePage_bounds (t : Ty) (len : Nat) :
    MeasureCell.Bounds none len (pageCount (I.measurePage t) len) .pageCount :=
  pageCount_bounds _ _ _ (L3.ActualCells.page_positive _)

theorem measurePage_same {a b e : Ty} (ha : elementType I.inv a = some e)
    (hb : elementType I.inv b = some e) : I.measurePage a = I.measurePage b := by
  simp only [measurePage, ha, hb, Option.getD_some]

/-- After instantiation, page counts use exactly the divisor of the physical
selector, independently of the interpretation of symbolic layouts. -/
theorem measurePage_concrete {t e : Ty} {pair : Nat × Nat}
    (page : (rowOf I.inv t).subscript.contains .page = true)
    (elem : elementType I.inv t = some e) (layout : layoutOf I.inv e = some pair) :
    I.measurePage t = I.cells.pageSize t ∧ I.measurePage t = pageLength (strideCeiling pair) := by
  have physical : I.cells.pageSize t = pageLength (strideCeiling pair) := by
    show (if (rowOf I.inv t).subscript.contains .page then L3.pageFor I.inv t else 0) = _
    rw [ite_eq_left page, L3.pageFor, elem]
    show (match layoutOf I.inv e with | some p => pageLength (strideCeiling p) | none => 0) = _
    rw [layout]
  simp [physical, measurePage, elem, layout]

theorem measureFacts_layout (layout : Ty → Nat × Nat) (ty : MT) (m : String) (x y : Term) :
    ({ I with symbolicLayout := layout } : ChapterInput).chapterSetting.fullMeasureFacts ty m x y =
      I.chapterSetting.fullMeasureFacts ty m x y := by
  cases ty <;> rfl

/-- A struct declares no variant [GRAM-4]. -/
def StructsPlain (I : ChapterInput) : Prop :=
  ∀ id d, I.inv.find? id = some d → d.kind = .struct → d.variants = []

/-- What the program's records owe the laws: its inventory is the prelude's,
the hosts' and its own declarations; no struct declares a variant [GRAM-4];
no enum declares a variant twice, and no struct or variant a field [TYPE-6]; and a constant's name holds none of the
characters the names of a state's symbols have. A row leaves in its windows what
its record's effect row does not write (`RowKeeps`), and changes in them what
its record lists (`RowChanges`). The setting computes the windows. The
program supplies `rowOp`, `rowRefs` and the written entries. Agreement with
the records gives both laws by `row_keeps` and `row_changes` in RowWindows. -/
structure Lawful (I : ChapterInput) : Prop where
  program : L3.ProgramInventory I.inv
  plain : StructsPlain I
  variantNames : ∀ id d, I.inv.find? id = some d → (d.variants.map (·.name)).Nodup
  fieldNames : ∀ id d, I.inv.find? id = some d →
    (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup
  constNames : ∀ x, (I.consts x).isSome = true → ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&']
  rowKeeps : RowKeeps I.chapterSetting
  rowChanges : RowChanges I.chapterSetting

/-! ## Which types have which parts -/

theorem partMode_some {t : Ty} {m : MT} (h : partMode t = some m) : m = .owned t ∧ m.isRun = false := by
  cases t <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | cases h

theorem element_spec {t : Ty} {el : MT} (h : I.element (.owned t) = some el) :
    (rowOf I.inv t).parts.hasElements = true ∧ ∃ e, I.cells.elem t = some e ∧ partMode e = some el := by
  have h' : (if ((rowOf I.inv t).parts == .entriesOwned) = true
      then none else (L3.slotType I.inv t).bind partMode) = some el := h
  by_cases no : ((rowOf I.inv t).parts == .entriesOwned) = true
  · rw [ite_eq_left no] at h'
    cases h'
  · rw [ite_eq_right no] at h'
    obtain ⟨e, he, hm⟩ := Option.bind_eq_some_iff.1 h'
    refine ⟨?_, e, he, hm⟩
    have he' := he
    unfold L3.slotType elementType at he'
    generalize (rowOf I.inv t).parts = parts at he' no ⊢
    cases parts with
    | elementsOwned => rfl
    | elementsReached => rfl
    | entriesOwned => simp at no
    | entriesReached => rfl
    | _ =>
      exfalso
      cases t with
      | named d ts cs fs => cases ts <;> cases he'
      | _ => cases he'

theorem elem_none {t : Ty} (h : (rowOf I.inv t).parts.hasFields = true) : I.cells.elem t = none := by
  show L3.slotType I.inv t = none
  unfold L3.slotType elementType
  generalize (rowOf I.inv t).parts = parts at h ⊢
  cases parts <;> first
    | exact absurd h (by decide)
    | (cases t with
       | named d ts cs fs => cases ts <;> rfl
       | _ => rfl)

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

/-- A type that holds no payloads has no variants. -/
theorem struct_variants (plain : StructsPlain I) {t : Ty} {d : Decl} (decl : I.inv.declOf t = some d)
    (no : (rowOf I.inv t).parts ≠ .payloadFieldsOwned) : I.cells.variants t = [] := by
  cases t with
  | named id ts cs fs =>
    show L3.payloadTypes I.inv (.named id ts cs fs) = []
    cases cell : (rowOf I.inv (.named id ts cs fs)).parts with
    | fieldsOwned =>
      have found : I.inv.find? id = some d := decl
      have empty := plain id d found (fields_struct cell found)
      have none_ : d.variantsByTag id = [] := by
        unfold Decl.variantsByTag
        split <;> simp [empty]
      simp [L3.payloadTypes, cell, decl, none_]
    | payloadFieldsOwned => exact absurd cell no
    | _ => simp [L3.payloadTypes, cell]
  | _ => cases decl

theorem element_none {t : Ty} (h : (rowOf I.inv t).parts.hasFields = true) : I.element (.owned t) = none := by
  show (if _ then none else (I.cells.elem t).bind partMode) = none
  rw [elem_none h]
  split <;> rfl

/-- A field: its row holds fields and no payloads, it is declared under its
name, and its place alone tells its type. -/
theorem field_spec {t : Ty} {f : String} {i : Nat} {m : MT} (h : I.field (.owned t) f = some (i, m)) :
    (rowOf I.inv t).parts.hasFields = true ∧ (rowOf I.inv t).parts ≠ .payloadFieldsOwned ∧
      (∃ d, I.inv.declOf t = some d ∧ indexIn f (d.fields.map (·.name)) = some i) ∧
      ((I.cells.fields t)[i]?).bind partMode = some m := by
  unfold field at h
  dsimp only at h
  split at h
  · cases h
  · rename_i no
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    refine ⟨?_, by simpa using no, ⟨d, hd, hj⟩, by rw [hu]; exact hn⟩
    have hu' : (L3.fieldTypes I.inv t)[i]? = some u := hu
    unfold L3.fieldTypes at hu'
    generalize (rowOf I.inv t).parts = parts at hu' ⊢
    cases parts <;> first
      | rfl
      | (exfalso; simp at hu')

theorem tagged_spec {t : Ty} {vs : List Variant} (h : I.tagged (.owned t) = some vs) :
    (rowOf I.inv t).parts = .payloadFieldsOwned ∧
      ∃ id ts cs fs d, t = .named id ts cs fs ∧ I.inv.find? id = some d ∧ vs = d.variantsByTag id := by
  cases t with
  | named id ts cs fs =>
    unfold tagged at h
    dsimp only at h
    split at h
    · rename_i parts
      obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
      exact ⟨by simpa using parts, id, ts, cs, fs, d, rfl, hd, h.symm⟩
    · cases h
  | _ => cases h

theorem payload_spec {t : Ty} {vn f : String} {i : Nat} {m : MT} (h : I.payloadField (.owned t) vn f = some (i, m)) :
    ∃ vs k v, I.tagged (.owned t) = some vs ∧ indexIn vn (vs.map (·.name)) = some k ∧ vs[k]? = some v ∧
      indexIn f (v.fields.map (·.name)) = some i ∧
      (((I.cells.variants t)[k]?).bind (·[i]?)).bind partMode = some m := by
  unfold payloadField at h
  obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨us, hus, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  refine ⟨vs, k, v, hvs, hk, hv, hj, ?_⟩
  rw [hus]
  show (us[i]?).bind partMode = _
  rw [hu]
  exact hn

/-! ## The laws -/

/-- A map's row holds entries, and neither fields nor payload fields. -/
theorem entry_alone (ty el : MT) (h : I.chapterSetting.entry ty = some el) :
    I.chapterSetting.element ty = none ∧ (∀ f, I.chapterSetting.field ty f = none) ∧
      ∀ vn f, I.chapterSetting.payloadField ty vn f = none := by
  have h : I.entry ty = some el := h
  cases ty with
  | owned t =>
    have h : (if I.cells.keyed t then (I.cells.elem t).bind partMode else none) = some el := h
    cases keyed : I.cells.keyed t with
    | false => simp [keyed] at h
    | true =>
      have parts : (rowOf I.inv t).parts = .entriesOwned :=
        eq_of_beq (show ((rowOf I.inv t).parts == .entriesOwned) = true from keyed)
      refine ⟨?_, fun f => ?_, fun vn f => ?_⟩
      · show (if I.cells.keyed t then none else (I.cells.elem t).bind partMode) = none
        rw [keyed]
        rfl
      · cases found : I.chapterSetting.field (.owned t) f with
        | none => rfl
        | some x =>
          have fields := (field_spec (i := x.1) (m := x.2) found).1
          rw [parts] at fields
          cases fields
      · cases found : I.chapterSetting.payloadField (.owned t) vn f with
        | none => rfl
        | some x =>
          obtain ⟨vs, _, _, tagged, _⟩ := payload_spec (i := x.1) (m := x.2) found
          have payloads := (tagged_spec tagged).1
          rw [parts] at payloads
          cases payloads
  | _ => cases h

theorem same_ty (a b : MT) (h : I.chapterSetting.sameTy a b = true) : a = b := (MT.same_iff a b).1 h

theorem same_ty_refl (a : MT) : I.chapterSetting.sameTy a a = true := (MT.same_iff a a).2 rfl

theorem referent_no_value (ty u : MT) (w : Owned) (h : I.chapterSetting.referent ty = some u) :
    I.chapterSetting.typed w ty = false := by
  cases ty with
  | owned _ => cases h
  | _ => rfl

theorem int_no_referent (b : Nat) (s : Bool) :
    I.chapterSetting.referent (I.chapterSetting.int b s) = none := rfl

theorem referent_not_reference (ty u : MT) (h : I.chapterSetting.referent ty = some u) :
    I.chapterSetting.referent u = none := by
  cases ty with
  | ref k => cases k <;> (cases h; rfl)
  | owned _ => cases h
  | unread _ => cases h

theorem part_plain (ty el : MT) (part : (∃ f i, I.chapterSetting.field ty f = some (i, el)) ∨
    (∃ vn f i, I.chapterSetting.payloadField ty vn f = some (i, el)) ∨ I.chapterSetting.element ty = some el) :
    I.chapterSetting.referent el = none := by
  suffices is : ∃ t, partMode t = some el by
    obtain ⟨t, is⟩ := is
    rw [(partMode_some is).1]
    rfl
  cases ty with
  | owned t =>
    rcases part with ⟨f, i, h⟩ | ⟨vn, f, i, h⟩ | h
    · obtain ⟨_, _, _, h⟩ := field_spec h
      obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨u, h⟩
    · obtain ⟨_, _, _, _, _, _, _, h⟩ := payload_spec h
      obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨u, h⟩
    · obtain ⟨_, e, _, h⟩ := element_spec h
      exact ⟨e, h⟩
  | ref _ | unread _ =>
    rcases part with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h

theorem int_no_element (b : Nat) (s : Bool) : I.chapterSetting.element (I.chapterSetting.int b s) = none := by
  have none_ : I.cells.elem (.int b s) = none := by
    show L3.slotType I.inv (.int b s) = none
    unfold L3.slotType elementType
    generalize (rowOf I.inv (.int b s)).parts = parts
    cases parts <;> rfl
  show (if _ then none else (I.cells.elem (.int b s)).bind partMode) = none
  rw [none_]
  split <;> rfl

theorem int_no_range (tc : TypeCells MT) (b : Nat) (s : Bool) (cells : I.chapterSetting.rangeCells = some tc) :
    tc.rangeKind (I.chapterSetting.int b s) = none := by
  cases (show some I.cells.overModes = some tc from cells)
  show L3.rowRange I.inv (.int b s) = none
  have plain : ∀ t : Ty, t = .int b s → (rowOf I.inv t).origin = .noOrigin := by
    intro t eq
    unfold rowOf
    split <;> first | rfl | cases eq | simp_all
  unfold L3.rowRange
  rw [plain _ rfl]

theorem range_element (tc : TypeCells MT) (base cell target : MT) (cells : I.chapterSetting.rangeCells = some tc)
    (baseKind : tc.keyed base = false ∨ tc.rangeKind base ≠ none) (stored : tc.elem base = some cell)
    (of_ : I.chapterSetting.element target = some cell) : I.chapterSetting.element base = some cell := by
  cases (show some I.cells.overModes = some tc from cells)
  cases base with
  | ref _ | unread _ => cases stored
  | owned t =>
    have plain : I.cells.keyed t = false := by
      rcases baseKind with plain | kind
      · exact plain
      have origin : (rowOf I.inv t).origin ≠ .noOrigin := by
        intro eq
        refine kind ?_
        show L3.rowRange I.inv t = none
        unfold L3.rowRange
        rw [eq]
      have all := rowOf_all (P := fun r => decide (r.origin = .noOrigin) || !(r.parts == .entriesOwned))
        (by decide +kernel) I.inv t
      show ((rowOf I.inv t).parts == .entriesOwned) = false
      simpa only [decide_eq_false origin, Bool.false_or, Bool.not_eq_true'] using all
    obtain ⟨e, elem, rfl⟩ := Option.map_eq_some_iff.1 (show (I.cells.elem t).map MT.owned = some cell from stored)
    cases target with
    | ref _ | unread _ => cases of_
    | owned u =>
      obtain ⟨_, e', _, mode⟩ := element_spec (show I.element (.owned u) = some (.owned e) from of_)
      cases (partMode_some mode).1
      show (if I.cells.keyed t then none else (I.cells.elem t).bind partMode) = _
      rw [plain, elem]
      exact mode

theorem int_no_field (b : Nat) (s : Bool) (f : String) :
    I.chapterSetting.field (I.chapterSetting.int b s) f = none := by
  show (if (rowOf I.inv (.int b s)).parts == .payloadFieldsOwned then none else none) = none
  split <;> rfl

theorem entries_no_field (ty el : MT) (f : String) (h : I.chapterSetting.entryElement ty = some el) :
    I.chapterSetting.field ty f = none := by
  cases ty with
  | owned t =>
    have h : ((if (rowOf I.inv t).parts == .entriesReached then L3.slotType I.inv t else none).map MT.owned) = some el := h
    show I.field (.owned t) f = none
    cases eq : I.field (.owned t) f with
    | none => rfl
    | some r =>
      obtain ⟨i, m⟩ := r
      have fields := (field_spec eq).1
      by_cases row : ((rowOf I.inv t).parts == .entriesReached) = true
      · rw [eq_of_beq row] at fields
        cases fields
      · rw [ite_eq_right row] at h
        cases h
  | _ => rfl

theorem int_no_payload (b : Nat) (s : Bool) (v f : String) :
    I.chapterSetting.payloadField (I.chapterSetting.int b s) v f = none := rfl

theorem referent_plain (ty u : MT) (h : I.chapterSetting.referent ty = some u) :
    I.chapterSetting.range ty = none ∧ I.chapterSetting.variants ty = none := by
  cases ty with
  | ref r => exact ⟨rfl, rfl⟩
  | _ => cases h

theorem range_ordered (ty : MT) (lo hi : Int) (h : I.chapterSetting.range ty = some (lo, hi)) : lo ≤ hi :=
  MT.range_ordered h

/-- A constant's bounds are the integer it folds to. -/
theorem const_bounds (k : String) (lo hi : Int) (h : I.chapterSetting.constBounds k = some (lo, hi)) :
    ∃ ty z, I.chapterSetting.constant k = some (ty, some z) ∧ lo ≤ z ∧ z ≤ hi := by
  have h' : ((I.consts k).bind fun (_, z) => z.map fun z => (z, z)) = some (lo, hi) := h
  obtain ⟨⟨ty, o⟩, hk, h'⟩ := Option.bind_eq_some_iff.1 h'
  have h' : o.map (fun z => (z, z)) = some (lo, hi) := h'
  obtain ⟨n, hn, eq⟩ := Option.map_eq_some_iff.1 h'
  have eq : (n, n) = (lo, hi) := eq
  subst hn
  cases eq
  exact ⟨ty, _, hk, Int.le_refl _, Int.le_refl _⟩

theorem truth_variants (L : I.Lawful) :
    I.chapterSetting.variants I.chapterSetting.truth = some ["False", "True"] := by
  obtain ⟨own, eq⟩ := L.program
  have bool : I.inv.find? (.prelude "Bool") =
      some { kind := .enum, variants := [{ name := "True" }, { name := "False" }] } := by
    unfold Inventory.find?
    rw [eq]
    rfl
  have row : (rowOf I.inv Ty.bool).parts = .payloadFieldsOwned := by
    show (match I.inv.find? (.prelude "Bool") with
      | some decl => classRow decl
      | none => Rows.struct_).parts = _
    rw [bool]
    rfl
  have tags : I.tagged (.owned Ty.bool) = (I.inv.find? (.prelude "Bool")).map (·.variantsByTag (.prelude "Bool")) := by
    show (if (rowOf I.inv Ty.bool).parts == .payloadFieldsOwned then _ else none) = _
    rw [row]
    rfl
  show (I.tagged (.owned Ty.bool)).map _ = _
  rw [tags, bool]
  rfl

theorem variants_distinct (L : I.Lawful) (ty : MT) (vs : List String)
    (h : I.chapterSetting.variants ty = some vs) : vs.Nodup := by
  have h' : (I.tagged ty).map (·.map (·.name)) = some vs := h
  obtain ⟨ws, hws, eq⟩ := Option.map_eq_some_iff.1 h'
  subst eq
  cases ty with
  | owned t =>
    obtain ⟨_, id, ts, cs, fs, d, _, hd, eq⟩ := tagged_spec hws
    subst eq
    have names := L.variantNames id d hd
    unfold Decl.variantsByTag
    split
    · rw [List.map_reverse]
      exact (List.reverse_perm _).nodup_iff.2 names
    · exact names
  | _ => cases hws

theorem steps_fields (ty : MT) (f : String) (i : Nat) (el : MT) (h : I.chapterSetting.field ty f = some (i, el)) :
    (.field f, el) ∈ I.chapterSetting.partSteps ty := by
  have h' : I.field ty f = some (i, el) := h
  cases ty with
  | owned t =>
    obtain ⟨_, _, ⟨d, hd, hi⟩, _⟩ := field_spec h'
    show (SStep.field f, el) ∈ (I.partNames (.owned t)).filterMap _
    refine List.mem_filterMap.2 ⟨.field f, ?_, ?_⟩
    · unfold partNames
      dsimp only
      rw [hd]
      obtain ⟨g, hg, name⟩ := List.mem_map.1 (List.mem_of_getElem? (indexIn_get hi))
      exact List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by rw [name]⟩)
    · show (I.field (.owned t) f).map _ = _
      rw [h']
      rfl
  | _ => cases h'

theorem steps_payloads (ty : MT) (vn f : String) (i : Nat) (el : MT)
    (h : I.chapterSetting.payloadField ty vn f = some (i, el)) :
    (.payload vn f, el) ∈ I.chapterSetting.partSteps ty := by
  have h' : I.payloadField ty vn f = some (i, el) := h
  cases ty with
  | owned t =>
    obtain ⟨vs, k, v, hvs, hk, hv, hi, _⟩ := payload_spec h'
    obtain ⟨_, id, ts, cs, fs, d, rfl, hd, rfl⟩ := tagged_spec hvs
    show (SStep.payload vn f, el) ∈ (I.partNames (.owned (.named id ts cs fs))).filterMap _
    refine List.mem_filterMap.2 ⟨.payload vn f, ?_, ?_⟩
    · have hd' : I.inv.declOf (.named id ts cs fs) = some d := hd
      unfold partNames
      dsimp only
      rw [hd']
      have named : v.name = vn := by
        have at_ := indexIn_get hk
        rw [List.getElem?_map, hv] at at_
        exact Option.some.inj at_
      obtain ⟨g, hg, name⟩ := List.mem_map.1 (List.mem_of_getElem? (indexIn_get hi))
      exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨v, Decl.mem_variantsByTag (List.mem_of_getElem? hv), List.mem_map.2 ⟨g, hg, by rw [named, name]⟩⟩)
    · show (I.payloadField (.owned (.named id ts cs fs)) vn f).map _ = _
      rw [h']
      rfl
  | _ => cases h'

theorem element_len (ty el : MT) (h : I.chapterSetting.element ty = some el) :
    I.chapterSetting.hasMeasure ty "len" = true := by
  cases ty with
  | owned t =>
    obtain ⟨row, e, el, _⟩ := element_spec h
    change ((I.measureCell (.owned t) "len").isSome &&
      (!(rowOf I.inv t).parts.hasElements || (I.cells.elem t).isSome)) = true
    exact Bool.and_eq_true_iff.2 ⟨elements_len row, by rw [el]; simp⟩
  | _ => cases h

/-- What the type's Measures cell states of a measure holds of the number the
setting reads, in a value of the type or not. -/
theorem measures_law (ty : MT) (m : String) (x y : Term) (f : RelFrame I.chapterSetting.toRelSetting) (w : Owned)
    (z : Int) (_ : evalVal I.chapterSetting.toRelSetting f x = some (Val.ofOwned w))
    (read : I.chapterSetting.measure ty m w = some z)
    (hy : evalVal I.chapterSetting.toRelSetting f y = some (.int z)) :
    ∀ rel ∈ I.chapterSetting.measureFacts ty m x y, evalRel I.chapterSetting.toRelSetting f rel = some true := by
  have read' : (I.measureNat ty m w).map Int.ofNat = some z := read
  obtain ⟨n, hn, eq⟩ := Option.map_eq_some_iff.1 read'
  subst eq
  cases ty with
  | owned t =>
    have lit (c : Nat) : evalVal I.chapterSetting.toRelSetting f (.lit 64 false c) = some (.int c) := rfl
    intro rel mem
    change rel ∈ I.measureFacts (.owned t) m y at mem
    simp only [measureFacts] at mem
    split at mem
    case isFalse => cases mem
    have mem' : rel ∈ ((I.measureCell (.owned t) m).map fun c =>
        c.facts (measuresOf I.inv t) (constCapacityOf t) y).getD [] := mem
    have hn' : ((I.measureCell (.owned t) m).bind fun c =>
        c.read (measuresOf I.inv t) (constCapacityOf t) (I.measurePage t) w) = some n := hn
    cases hc : I.measureCell (.owned t) m with
    | none => rw [hc] at hn'; cases hn'
    | some c =>
      rw [hc] at hn' mem'
      have hn'' : c.read (measuresOf I.inv t) (constCapacityOf t) (I.measurePage t) w = some n := hn'
      have mem'' : rel ∈ c.facts (measuresOf I.inv t) (constCapacityOf t) y := mem'
      have bound : ∀ {i : Nat}, c.part = some i → c ≠ .pageCount → ∃ k, c.bounded (measuresOf I.inv t) (constCapacityOf t) k = n := by
        intro i hi page
        by_cases const : (c = .lenConstant ∨ c = .capConstant) ∧ (constCapacityOf t).isSome = true
        · obtain ⟨kind, given⟩ := const
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 given
          refine ⟨0, ?_⟩
          rw [hb] at hn'' ⊢
          rcases kind with rfl | rfl
          · have hn'' : some b = some n := hn''
            exact Option.some.inj hn''
          · have hn'' : some b = some n := hn''
            exact Option.some.inj hn''
        · have eq : c.read (measuresOf I.inv t) (constCapacityOf t) (I.measurePage t) w =
              (w.numberAt i).map fun k => c.bounded (measuresOf I.inv t) (constCapacityOf t) k := by
            cases hb : constCapacityOf t with
            | none =>
              cases c <;> first
                | exact absurd rfl page
                | (cases hi; rfl)
                | cases hi
            | some b =>
              rw [hb] at const
              cases c <;> first
                | exact absurd rfl page
                | exact absurd ⟨.inl rfl, rfl⟩ const
                | exact absurd ⟨.inr rfl, rfl⟩ const
                | (cases hi; rfl)
                | cases hi
          rw [eq] at hn''
          obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.1 hn''
          exact ⟨k, hk⟩
      cases cap : constCapacityOf t with
      | none =>
        rw [cap] at mem''
        cases c <;> simp [MeasureCell.facts] at mem''
      | some b =>
        rw [cap] at mem'' bound
        have eqFact : (∀ k, c.bounded (measuresOf I.inv t) (some b) k = b) → (∃ i, c.part = some i ∧ c ≠ .pageCount) →
            rel = .cmp .eq y (.lit 64 false b) → evalRel I.chapterSetting.toRelSetting f rel = some true := by
          rintro const ⟨i, hi, page⟩ rfl
          obtain ⟨k, hk⟩ := bound hi page
          rw [const] at hk
          have hk : b = n := hk
          simp only [evalRel, hy, lit, Cmp.eval, hk]
          simp
        have leFact : (∀ k, c.bounded (measuresOf I.inv t) (some b) k ≤ b) → (∃ i, c.part = some i ∧ c ≠ .pageCount) →
            rel = .cmp .le y (.lit 64 false b) → evalRel I.chapterSetting.toRelSetting f rel = some true := by
          rintro least ⟨i, hi, page⟩ rfl
          obtain ⟨k, hk⟩ := bound hi page
          have := least k
          rw [hk] at this
          simp only [evalRel, hy, lit, Cmp.eval, Option.some.injEq, decide_eq_true_eq]
          show (n : Int) ≤ (b : Int)
          omega
        cases c with
        | lenConstant => exact eqFact (fun _ => rfl) ⟨_, rfl, by decide⟩ (by simpa [MeasureCell.facts] using mem'')
        | capConstant => exact eqFact (fun _ => rfl) ⟨_, rfl, by decide⟩ (by simpa [MeasureCell.facts] using mem'')
        | lenExact =>
          by_cases const : (measuresOf I.inv t).contains .capConstant = true
          · refine leFact (fun k => ?_) ⟨_, rfl, by decide⟩ ?_
            · simp only [MeasureCell.bounded, const, ↓reduceIte, Option.map_some, Option.getD_some]
              exact Nat.min_le_right ..
            · simpa only [MeasureCell.facts, const, ↓reduceIte, Option.map_some, Option.toList_some,
                List.mem_singleton] using mem''
          · simp only [MeasureCell.facts, const, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at mem''
        | headBounded =>
          by_cases const : (measuresOf I.inv t).contains .capConstant = true
          · refine leFact (fun k => ?_) ⟨_, rfl, by decide⟩ ?_
            · simp only [MeasureCell.bounded, const, ↓reduceIte, Option.map_some, Option.getD_some]
              exact Nat.min_le_right ..
            · simpa only [MeasureCell.facts, const, ↓reduceIte, Option.map_some, Option.toList_some,
                List.mem_singleton] using mem''
          · simp only [MeasureCell.facts, const, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at mem''
        | _ => simp [MeasureCell.facts] at mem''
  | _ => cases hn

/-- The three laws of the theory step are part L9's. -/
theorem theory_laws :
    (∀ (fs : List Rel) (f : RelFrame I.chapterSetting.toRelSetting), ConstantsRead I.chapterSetting.toRelSetting f →
      I.chapterSetting.theoryContra fs = true → ¬ ∀ r ∈ fs, evalRel I.chapterSetting.toRelSetting f r = some true) ∧
    TheorySup I.chapterSetting ∧
    ∀ (fs : List Rel) (F : Term) (c : Int) (f : RelFrame I.chapterSetting.toRelSetting),
      ConstantsRead I.chapterSetting.toRelSetting f → I.chapterSetting.theorySup fs F = some c →
      (∀ r ∈ fs, evalRel I.chapterSetting.toRelSetting f r = some true) →
      evalRel I.chapterSetting.toRelSetting f (.cmp .le F (.lit 128 true c)) = some true :=
  theoryFieldsSound I.chapterSetting rfl rfl

/-- The setting's history answers as the trace does. -/
theorem reads_trace : ReadsTrace I.chapterSetting ValidityDigest.ofTrace := ValidityDigest.answers

end ChapterInput

theorem chapterInts (I : ChapterInput) : I.chapterSetting.toRelSetting.IntsHaveNoParts := by
  intro b s
  refine ⟨ChapterInput.int_no_field (I := I) b s, ChapterInput.int_no_payload (I := I) b s,
    rfl, rfl, ChapterInput.int_no_element (I := I) b s, fun m => ?_⟩
  have none_ : ((measuresOf I.inv (.int b s)).find? (·.name == m)).isSome = false := by
    unfold measuresOf rowOf
    split <;> first | rfl | contradiction
  change (((measuresOf I.inv (.int b s)).find? (·.name == m)).isSome && I.measureReady (.int b s)) = false
  rw [none_, Bool.false_and]

end Kernel
