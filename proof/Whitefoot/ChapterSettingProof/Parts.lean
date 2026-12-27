import Whitefoot.ChapterSetting
import Whitefoot.ObligationProblem.TheoryProof
import Whitefoot.StateProof.JoinParts
import Whitefoot.TypeProof.ActualCells
import Whitefoot.ValidityDigestProof

/-!
# The laws of the chapters' setting on types and parts

What a row of the type property table says of a type's parts and measures
decides which steps a type has (`rowOf_all`): a type with elements has neither
fields nor variants, and one with fields or variants has no measure. The laws
of `StateLaws` proved here are of `ChapterInput.chapterSetting` over every
input that is `ChapterInput.Lawful`; `Layout.lean` proves those of slots and
words.
-/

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

/-- Whether a Parts cell gives a type elements. -/
def PartsCell.hasElements : PartsCell → Bool
  | .elementsOwned | .elementsReached => true
  | _ => false

/-- Whether a Parts cell gives a type fields, its content or payload fields. -/
def PartsCell.hasFields : PartsCell → Bool
  | .contentOwned | .fieldsOwned | .payloadFieldsOwned => true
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

namespace ChapterInput

open StateProof.Parts (indexIn_get)

variable {I : ChapterInput}

/-- What the program's records owe the laws: its inventory is the prelude's,
the hosts' and its own declarations; no enum declares a variant twice, and no
struct or variant a field [TYPE-6]; and a constant's name holds none of the
characters the names of a state's symbols have. A row leaves in its windows what
its record's effect row does not write (`RowKeeps`): the setting takes `rowOp`,
`rowStored`, `rowRefs` and the written entries as inputs, so this is owed where
they are filled. -/
structure Lawful (I : ChapterInput) : Prop where
  program : L3.ProgramInventory I.inv
  variantNames : ∀ id d, I.inv.find? id = some d → (d.variants.map (·.name)).Nodup
  fieldNames : ∀ id d, I.inv.find? id = some d →
    (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup
  constNames : ∀ x, (I.consts x).isSome = true → ∀ c ∈ x.toList, c ∉ [' ', '#', '?', '^', '&']
  rowKeeps : RowKeeps I.chapterSetting

/-! ## Which types have which parts -/

theorem partMode_some {t : Ty} {m : MT} (h : partMode t = some m) : m = .owned t ∧ m.isRun = false := by
  cases t <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | cases h

theorem element_spec {t : Ty} {el : MT} (h : I.element (.owned t) = some el) :
    (rowOf I.inv t).parts.hasElements = true ∧ ∃ e, I.cells.elem t = some e ∧ partMode e = some el := by
  have h' : (if ((rowOf I.inv t).parts == .entriesOwned ||
      (if (rowOf I.inv t).parts == .entriesReached then L3.slotType I.inv t else none).isSome) = true
      then none else (L3.slotType I.inv t).bind partMode) = some el := h
  by_cases no : ((rowOf I.inv t).parts == .entriesOwned ||
      (if (rowOf I.inv t).parts == .entriesReached then L3.slotType I.inv t else none).isSome) = true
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
    | entriesReached => simp [he] at no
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

theorem same_ty (a b : MT) (h : I.chapterSetting.sameTy a b = true) : a = b := (MT.same_iff a b).1 h

theorem same_ty_refl (a : MT) : I.chapterSetting.sameTy a a = true := (MT.same_iff a a).2 rfl

theorem int_no_referent (b : Nat) (s : Bool) :
    I.chapterSetting.referent (I.chapterSetting.int b s) = none := rfl

theorem int_no_element (b : Nat) (s : Bool) : I.chapterSetting.element (I.chapterSetting.int b s) = none := by
  have none_ : I.cells.elem (.int b s) = none := by
    show L3.slotType I.inv (.int b s) = none
    unfold L3.slotType elementType
    generalize (rowOf I.inv (.int b s)).parts = parts
    cases parts <;> rfl
  show (if _ then none else (I.cells.elem (.int b s)).bind partMode) = none
  rw [none_]
  split <;> rfl

theorem int_no_field (b : Nat) (s : Bool) (f : String) :
    I.chapterSetting.field (I.chapterSetting.int b s) f = none := by
  show (if (rowOf I.inv (.int b s)).parts == .payloadFieldsOwned then none else none) = none
  split <;> rfl

theorem int_no_payload (b : Nat) (s : Bool) (v f : String) :
    I.chapterSetting.payloadField (I.chapterSetting.int b s) v f = none := rfl

theorem referent_plain (ty u : MT) (h : I.chapterSetting.referent ty = some u) :
    I.chapterSetting.range ty = none ∧ I.chapterSetting.variants ty = none := by
  cases ty with
  | ref r => exact ⟨rfl, rfl⟩
  | _ => cases h

theorem range_ordered (ty : MT) (lo hi : Int) (h : I.chapterSetting.range ty = some (lo, hi)) : lo ≤ hi := by
  have h' : MT.range ty = some (lo, hi) := h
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

/-- A value of an enum is one of its variants: its row has payload fields and
no other part, and the tag is below their number. -/
theorem variants_law (w : Owned) (ty : MT) (vs : List String) (typed : I.chapterSetting.typed w ty = true)
    (h : I.chapterSetting.variants ty = some vs) : ∃ hp t ps, w = .agg hp t ps ∧ t < vs.length := by
  have h' : (I.tagged ty).map (·.map (·.name)) = some vs := h
  obtain ⟨ws, hws, eq⟩ := Option.map_eq_some_iff.1 h'
  subst eq
  cases ty with
  | owned t =>
    obtain ⟨parts, id, ts, cs, fs, d, rfl, hd, rfl⟩ := tagged_spec hws
    have typed' : I.typed w (.owned (.named id ts cs fs)) = true := typed
    unfold ChapterInput.typed at typed'
    rw [Bool.and_eq_true] at typed'
    have fit := typed'.2
    have fields : (rowOf I.inv (.named id ts cs fs)).parts.hasFields = true := by rw [parts]; rfl
    cases w with
    | agg hp tag ps =>
      refine ⟨hp, tag, ps, rfl, ?_⟩
      unfold proper at fit
      simp only [elem_none fields] at fit
      rw [parts] at fit
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at fit
      obtain ⟨us, hus, _⟩ := (Option.any_eq_true _ _).1 fit.2
      have lt := (List.getElem?_eq_some_iff.1 hus).1
      have len : (I.cells.variants (.named id ts cs fs)).length = (d.variantsByTag id).length := by
        show (L3.payloadTypes I.inv (.named id ts cs fs)).length = _
        have hd' : I.inv.declOf (.named id ts cs fs) = some d := hd
        unfold L3.payloadTypes
        rw [parts, hd']
        simp
      rw [List.length_map]
      omega
    | handle o =>
      unfold proper at fit
      have no : I.cells.handle (.named id ts cs fs) = false := payload_no_handle parts
      rw [no] at fit
      cases fit
    | keyed s => cases fit
    | int b s z =>
      unfold proper at fit
      dsimp only at fit
      rw [show (Ty.named id ts cs fs == Ty.int b s) = false from rfl] at fit
      cases fit
    | float b x =>
      unfold proper at fit
      dsimp only at fit
      rw [show (Ty.named id ts cs fs == Ty.float b) = false from rfl] at fit
      cases fit
    | unit =>
      unfold proper at fit
      dsimp only at fit
      rw [show (Ty.named id ts cs fs == Ty.unit) = false from rfl] at fit
      cases fit
  | _ => cases hws

/-- Only a declared type and a run have elements. -/
theorem scalar_elem {inv : Inventory} {t : Ty} (named : ∀ id ts cs fs, t ≠ .named id ts cs fs)
    (run : ∀ paged e, t ≠ .run paged e) : L3.slotType inv t = none := by
  unfold L3.slotType elementType
  generalize (rowOf inv t).parts = parts
  cases t with
  | named id ts cs fs => exact absurd rfl (named id ts cs fs)
  | run paged e => exact absurd rfl (run paged e)
  | _ => cases parts <;> rfl

/-- A value of a declared type that is no handle is an aggregate. -/
theorem named_aggregate {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {a : Owned}
    (typed : I.chapterSetting.typed a (.owned (.named id ts cs fs)) = true)
    (no : L3.rowHandle I.inv (.named id ts cs fs) = false) : ∃ hp tag ps, a = .agg hp tag ps := by
  have typed' : I.typed a (.owned (.named id ts cs fs)) = true := typed
  unfold ChapterInput.typed at typed'
  rw [Bool.and_eq_true] at typed'
  have fit := typed'.2
  cases a with
  | agg hp tag ps => exact ⟨hp, tag, ps, rfl⟩
  | handle o =>
    unfold proper at fit
    have none_ : I.cells.handle (.named id ts cs fs) = false := no
    rw [none_] at fit
    cases fit
  | keyed s => cases fit
  | int b s z =>
    unfold proper at fit
    dsimp only at fit
    rw [show (Ty.named id ts cs fs == Ty.int b s) = false from rfl] at fit
    cases fit
  | float b x =>
    unfold proper at fit
    dsimp only at fit
    rw [show (Ty.named id ts cs fs == Ty.float b) = false from rfl] at fit
    cases fit
  | unit =>
    unfold proper at fit
    dsimp only at fit
    rw [show (Ty.named id ts cs fs == Ty.unit) = false from rfl] at fit
    cases fit

/-- A part a step reaches in a value is a part of an aggregate: a field and a payload field
of the value, and an element of the storage in it that holds its slots. -/
theorem part_inside (ty el : MT) (a : Owned) (s : ObservationStep) (p : Path)
    (typed : I.chapterSetting.typed a ty = true) (part : s.part I.chapterSetting a ty = some (p, el)) :
    a.partAt p = true := by
  cases s with
  | field f =>
    obtain ⟨⟨i, m⟩, field, eq⟩ := Option.map_eq_some_iff.1
      (show (I.field ty f).map (fun e => ([e.1], e.2)) = some (p, el) from part)
    cases eq
    cases ty with
    | owned t =>
      obtain ⟨fields, _, ⟨d, hd, _⟩, _⟩ := field_spec field
      cases t with
      | named id ts cs fs =>
        obtain ⟨_, _, _, rfl⟩ := named_aggregate typed (parts_no_handle (by rw [fields]; rfl))
        rfl
      | _ => cases hd
    | _ => cases field
  | payload vn f =>
    simp only [ObservationStep.part] at part
    split at part
    · next variants _ =>
      split at part
      · cases part
        obtain ⟨_, _, _, rfl, _⟩ := variants_law a ty _ typed variants
        rfl
      · cases part
    · cases part
  | index z =>
    simp only [ObservationStep.part] at part
    split at part
    · next e k element _ =>
      cases part
      cases ty with
      | owned t =>
        have element : I.element (.owned t) = some el := element
        obtain ⟨elements, inner, elem, _⟩ := element_spec element
        have unkeyed : I.cells.keyed t = false := by
          unfold ChapterInput.element at element
          dsimp only at element
          split at element
          · cases element
          · next no =>
            rw [Bool.not_eq_true, Bool.or_eq_false_iff] at no
            exact no.1
        cases t with
        | named id ts cs fs =>
          obtain ⟨hp, tag, ps, rfl⟩ := named_aggregate typed
            (parts_no_handle (by rw [elements, Bool.or_true]))
          have typed' : I.typed (.agg hp tag ps) (.owned (.named id ts cs fs)) = true := typed
          unfold ChapterInput.typed at typed'
          rw [Bool.and_eq_true] at typed'
          have fit := typed'.2
          unfold proper at fit
          simp only [elem, unkeyed, Bool.false_and, Bool.and_eq_true] at fit
          have fit := fit.2
          split at fit
          · cases fit
          · show Owned.partAt _ [Layout.slots, k] = true
            rfl
          · cases fit
        | run _ _ => cases typed
        | int b s =>
          have none_ : L3.slotType I.inv (.int b s) = none :=
            scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
          have some_ : L3.slotType I.inv (.int b s) = some inner := elem
          rw [none_] at some_
          cases some_
        | float b =>
          have none_ : L3.slotType I.inv (.float b) = none :=
            scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
          have some_ : L3.slotType I.inv (.float b) = some inner := elem
          rw [none_] at some_
          cases some_
        | unit =>
          have none_ : L3.slotType I.inv (.unit) = none :=
            scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
          have some_ : L3.slotType I.inv (.unit) = some inner := elem
          rw [none_] at some_
          cases some_
        | param k =>
          have none_ : L3.slotType I.inv (.param k) = none :=
            scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
          have some_ : L3.slotType I.inv (.param k) = some inner := elem
          rw [none_] at some_
          cases some_
      | _ => cases element
    · cases part
  | _ => cases part

theorem element_len (ty el : MT) (h : I.chapterSetting.element ty = some el) :
    I.chapterSetting.hasMeasure ty "len" = true := by
  cases ty with
  | owned t => exact elements_len (element_spec h).1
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
    have mem' : rel ∈ ((I.measureCell (.owned t) m).map fun c =>
        c.facts (measuresOf I.inv t) (constCapacityOf t) y).getD [] := mem
    have hn' : ((I.measureCell (.owned t) m).bind fun c =>
        c.read (measuresOf I.inv t) (constCapacityOf t) (I.cells.pageSize t) w) = some n := hn
    cases hc : I.measureCell (.owned t) m with
    | none => rw [hc] at hn'; cases hn'
    | some c =>
      rw [hc] at hn' mem'
      have hn'' : c.read (measuresOf I.inv t) (constCapacityOf t) (I.cells.pageSize t) w = some n := hn'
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
        · have eq : c.read (measuresOf I.inv t) (constCapacityOf t) (I.cells.pageSize t) w =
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
end Kernel
