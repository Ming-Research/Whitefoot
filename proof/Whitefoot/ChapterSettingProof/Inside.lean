import Whitefoot.ChapterSettingProof.Values
import Whitefoot.ChapterSettingProof.Windows

/-!
# Paths to parts of typed values

A field or payload steps into an aggregate. The slots of an indexed
value are themselves in an aggregate, as the fit of the value requires.
-/

namespace Kernel.ChapterInput

variable {I : ChapterInput}

/-- A successful word read rules out the empty aggregate of an unapplied
storage type. The shape and header constrain the words of this very value. -/
theorem runtime_words {t : Ty} {w : Owned} {i n : Nat}
    (runtime : (measuresOf I.inv t).contains .capExact = true)
    (typed : I.typed w (.owned t) = true) (read : w.numberAt i = some n) :
    ∃ l c d, w.numberAt Layout.len = some l ∧ w.numberAt Layout.cap = some c ∧
      w.numberAt Layout.head = some d ∧ l ≤ c ∧ d ≤ c := by
  have rows := rowOf_all (P := fun r => !(r.measures.filter (· != .noMeasure)).contains .capExact ||
    (decide (r.parts = .elementsOwned) && !r.subscript.contains .segmentOffset &&
      !r.measures.contains .bytesBounded)) (by decide +kernel) I.inv t
  unfold measuresOf at runtime
  simp only [runtime, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at rows
  obtain ⟨⟨parts, seg⟩, keys⟩ := rows
  have noFields : (rowOf I.inv t).parts.hasFields = false := by rw [parts]; rfl
  have keyed : I.cells.keyed t = false := by
    show ((rowOf I.inv t).parts == .entriesOwned) = false
    rw [parts]; rfl
  have fit : fitsF I.cells (w.size + 1) t w [] = true := typed
  cases w with
  | keyed _ => simp [fitsF] at fit
  | agg heap tag ps =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at fit
    obtain ⟨⟨_, _, node⟩, inner⟩ := fit
    have header := (Bool.and_eq_true_iff.1 node).2
    cases el : I.cells.elem t with
    | none =>
      have ks : I.cells.keySet t = false := keys
      rw [el] at inner
      simp only [no_variants noFields, ks, no_fields noFields, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at inner
      cases ps with
      | nil => cases i <;> cases read
      | _ => cases inner
    | some e =>
      rw [el] at inner header
      rw [keyed] at inner header
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at inner
      obtain ⟨shape, _, words⟩ := inner
      obtain ⟨l,c,d,hl,hc,hd,_,_,rfl⟩ := words_there (heap := heap) (tag := tag) words
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sh,st,xs,after,eq⟩ :=
        letI := Ty.decEq
        window_form shape
      cases eq
      have fill := (letI := Ty.decEq; window_iff.1 shape).1.2.1
      have unseg : I.cells.segmented t = false := seg
      unfold filledEnd at fill
      rw [unseg] at fill
      have head : headerFits I.cells t (.full (.int 64 false l) (.full (.int 64 false c)
          (.full (.int 64 false d) (.full (.agg sh st xs) after)))) = true := header
      simp only [headerFits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at head
      exact ⟨_, _, _, Owned.wordAt_number hl, Owned.wordAt_number hc, Owned.wordAt_number hd,
        fill, by rcases head.1.1.2 with rfl | ⟨_, lt⟩ <;> omega⟩
  | _ => cases read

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
  have fit := proper_of_typed typed'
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
          · next no => exact Bool.eq_false_iff.2 no
        cases t with
        | named id ts cs fs =>
          obtain ⟨hp, tag, ps, rfl⟩ := named_aggregate typed
            (parts_no_handle (by rw [elements, Bool.or_true]))
          have typed' : I.typed (.agg hp tag ps) (.owned (.named id ts cs fs)) = true := typed
          have fit := proper_of_typed typed'
          unfold proper at fit
          simp only [elem, unkeyed, Bool.false_and, Bool.and_eq_true] at fit
          have fit := fit.2
          split at fit
          · cases fit
          · show Owned.partAt _ [Layout.slots, k] = true
            rfl
          · cases fit
        | run paged e =>
          have no : true = false := typed_no_run (I := I) (ty := .owned (.run paged e)) typed
          cases no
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

end Kernel.ChapterInput
