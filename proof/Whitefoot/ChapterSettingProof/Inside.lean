module

public import Whitefoot.ChapterSettingProof.Values
public import Whitefoot.ChapterSettingProof.Windows

/-!
# Paths to parts of typed values

A field or payload steps into an aggregate. The slots of an indexed
value are themselves in an aggregate, as the fit of the value requires.
-/

@[expose] public section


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
      simp only [no_variants noFields, ks, no_fields noFields,
        Bool.false_eq_true] at inner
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


/-- A value with fields is a struct, and a value with elements and the storage of its slots
hold no variant either, so the tag of each is 0. -/
theorem plain_tags (L : I.Lawful) (ty el : MT) (a : Owned) (typed : I.chapterSetting.typed a ty = true) :
    ((∃ f i, I.chapterSetting.field ty f = some (i, el)) → a.tag? = some 0) ∧
    (I.chapterSetting.element ty = some el → ∀ (k : Nat) (r : Path) (i : Nat) (s : Path),
      I.chapterSetting.toRelSetting.slotPath ty k = r ++ i :: s → (a.at? r).bind Owned.tag? = some 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, i, field⟩
    have field : I.field ty f = some (i, el) := field
    cases ty with
    | owned t =>
      obtain ⟨fields, no, ⟨d, hd, _⟩, _⟩ := field_spec field
      cases t with
      | named id ts cs fs =>
        obtain ⟨hp, tag, ps, rfl⟩ := named_aggregate typed (parts_no_handle (by rw [fields]; rfl))
        have typed' : I.typed (.agg hp tag ps) (.owned (.named id ts cs fs)) = true := typed
        have fit := proper_of_typed typed'
        unfold proper at fit
        simp only [elem_none fields, struct_variants L.plain hd no, List.isEmpty_nil, ↓reduceIte,
          Bool.and_eq_true] at fit
        exact congrArg some (eq_of_beq fit.1.1.2)
      | _ => cases hd
    | _ => cases field
  · intro element k r i s split_
    have element : I.element ty = some el := element
    cases ty with
    | owned t =>
      obtain ⟨elements, inner, elem, _⟩ := element_spec element
      have unkeyed : I.cells.keyed t = false := by
        unfold ChapterInput.element at element
        dsimp only at element
        split at element
        · cases element
        · next no => exact Bool.eq_false_iff.2 no
      cases t with
      | named id ts cs fs =>
        obtain ⟨hp, tag, ps, rfl⟩ := named_aggregate typed (parts_no_handle (by rw [elements, Bool.or_true]))
        have typed' : I.typed (.agg hp tag ps) (.owned (.named id ts cs fs)) = true := typed
        have fit := proper_of_typed typed'
        unfold proper at fit
        simp only [elem, unkeyed, Bool.false_and, Bool.and_eq_true] at fit
        obtain ⟨⟨top, _⟩, fit⟩ := fit
        have split_ : [Layout.slots, k] = r ++ i :: s := split_
        cases r with
        | nil => simpa only [Owned.at?, Option.bind_some, Owned.tag?, Option.some.injEq] using eq_of_beq top
        | cons x r =>
          obtain ⟨rfl, rest⟩ := List.cons.inj split_
          cases r with
          | nil =>
            split at fit
            · cases fit
            · simp only [Bool.and_eq_true] at fit
              exact congrArg some (eq_of_beq fit.1.1.2)
            · cases fit
          | cons y r =>
            have none_ := (List.cons.inj rest).2
            simp at none_
      | run paged e =>
        have no : true = false := typed_no_run (I := I) (ty := .owned (.run paged e)) typed
        cases no
      | int b s =>
        have none_ : L3.slotType I.inv (.int b s) = none :=
          scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
        cases none_.symm.trans elem
      | float b =>
        have none_ : L3.slotType I.inv (.float b) = none :=
          scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
        cases none_.symm.trans elem
      | unit =>
        have none_ : L3.slotType I.inv .unit = none :=
          scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
        cases none_.symm.trans elem
      | param k =>
        have none_ : L3.slotType I.inv (.param k) = none :=
          scalar_elem (fun _ _ _ _ is_ => by cases is_) fun _ _ is_ => by cases is_
        cases none_.symm.trans elem
    | _ => cases element

private theorem runtime_cells {t : Ty} (h : (measuresOf I.inv t).contains .capExact = true) :
    I.measureCell (.owned t) "cap" = some .capExact ∧
    I.measureCell (.owned t) "len" = some .lenExact ∧
    (measuresOf I.inv t).contains .capConstant = false := by
  have rows := rowOf_all (P := fun r =>
    let ms := r.measures.filter (· != .noMeasure)
    !ms.contains .capExact ||
      (decide (ms.find? (·.name == "cap") = some .capExact) &&
       decide (ms.find? (·.name == "len") = some .lenExact) && !ms.contains .capConstant))
    (by decide +kernel) I.inv t
  unfold measuresOf at h
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at rows
  exact ⟨rows.1.1, rows.1.2, rows.2⟩

private theorem page_runtime {t : Ty} {m : String} (h : I.measureCell (.owned t) m = some .pageCount) :
    (measuresOf I.inv t).contains .capExact = true := by
  have mem : MeasureCell.pageCount ∈ measuresOf I.inv t := List.mem_of_find?_eq_some h
  have rows := rowOf_all (P := fun r =>
    let ms := r.measures.filter (· != .noMeasure)
    !ms.contains .pageCount || ms.contains .capExact) (by decide +kernel) I.inv t
  change (!(measuresOf I.inv t).contains .pageCount || (measuresOf I.inv t).contains .capExact) = true at rows
  rw [List.contains_iff_mem.2 mem] at rows
  exact rows

theorem linked_measures (ty : MT) (m : String) (x y : Term) (f : RelFrame I.chapterSetting.toRelSetting)
    (w : Owned) (z : Int) (read : I.chapterSetting.measure ty m w = some z)
    (hy : evalVal I.chapterSetting.toRelSetting f y = some (.int z)) (typed : I.typed w ty = true)
    (agree : ∀ k v, I.chapterSetting.measure ty k w = some v →
      evalVal I.chapterSetting.toRelSetting f (.measure x k) = some (.int v)) :
    ∀ r ∈ (I.measureLink ty m).relations x y, evalRel I.chapterSetting.toRelSetting f r = some true := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 (show (I.measureNat ty m w).map Int.ofNat = some z from read)
  cases ty with
  | owned t =>
    have capRead (rt : (measuresOf I.inv t).contains .capExact = true)
        (c : Nat) (hc : w.numberAt Layout.cap = some c) :
        evalVal I.chapterSetting.toRelSetting f (.measure x "cap") = some (.int c) := by
      apply agree
      change (I.measureNat (.owned t) "cap" w).map Int.ofNat = _
      simp only [measureNat, (runtime_cells rt).1, Option.bind_some, MeasureCell.read,
        MeasureCell.part, MeasureCell.bounded, hc, Option.map_some]
      rfl
    intro r hr
    simp only [measureNat] at hn
    simp only [measureLink] at hr
    split at hr
    case isFalse => cases hr
    cases cell : I.measureCell (.owned t) m with
    | none => rw [cell] at hn; cases hn
    | some a =>
      rw [cell] at hn hr
      cases a with
      | lenExact | headBounded =>
        by_cases rt : (measuresOf I.inv t).contains .capExact = true
        · simp only [rt, ↓reduceIte, MeasureLink.relations, List.mem_singleton] at hr
          subst r
          simp only [Option.bind_some, MeasureCell.read, MeasureCell.part, MeasureCell.bounded,
            (runtime_cells rt).2.2, Bool.false_eq_true, ↓reduceIte] at hn
          obtain ⟨k, hn, heq⟩ := Option.map_eq_some_iff.1 hn
          change k = n at heq
          subst k
          obtain ⟨l,c,d,hl,hc,hd,le,de⟩ := runtime_words rt typed hn
          have bound : n ≤ c := by
            first
            | have b : MeasureCell.Bounds (some c) l l .lenExact := by
                intro k eq; cases eq; exact le
              rw [hl] at hn
              exact Option.some.inj hn ▸ b c rfl
            | have b : MeasureCell.Bounds (some c) l d .headBounded := by
                intro k eq; cases eq; exact de
              rw [hd] at hn
              exact Option.some.inj hn ▸ b c rfl
          simp only [evalRel, hy, capRead rt c hc, Cmp.eval, Option.some.injEq, decide_eq_true_eq, Int.ofNat_eq_natCast]
          omega
        · simp only [rt, Bool.false_eq_true, ↓reduceIte, MeasureLink.relations, List.not_mem_nil] at hr
      | pageCount =>
        have rt := page_runtime cell
        have hn' : (w.numberAt Layout.len).map (pageCount (I.measurePage t)) = some n := hn
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hn'
        have len := agree "len" (Int.ofNat l) (by
          change (I.measureNat (.owned t) "len" w).map Int.ofNat = _
          simp only [measureNat, (runtime_cells rt).2.1, Option.bind_some, MeasureCell.read,
            MeasureCell.part, MeasureCell.bounded, (runtime_cells rt).2.2, Bool.false_eq_true,
            ↓reduceIte, hl, Option.map_some])
        have zero : evalVal I.chapterSetting.toRelSetting f (.lit 64 false 0) = some (.int 0) := rfl
        obtain ⟨empty, positive, le⟩ := measurePage_bounds (I := I) t l
        simp only [MeasureLink.relations, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simp only [evalRel, hy, len, zero, Cmp.eval, Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] <;>
          omega
      | _ => cases hr
  | _ => cases typed

end Kernel.ChapterInput
