module

public import Whitefoot.ChapterSettingProof.Parts

/-!
# The laws of the chapters' setting on slots and words

The laws hold of every value, one that is none of its type too. A slot lies
under the part that holds the slots and a word of the layout is another part
(`lookupPaths_words`), and the run a range projects has no word at all. What a
lookup finds is a function of the words `lookupPaths` lists, the number of
parts and the type (`slot_eq`, `rowSlots_eq`, `measureNat_eq`).
-/

@[expose] public section


namespace Kernel

/-! ## Paths that part at their first step -/

theorem pathsApart_ne {i j : Nat} (h : i ≠ j) (p q : Path) : pathsApart (i :: p) (j :: q) = true := by
  have h1 : (i == j) = false := by simpa using h
  have h2 : (j == i) = false := by simpa using Ne.symm h
  simp [pathsApart, List.isPrefixOf, h1, h2]

theorem pathsApart_cons (i : Nat) (p q : Path) : pathsApart (i :: p) (i :: q) = pathsApart p q := by
  simp [pathsApart, List.isPrefixOf]

/-! ## What a reading of a word depends on -/

theorem Owned.numberAt_eq {a b : Owned} {i : Nat} (h : a.at? [i] = b.at? [i]) : a.numberAt i = b.numberAt i := by
  unfold Owned.numberAt
  rw [h]

theorem Owned.wordAt_eq {a b : Owned} {i : Nat} (h : a.at? [i] = b.at? [i]) : a.wordAt i = b.wordAt i := by
  unfold Owned.wordAt
  rw [h]

theorem MeasureCell.read_eq {cells : List MeasureCell} {cap : Option Nat} {page : Nat} {a b : Owned} {c : MeasureCell}
    (words : ∀ i, c.part = some i → a.at? [i] = b.at? [i]) (count : a.partCount = b.partCount) :
    c.read cells cap page a = c.read cells cap page b := by
  have num : ∀ i, c.part = some i → a.numberAt i = b.numberAt i := fun i hi => Owned.numberAt_eq (words i hi)
  cases c with
  | runLen =>
    show some _ = some _
    rw [count]
  | noMeasure => rfl
  | pageCount =>
    show Option.map _ (a.numberAt Layout.len) = Option.map _ (b.numberAt Layout.len)
    rw [num _ rfl]
  | lenConstant =>
    show cap.or (Option.map _ (a.numberAt Layout.len)) = cap.or (Option.map _ (b.numberAt Layout.len))
    rw [num _ rfl]
  | capConstant =>
    show cap.or (Option.map _ (a.numberAt Layout.cap)) = cap.or (Option.map _ (b.numberAt Layout.cap))
    rw [num _ rfl]
  | lenExact | lenBounded =>
    show Option.map _ (a.numberAt Layout.len) = Option.map _ (b.numberAt Layout.len)
    rw [num _ rfl]
  | capExact | bytesBounded =>
    show Option.map _ (a.numberAt Layout.cap) = Option.map _ (b.numberAt Layout.cap)
    rw [num _ rfl]
  | headBounded =>
    show Option.map _ (a.numberAt Layout.head) = Option.map _ (b.numberAt Layout.head)
    rw [num _ rfl]

/-- Whether an offset lies below a length. -/
def offsetBelow (z : Int) (n : Nat) : Bool := decide (0 ≤ z ∧ z.toNat < n)

theorem Owned.numberAt_admits (w : Owned) (i : Nat) (z : Int) :
    (w.numberAt i).any (offsetBelow z) = lengthAdmits (w.at? [i]) z := by
  unfold Owned.numberAt lengthAdmits
  cases w.at? [i] with
  | none => rfl
  | some x =>
    cases x with
    | int b s n =>
      show Option.any (offsetBelow z) (if 0 ≤ n then some n.toNat else none) = decide (0 ≤ z ∧ z < n)
      by_cases h : 0 ≤ n
      · rw [ite_eq_left h]
        show decide (0 ≤ z ∧ z.toNat < n.toNat) = _
        exact decide_eq_decide.2 (by omega)
      · rw [ite_eq_right h]
        exact (decide_eq_false (by omega)).symm
    | _ => rfl

/-- A length admits the same offsets in two values whose words for it do. -/
theorem MeasureCell.read_admits {cells : List MeasureCell} {cap : Option Nat} {page : Nat} {a b : Owned}
    {c : MeasureCell} {z : Int} (len : c.name = "len") (count : a.partCount = b.partCount)
    (admit : ∀ i, c.part = some i → lengthAdmits (a.at? [i]) z = lengthAdmits (b.at? [i]) z) :
    (c.read cells cap page a).any (offsetBelow z) = (c.read cells cap page b).any (offsetBelow z) := by
  have words {f : Nat → Nat} {q : Bool} (bound : ∀ n, offsetBelow z (f n) = (offsetBelow z n && q))
      (admit : lengthAdmits (a.at? [Layout.len]) z = lengthAdmits (b.at? [Layout.len]) z) :
      ((a.numberAt Layout.len).map f).any (offsetBelow z) = ((b.numberAt Layout.len).map f).any (offsetBelow z) := by
    have each (w : Owned) :
        ((w.numberAt Layout.len).map f).any (offsetBelow z) = (lengthAdmits (w.at? [Layout.len]) z && q) := by
      rw [← Owned.numberAt_admits]
      cases w.numberAt Layout.len with
      | none => rfl
      | some n => exact bound n
    rw [each, each, admit]
  have whole (n : Nat) : offsetBelow z n = (offsetBelow z n && true) := (Bool.and_true _).symm
  cases c with
  | runLen =>
    show (some a.partCount).any _ = (some b.partCount).any _
    rw [count]
  | lenBounded => exact words (f := fun n => n) whole (admit _ rfl)
  | lenConstant =>
    cases cap with
    | none => exact words (f := fun n => n) whole (admit _ rfl)
    | some m => rfl
  | lenExact =>
    refine words (f := fun n => MeasureCell.bounded cells cap n .lenExact) (q := (cap.all fun m =>
      !cells.contains .capConstant || decide (z.toNat < m))) (fun n => ?_) (admit _ rfl)
    show offsetBelow z (if cells.contains .capConstant = true then (cap.map (min n)).getD n else n) = _
    by_cases const : cells.contains .capConstant = true
    · rw [ite_eq_left const, const]
      cases cap with
      | none => exact whole n
      | some m =>
        show decide (0 ≤ z ∧ z.toNat < min n m) = (decide (0 ≤ z ∧ z.toNat < n) && decide (z.toNat < m))
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    · rw [ite_eq_right const, Bool.eq_false_iff.2 const]
      cases cap <;> exact whole n
  | _ => exact absurd len (by decide)

/-- The element total of an aggregate, by the parts it reads. -/
theorem storedTotal_at (h : Bool) (t : Nat) (ps : Parts) :
    storedTotal (.agg h t ps) = ((Owned.agg h t ps).at? [Layout.len]).bind fun _ =>
      match (Owned.agg h t ps).at? [Layout.cap] with
      | some (.int _ _ n) => some n.toNat
      | _ => none := by
  unfold Layout.len Layout.cap
  cases ps with
  | nil => rfl
  | vacant r => rfl
  | full v r =>
    cases r with
    | nil => simp [storedTotal, Owned.at?, Parts.get?]
    | vacant r => simp [storedTotal, Owned.at?, Parts.get?]
    | full w r => cases w <;> simp [storedTotal, Owned.at?, Parts.get?]

/-- The boundaries stay where the slots are hidden from their reader. -/
theorem metadata_at (h : Bool) (t : Nat) (ps : Parts) :
    (L3.segmentMetadata (.agg h t ps)).at? [Layout.bounds] = (Owned.agg h t ps).at? [Layout.bounds] := by
  have edit : (Owned.agg h t ps).setAt [Layout.slots] none = (ps.set? Layout.slots none).map (Owned.agg h t) := rfl
  unfold L3.segmentMetadata
  rw [edit]
  cases hs : ps.set? Layout.slots none with
  | none => rfl
  | some qs =>
    have get := WinFacts.get?_set?_ne ps Layout.slots none qs Layout.bounds hs (by decide)
    show (Owned.agg h t qs).at? [Layout.bounds] = _
    simp only [Owned.at?, get]

private theorem bind_present {α β : Type} {x y : Option α} {r : Option β} (h : x.isSome = y.isSome) :
    (x.bind fun _ => r) = y.bind fun _ => r := by
  cases x <;> cases y <;> first
    | rfl
    | simp at h

/-- The extent of a segment reads of the length only that there is a word. -/
theorem segmentExtent_eq {a b : Owned} (tag : a.tag? = b.tag?)
    (len : (a.at? [Layout.len]).isSome = (b.at? [Layout.len]).isSome)
    (cap : a.at? [Layout.cap] = b.at? [Layout.cap]) (bounds : a.at? [Layout.bounds] = b.at? [Layout.bounds]) (k : Nat) :
    L3.checkedExtent L3.segmentOps.lengths a k = L3.checkedExtent L3.segmentOps.lengths b k := by
  have none_ {v : Owned} (h : storedTotal v = none) : L3.checkedExtent L3.segmentOps.lengths v k = none := by
    unfold L3.checkedExtent
    rw [h]
    cases L3.segmentOps.lengths (L3.segmentMetadata v) <;> rfl
  cases a with
  | agg h t ps =>
    cases b with
    | agg h' t' ps' =>
      have total : storedTotal (.agg h t ps) = storedTotal (.agg h' t' ps') := by
        rw [storedTotal_at, storedTotal_at, cap]
        exact bind_present len
      have lengths : L3.segmentOps.lengths (L3.segmentMetadata (.agg h t ps)) =
          L3.segmentOps.lengths (L3.segmentMetadata (.agg h' t' ps')) := by
        show L3.segmentsLengths _ = L3.segmentsLengths _
        unfold L3.segmentsLengths
        rw [metadata_at, metadata_at, bounds]
      unfold L3.checkedExtent
      rw [total, lengths]
    | _ => cases tag
  | _ =>
    cases b with
    | agg h' t' ps' => cases tag
    | _ => exact Eq.trans (none_ rfl) (Eq.symm (none_ rfl))

namespace ChapterInput

open StateProof.Parts (indexIn_get)

variable {I : ChapterInput}

theorem cells_lawful : LawfulCells I.cells :=
  rowCellsLawful I.inv (L3.pageFor I.inv) L3.segmentOps.lengths I.cells

/-! ## The words a lookup reads -/

theorem run_words {paged : Bool} {e : Ty} (m : String) : I.measurePath (.owned (.run paged e)) m = none := by
  have cells : measuresOf I.inv (.run paged e) = [.runLen] := by cases paged <;> rfl
  show ((measuresOf I.inv (.run paged e)).find? (·.name == m)).bind _ = none
  rw [cells, List.find?_cons]
  split <;> rfl

theorem run_reads {paged : Bool} {e : Ty} : (I.cells.subscript (.run paged e)).reads = false := by
  cases paged <;> rfl

theorem isRun_false {t : Ty} (h : (I.cells.subscript t).reads = true) : (MT.owned t).isRun = false := by
  cases t with
  | run paged e => rw [run_reads] at h; cases h
  | _ => rfl

/-- A lookup reads no word in a run a range projects. -/
theorem run_lookup {ty : MT} (h : ty.isRun = true) (q : LayoutQuery) : I.lookupPaths ty q = [] := by
  cases ty with
  | owned t =>
    cases t with
    | run paged e =>
      show (I.measurePath _ _).toList ++ I.layoutWords _ q = []
      have words : I.layoutWords (.owned (.run paged e)) q = [] := rfl
      rw [run_words, words]
      rfl
    | _ => cases h
  | _ => cases h

theorem measurePath_word {ty : MT} {m : String} {p : Path} (h : I.measurePath ty m = some p) :
    ∃ i, p = [i] ∧ i ≠ Layout.slots := by
  obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨i, hi, h⟩ := Option.map_eq_some_iff.1 h
  refine ⟨i, h.symm, ?_⟩
  cases c <;> cases hi <;> decide

/-- Each word a lookup reads is a part of its own beside the slots. -/
theorem lookupPaths_words {ty : MT} {q : LayoutQuery} {d : Path} (h : d ∈ I.lookupPaths ty q) :
    ∃ i, d = [i] ∧ i ≠ Layout.slots := by
  rcases List.mem_append.1 h with h | h
  · exact measurePath_word (Option.mem_toList.1 h)
  · unfold layoutWords at h
    split at h
    · cases h
    · have around (h : d ∈ I.headWords ty) : ∃ i, d = [i] ∧ i ≠ Layout.slots := by
        cases ty with
        | owned t =>
          unfold headWords at h
          dsimp only at h
          split at h
          · rcases List.mem_cons.1 h with rfl | h
            · exact ⟨_, rfl, by decide⟩
            · rcases List.mem_cons.1 h with rfl | h
              · exact ⟨_, rfl, by decide⟩
              · cases h
          · cases h
        | _ => cases h
      cases q with
      | slot z => exact around h
      | measure m =>
        dsimp only at h
        split at h
        · exact around h
        · cases h
      | segment z =>
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        · cases h
      | rowSlots sel =>
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, rfl, by decide⟩
        · cases h

/-- A type with fields or payload fields has no word. -/
theorem fields_lookup {t : Ty} (h : (rowOf I.inv t).parts.hasFields = true) (q : LayoutQuery) :
    I.lookupPaths (.owned t) q = [] := by
  have path (m : String) : I.measurePath (.owned t) m = none := by
    show ((measuresOf I.inv t).find? (·.name == m)).bind _ = none
    rw [fields_no_measure h]
    rfl
  have words : I.layoutWords (.owned t) q = [] := by
    unfold layoutWords
    rw [element_none h]
    simp
  show (I.measurePath _ _).toList ++ I.layoutWords _ q = []
  rw [path, words]
  rfl

/-! ## What a lookup finds depends on -/

theorem measureNat_eq {ty : MT} {m : String} {a b : Owned} (words : ∀ p, I.measurePath ty m = some p → a.at? p = b.at? p)
    (count : a.partCount = b.partCount) : I.measureNat ty m a = I.measureNat ty m b := by
  cases ty with
  | owned t =>
    show (I.measureCell (.owned t) m).bind _ = (I.measureCell (.owned t) m).bind _
    unfold measurePath at words
    cases hc : I.measureCell (.owned t) m with
    | none => rfl
    | some c =>
      rw [hc] at words
      refine MeasureCell.read_eq (fun i hi => words [i] ?_) count
      show c.part.map _ = _
      rw [hi]
      rfl
  | _ => rfl

theorem slot_words {t : Ty} {el : MT} (he : I.element (.owned t) = some el)
    (hr : (I.cells.subscript t).reads = true) (z : Int) :
    I.layoutWords (.owned t) (.slot z) = [[Layout.cap], [Layout.head]] := by
  simp [layoutWords, headWords, isRun_false hr, he, hr]

theorem slot_eq {ty : MT} {a b : Owned} {z : Int} (words : ∀ p ∈ I.lookupPaths ty (.slot z), a.at? p = b.at? p)
    (count : a.partCount = b.partCount) : I.slot ty a z = I.slot ty b z := by
  cases ty with
  | owned t =>
    have len : I.measureNat (.owned t) "len" a = I.measureNat (.owned t) "len" b :=
      measureNat_eq (fun p hp => words p (List.mem_append_left _ (Option.mem_toList.2 hp))) count
    cases he : I.element (.owned t) with
    | none => simp [slot, he]
    | some el =>
      cases hr : (I.cells.subscript t).reads with
      | false => simp only [slot, hr, len, Bool.false_eq_true, ↓reduceIte]
      | true =>
        have at_ : ∀ p ∈ [[Layout.cap], [Layout.head]], a.at? p = b.at? p := fun p hp =>
          words p (List.mem_append_right _ (by rw [slot_words he hr]; exact hp))
        have cap := Owned.wordAt_eq (at_ [Layout.cap] (by simp))
        have head := Owned.wordAt_eq (at_ [Layout.head] (by simp))
        simp only [slot, hr, len, cap, head]
  | _ => rfl

theorem admits_present {w : Option Owned} {z : Int} (h : lengthAdmits w z = true) : w.isSome = true := by
  cases w with
  | none => simp [lengthAdmits] at h
  | some _ => rfl

theorem offsetAt_some {idx : String → Option Int} {x : String} {k : Nat} (h : offsetAt idx x = some k) :
    idx x = some (k : Int) := by
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  have h : (if 0 ≤ z then some z.toNat else none) = some k := h
  split at h
  · cases h
    exact hz.trans (congrArg some (by omega))
  · cases h

/-- A segment's offsets depend on the count of segments only by whether it
admits the position. -/
theorem segment_offsets {t : Ty} {a b : Owned} {c : Nat} {idx : String → Option Int} {x : String}
    (tag : a.tag? = b.tag?) (cap : a.at? [Layout.cap] = b.at? [Layout.cap])
    (bounds : a.at? [Layout.bounds] = b.at? [Layout.bounds])
    (admit : I.cells.segmented t = true → ∀ k : Nat, idx x = some (k : Int) →
      lengthAdmits (a.at? [Layout.len]) k = lengthAdmits (b.at? [Layout.len]) k) :
    I.rowOffsets t a c idx (.segment x) = I.rowOffsets t b c idx (.segment x) := by
  show (if I.cells.segmented t = true then _ else none) = (if I.cells.segmented t = true then _ else none)
  by_cases seg : I.cells.segmented t = true
  · rw [ite_eq_left seg, ite_eq_left seg]
    cases hk : offsetAt idx x with
    | none => rfl
    | some k =>
      have same := admit seg k (offsetAt_some hk)
      show some (if lengthAdmits (a.at? [Layout.len]) k = true then _ else []) =
        some (if lengthAdmits (b.at? [Layout.len]) k = true then _ else [])
      by_cases there : lengthAdmits (b.at? [Layout.len]) k = true
      · have here := same.trans there
        have extent : I.cells.segmentExtent t a k = I.cells.segmentExtent t b k :=
          segmentExtent_eq tag ((admits_present here).trans (admits_present there).symm) cap bounds k
        rw [ite_eq_left here, ite_eq_left there, extent]
      · rw [ite_eq_right fun here => there (same.symm.trans here), ite_eq_right there]
  · rw [ite_eq_right seg, ite_eq_right seg]

/-- A type whose subscript selects a segment keeps its count in the word of the
length. -/
theorem segmented_len {t : Ty} (h : I.cells.segmented t = true) :
    I.measurePath (.owned t) "len" = some [Layout.len] := by
  have all := rowOf_all (P := fun r => !r.subscript.contains .segmentOffset ||
      ((r.measures.filter (· != .noMeasure)).find? (·.name == "len")).any (·.part == some Layout.len))
    (by decide +kernel) I.inv t
  have seg : (rowOf I.inv t).subscript.contains .segmentOffset = true := h
  simp only [seg, Bool.not_true, Bool.false_or] at all
  change ((measuresOf I.inv t).find? (fun c => c.name == "len")).any _ = true at all
  show ((measuresOf I.inv t).find? (fun c => c.name == "len")).bind _ = _
  cases hc : (measuresOf I.inv t).find? (fun c => c.name == "len") with
  | none =>
    rw [hc] at all
    simp at all
  | some c =>
    rw [hc] at all
    have same : (c.part == some Layout.len) = true := all
    have part : c.part = some Layout.len := eq_of_beq same
    show c.part.map _ = _
    rw [part]
    rfl

theorem rowSlots_eq {ty : MT} {a b : Owned} {sel : SRowSelection}
    (words : ∀ p ∈ I.lookupPaths ty (.rowSlots sel), a.at? p = b.at? p) (tag : a.tag? = b.tag?)
    (count : a.partCount = b.partCount) (idx : String → Option Int) : I.rowSlots ty a sel idx = I.rowSlots ty b sel idx := by
  cases ty with
  | owned t =>
    cases he : I.element (.owned t) with
    | none => simp [rowSlots, he]
    | some el =>
      cases run : (MT.owned t).isRun with
      | true => simp only [rowSlots, run, count, ↓reduceIte]
      | false =>
        have listed : I.layoutWords (.owned t) (.rowSlots sel) =
            [[Layout.len], [Layout.cap], [Layout.head], [Layout.bounds]] := by
          simp [layoutWords, run, he]
        have at_ : ∀ p ∈ [[Layout.len], [Layout.cap], [Layout.head], [Layout.bounds]], a.at? p = b.at? p :=
          fun p hp => words p (List.mem_append_right _ (by rw [listed]; exact hp))
        have len := at_ [Layout.len] (by simp)
        have cap := at_ [Layout.cap] (by simp)
        have head := at_ [Layout.head] (by simp)
        have bounds := at_ [Layout.bounds] (by simp)
        have offsets (c : Nat) : I.rowOffsets t a c idx sel = I.rowOffsets t b c idx sel := by
          cases sel with
          | segment x => exact segment_offsets tag cap bounds fun _ k _ => by rw [len]
          | page | window | all => simp only [rowOffsets, Owned.wordAt_eq len]
          | _ => rfl
        simp only [rowSlots, run, Bool.false_eq_true, ↓reduceIte, Owned.wordAt_eq cap, Owned.wordAt_eq head, offsets]
  | _ => rfl

theorem len_word {ty : MT} {p : Path} (h : I.measurePath ty "len" = some p) : p = [Layout.len] := by
  cases ty with
  | owned t =>
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, hi, h⟩ := Option.map_eq_some_iff.1 h
    have found := List.find?_some hc
    have name : c.name = "len" := by simpa using found
    subst h
    cases c <;> first
      | exact absurd name (by decide)
      | (cases hi; rfl)
      | cases hi
  | _ => cases h

/-- Two values whose counts of segments both admit a position or both do not,
and whose other words are alike, have the segment there in the same slots
[OP-13]. -/
theorem segmentSlots_eq {ty : MT} {a b : Owned} {z : Int} (tag : a.tag? = b.tag?)
    (admit : ∀ p, I.measurePath ty "len" = some p → lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z)
    (words : ∀ p ∈ I.lookupPaths ty (.segment z), I.measurePath ty "len" ≠ some p → a.at? p = b.at? p)
    {x : String} {idx : String → Option Int} (hx : idx x = some z) :
    I.rowSlots ty a (.segment x) idx = I.rowSlots ty b (.segment x) idx := by
  cases ty with
  | owned t =>
    cases he : I.element (.owned t) with
    | none => simp [rowSlots, he]
    | some el =>
      cases run : (MT.owned t).isRun with
      | true => simp only [rowSlots, run, ↓reduceIte]
      | false =>
        have listed : I.layoutWords (.owned t) (.segment z) = [[Layout.cap], [Layout.head], [Layout.bounds]] := by
          simp [layoutWords, run, he]
        have at_ : ∀ p ∈ [[Layout.cap], [Layout.head], [Layout.bounds]], a.at? p = b.at? p := fun p hp =>
          words p (List.mem_append_right _ (by rw [listed]; exact hp)) fun e => by
            rw [len_word e] at hp
            exact absurd hp (by decide)
        have cap := at_ [Layout.cap] (by simp)
        have head := at_ [Layout.head] (by simp)
        have offsets (c : Nat) : I.rowOffsets t a c idx (.segment x) = I.rowOffsets t b c idx (.segment x) :=
          segment_offsets tag cap (at_ [Layout.bounds] (by simp)) fun seg k hk => by
            have at_z : (k : Int) = z := Option.some.inj (hk.symm.trans hx)
            rw [at_z]
            exact admit _ (segmented_len seg)
        simp only [rowSlots, run, Bool.false_eq_true, ↓reduceIte, Owned.wordAt_eq cap, Owned.wordAt_eq head, offsets]
  | _ => rfl

/-- Every word a lookup reads is listed: two values alike there and in their
number of parts have one layout, whether they are of the type or not. -/
theorem layout_stable (ty : MT) (a b : Owned) (q : LayoutQuery) (tag : a.tag? = b.tag?)
    (count : a.partCount = b.partCount)
    (words : ∀ p ∈ layoutPaths I.chapterSetting ty a q, a.at? p = b.at? p) :
    SameLayout I.chapterSetting ty a b q := by
  have words' : ∀ p ∈ I.lookupPaths ty q, a.at? p = b.at? p := words
  refine ⟨rfl, ?_⟩
  cases q with
  | slot z => exact slot_eq words' count
  | segment z =>
    exact fun x idx hx => segmentSlots_eq tag
      (fun p hp => by rw [words' p (List.mem_append_left _ (Option.mem_toList.2 hp))]) (fun p hp _ => words' p hp) hx
  | rowSlots sel => exact rowSlots_eq words' tag count
  | measure m =>
    refine ⟨rfl, ?_⟩
    show (I.measureNat ty m a).map Int.ofNat = (I.measureNat ty m b).map Int.ofNat
    rw [measureNat_eq (fun p hp => words' p (List.mem_append_left _ (Option.mem_toList.2 hp))) count]

/-- The type says where each measure lies. -/
theorem measure_path (ty : MT) (m : String) (a b : Owned) :
    I.chapterSetting.measurePath ty a m = I.chapterSetting.measurePath ty b m := rfl

/-- The length bears on a slot only by the offsets it admits. -/
theorem slot_below (t : Ty) (w : Owned) (z : Int) : I.slot (.owned t) w z =
    if (I.element (.owned t)).isNone || I.cells.segmented t then none else
      if (I.measureNat (.owned t) "len" w).any (offsetBelow z) = true then
        if (I.cells.subscript t).reads then
          (w.wordAt Layout.cap).bind fun c => (w.wordAt Layout.head).bind fun h =>
            if z.toNat < c then some ((I.cells.subscript t).slot h c z.toNat) else none
        else some z.toNat
      else none := by
  simp only [slot]
  cases out : ((I.element (.owned t)).isNone || I.cells.segmented t) with
  | true => rfl
  | false =>
    cases I.measureNat (.owned t) "len" w with
    | none => rfl
    | some n =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.any_some]
      by_cases h : 0 ≤ z ∧ z.toNat < n
      · rw [ite_eq_left h, ite_eq_left (show offsetBelow z n = true from decide_eq_true h)]
      · rw [ite_eq_right h, ite_eq_right fun e : offsetBelow z n = true => h (of_decide_eq_true e)]

/-- Two values whose lengths admit the same offsets, and whose other words are
alike, have one slot for an offset [WIN-1]. -/
theorem slot_admitted (ty : MT) (a b : Owned) (z : Int) (_ : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (admit : ∀ p, I.chapterSetting.measurePath ty a "len" = some p →
      lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z)
    (words : ∀ p ∈ layoutPaths I.chapterSetting ty a (.slot z),
      I.chapterSetting.measurePath ty a "len" ≠ some p → a.at? p = b.at? p) :
    SameLayout I.chapterSetting ty a b (.slot z) := by
  refine ⟨rfl, ?_⟩
  show I.slot ty a z = I.slot ty b z
  have admit' : ∀ p, I.measurePath ty "len" = some p → lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z := admit
  have words' : ∀ p ∈ I.lookupPaths ty (.slot z), I.measurePath ty "len" ≠ some p → a.at? p = b.at? p := words
  cases ty with
  | owned t =>
    have same : (I.measureNat (.owned t) "len" a).any (offsetBelow z) =
        (I.measureNat (.owned t) "len" b).any (offsetBelow z) := by
      show ((I.measureCell (.owned t) "len").bind _).any _ = ((I.measureCell (.owned t) "len").bind _).any _
      cases hc : I.measureCell (.owned t) "len" with
      | none => rfl
      | some c =>
        have found := List.find?_some hc
        have name : c.name = "len" := by simpa using found
        refine MeasureCell.read_admits name count fun i hi => admit' [i] ?_
        show (I.measureCell (.owned t) "len").bind _ = some [i]
        rw [hc]
        show c.part.map _ = some [i]
        rw [hi]
        rfl
    rw [slot_below, slot_below, same]
    cases he : I.element (.owned t) with
    | none => rfl
    | some el =>
      cases hr : (I.cells.subscript t).reads with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        have at_ : ∀ p ∈ [[Layout.cap], [Layout.head]], a.at? p = b.at? p := fun p hp =>
          words' p (List.mem_append_right _ (by rw [slot_words he hr]; exact hp)) fun e => by
            rw [len_word e] at hp
            exact absurd hp (by decide)
        rw [Owned.wordAt_eq (at_ [Layout.cap] (by simp)), Owned.wordAt_eq (at_ [Layout.head] (by simp))]
  | _ => rfl

/-- Two values whose counts of segments admit the same positions, and whose
other words are alike, have one layout of a segment [OP-13]. -/
theorem segment_admitted (ty : MT) (a b : Owned) (z : Int) (tag : a.tag? = b.tag?) (_ : a.partCount = b.partCount)
    (admit : ∀ p, I.chapterSetting.measurePath ty a "len" = some p →
      lengthAdmits (a.at? p) z = lengthAdmits (b.at? p) z)
    (words : ∀ p ∈ layoutPaths I.chapterSetting ty a (.segment z),
      I.chapterSetting.measurePath ty a "len" ≠ some p → a.at? p = b.at? p) :
    SameLayout I.chapterSetting ty a b (.segment z) := by
  refine ⟨rfl, ?_⟩
  exact fun _ _ hx => segmentSlots_eq tag admit words hx

/-! ## Slots -/

/-- What a selected slot says: the offset is below the length, and the slot is
the cell's at some head and a capacity above the offset, or the offset. -/
theorem slot_spec {t : Ty} {a : Owned} {z : Int} {k : Nat} (h : I.slot (.owned t) a z = some k) :
    ∃ n, I.measureNat (.owned t) "len" a = some n ∧ 0 ≤ z ∧ z.toNat < n ∧
      (((I.cells.subscript t).reads = false ∧ k = z.toNat) ∨
        ((I.cells.subscript t).reads = true ∧ ∃ c h, a.wordAt Layout.cap = some c ∧ a.wordAt Layout.head = some h ∧
          z.toNat < c ∧ k = (I.cells.subscript t).slot h c z.toNat)) := by
  simp only [slot] at h
  split at h
  · cases h
  · obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i inside
      refine ⟨n, hn, inside.1, inside.2, ?_⟩
      split at h
      · rename_i reads
        obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨hd, hh, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · rename_i below
          exact .inr ⟨reads, c, hd, hc, hh, below, (Option.some.inj h).symm⟩
        · cases h
      · rename_i reads
        exact .inl ⟨by simpa using reads, (Option.some.inj h).symm⟩
    · cases h

theorem slot_outside (ty el : MT) (a : Owned) (z : Int) (_ : I.chapterSetting.element ty = some el)
    (outside : ∀ n, I.chapterSetting.measure ty "len" a = some n → ¬ (0 ≤ z ∧ z < n)) :
    I.chapterSetting.slot ty a z = none ∧
      I.chapterSetting.layoutSupport ty a (.slot z) = I.chapterSetting.layoutSupport ty a (.measure "len") := by
  constructor
  · show I.slot ty a z = none
    cases ty with
    | owned t =>
      cases h : I.slot (.owned t) a z with
      | none => rfl
      | some k =>
        obtain ⟨n, hn, low, high, _⟩ := slot_spec h
        refine absurd ⟨low, ?_⟩ (outside n (by
          show (I.measureNat (.owned t) "len" a).map Int.ofNat = some (Int.ofNat n)
          rw [hn]
          rfl))
        omega
    | _ => rfl
  · show I.layoutWords ty (.slot z) = I.layoutWords ty (.measure "len")
    unfold layoutWords
    simp

/-- Two offsets of one value select one slot only where they are equal. -/
theorem slot_injective {t : Ty} {el : MT} {a : Owned} {y z : Int} {k : Nat} (he : I.element (.owned t) = some el)
    (hy : I.slot (.owned t) a y = some k) (hz : I.slot (.owned t) a z = some k) : y = z := by
  obtain ⟨n, _, y0, _, hy⟩ := slot_spec hy
  obtain ⟨n', _, z0, _, hz⟩ := slot_spec hz
  have same : y.toNat = z.toNat := by
    rcases hy with ⟨ry, ey⟩ | ⟨ry, c, h, hc, hh, by_, ey⟩
    · rcases hz with ⟨_, ez⟩ | ⟨rz, _⟩
      · exact ey.symm.trans ez
      · rw [ry] at rz
        cases rz
    · rcases hz with ⟨rz, _⟩ | ⟨_, c', h', hc', hh', bz, ez⟩
      · rw [ry] at rz
        cases rz
      · cases hc.symm.trans hc'
        cases hh.symm.trans hh'
        obtain ⟨_, e, elem, _⟩ := element_spec he
        exact ((cells_lawful (I := I)).2.1 t (by rw [elem]; rfl) h c).2 _ _ by_ bz (ey.symm.trans ez)
  clear hy hz
  omega

/-! ## The parts a step reaches -/

/-- The three steps that reach a part. -/
inductive Reaches (I : ChapterInput) (a : Owned) (ty : MT) : ObservationStep → Path → MT → Prop where
  | field {f : String} {i : Nat} {el : MT} : I.field ty f = some (i, el) → Reaches I a ty (.field f) [i] el
  | payload {vn f : String} {vs : List String} {i k : Nat} {el : MT} : I.variants ty = some vs →
      I.payloadField ty vn f = some (i, el) → indexIn vn vs = some k → a.tag? = some k →
      Reaches I a ty (.payload vn f) [i] el
  | index {z : Int} {k : Nat} {el : MT} : I.element ty = some el → I.slot ty a z = some k →
      Reaches I a ty (.index z) (I.chapterSetting.toRelSetting.slotPath ty k) el

theorem part_reaches {a : Owned} {ty el : MT} {s : ObservationStep} {p : Path}
    (h : s.part I.chapterSetting a ty = some (p, el)) : Reaches I a ty s p el := by
  cases s with
  | field f =>
    have h' : (I.field ty f).map (fun e => ([e.1], e.2)) = some (p, el) := h
    obtain ⟨⟨i, u⟩, hf, eq⟩ := Option.map_eq_some_iff.1 h'
    cases eq
    exact .field hf
  | payload vn f =>
    unfold ObservationStep.part at h
    dsimp only at h
    cases hv : I.chapterSetting.variants ty with
    | none => rw [hv] at h; cases h
    | some vs =>
      cases hp : I.chapterSetting.payloadField ty vn f with
      | none => rw [hv, hp] at h; cases h
      | some e =>
        obtain ⟨i, u⟩ := e
        rw [hv, hp] at h
        dsimp only at h
        split at h
        · rename_i held
          cases h
          rw [Bool.and_eq_true, beq_iff_eq] at held
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 held.1
          exact .payload hv hp (held.2.trans hk) hk
        · cases h
  | index z =>
    unfold ObservationStep.part at h
    dsimp only at h
    cases he : I.chapterSetting.element ty with
    | none => rw [he] at h; cases h
    | some u =>
      cases hs : I.chapterSetting.slot ty a z with
      | none => rw [he, hs] at h; cases h
      | some k =>
        rw [he, hs] at h
        cases h
        exact .index he hs
  | every | group | measure | missing => cases h

theorem slotPath_run {ty : MT} (h : ty.isRun = true) (k : Nat) :
    I.chapterSetting.toRelSetting.slotPath ty k = [k] := by
  show (if ty.isRun then [] else [Layout.slots]) ++ [k] = [k]
  rw [h]
  rfl

theorem slotPath_stored {ty : MT} (h : ty.isRun = false) (k : Nat) :
    I.chapterSetting.toRelSetting.slotPath ty k = [Layout.slots, k] := by
  show (if ty.isRun then [] else [Layout.slots]) ++ [k] = [Layout.slots, k]
  rw [h]
  rfl

/-- A slot is no word of the layout. -/
theorem slot_apart {ty : MT} {q : LayoutQuery} (k : Nat) :
    (I.lookupPaths ty q).all (pathsApart (I.chapterSetting.toRelSetting.slotPath ty k)) = true := by
  cases run : ty.isRun with
  | true =>
    rw [run_lookup run]
    rfl
  | false =>
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨i, rfl, ne⟩ := lookupPaths_words hd
    rw [slotPath_stored run]
    exact pathsApart_ne (Ne.symm ne) _ _

theorem slots_apart (a : Owned) (ty : MT) (sel : SRowSelection) (idx : String → Option Int) (q : LayoutQuery) :
    slotsApart I.chapterSetting a ty sel idx q = true := by
  show (I.rowSlots ty a sel idx).all (fun ks => ks.all fun k =>
    (I.lookupPaths ty q).all (pathsApart (I.chapterSetting.toRelSetting.slotPath ty k))) = true
  cases I.rowSlots ty a sel idx with
  | none => rfl
  | some ks => exact List.all_eq_true.2 fun k _ => slot_apart k

/-- A step into a field or a payload field is into a type whose row has fields,
and the place of the part, beside the variant held, tells its type. -/
theorem fields_of {a : Owned} {t : Ty} {s : ObservationStep} {p : Path} {el : MT} (h : Reaches I a (.owned t) s p el)
    (step : ∀ z, s ≠ .index z) : (rowOf I.inv t).parts.hasFields = true ∧ ∃ i, p = [i] ∧
      (if (rowOf I.inv t).parts == .payloadFieldsOwned then
        ((a.tag?.bind fun k => (I.cells.variants t)[k]?).bind (·[i]?)).bind partMode
      else ((I.cells.fields t)[i]?).bind partMode) = some el := by
  cases h with
  | field hf =>
    obtain ⟨parts, no, _, ty⟩ := field_spec hf
    refine ⟨parts, _, rfl, ?_⟩
    rw [ite_eq_right (by simpa using no)]
    exact ty
  | payload hv hp hk ht =>
    obtain ⟨vs, k, v, hvs, hk', _, _, ty⟩ := payload_spec hp
    have parts := (tagged_spec hvs).1
    refine ⟨by rw [parts]; rfl, _, rfl, ?_⟩
    have names : I.variants (.owned t) = some (vs.map (·.name)) := by
      show (I.tagged (.owned t)).map _ = _
      rw [hvs]
      rfl
    cases hv.symm.trans names
    cases hk.symm.trans hk'
    rw [ite_eq_left (by simp [parts]), ht]
    exact ty
  | index => exact absurd rfl (step _)

theorem index_or {a : Owned} {ty el : MT} {s : ObservationStep} {p : Path} (_ : Reaches I a ty s p el) :
    (∃ z, s = .index z) ∨ ∀ z, s ≠ .index z := by
  cases s with
  | index z => exact .inl ⟨z, rfl⟩
  | _ => exact .inr fun z h => by cases h

/-- Only a type with an owned value has parts. -/
theorem reaches_owned {a : Owned} {ty el : MT} {s : ObservationStep} {p : Path} (h : Reaches I a ty s p el) :
    ∃ t, ty = .owned t := by
  cases ty with
  | owned t => exact ⟨t, rfl⟩
  | _ =>
    cases h with
    | field h => cases h
    | payload h _ _ _ => cases h
    | index h _ => cases h

theorem layout_apart (a : Owned) (ty : MT) (s t : ObservationStep) (q : LayoutQuery) :
    layoutApart I.chapterSetting a ty s t q = true := by
  unfold layoutApart
  cases hs : s.part I.chapterSetting a ty with
  | none => rfl
  | some e =>
    obtain ⟨p, el⟩ := e
    have rs := part_reaches hs
    obtain ⟨u, rfl⟩ := reaches_owned rs
    dsimp only
    rw [Bool.and_eq_true, Bool.and_eq_true]
    have alike {x : MT} : el = x → (p == p && el.same x) = true := by
      rintro rfl
      rw [(MT.same_iff el el).2 rfl]
      simp
    rcases index_or rs with ⟨z, rfl⟩ | plain
    · cases rs with
      | index he hz =>
        refine ⟨⟨?_, slot_apart _⟩, Bool.or_true _⟩
        cases ht : t.part I.chapterSetting a (.owned u) with
        | none => rfl
        | some e =>
          obtain ⟨p', el'⟩ := e
          have rt := part_reaches ht
          rcases index_or rt with ⟨y, rfl⟩ | plain
          · cases rt with
            | index he' hy =>
              rename_i k k'
              cases he.symm.trans he'
              show ((_ == _ && el.same el) || pathsApart _ _) = true
              by_cases same : k = k'
              · subst same
                rw [alike rfl]
                rfl
              · have apart : pathsApart (I.chapterSetting.toRelSetting.slotPath (.owned u) k)
                    (I.chapterSetting.toRelSetting.slotPath (.owned u) k') = true := by
                  cases run : (MT.owned u).isRun with
                  | true =>
                    rw [slotPath_run run, slotPath_run run]
                    exact pathsApart_ne same _ _
                  | false =>
                    rw [slotPath_stored run, slotPath_stored run, pathsApart_cons]
                    exact pathsApart_ne same _ _
                rw [apart, Bool.or_true]
          · rw [element_none (fields_of rt plain).1] at he
            cases he
    · obtain ⟨parts, i, rfl, place⟩ := fields_of rs plain
      have none_ : I.chapterSetting.element (.owned u) = none := element_none parts
      have words : (I.lookupPaths (.owned u) q).all (pathsApart [i]) = true := by
        rw [fields_lookup parts]
        rfl
      refine ⟨⟨?_, words⟩, by rw [none_]; rfl⟩
      cases ht : t.part I.chapterSetting a (.owned u) with
      | none => rfl
      | some e =>
        obtain ⟨p', el'⟩ := e
        have rt := part_reaches ht
        rcases index_or rt with ⟨y, rfl⟩ | plain'
        · cases rt with
          | index he' _ => rw [element_none parts] at he'; cases he'
        · obtain ⟨_, j, rfl, place'⟩ := fields_of rt plain'
          show (([i] == [j] && el.same el') || pathsApart [i] [j]) = true
          by_cases same : i = j
          · subst same
            rw [alike (Option.some.inj (place.symm.trans place'))]
            rfl
          · rw [pathsApart_ne same, Bool.or_true]

theorem parts_distinct (ty : MT) (a : Owned) (s t : ObservationStep) (p : Path) (el el' : MT)
    (hs : s.part I.chapterSetting a ty = some (p, el)) (ht : t.part I.chapterSetting a ty = some (p, el')) : s = t := by
  have rs := part_reaches hs
  have rt := part_reaches ht
  obtain ⟨u, rfl⟩ := reaches_owned rs
  generalize eq : p = p' at rt
  rcases index_or rs with ⟨z, rfl⟩ | ps
  · rcases index_or rt with ⟨y, rfl⟩ | pt
    · cases rs with
      | index he hz =>
        cases rt with
        | index he' hy =>
          have same := List.append_cancel_left (as := I.chapterSetting.slotsPath (.owned u)) eq
          cases same
          rw [slot_injective he hz hy]
    · cases rs with
      | index he hz =>
        rw [element_none (fields_of rt pt).1] at he
        cases he
  · obtain ⟨parts, _⟩ := fields_of rs ps
    rcases index_or rt with ⟨y, rfl⟩ | pt
    · cases rt with
      | index he _ =>
        rw [element_none parts] at he
        cases he
    · cases rs with
      | field hf =>
        obtain ⟨_, no, ⟨d, hd, hi⟩, _⟩ := field_spec hf
        cases rt with
        | field hg =>
          cases eq
          obtain ⟨_, _, ⟨d', hd', hi'⟩, _⟩ := field_spec hg
          cases hd.symm.trans hd'
          have := (indexIn_get hi).symm.trans (indexIn_get hi')
          cases this
          rfl
        | payload hv hp hk hh =>
          obtain ⟨vs, _, _, hvs, _⟩ := payload_spec hp
          exact absurd (tagged_spec hvs).1 no
        | index => exact absurd rfl (pt _)
      | payload hv hp hk hh =>
        obtain ⟨vs, k, v, hvs, hk1, hv1, hi, _⟩ := payload_spec hp
        cases rt with
        | field hg => exact absurd (tagged_spec hvs).1 (field_spec hg).2.1
        | payload hv' hp' hk' hh' =>
          cases eq
          obtain ⟨vs', k', v', hvs', hk2, hv2, hi', _⟩ := payload_spec hp'
          cases hvs.symm.trans hvs'
          cases hv.symm.trans hv'
          cases hh.symm.trans hh'
          have variant := (indexIn_get hk).symm.trans (indexIn_get hk')
          cases variant
          cases hk1.symm.trans hk2
          cases hv1.symm.trans hv2
          have name := (indexIn_get hi).symm.trans (indexIn_get hi')
          cases name
          rfl
        | index => exact absurd rfl (pt _)
      | index => exact absurd rfl (ps _)

/-! ## Words beside slots -/

theorem lookup_reads (ty : MT) (a : Owned) (k : Option String) (z : Int) (m : String) (p : Path)
    (h : I.chapterSetting.lookupReads ty k m = false) (hp : I.chapterSetting.measurePath ty a m = some p) :
    ∀ d ∈ layoutPaths I.chapterSetting ty a (.lookup z k), pathsApart p d = true := by
  have h' : (I.measurePath ty m).all (fun p => (I.lookupPaths ty (.lookup 0 k)).any fun d => !pathsApart p d) = false := h
  have hp' : I.measurePath ty m = some p := hp
  have paths : I.lookupPaths ty (.lookup z k) = I.lookupPaths ty (.lookup 0 k) := by cases k <;> rfl
  rw [hp'] at h'
  intro d hd
  have hd' : d ∈ I.lookupPaths ty (.lookup 0 k) := paths ▸ hd
  have := List.any_eq_false.1 h' d hd'
  simpa using this

theorem slots_beside (ty el : MT) (a : Owned) (k : Option String) (z : Int)
    (_ : I.chapterSetting.element ty = some el) :
    ∀ d ∈ layoutPaths I.chapterSetting ty a (.lookup z k), pathsApart (I.chapterSetting.slotsPath ty) d = true := by
  intro d hd
  have hd' : d ∈ I.lookupPaths ty (.lookup z k) := hd
  show pathsApart (if ty.isRun then [] else [Layout.slots]) d = true
  cases run : ty.isRun with
  | true =>
    rw [run_lookup run] at hd'
    cases hd'
  | false =>
    obtain ⟨i, rfl, ne⟩ := lookupPaths_words hd'
    exact pathsApart_ne (Ne.symm ne) _ _

theorem entry_layout (ty el : MT) (h : I.chapterSetting.entry ty = some el) :
    I.chapterSetting.slotsPath ty = [Layout.slots] ∧ I.chapterSetting.slotsPath el ≠ [] ∧
    ∀ (a : Owned) (k : Option String) (z : Int), ∀ d ∈ layoutPaths I.chapterSetting ty a (.lookup z k),
      pathsApart (I.chapterSetting.slotsPath ty) d = true := by
  change I.entry ty = some el at h
  cases ty with
  | owned t =>
    rw [entry] at h
    split at h
    · next keyed =>
      obtain ⟨_, _, mode⟩ := Option.bind_eq_some_iff.mp h
      have slots := keyed_slots (I := I) (t := t) keyed
      refine ⟨slots, ?_, ?_⟩
      · show (if el.isRun then [] else [Layout.slots]) ≠ []
        rw [(partMode_some mode).2]
        exact List.cons_ne_nil _ _
      · intro a k z d hd
        have member : d ∈ I.lookupPaths (.owned t) (.lookup z k) := hd
        obtain ⟨i, rfl, ne⟩ := lookupPaths_words member
        rw [slots]
        exact pathsApart_ne (Ne.symm ne) _ _
    · cases h
  | _ => cases h

theorem layout_flat (ty : MT) (a : Owned) (q : LayoutQuery) :
    (∀ d ∈ layoutPaths I.chapterSetting ty a q, d.length ≤ 1) ∧ (I.chapterSetting.slotsPath ty).length ≤ 1 := by
  refine ⟨fun d hd => ?_, ?_⟩
  · have hd' : d ∈ I.lookupPaths ty q := hd
    obtain ⟨i, rfl, _⟩ := lookupPaths_words hd'
    exact Nat.le_refl 1
  · show (if ty.isRun then [] else [Layout.slots]).length ≤ 1
    split
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1

theorem part_slots (ty el : MT) (part : (∃ f i, I.chapterSetting.field ty f = some (i, el)) ∨
      (∃ vn f i, I.chapterSetting.payloadField ty vn f = some (i, el)) ∨ I.chapterSetting.element ty = some el)
    (_ : (I.chapterSetting.element el).isSome = true) : I.chapterSetting.slotsPath el ≠ [] := by
  have run : el.isRun = false := by
    cases ty with
    | owned t =>
      rcases part with ⟨f, i, h⟩ | ⟨vn, f, i, h⟩ | h
      · obtain ⟨_, _, _, h⟩ := field_spec h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        exact (partMode_some h).2
      · obtain ⟨_, _, _, _, _, _, _, h⟩ := payload_spec h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        exact (partMode_some h).2
      · obtain ⟨_, _, _, h⟩ := element_spec h
        exact (partMode_some h).2
    | _ => rcases part with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h
  show (if el.isRun then [] else [Layout.slots]) ≠ []
  rw [run]
  exact fun h => by cases h

/-! ## The projection of a range -/

theorem projection_slots (ty el : MT) (h : I.chapterSetting.element ty = some el) :
    I.chapterSetting.element (I.chapterSetting.projectionTy ty) = some el ∧
      I.chapterSetting.range (I.chapterSetting.projectionTy ty) = none ∧
      I.chapterSetting.variants (I.chapterSetting.projectionTy ty) = none ∧
      ∀ (ps : Parts) (z : Int),
        (I.chapterSetting.slot (I.chapterSetting.projectionTy ty) (.agg false 0 ps) z).map
            (I.chapterSetting.toRelSetting.slotPath (I.chapterSetting.projectionTy ty)) =
          if 0 ≤ z ∧ z.toNat < ps.length then some [z.toNat] else none := by
  have h' : I.element ty = some el := h
  have isOwned : ∃ e, el = .owned e ∧ partMode e = some el := by
    cases ty with
    | owned t =>
      obtain ⟨_, e, _, hm⟩ := element_spec h'
      exact ⟨e, (partMode_some hm).1, hm⟩
    | _ => cases h'
  obtain ⟨e, rfl, mode⟩ := isOwned
  have proj : I.chapterSetting.projectionTy ty = .owned (.run false e) := by
    show (match I.element ty with
      | some (.owned e) => MT.owned (.run false e)
      | _ => ty) = _
    rw [h']
  have elem : I.element (.owned (.run false e)) = some (.owned e) := mode
  rw [proj]
  refine ⟨elem, rfl, rfl, fun ps z => ?_⟩
  have len : I.measureNat (.owned (.run false e)) "len" (.agg false 0 ps) = some ps.length := rfl
  have whole : I.cells.segmented (.run false e) = false := rfl
  have found : I.slot (.owned (.run false e)) (.agg false 0 ps) z =
      if 0 ≤ z ∧ z.toNat < ps.length then some z.toNat else none := by
    simp only [slot, elem, whole, len, run_reads]
    simp
  show (I.slot (.owned (.run false e)) (.agg false 0 ps) z).map _ = _
  rw [found]
  split
  · show some (I.chapterSetting.toRelSetting.slotPath (.owned (.run false e)) z.toNat) = _
    rw [slotPath_run rfl]
  · rfl

/-- An offset below the number of elements of a run, contiguous or over pages,
selects the element of that number (`EntrySig.ListsRuns`). -/
theorem listed_slot (paged : Bool) (e : Ty) (element : (I.element (.owned (.run paged e))).isSome = true)
    (V : Owned) (z : Int) (lo : 0 ≤ z) (hi : z.toNat < V.partCount) :
    (I.chapterSetting.slot (.owned (.run paged e)) V z).map
      (I.chapterSetting.toRelSetting.slotPath (.owned (.run paged e))) = some [z.toNat] := by
  exact I.listedRunLayout paged e element V z lo hi

end ChapterInput
end Kernel
