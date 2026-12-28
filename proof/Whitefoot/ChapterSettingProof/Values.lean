import Whitefoot.ChapterSettingProof.Parts
import Whitefoot.OwnProofs.RowSteps

/-!
# What the fit of a value says of it in the chapters' setting

`ChapterInput.typed` is chapter 7's `fitsTy` over part L3's cells. A law of
`StateLaws` reads a value's words, flags and variants, which `fitsTy` states by
the cells; `proper_of_fits` states them as `ChapterInput.proper` does, by the
row of the type property table. The words of a storage are within the bounds of
its Measures cell (`storage_admits`), and a run of segments has the boundaries
of its segments (`bounds_lengths`).
-/

namespace Kernel

open L3 (boundariesOf)

namespace ChapterInput

variable {I : ChapterInput}

/-! ## Words -/

theorem word_range {b : Nat} {s : Bool} {z : Int} (h : I.cells.scalar I.cells.word (.int b s z) = true) :
    b = 64 ∧ s = false ∧ 0 ≤ z ∧ z < 2 ^ 64 := by
  have h : (b == 64 && s == false && inRange 64 false z) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨eb, es⟩, r⟩ := h
  have r : decide (0 ≤ z ∧ z < (2 : Int) ^ 64) = true := r
  exact ⟨eb, es, (of_decide_eq_true r).1, (of_decide_eq_true r).2⟩

theorem scalar_word {v : Owned} (h : I.cells.scalar I.cells.word v = true) :
    ∃ z, v = .int 64 false z ∧ 0 ≤ z ∧ z < 2 ^ 64 := by
  cases v with
  | int b s z =>
    obtain ⟨rfl, rfl, low, high⟩ := word_range h
    exact ⟨z, rfl, low, high⟩
  | _ => exact (Bool.false_ne_true h).elim

/-- The first three parts of a value whose words fit are each a `u64`. -/
theorem words_there {heap : Bool} {tag : Nat} {parts : Parts} (h : wordsFit I.cells parts = true) :
    ∃ l c d : Int, (Owned.agg heap tag parts).wordAt Layout.len = some l.toNat ∧
      (Owned.agg heap tag parts).wordAt Layout.cap = some c.toNat ∧
      (Owned.agg heap tag parts).wordAt Layout.head = some d.toNat ∧ (0 ≤ l ∧ 0 ≤ c ∧ 0 ≤ d) ∧
      ∃ rest, parts = .full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d) rest)) := by
  unfold wordsFit at h
  split at h
  · rename_i a b e rest
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, he⟩ := h
    obtain ⟨l, rfl, ll, lh⟩ := scalar_word ha
    obtain ⟨c, rfl, cl, ch⟩ := scalar_word hb
    obtain ⟨d, rfl, dl, dh⟩ := scalar_word he
    refine ⟨l, c, d, ?_, ?_, ?_, ⟨ll, cl, dl⟩, rest, rfl⟩
    · first
      | exact ite_eq_left (show 0 ≤ l ∧ l < 2 ^ 64 from ⟨ll, lh⟩)
      | simp [Owned.wordAt, Owned.at?, Parts.get?, Layout.len, ll, lh]
    · first
      | exact ite_eq_left (show 0 ≤ c ∧ c < 2 ^ 64 from ⟨cl, ch⟩)
      | simp [Owned.wordAt, Owned.at?, Parts.get?, Layout.cap, cl, ch]
    · first
      | exact ite_eq_left (show 0 ≤ d ∧ d < 2 ^ 64 from ⟨dl, dh⟩)
      | simp [Owned.wordAt, Owned.at?, Parts.get?, Layout.head, dl, dh]
  · cases h

/-! ## The boundaries of a run of segments [OP-13] -/

theorem bounds_up {total : Int} : ∀ (n : Nat) (low : Int) (b : Nat) (s : Bool) (z : Int) (rest : Parts),
    boundsUp I.cells total low n (.full (.int b s z) rest) = true →
    (b = 64 ∧ s = false ∧ 0 ≤ z ∧ low ≤ z) ∧ ∃ ds : List Nat, ds.length = n ∧
      Parts.full (.int b s z) rest =
        Parts.ofList ((boundariesOf ds).map fun (x : Nat) => some (Owned.int 64 false (Int.ofNat (z.toNat + x)))) ∧
      total = Int.ofNat (z.toNat + ds.sum)
  | 0, low, b, s, z, rest, h => by
    cases rest with
    | nil =>
      have h : (I.cells.scalar I.cells.word (.int b s z) && decide (low ≤ z) && z == total) = true := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨word, le⟩, eq⟩ := h
      obtain ⟨rfl, rfl, pos, _⟩ := word_range word
      refine ⟨⟨rfl, rfl, pos, le⟩, [], rfl, ?_, ?_⟩
      · show _ = Parts.full (.int 64 false (Int.ofNat (z.toNat + 0))) .nil
        rw [show Int.ofNat (z.toNat + 0) = z from Int.toNat_of_nonneg pos]
      · show total = Int.ofNat (z.toNat + 0)
        rw [show Int.ofNat (z.toNat + 0) = z from Int.toNat_of_nonneg pos, eq]
    | _ => exact (Bool.false_ne_true h).elim
  | n + 1, low, b, s, z, rest, h => by
    cases rest with
    | full x r =>
      cases x with
      | int b' s' z' =>
        have h : (I.cells.scalar I.cells.word (.int b s z) && decide (low ≤ z) &&
          boundsUp I.cells total z n (.full (.int b' s' z') r)) = true := h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨word, le⟩, tail⟩ := h
        obtain ⟨rfl, rfl, pos, _⟩ := word_range word
        obtain ⟨⟨rfl, rfl, pos', le'⟩, ds, len, eq, sum⟩ := bounds_up n z b' s' z' r tail
        refine ⟨⟨rfl, rfl, pos, le⟩, (z'.toNat - z.toNat) :: ds, by rw [List.length_cons, len], ?_, ?_⟩
        · rw [eq]
          show _ = Parts.full (.int 64 false (Int.ofNat (z.toNat + 0)))
            (Parts.ofList (((boundariesOf ds).map ((z'.toNat - z.toNat) + ·)).map
              fun (x : Nat) => some (Owned.int 64 false (Int.ofNat (z.toNat + x)))))
          rw [show Int.ofNat (z.toNat + 0) = z from Int.toNat_of_nonneg pos, List.map_map]
          refine congrArg (Parts.full _) (congrArg Parts.ofList (List.map_congr_left fun x _ => ?_))
          show some (Owned.int 64 false (Int.ofNat (z'.toNat + x))) =
            some (Owned.int 64 false (Int.ofNat (z.toNat + (z'.toNat - z.toNat + x))))
          rw [show z.toNat + (z'.toNat - z.toNat + x) = z'.toNat + x by omega]
        · rw [sum, List.sum_cons, show z.toNat + (z'.toNat - z.toNat + ds.sum) = z'.toNat + ds.sum by omega]
      | _ => simp [boundsUp] at h
    | _ => simp [boundsUp] at h

/-- Boundaries that fit are those of as many segments as the length, whose
elements are as many as the capacity. -/
theorem bounds_lengths {l c : Int} {bounds : Parts} (h : boundsFit I.cells l c bounds = true) :
    ∃ ds : List Nat, ds.length = l.toNat ∧ c = Int.ofNat ds.sum ∧
      bounds = Parts.ofList ((boundariesOf ds).map fun (b : Nat) => some (Owned.int 64 false b)) := by
  cases bounds with
  | full x rest =>
    cases x with
    | int b s z =>
      have h : (z == 0 && boundsUp I.cells c 0 l.toNat (.full (.int b s z) rest)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, up⟩ := h
      obtain ⟨_, ds, len, eq, sum⟩ := bounds_up _ _ _ _ _ _ up
      refine ⟨ds, len, ?_, eq.trans (congrArg Parts.ofList (List.map_congr_left fun x _ => ?_))⟩
      · rw [sum, show (0 : Int).toNat + ds.sum = ds.sum from Nat.zero_add _]
      · rw [show (0 : Int).toNat + x = x from Nat.zero_add _]
        rfl
    | _ => exact (Bool.false_ne_true h).elim
  | _ => exact (Bool.false_ne_true h).elim

/-- A run of segments whose boundaries fit has them [OP-13]. -/
theorem boundaried_of_fit {heap : Bool} {tag : Nat} {l c d : Int} {slots : Owned} {bounds : Parts}
    (len : (Owned.agg heap tag (.full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d)
      (.full slots (.full (.agg false 0 bounds) .nil)))))).wordAt Layout.len = some l.toNat)
    (cap : (Owned.agg heap tag (.full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d)
      (.full slots (.full (.agg false 0 bounds) .nil)))))).wordAt Layout.cap = some c.toNat)
    (fit : boundsFit I.cells l c bounds = true) :
    (Owned.agg heap tag (.full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d)
      (.full slots (.full (.agg false 0 bounds) .nil)))))).boundaried = true := by
  obtain ⟨ds, count, sum, eq⟩ := bounds_lengths fit
  have at_ : (Owned.agg heap tag (.full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d)
      (.full slots (.full (.agg false 0 bounds) .nil)))))).at? [Layout.bounds] = some (.agg false 0 bounds) := by
    first
    | rfl
    | simp [Owned.at?, Parts.get?, Layout.bounds]
  have lengths : L3.segmentsLengths (Owned.agg heap tag (.full (.int 64 false l) (.full (.int 64 false c)
      (.full (.int 64 false d) (.full slots (.full (.agg false 0 bounds) .nil)))))) = some ds := by
    unfold L3.segmentsLengths
    rw [at_]
    show (L3.wordsOf bounds).map L3.gapsOf = some ds
    rw [eq, L3.words_ofList]
    show some (L3.gapsOf (boundariesOf ds)) = some ds
    rw [L3.gaps_boundaries]
  have total : c.toNat = ds.sum := by
    rw [sum]
    rfl
  unfold Owned.boundaried
  rw [lengths, len, cap, at_, total, ← count, eq]
  simp

/-! ## What the rows say of a storage -/

private abbrev ElementRow (r : TypeRow) : Bool :=
  let ms := r.measures.filter (· != .noMeasure)
  !(r.parts == .elementsOwned) ||
    ((!ms.contains .capConstant || !r.subscript.contains .segmentOffset) &&
      (!ms.contains .lenConstant || (!r.subscript.contains .segmentOffset && !L3.rowWindow r)) &&
      (!(ms.contains .lenConstant || ms.contains .capConstant) ||
        r.measures.any fun c => c == .lenConstant || c == .capConstant))

theorem element_row {inv : Inventory} {t : Ty} (h : (rowOf inv t).parts = .elementsOwned) :
    (.capConstant ∈ measuresOf inv t → (rowOf inv t).subscript.contains .segmentOffset = false) ∧
      (.lenConstant ∈ measuresOf inv t → (rowOf inv t).subscript.contains .segmentOffset = false ∧
        L3.rowWindow (rowOf inv t) = false) ∧
      (.lenConstant ∈ measuresOf inv t ∨ .capConstant ∈ measuresOf inv t →
        (rowOf inv t).measures.any (fun c => c == .lenConstant || c == .capConstant) = true) := by
  have all := rowOf_all (P := ElementRow) (by decide +kernel) inv t
  have all : ((!(measuresOf inv t).contains .capConstant || !(rowOf inv t).subscript.contains .segmentOffset) &&
      (!(measuresOf inv t).contains .lenConstant ||
        (!(rowOf inv t).subscript.contains .segmentOffset && !L3.rowWindow (rowOf inv t))) &&
      (!((measuresOf inv t).contains .lenConstant || (measuresOf inv t).contains .capConstant) ||
        (rowOf inv t).measures.any fun c => c == .lenConstant || c == .capConstant)) = true := by
    unfold ElementRow at all
    rw [h] at all
    exact all
  rw [Bool.and_eq_true, Bool.and_eq_true] at all
  obtain ⟨⟨cap, len⟩, const⟩ := all
  refine ⟨fun mem => ?_, fun mem => ?_, fun mem => ?_⟩
  · rw [List.contains_iff_mem.2 mem] at cap
    have cap : (!(rowOf inv t).subscript.contains .segmentOffset) = true := cap
    rw [Bool.not_eq_true'] at cap
    exact cap
  · rw [List.contains_iff_mem.2 mem] at len
    have len : (!(rowOf inv t).subscript.contains .segmentOffset && !L3.rowWindow (rowOf inv t)) = true := len
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at len
    exact len
  · rcases mem with mem | mem
    · rw [List.contains_iff_mem.2 mem] at const
      exact const
    · rw [List.contains_iff_mem.2 mem, Bool.or_true] at const
      exact const

/-- A constant measure is the capacity its type writes. -/
theorem size_of_capacity {inv : Inventory} {t : Ty} {n : Nat} (k : constCapacityOf t = some n)
    (m : (rowOf inv t).measures.any (fun c => c == .lenConstant || c == .capConstant) = true) :
    L3.constantSize inv t = some n := by
  cases t with
  | named d ts cs fs =>
    have k : constCapacity cs = some n := k
    unfold constCapacity at k
    split at k
    · cases k
      unfold L3.constantSize
      rw [m]
      rfl
    · cases k
  | _ => cases k

/-- Each word of a storage that a measure reads is within the bounds of the
measure's cell. -/
theorem storage_admits {inv : Inventory} {t : Ty} {w : Owned} {l c d : Nat}
    (row : (rowOf inv t).parts = .elementsOwned) (hl : w.wordAt Layout.len = some l)
    (hc : w.wordAt Layout.cap = some c) (hd : w.wordAt Layout.head = some d)
    (below : (rowOf inv t).subscript.contains .segmentOffset = false → l ≤ c)
    (full : (rowOf inv t).subscript.contains .segmentOffset = false → L3.rowWindow (rowOf inv t) = false → l = c)
    (inside : d ≤ c) (size : ∀ n, L3.constantSize inv t = some n → c = n) :
    (measuresOf inv t).all (MeasureCell.admits (measuresOf inv t) (constCapacityOf t) w) = true := by
  obtain ⟨capSeg, lenSeg, const⟩ := element_row row
  have fixed : ∀ n, constCapacityOf t = some n →
      .lenConstant ∈ measuresOf inv t ∨ .capConstant ∈ measuresOf inv t → c = n :=
    fun n k mem => size n (size_of_capacity k (const mem))
  -- An exact word, beside the capacity a type writes.
  have exact_ : ∀ x : Nat, (.capConstant ∈ measuresOf inv t → x ≤ c) →
      ((if (measuresOf inv t).contains .capConstant then ((constCapacityOf t).map (min x)).getD x else x) == x) =
        true := by
    intro x le
    rw [beq_iff_eq]
    split
    · rename_i mem
      have mem := List.contains_iff_mem.1 mem
      cases k : constCapacityOf t with
      | none => rfl
      | some n =>
        have eq := fixed n k (.inr mem)
        have := le mem
        show min x n = x
        omega
    · rfl
  rw [List.all_eq_true]
  intro m mem
  cases m with
  | lenConstant =>
    show ((w.wordAt Layout.len).any fun n => (constCapacityOf t).getD n == n) = true
    rw [hl]
    show ((constCapacityOf t).getD l == l) = true
    rw [beq_iff_eq]
    cases k : constCapacityOf t with
    | none => rfl
    | some n =>
      have eq := fixed n k (.inl mem)
      have same := full (lenSeg mem).1 (lenSeg mem).2
      show n = l
      omega
  | capConstant =>
    show ((w.wordAt Layout.cap).any fun n => (constCapacityOf t).getD n == n) = true
    rw [hc]
    show ((constCapacityOf t).getD c == c) = true
    rw [beq_iff_eq]
    cases k : constCapacityOf t with
    | none => rfl
    | some n => exact (fixed n k (.inr mem)).symm
  | lenExact =>
    show ((w.wordAt Layout.len).any fun n => (if (measuresOf inv t).contains .capConstant then
      ((constCapacityOf t).map (min n)).getD n else n) == n) = true
    rw [hl]
    exact exact_ l fun cap => below (capSeg cap)
  | headBounded =>
    show ((w.wordAt Layout.head).any fun n => (if (measuresOf inv t).contains .capConstant then
      ((constCapacityOf t).map (min n)).getD n else n) == n) = true
    rw [hd]
    exact exact_ d fun _ => inside
  | lenBounded | pageCount =>
    show ((w.wordAt Layout.len).any fun n => n == n) = true
    rw [hl]
    exact beq_self_eq_true l
  | capExact | bytesBounded =>
    show ((w.wordAt Layout.cap).any fun n => n == n) = true
    rw [hc]
    exact beq_self_eq_true c
  | runLen | noMeasure => rfl

/-- Without a constant capacity a measure's cell admits every word. -/
theorem word_admits {cells : List MeasureCell} {w : Owned} {l c d : Nat} (hl : w.wordAt Layout.len = some l)
    (hc : w.wordAt Layout.cap = some c) (hd : w.wordAt Layout.head = some d) (m : MeasureCell) :
    m.admits cells none w = true := by
  have same : ∀ x : Nat, ((if cells.contains .capConstant then x else x) == x) = true := by
    intro x
    split <;> exact beq_self_eq_true x
  cases m with
  | lenConstant | lenBounded | pageCount =>
    show ((w.wordAt Layout.len).any fun n => n == n) = true
    rw [hl]
    exact beq_self_eq_true l
  | capConstant | capExact | bytesBounded =>
    show ((w.wordAt Layout.cap).any fun n => n == n) = true
    rw [hc]
    exact beq_self_eq_true c
  | lenExact =>
    show ((w.wordAt Layout.len).any fun n => (if cells.contains .capConstant then n else n) == n) = true
    rw [hl]
    exact same l
  | headBounded =>
    show ((w.wordAt Layout.head).any fun n => (if cells.contains .capConstant then n else n) == n) = true
    rw [hd]
    exact same d
  | runLen | noMeasure => rfl

/-! ## Which cells a type has -/

theorem no_variants {t : Ty} (h : (rowOf I.inv t).parts.hasFields = false) : I.cells.variants t = [] := by
  show L3.payloadTypes I.inv t = []
  unfold L3.payloadTypes
  generalize (rowOf I.inv t).parts = parts at h ⊢
  cases parts <;> first
    | (cases h; done)
    | rfl
    | simp

theorem no_fields {t : Ty} (h : (rowOf I.inv t).parts.hasFields = false) : I.cells.fields t = [] := by
  show L3.fieldTypes I.inv t = []
  unfold L3.fieldTypes
  generalize (rowOf I.inv t).parts = parts at h ⊢
  cases parts <;> first
    | (cases h; done)
    | rfl
    | simp

theorem keySet_row {t : Ty} (h : I.cells.keySet t = true) : (rowOf I.inv t).parts.hasFields = false := by
  have h : (rowOf I.inv t).measures.contains .bytesBounded = true := h
  have all := rowOf_all (P := fun r => !r.measures.contains .bytesBounded || !r.parts.hasFields)
    (by decide +kernel) I.inv t
  rw [h] at all
  simpa using all

theorem keyed_row {t : Ty} (h : I.cells.keyed t = true) :
    (rowOf I.inv t).parts.hasFields = false := by
  have h : ((rowOf I.inv t).parts == .entriesOwned) = true := h
  rw [eq_of_beq h]
  rfl

/-- A type of slots that has a value and is neither a map nor a view of one
holds its elements. -/
theorem slots_row {t e : Ty} (el : I.cells.elem t = some e) (keyed : I.cells.keyed t = false)
    (view : (I.cells.entryView t).isNone = true) (value : I.cells.noValue t = false) :
    (rowOf I.inv t).parts = .elementsOwned := by
  have el : L3.slotType I.inv t = some e := el
  have keyed : ((rowOf I.inv t).parts == .entriesOwned) = false := keyed
  have view : (if (rowOf I.inv t).parts == .entriesReached then L3.slotType I.inv t else none).isNone = true := view
  have value : L3.rowNoValue I.inv t = false := value
  rw [el] at view
  cases row : (rowOf I.inv t).parts with
  | elementsOwned => rfl
  | entriesOwned => rw [row] at keyed; cases keyed
  | entriesReached => rw [row] at view; cases view
  | _ =>
    exfalso
    cases t with
    | run p u => cases value
    | named d ts cs fs => cases ts <;> simp [L3.slotType, elementType, row] at el
    | _ => simp [L3.slotType, elementType, row] at el

/-! ## The parts of a value that fits -/

private theorem none_below (i : Nat) : (pathsUnder [] i).contains [] = false := rfl

theorem parts_lift {F G : Ty → Owned → List Path → Bool} (h : ∀ t w, F t w [] = true → G t w [] = true) :
    ∀ (ts : List Ty) (ps : Parts) (i : Nat), partsFitF F [] i ts ps = true → partsFitF G [] i ts ps = true
  | [], .nil, _, _ => by simp only [partsFitF]
  | [], .full .., _, fit | [], .vacant _, _, fit => by simp [partsFitF] at fit
  | _ :: _, .nil, _, fit => by simp [partsFitF] at fit
  | _ :: _, .vacant _, _, fit => by
    simp only [partsFitF, none_below, Bool.false_and, Bool.false_eq_true] at fit
  | t :: ts, .full w rest, i, fit => by
    simp only [partsFitF, none_below, Bool.false_or, Bool.and_eq_true] at fit ⊢
    exact ⟨h _ _ fit.1, parts_lift h ts rest _ fit.2⟩

theorem slots_lift {F G : Owned → List Path → Bool} (h : ∀ w, F w [] = true → G w [] = true) :
    ∀ (ps : Parts) (i : Nat), slotsFitF F [] i ps = true → slotsFitF G [] i ps = true
  | .nil, _, _ => by simp only [slotsFitF]
  | .vacant rest, _, fit => by
    simp only [slotsFitF] at fit ⊢
    exact slots_lift h rest _ fit
  | .full w rest, i, fit => by
    simp only [slotsFitF, none_below, Bool.false_or, Bool.and_eq_true] at fit ⊢
    exact ⟨h _ fit.1, slots_lift h rest _ fit.2⟩

theorem entries_lift {F G : Owned → List Path → Bool} (h : ∀ w, F w [] = true → G w [] = true) :
    ∀ (s : Sparse) (i : Nat), s.fits F [] i = true → s.fits G [] i = true
  | .nil _, _, fit => by
    simp only [Sparse.fits] at fit ⊢
    exact fit
  | .cell gap ps tail, i, fit => by
    simp only [Sparse.fits, none_below, Bool.false_or, Bool.and_eq_true] at fit ⊢
    refine ⟨?_, entries_lift h tail _ fit.2⟩
    have entry := fit.1
    cases ps with
    | nil => cases entry
    | _ => exact h _ entry

/-- **A value that fits its type is `proper`.** -/
theorem proper_of_fits : ∀ (n : Nat) (t : Ty) (v : Owned), fitsF I.cells n t v [] = true → I.proper n t v = true
  | 0, _, _, fit => by simp [fitsF] at fit
  | n + 1, t, v, fit => by
    have lower := proper_of_fits n
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte] at fit
    cases v with
    | int b s z =>
      have sc : L3.scalarOf t (.int b s z) = true := (Bool.and_eq_true_iff.1 fit).2
      show (t == Ty.int b s && inRange b s z) = true
      cases t with
      | int b' s' =>
        have sc : (b == b' && s == s' && inRange b' s' z) = true := sc
        simp only [Bool.and_eq_true, beq_iff_eq] at sc
        obtain ⟨⟨rfl, rfl⟩, range⟩ := sc
        exact Bool.and_eq_true_iff.2 ⟨(Ty.beq_iff _ _).2 rfl, range⟩
      | _ => exact (Bool.false_ne_true sc).elim
    | float b x =>
      have sc : L3.scalarOf t (.float b x) = true := (Bool.and_eq_true_iff.1 fit).2
      show (t == Ty.float b && (FloatFmt.ofWidth? b).any fun f => isFloatValue f x) = true
      cases t with
      | float b' =>
        have sc : (b == b' && ((FloatFmt.f32.width == b' && isFloatValue .f32 x) ||
          ((FloatFmt.f64.width == b' && isFloatValue .f64 x) || false))) = true := sc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, or_false, beq_iff_eq] at sc
        obtain ⟨rfl, format⟩ := sc
        refine Bool.and_eq_true_iff.2 ⟨(Ty.beq_iff _ _).2 rfl, ?_⟩
        rcases format with ⟨rfl, value⟩ | ⟨rfl, value⟩ <;> exact value
      | _ => exact (Bool.false_ne_true sc).elim
    | unit =>
      have sc : L3.scalarOf t .unit = true := (Bool.and_eq_true_iff.1 fit).2
      cases t with
      | unit => exact (Ty.beq_iff _ _).2 rfl
      | _ => exact (Bool.false_ne_true sc).elim
    | handle o => exact fit
    | keyed s => cases fit
    | agg heap tag parts =>
      simp only [Bool.and_eq_true] at fit
      obtain ⟨⟨_, view, node⟩, inner⟩ := fit
      obtain ⟨flags, header⟩ := Bool.and_eq_true_iff.1 node
      simp only [flagsFit, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at flags
      obtain ⟨⟨value, flag⟩, tagged⟩ := flags
      unfold proper
      dsimp only
      cases el : I.cells.elem t with
      | some e =>
        rw [el] at inner flag header
        dsimp only at inner
        cases keyed : I.cells.keyed t with
        | true =>
          have noFields := keyed_row keyed
          rw [no_variants noFields] at tagged
          have tag0 : tag = 0 := tagged.elim id fun h => by cases h
          rw [keyed] at flag
          have flag : heap = true := flag
          subst tag0 flag
          rw [keyed] at inner
          simp only [↓reduceIte] at inner
          split at inner
          · simp only [Bool.and_eq_true] at inner
            exact entries_lift (G := fun w _ => I.proper n e w) (fun w hw => lower e w hw) _ _ inner.2
          · cases inner
        | false =>
          have row := slots_row el keyed view value
          rw [no_variants (by rw [row]; rfl)] at tagged
          have tag0 : tag = 0 := tagged.elim id fun h => by cases h
          rw [keyed] at flag
          have flag : heap = false := flag
          subst tag0 flag
          rw [keyed] at inner header
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at inner
          obtain ⟨shape, slots, words⟩ := inner
          obtain ⟨l, c, d, lenAt, capAt, headAt, ⟨l0, c0, d0⟩, rest, rfl⟩ :=
            words_there (heap := false) (tag := 0) words
          obtain ⟨hp, tg, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, after, eq⟩ :=
            letI := Ty.decEq
            window_form shape
          cases eq
          obtain ⟨⟨_, fill, ends⟩, _⟩ := (letI := Ty.decEq; window_iff.1 shape)
          have slots : slotsFitF (fitsF I.cells n e) [] 0 xs = true := slots
          have header : headerFits I.cells t (.full (.int 64 false l) (.full (.int 64 false c)
            (.full (.int 64 false d) (.full (.agg sh st xs) after)))) = true := header
          simp only [headerFits, Bool.and_eq_true] at header
          obtain ⟨⟨⟨node, at_⟩, size⟩, bounds⟩ := header
          have headLe : d ≤ c ∧ ((I.cells.subscript t).reads = false → d = 0) := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at at_
            rcases at_ with rfl | ⟨reads, lt⟩
            · exact ⟨c0, fun _ => rfl⟩
            · exact ⟨Int.le_of_lt lt, fun no => by rw [reads] at no; cases no⟩
          have describes : I.describes t (.agg false 0 (.full (.int 64 false l) (.full (.int 64 false c)
              (.full (.int 64 false d) (.full (.agg sh st xs) after))))) = true := by
            unfold describes
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨⟨by rw [lenAt]; rfl, ?_⟩, ?_⟩, ?_⟩
            · rw [headAt, capAt]
              show (if (I.cells.subscript t).reads then decide (d.toNat ≤ c.toNat) else d.toNat == 0) = true
              split
              · exact decide_eq_true (by have := headLe.1; omega)
              · rename_i no
                rw [headLe.2 (Bool.eq_false_iff.2 no)]
                rfl
            · refine storage_admits row lenAt capAt headAt (fun seg => ?_) (fun seg window => ?_)
                (by have := headLe.1; omega) (fun k hk => ?_)
              · have seg : I.cells.segmented t = false := seg
                unfold filledEnd at fill
                rw [seg] at fill
                exact fill
              · have seg : I.cells.segmented t = false := seg
                have window : I.cells.window t = false := window
                cases after with
                | nil =>
                  have ends : (!I.cells.segmented t && (I.cells.window t || l == c)) = true := ends
                  rw [seg, window] at ends
                  rw [show l = c from eq_of_beq ends]
                | full x r =>
                  cases x <;> cases r <;> simp [afterSlots, seg] at ends
                | vacant r => simp [afterSlots] at ends
              · have hk : I.cells.size t = some k := hk
                rw [hk] at size
                have size : (c == Int.ofNat k) = true := size
                rw [eq_of_beq size]
                rfl
            · cases seg : I.cells.segmented t with
              | false => rfl
              | true =>
                cases after with
                | full x r =>
                  cases x with
                  | agg h k bs =>
                    cases r with
                    | nil =>
                      have bounds : ((!h && k == 0) && boundsFit I.cells l c bs) = true := bounds
                      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at bounds
                      obtain ⟨⟨rfl, rfl⟩, fit⟩ := bounds
                      exact boundaried_of_fit lenAt capAt fit
                    | _ => simp [afterSlots] at ends
                  | _ => simp [afterSlots] at ends
                | _ => simp [afterSlots, seg] at ends
          have lifted := slots_lift (G := fun w _ => I.proper n e w) (fun w hw => lower e w hw) _ _ slots
          exact Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2
            ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 node, describes⟩, lifted⟩⟩
      | none =>
        rw [el] at inner flag
        dsimp only at inner
        have flag : heap = (isCell I.inv t || I.cells.keySet t) := flag
        cases vs : I.cells.variants t with
        | nil =>
          rw [vs] at inner tagged
          have tag0 : tag = 0 := tagged.elim id fun h => by cases h
          subst tag0 flag
          dsimp only at inner
          have node : (!I.cells.noValue t && (0 : Nat) == 0 &&
              (isCell I.inv t || I.cells.keySet t) == (isCell I.inv t || I.cells.keySet t)) = true := by
            rw [value, beq_self_eq_true (isCell I.inv t || I.cells.keySet t)]
            rfl
          refine Bool.and_eq_true_iff.2 ⟨node, ?_⟩
          cases keySet : I.cells.keySet t with
          | true =>
            rw [keySet, no_fields (keySet_row keySet)] at inner
            simp only [List.isEmpty_nil, and_self, ↓reduceIte, Bool.and_eq_true] at inner
            obtain ⟨l, c, d, lenAt, capAt, headAt, _⟩ :=
              words_there (heap := (isCell I.inv t || true)) (tag := 0) inner.2.2
            exact List.all_eq_true.2 fun m _ => word_admits lenAt capAt headAt m
          | false =>
            rw [keySet] at inner
            simp only [Bool.false_eq_true, false_and, ↓reduceIte] at inner
            exact parts_lift (G := fun u w _ => I.proper n u w) (fun u w hw => lower u w hw) _ _ _ inner
        | cons a as =>
          rw [vs] at inner
          simp only [Bool.and_eq_true] at inner
          obtain ⟨own, payload⟩ := inner
          refine Bool.and_eq_true_iff.2 ⟨own, ?_⟩
          cases found : (a :: as)[tag]? with
          | none => rw [found] at payload; cases payload
          | some fs =>
            rw [found] at payload
            exact parts_lift (G := fun u w _ => I.proper n u w) (fun u w hw => lower u w hw) _ _ _ payload

theorem proper_of_typed {w : Owned} {t : Ty} (typed : I.typed w (.owned t) = true) :
    I.proper (w.size + 1) t w = true :=
  proper_of_fits _ t w typed

/-! ## Variants -/

/-- An enum that has a value declares a variant. -/
theorem enum_variants {t : Ty} (h : (rowOf I.inv t).parts = .payloadFieldsOwned) (value : I.cells.noValue t = false) :
    (I.cells.variants t).isEmpty = false := by
  have value : L3.rowNoValue I.inv t = false := value
  show (L3.payloadTypes I.inv t).isEmpty = false
  cases t with
  | run p u => cases value
  | _ => simpa [L3.rowNoValue, h] using value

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
    have fit := proper_of_typed typed
    have fields : (rowOf I.inv (.named id ts cs fs)).parts.hasFields = true := by rw [parts]; rfl
    cases w with
    | agg hp tag ps =>
      refine ⟨hp, tag, ps, rfl, ?_⟩
      unfold proper at fit
      simp only [elem_none fields] at fit
      split at fit
      · rename_i none
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at fit
        rw [enum_variants parts fit.1.1.1] at none
        cases none
      · rw [Bool.and_eq_true] at fit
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
  have fit := proper_of_typed typed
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
          have fit := proper_of_typed (I := I) (w := .agg hp tag ps) (t := .named id ts cs fs) typed
          unfold proper at fit
          simp only [elem, unkeyed, Bool.false_and, Bool.and_eq_true] at fit
          have fit := fit.2
          split at fit
          · cases fit
          · show Owned.partAt _ [Layout.slots, k] = true
            rfl
          · cases fit
        | run paged _ => cases paged <;> cases a <;> cases typed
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

end ChapterInput
end Kernel
