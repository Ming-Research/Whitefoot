import Whitefoot.TypeProof.Subst
import Whitefoot.ChapterSettingProof.Bounds

/-! # Measures of values with a storage layout -/

namespace Kernel.ChapterInput

variable {I : ChapterInput} {t : Ty} {a : Owned}

/-- The rows with measures are storage and KeySet. Neither is a handle. -/
private theorem measured_row {m : MeasureCell} (mem : m ∈ measuresOf I.inv t) :
    (rowOf I.inv t).parts.hasElements = true ∨ I.cells.keySet t = true := by
  have all := rowOf_all (P := fun r => (r.measures.filter (· != .noMeasure)).isEmpty ||
    (r.parts.hasElements || r.measures.contains .bytesBounded)) (by decide +kernel) I.inv t
  have empty : (measuresOf I.inv t).isEmpty = false := List.isEmpty_eq_false_iff.mpr
    (fun e => by rw [e] at mem; cases mem)
  change ((measuresOf I.inv t).isEmpty || ((rowOf I.inv t).parts.hasElements || I.cells.keySet t)) = true at all
  rw [empty, Bool.false_or, Bool.or_eq_true] at all
  exact all

theorem storage_agg (typed : I.typed a (.owned t) = true)
    (row : (rowOf I.inv t).parts.hasElements = true ∨ I.cells.keySet t = true) :
    ∃ hp tag ps, a = .agg hp tag ps := by
  cases t with
  | named id ts cs fs =>
    apply named_aggregate typed
    have all := rowOf_all (P := fun r => !(r.parts.hasElements || r.measures.contains .bytesBounded) ||
      !(r.release == .handle)) (by decide +kernel) I.inv (.named id ts cs fs)
    have yes : ((rowOf I.inv (.named id ts cs fs)).parts.hasElements ||
        (rowOf I.inv (.named id ts cs fs)).measures.contains .bytesBounded) = true := by
      rw [Bool.or_eq_true]
      exact row
    rw [yes] at all
    simpa [L3.rowHandle] using all
  | run p e => cases (show true = false from typed_no_run typed)
  | int b s =>
    change (rowOf I.inv (.int b s)).parts.hasElements = true ∨
      (rowOf I.inv (.int b s)).measures.contains .bytesBounded = true at row
    unfold rowOf at row
    split at row <;> first | contradiction | simp [Rows.i8, Rows.i16, Rows.i32, Rows.i64, PartsCell.hasElements] at row
  | float b =>
    change (rowOf I.inv (.float b)).parts.hasElements = true ∨
      (rowOf I.inv (.float b)).measures.contains .bytesBounded = true at row
    unfold rowOf at row
    split at row <;> first | contradiction | simp [Rows.f32, Rows.f64, PartsCell.hasElements] at row
  | _ => exact row.elim (fun h => nomatch (show false = true from h)) (fun h => nomatch (show false = true from h))

theorem storage_shape (typed : I.typed a (.owned t) = true)
    (row : (rowOf I.inv t).parts.hasElements = true) (elem : (I.cells.elem t).isSome = true) :
    (rowOf I.inv t).parts = .elementsOwned ∧ windowShaped I.cells t a = true ∧ I.describes t a = true := by
  obtain ⟨hp, tag, ps, rfl⟩ := storage_agg typed (.inl row)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp elem
  have key : I.cells.keyed t = false := by
    change ((rowOf I.inv t).parts == .entriesOwned) = false
    cases eq : (rowOf I.inv t).parts <;> first | rfl | (rw [eq] at row; cases row)
  have fit : fitsTy I.cells t (.agg hp tag ps) = true := typed
  simp only [fitsTy, fitsF, show ([] : List Path).contains [] = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, he, key] at fit
  obtain ⟨⟨_, view, node⟩, shape, _⟩ := fit
  have flags := (Bool.and_eq_true_iff.mp node).1
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flags).1).1
  rw [Bool.not_eq_true'] at ok
  refine ⟨slots_row he key view ok, shape, ?_⟩
  have pr := proper_of_typed typed
  unfold proper at pr
  simp only [he, Bool.and_eq_true] at pr
  have inner := pr.2
  split at inner
  · simp [key] at inner
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inner).1).2
  · cases inner

private theorem admitted {c : MeasureCell} (typed : I.typed a (.owned t) = true)
    (mem : c ∈ measuresOf I.inv t)
    (guard : (!(rowOf I.inv t).parts.hasElements || (I.cells.elem t).isSome) = true) :
    c.part.isSome = true ∧ c.admits (measuresOf I.inv t) (constCapacityOf t) a = true := by
  have parts := rowOf_all (P := fun r =>
    (!(r.parts == .elementsOwned || r.measures.contains .bytesBounded) ||
      (r.measures.filter (· != .noMeasure)).all (fun m => m.part.isSome))) (by decide +kernel) I.inv t
  have has (h : (rowOf I.inv t).parts = .elementsOwned ∨ I.cells.keySet t = true) : c.part.isSome = true := by
    have yes : ((rowOf I.inv t).parts == .elementsOwned || (rowOf I.inv t).measures.contains .bytesBounded) = true :=
      by rw [Bool.or_eq_true]; exact h.imp_left (fun e => by rw [e]; decide)
    rw [yes, Bool.not_true, Bool.false_or] at parts
    exact List.all_eq_true.mp parts c mem
  rcases measured_row (I := I) mem with row | key
  · rw [row, Bool.not_true, Bool.false_or] at guard
    obtain ⟨r, _, desc⟩ := storage_shape typed row guard
    simp only [describes, Bool.and_eq_true] at desc
    exact ⟨has (.inl r), List.all_eq_true.mp desc.1.2 c mem⟩
  · refine ⟨has (.inr key), ?_⟩
    obtain ⟨hp, tag, ps, rfl⟩ := storage_agg typed (.inr key)
    have pr := proper_of_typed typed
    have no : (rowOf I.inv t).parts = .noStep := by
      have all := rowOf_all (P := fun r => !r.measures.contains .bytesBounded || r.parts == .noStep)
        (by decide +kernel) I.inv t
      change (rowOf I.inv t).measures.contains .bytesBounded = true at key
      rw [key, Bool.not_true, Bool.false_or] at all
      exact eq_of_beq all
    have el : I.cells.elem t = none := by
      change L3.slotType I.inv t = none
      cases t with
      | named d ts cs fs => cases ts <;> simp [L3.slotType, elementType, no]
      | run p e => cases p <;> cases no
      | _ => exact scalar_elem (fun _ _ _ _ e => by cases e) (fun _ _ e => by cases e)
    unfold proper at pr
    simp only [el, no_variants (keySet_row key), List.isEmpty_nil, ↓reduceIte, key, Bool.and_eq_true] at pr
    have cells := rowOf_all (P := fun r => !r.measures.contains .bytesBounded ||
      (r.measures.filter (· != .noMeasure)).all (fun d => d == .lenBounded || d == .bytesBounded))
      (by decide +kernel) I.inv t
    change (rowOf I.inv t).measures.contains .bytesBounded = true at key
    rw [key, Bool.not_true, Bool.false_or] at cells
    have which := List.all_eq_true.mp cells c mem
    have ok := List.all_eq_true.mp pr.2 c mem
    rw [Bool.or_eq_true] at which
    rcases which with h | h <;> rw [eq_of_beq h] at ok ⊢ <;> exact ok

private theorem word_bound {i n : Nat} (h : a.wordAt i = some n) : n < 2 ^ 64 := by
  unfold Owned.wordAt at h
  split at h
  · split at h
    · cases h
      omega
    · cases h
  · cases h

theorem read_admitted {c : MeasureCell} {cs : List MeasureCell} {cap : Option Nat} {i n : Nat}
    (part : c.part = some i) (word : a.wordAt i = some n)
    (ok : c.admits cs cap a = true) (page : Nat) :
    c.read cs cap page a = some (if c = .pageCount then pageCount page n else n) := by
  simp only [MeasureCell.admits, part, Option.all_some, word, Option.any_some, beq_iff_eq] at ok
  have number := Owned.wordAt_number word
  cases c <;> cases part <;>
    first
    | (simp [MeasureCell.read, MeasureCell.part, number, ok]; done)
    | (cases cap <;> simp_all [MeasureCell.read, MeasureCell.part, MeasureCell.bounded, Option.or])

theorem measure_present (ty : MT) (m : String) (a : Owned) (typed : I.typed a ty = true)
    (h : I.chapterSetting.hasMeasure ty m = true) :
    ∃ z, I.chapterSetting.measure ty m a = some z ∧
      inTypeRange I.chapterSetting (.owned (.int 64 false z)) (I.chapterSetting.int 64 false) = true := by
  cases ty with
  | owned t =>
    have ⟨found, guard⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
      (show ((measuresOf I.inv t).find? (·.name == m)).isSome = true from found)
    obtain ⟨part, ok⟩ := admitted typed (List.mem_of_find?_eq_some hc) guard
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp part
    have someWord := ok
    simp only [MeasureCell.admits, hi, Option.all_some, Option.any_eq_true] at someWord
    obtain ⟨n, hn, _⟩ := someWord
    let page := I.cells.pageSize t
    let v := if c = .pageCount then pageCount page n else n
    have le : v ≤ n := by
      unfold v
      split
      · rcases Nat.eq_zero_or_pos page with zero | pos
        · simp [pageCount, zero]
        · exact (pageCount_bounds none page n pos).2.2
      · exact Nat.le_refl _
    refine ⟨Int.ofNat v, ?_, ?_⟩
    · change ((I.measureCell (.owned t) m).bind (fun d =>
        d.read (measuresOf I.inv t) (constCapacityOf t) page a)).map Int.ofNat = _
      rw [show I.measureCell (.owned t) m = some c from hc, Option.bind_some,
        read_admitted hi hn ok page]
      rfl
    · change (decide (0 ≤ Int.ofNat v) && decide (Int.ofNat v ≤ (2 : Int)^64 - 1)) = true
      have := word_bound hn
      change (decide (0 ≤ (v : Int)) && decide ((v : Int) ≤ (2 : Int)^64 - 1)) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  | _ => cases typed

/-- A well-applied nominal type with elements has the prelude's one
type argument. The guard on measures therefore leaves every applied type
unchanged. -/
private theorem element_arg (program : L3.ProgramInventory I.inv)
    {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
    (arity : L3.Arity I.inv id ts cs fs)
    (row : (rowOf I.inv (.named id ts cs fs)).parts.hasElements = true) :
    (I.cells.elem (.named id ts cs fs)).isSome = true := by
  obtain ⟨d, found, count, _⟩ := arity
  have which : id = .prelude "Array" ∨ id = .prelude "Slots" ∨ id = .prelude "Ring" ∨
      id = .prelude "Paged" ∨ id = .prelude "Segments" ∨ id = .prelude "Entries" := by
    rw [rowOf] at row
    split at row
    · rename_i r named
      unfold namedRow at named
      split at named <;> (try split at named) <;> cases named <;>
        first | (simp; done) | exact absurd row (by decide)
    · rw [found] at row
      dsimp only at row
      unfold classRow at row
      split at row
      · cases row
      · split at row
        · cases row
        · split at row <;> cases row
  obtain ⟨own, decls⟩ := program
  have one : ts.length = 1 := by
    rw [count]
    have eq : (I.inv.find? id).map (fun x => x.tparams.length) = some 1 := by
      unfold Inventory.find?
      rw [decls]
      rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [found] at eq
    exact Option.some.inj eq
  cases ts with
  | nil => cases one
  | cons e es => rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> cases cs <;> rfl

theorem hasMeasure_applied (L : I.Lawful) (ok : L3.Applied I.inv t) (m : String) :
    I.chapterSetting.hasMeasure (.owned t) m = (I.measureCell (.owned t) m).isSome := by
  change ((I.measureCell (.owned t) m).isSome &&
    (!(rowOf I.inv t).parts.hasElements || (I.cells.elem t).isSome)) = _
  suffices guard : (!(rowOf I.inv t).parts.hasElements || (I.cells.elem t).isSome) = true by
    rw [guard, Bool.and_true]
  cases t with
  | named id ts cs fs =>
    cases row : (rowOf I.inv (.named id ts cs fs)).parts.hasElements with
    | false => rfl
    | true => exact element_arg L.program (L3.applied_named.mp ok).1 row
  | run p e => cases p <;> rfl
  | int b s | float b =>
    unfold rowOf
    split <;> first | contradiction | rfl
  | _ => rfl

end Kernel.ChapterInput
