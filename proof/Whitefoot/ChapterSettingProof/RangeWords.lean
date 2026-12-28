import Whitefoot.ChapterSettingProof.Values
import Whitefoot.ChapterSettingProof.Windows

/-!
# The words of a value a run is formed of

Forming a run of elements reads the descriptor of the storage it is formed of
and holds the run's end against its length [REF-4]. A typed value of such a
type has the three words, its measure `len` is the first of them, and a
subscript of it selects one element.
-/

namespace Kernel

/-- What the formation of a run needs of the storage's value: its three words
are there, the measure `len` is the length's word, and the type is no run of
segments, whose subscript selects more than an element [REF-4, TYPE-12]. -/
def RangeWords (σ : StateSetting) : Prop :=
  ∀ (tc : TypeCells σ.Ty) (ty el : σ.Ty) (w : Owned), σ.rangeCells = some tc → tc.rangeKind ty ≠ none →
    σ.element ty = some el → σ.typed w ty = true →
    tc.segmented ty = false ∧ ∃ n h c : Nat, w.at? [Layout.len] = some (.int 64 false n) ∧ w.at? [Layout.head] = some (.int 64 false h) ∧
      w.at? [Layout.cap] = some (.int 64 false c) ∧ σ.measure ty "len" w = some (n : Int)

theorem Owned.at_of_wordAt {w : Owned} {i n : Nat} (h : w.wordAt i = some n) : w.at? [i] = some (.int 64 false n) := by
  unfold Owned.wordAt at h
  split at h
  · next z hz =>
    split at h
    · next inside =>
      rw [hz, ← Option.some.inj h, Int.toNat_of_nonneg inside.1]
    · cases h
  · cases h

namespace ChapterInput

variable {I : ChapterInput}

/-- A type a run is formed of, that a value has, is a nominal one whose row owns the elements. -/
theorem element_named {t : Ty} {el : MT} {w : Owned} (kind : I.cells.rangeKind t ≠ none)
    (element : I.element (.owned t) = some el) (typed : I.typed w (.owned t) = true) :
    (∃ d ts cs fs, t = .named d ts cs fs) ∧ (rowOf I.inv t).parts = .elementsOwned := by
  obtain ⟨elements, e, elem, _⟩ := element_spec element
  have noRun := typed_no_run typed
  have elem : L3.slotType I.inv t = some e := elem
  have entries : ((rowOf I.inv t).parts == .entriesReached) = false := by
    have all := rowOf_all (P := fun r => decide (r.origin = .noOrigin) || !(r.parts == .entriesReached))
      (by decide +kernel) I.inv t
    have origin : (rowOf I.inv t).origin ≠ .noOrigin := by
      intro e
      refine kind ?_
      show L3.rowRange I.inv t = none
      unfold L3.rowRange
      rw [e]
    simpa only [decide_eq_false origin, Bool.false_or, Bool.not_eq_true'] using all
  unfold L3.slotType elementType at elem
  generalize (rowOf I.inv t).parts = parts at elements elem entries ⊢
  cases t with
  | run p u => cases noRun
  | named d ts cs fs =>
    refine ⟨⟨d, ts, cs, fs, rfl⟩, ?_⟩
    cases parts <;> first
      | rfl
      | exact absurd elements (by decide)
      | exact absurd entries (by decide)
      | (cases ts <;> cases elem)
  | _ => cases parts <;> cases elem

/-- A typed value of a type a run is formed of is described by its words. -/
theorem describes_of_typed {t : Ty} {el : MT} {w : Owned} (kind : I.cells.rangeKind t ≠ none)
    (element : I.element (.owned t) = some el) (typed : I.typed w (.owned t) = true) : I.describes t w = true := by
  obtain ⟨⟨d, ts, cs, fs, named⟩, owned⟩ := element_named kind element typed
  obtain ⟨_, e, elem, _⟩ := element_spec element
  have keyed : I.cells.keyed t = false := by
    show ((rowOf I.inv t).parts == .entriesOwned) = false
    rw [owned]
    rfl
  have fit := proper_of_typed typed
  cases w with
  | agg heap tag parts =>
    unfold proper at fit
    simp only [elem] at fit
    have held := (Bool.and_eq_true_iff.1 fit).2
    split at held
    · rw [keyed, Bool.false_and] at held
      cases held
    · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 held).1).2
    · cases held
  | handle o =>
    have all := rowOf_all (P := fun r => !(r.parts == .elementsOwned) || !(r.release == .handle))
      (by decide +kernel) I.inv t
    rw [owned] at all
    have none : I.cells.handle t = false := by
      show ((rowOf I.inv t).release == .handle) = false
      simpa using all
    unfold proper at fit
    rw [none] at fit
    cases fit
  | keyed s => cases fit
  | int b s z =>
    subst named
    unfold proper at fit
    dsimp only at fit
    rw [show (Ty.named d ts cs fs == Ty.int b s) = false from rfl] at fit
    cases fit
  | float b x =>
    subst named
    unfold proper at fit
    dsimp only at fit
    rw [show (Ty.named d ts cs fs == Ty.float b) = false from rfl] at fit
    cases fit
  | unit =>
    subst named
    unfold proper at fit
    dsimp only at fit
    rw [show (Ty.named d ts cs fs == Ty.unit) = false from rfl] at fit
    cases fit

/-- The cell of the measure `len` of a storage a run is formed of. -/
theorem range_len {t : Ty} (kind : I.cells.rangeKind t ≠ none) (owned : (rowOf I.inv t).parts = .elementsOwned) :
    I.measureCell (.owned t) "len" = some .lenConstant ∨ I.measureCell (.owned t) "len" = some .lenExact := by
  have all := rowOf_all (P := fun r => decide (r.origin = .noOrigin) || !(r.parts == .elementsOwned) ||
      decide ((r.measures.filter (· != .noMeasure)).find? (·.name == "len") = some .lenConstant ∨
        (r.measures.filter (· != .noMeasure)).find? (·.name == "len") = some .lenExact))
    (by decide +kernel) I.inv t
  have origin : (rowOf I.inv t).origin ≠ .noOrigin := by
    intro e
    refine kind ?_
    show L3.rowRange I.inv t = none
    unfold L3.rowRange
    rw [e]
  have parts : ((rowOf I.inv t).parts == .elementsOwned) = true := by rw [owned]; rfl
  simp only [decide_eq_false origin, parts, Bool.not_true, Bool.false_or, decide_eq_true_eq] at all
  exact all

/-- A storage a run is formed of is no run of segments. -/
theorem range_whole {t : Ty} (kind : I.cells.rangeKind t ≠ none) : I.cells.segmented t = false := by
  have all := rowOf_all (P := fun r => decide (r.origin = .noOrigin) || !r.subscript.contains .segmentOffset)
    (by decide +kernel) I.inv t
  have origin : (rowOf I.inv t).origin ≠ .noOrigin := by
    intro e
    refine kind ?_
    show L3.rowRange I.inv t = none
    unfold L3.rowRange
    rw [e]
  have whole : (!(rowOf I.inv t).subscript.contains .segmentOffset) = true := by
    simpa only [decide_eq_false origin, Bool.false_or] using all
  show (rowOf I.inv t).subscript.contains .segmentOffset = false
  simpa using whole

theorem range_words (I : ChapterInput) : RangeWords I.chapterSetting := by
  intro tc ty el w cells kind element typed
  have same : I.cells.overModes = tc := Option.some.inj cells
  subst same
  cases ty with
  | owned t =>
    have element : I.element (.owned t) = some el := element
    have typed : I.typed w (.owned t) = true := typed
    have kind : I.cells.rangeKind t ≠ none := kind
    have words := describes_of_typed kind element typed
    unfold describes at words
    simp only [Bool.and_eq_true] at words
    obtain ⟨⟨⟨len, rest⟩, admits⟩, _⟩ := words
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 len
    obtain ⟨h, hh, rest⟩ := (Option.any_eq_true _ _).1 rest
    obtain ⟨c, hc, _⟩ := (Option.any_eq_true _ _).1 rest
    refine ⟨range_whole kind, n, h, c, Owned.at_of_wordAt hn, Owned.at_of_wordAt hh, Owned.at_of_wordAt hc, ?_⟩
    have read : I.measureNat (.owned t) "len" w = some n := by
      show ((I.measureCell (.owned t) "len").bind fun c =>
        c.read (measuresOf I.inv t) (constCapacityOf t) (I.cells.pageSize t) w) = some n
      rcases range_len kind (element_named kind element typed).2 with cell | cell
      · have within := List.all_eq_true.1 admits _
          (List.mem_of_find?_eq_some (show (measuresOf I.inv t).find? (·.name == "len") = some .lenConstant from cell))
        have within : ((w.wordAt Layout.len).any fun k => (constCapacityOf t).getD k == k) = true := within
        rw [hn] at within
        have within : ((constCapacityOf t).getD n == n) = true := within
        rw [cell]
        show ((constCapacityOf t).or
          ((w.numberAt Layout.len).map fun k => (constCapacityOf t).getD k)) = some n
        rw [Owned.wordAt_number hn]
        cases cap : constCapacityOf t with
        | none => rfl
        | some m =>
          rw [cap] at within
          exact congrArg some (eq_of_beq within)
      · have within := List.all_eq_true.1 admits _
          (List.mem_of_find?_eq_some (show (measuresOf I.inv t).find? (·.name == "len") = some .lenExact from cell))
        have within : ((w.wordAt Layout.len).any fun k =>
            MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) k .lenExact == k) = true := within
        rw [hn] at within
        have within : (MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) n .lenExact == n) = true := within
        rw [cell]
        show (w.numberAt Layout.len).map (fun k =>
          MeasureCell.bounded (measuresOf I.inv t) (constCapacityOf t) k .lenExact) = some n
        rw [Owned.wordAt_number hn]
        exact congrArg some (eq_of_beq within)
    show (I.measureNat (.owned t) "len" w).map Int.ofNat = some (n : Int)
    rw [read]
    rfl
  | _ => exact absurd rfl kind

end ChapterInput
end Kernel
