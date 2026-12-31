module

public import Whitefoot.ChapterSettingProof.WindowLayout
public import Whitefoot.OwnProofs.Consequences

/-! # The stored descriptor and slot array of a typed window -/

@[expose] public section


namespace Kernel.ChapterInput

open WinFacts StateProof.WindowChanges

variable {I : ChapterInput} {t : Ty} {s : WinShape} {a : Owned}

private theorem plain_end {l c : Int} {rest : Parts} (plain : I.cells.segmented t = false)
    (ends : afterSlots I.cells t l c rest = true) : rest = .nil := by
  cases rest with
  | nil => rfl
  | vacant => cases ends
  | full x r => cases x <;> cases r <;> simp [afterSlots, plain] at ends

/-- A linear layout skips the head when reading a view. Its stored
word is nevertheless fixed by the type's header check. -/
private theorem typed_parts (cells : WindowCells I t s) (typed : I.typed a (.owned t) = true) :
    ∃ l c d xs e n,
      a = .agg false 0 (.full (.int 64 false l) (.full (.int 64 false c)
        (.full (.int 64 false d) (.full (.agg false 0 xs) .nil)))) ∧
      (s.isRing = false → d = 0) ∧ I.cells.elem t = some e ∧
      slotsFitF (fitsF I.cells n e) [] 0 xs = true := by
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp cells.layout.element
  obtain ⟨parts, e, elem, _⟩ := element_spec (I := I) (t := t) he
  have agg : ∃ hp tag ps, a = .agg hp tag ps := by
    obtain ⟨id, ts, cs, fs, rfl⟩ := cells.named
    exact named_aggregate (I := I) typed (parts_no_handle (by rw [parts, Bool.or_true]))
  obtain ⟨hp, tag, ps, rfl⟩ := agg
  have fit : fitsF I.cells ((Owned.agg hp tag ps).size + 1) t (.agg hp tag ps) [] = true := typed
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true,
    ↓reduceIte, elem, cells.noKey, Bool.and_eq_true] at fit
  obtain ⟨⟨_, noEntry, node⟩, shape, slots, words⟩ := fit
  obtain ⟨flags, header⟩ := Bool.and_eq_true_iff.mp node
  simp only [flagsFit, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at flags
  obtain ⟨⟨value, flag⟩, tagged⟩ := flags
  have row := slots_row elem cells.noKey noEntry value
  rw [no_variants (by rw [row]; rfl)] at tagged
  have tag0 : tag = 0 := tagged.elim id fun h => by cases h
  rw [elem, cells.noKey] at flag
  have heap0 : hp = false := flag
  subst tag hp
  simp only [elem, Option.isNone_some, cells.noKey, Bool.false_or] at header
  obtain ⟨l, c, d, _, _, _, _, rest, rfl⟩ :=
    words_there (I := I) (heap := false) (tag := 0) words
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sh, st, xs, tail, eq⟩ :=
    letI := Ty.decEq
    window_form shape
  cases eq
  obtain ⟨⟨_, _, ends⟩, _⟩ := (letI := Ty.decEq; window_iff.1 shape)
  obtain rfl := plain_end cells.plain ends
  simp only [headerFits, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at header
  obtain ⟨⟨⟨⟨rfl, rfl⟩, origin⟩, _⟩, _⟩ := header
  refine ⟨l, c, d, xs, e, _, rfl, ?_, elem, slots⟩
  intro linear
  simpa [cells.ring, linear] using origin

/-- Each descriptor word has the exact unsigned representation. The
slot array has the indicated capacity, and all occupied slots are
checked at one element type without any exempt paths. -/
theorem typed_window_storage {v : View} (cells : WindowCells I t s)
    (typed : I.typed a (.owned t) = true) (view : (WindowLayout.machine s.isRing).view a = some v) :
    ∃ xs e n,
      a = .agg false 0 (.full (u64V v.len) (.full (u64V v.cap)
        (.full (u64V v.head) (.full (.agg false 0 xs) .nil)))) ∧
      xs.length = v.cap ∧ I.cells.elem t = some e ∧
      slotsFitF (fitsF I.cells n e) [] 0 xs = true := by
  have words := window_words cells typed
  obtain ⟨len, cap, heap, mark, ys, array, size, _⟩ := machine_view view
  have l := word_at len words.stored.1
  have c := word_at cap words.stored.2.1
  obtain ⟨lenWord, capWord, d, xs, e, n, rfl, zero, elem, slots⟩ := typed_parts cells typed
  have h : Owned.int 64 false d = u64V v.head := by
    cases ring : s.isRing with
    | false =>
      rw [ring] at view
      rw [zero ring, (view_wf view).2.2 rfl]
      rfl
    | true =>
      rw [ring] at view
      exact Option.some.inj (view_head view words)
  have arr : Owned.agg false 0 xs = .agg heap mark ys := Option.some.inj array
  have same : xs = ys := by cases arr; rfl
  subst ys
  refine ⟨xs, e, n, ?_, size, elem, slots⟩
  have hl : Owned.int 64 false lenWord = u64V v.len := Option.some.inj l
  have hc : Owned.int 64 false capWord = u64V v.cap := Option.some.inj c
  rw [hl, hc, h]

private theorem slot_fits {n i : Nat} {xs : Parts} {w : Owned}
    (fits : slotsFitF (fitsF I.cells n t) [] 0 xs = true)
    (atSlot : xs.get? i = some (some w)) : fitsF I.cells n t w [] = true := by
  rcases slotsFitF_at 0 xs i w fits atSlot with hole | fit
  · cases hole
  · exact fit

/-- A path continuing into one element rules out integer siblings,
even in a different array checked at the same element type. -/
theorem no_integer_slots {n m i : Nat} {xs ys : Parts} {hp : Bool} {tag : Nat} {parts : Parts}
    (source : slotsFitF (fitsF I.cells n t) [] 0 xs = true)
    (inside : xs.get? i = some (some (.agg hp tag parts)))
    (other : slotsFitF (fitsF I.cells m t) [] 0 ys = true)
    (j bits : Nat) (signed : Bool) (value : Int) :
    ys.get? j ≠ some (some (.int bits signed value)) := by
  intro integer
  have agg := slot_fits source inside
  have scalar := slot_fits other integer
  cases n with
  | zero => cases agg
  | succ n =>
    cases m with
    | zero => cases scalar
    | succ m =>
      have prim : I.cells.primitive t = true := (Bool.and_eq_true_iff.mp scalar).1
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl,
        Bool.false_eq_true, ↓reduceIte, prim, Bool.not_true, Bool.false_and] at agg

end Kernel.ChapterInput
