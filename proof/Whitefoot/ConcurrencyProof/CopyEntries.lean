import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.OwnProofs.Overlap

/-! # The entries of a member's copy of a family of cells

A member's copy of a family is one keyed component that stores an entry only
for the cells the member accumulated into (`Cell.initialCopy`). This file says
which keys it stores and what a key it does not store reads as, and that a
strand's own run keeps what a binding of its activation shows where the run
writes neither at the place nor above it.
-/

namespace Kernel
namespace CopyEntries

/-! ## Keys -/

private theorem mem_cells (n : Nat) : ∀ (s : Sparse) (start : Nat),
    n ∈ (s.cells start).map (·.1) ↔ start ≤ n ∧ s.find? (n - start) ≠ none
  | .nil _, start => by simp [Sparse.cells, Sparse.find?]
  | .cell gap ps rest, start => by
    simp only [Sparse.cells, List.map_cons, List.mem_cons, mem_cells n rest, Sparse.find?]
    by_cases below : n - start < gap
    · simp only [below, ↓reduceIte, ne_eq, not_true_eq_false, and_false, iff_false]
      omega
    · by_cases here : n - start = gap
      · simp only [below, here, Nat.lt_irrefl, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
        omega
      · simp only [below, here, ↓reduceIte]
        have e : n - (start + gap + 1) = n - start - (gap + 1) := by omega
        rw [e]
        constructor
        · rintro (eq | ⟨le, h⟩)
          · omega
          · exact ⟨by omega, h⟩
        · rintro ⟨le, h⟩
          exact .inr ⟨by omega, h⟩

/-- The keys of a component are the indices it stores an entry for. -/
theorem mem_keys {s : Sparse} {n : Nat} : n ∈ s.keys ↔ s.find? n ≠ none := by
  have h := mem_cells n s 0
  simpa only [Nat.zero_le, true_and, Nat.sub_zero] using h

/-- An index with no entry reads as the default. -/
theorem get_unstored {s : Sparse} {n : Nat} (h : s.find? n = none) :
    s.get n = some (Sparse.absent s.numbers n) := by
  simp [Sparse.get, h, Sparse.unpack]

/-- No entry under a filled default reads as the default does. -/
theorem get_stored {s : Sparse} {n : Nat} {w : EntryFill} (default : s.numbers = .filled w)
    (h : s.find? n ≠ none) : s.get n ≠ some (Sparse.absent (.filled w) n) := by
  cases found : s.find? n with
  | none => exact absurd found h
  | some ps =>
    rw [Sparse.get, found, default]
    by_cases nil : ps = .nil
    · subst nil
      simp [Sparse.unpack]
    · rw [Sparse.unpack_present nil]
      intro eq
      by_cases same : ps = w.parts
      · simp [Sparse.present, same, Sparse.absent] at eq
      · simp [Sparse.present, same, Sparse.absent] at eq

/-- What a place just below a keyed root holds. -/
theorem get_entry {s : Store} {r : Root} {e : Sparse} (h : s.root? r = some (.owned (.keyed e))) (n : Nat) :
    s.get? ⟨r, [n]⟩ = (e.get n).map Held.owned := by
  rw [PlaceFrame.get?_root_owned h, Owned.at?]
  cases e.get n <;> rfl

/-- What an entry's payload holds. -/
theorem get_payload {s : Store} {r : Root} {e : Sparse} (h : s.root? r = some (.owned (.keyed e))) (n : Nat) :
    s.get? ⟨r, [n, 0]⟩ = ((e.get n).bind fun v => v.at? [0]).map Held.owned := by
  rw [PlaceFrame.get?_root_owned h, Owned.at?]
  cases e.get n <;> rfl

/-! ## The strand's own activation -/

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {z : StrandId} {inside : Machine P → Prop}

/-- An activation numbered at the start of a strand's run and there at its end
is there throughout: none that ended begins again. -/
theorem act_there {a d : Machine P} {act : ActId} (path : StepsAlone c env z inside a d)
    (inv : FrameStep.Inv a) (numbered : FrameStep.Allocated a act) (last : act ∈ d.store.acts) :
    act ∈ a.store.acts := by
  induction path with
  | refl => exact last
  | step a m d _ first _ ih =>
    have rel := FrameStep.stepAt_rel (src := .strand z) inv first
    have later : FrameStep.Allocated m act :=
      ⟨Nat.lt_of_lt_of_le numbered.1 (rel.grow _).1,
        FrameStep.reservedGrow numbered.2 fun y => (rel.grow y).2⟩
    exact (rel.numbered act (ih rel.now later last)).resolve_right fun h => h numbered

/-- Along one strand's run, a place at a binding of an activation that is
there at both ends keeps its observation where no event of the run writes at
or above it. -/
theorem own_observe {a d : Machine P} {act : ActId} {name : String} {x : Place}
    (path : StepsAlone c env z inside a d) (inv : FrameStep.Inv a) (valid : PlaceFrame.Valid a)
    (root : x.root = .binding act name) (first : act ∈ a.store.acts) (last : act ∈ d.store.acts)
    (clear : ∀ e ∈ stepEvents a d, ∀ y, e.kind = .access y → y.writes = true → y.place.covers x = false) :
    a.store.observe x = d.store.observe x := by
  have run : ∃ es, d.trace.toList = a.trace.toList ++ es ∧
      ((∀ e ∈ es, ∀ y, e.kind = .access y → y.writes = true → y.place.covers x = false) →
        a.store.observe x = d.store.observe x) := by
    clear clear
    induction path with
    | refl => exact ⟨[], (List.append_nil _).symm, fun _ => rfl⟩
    | step a m d _ move rest ih =>
      have progress := PlaceFrame.step (src := .strand z) valid move
      have rel := FrameStep.stepAt_rel (src := .strand z) inv move
      have numbered := inv.acts act first
      have later : FrameStep.Allocated m act :=
        ⟨Nat.lt_of_lt_of_le numbered.1 (rel.grow _).1,
          FrameStep.reservedGrow numbered.2 fun y => (rel.grow y).2⟩
      have mid := act_there rest rel.now later last
      obtain ⟨head, grown, _⟩ := progress.2.2.2
      obtain ⟨tail, ended, kept⟩ := ih rel.now progress.valid mid last
      refine ⟨head ++ tail, by rw [ended, grown, List.append_assoc], fun clean => ?_⟩
      refine (progress.observes (fun ev he y kind hw => ?_) (fun act' name' root' => ?_)).trans
        (kept fun ev he => clean ev (List.mem_append_right _ he))
      · unfold stepEvents at he
        rw [grown, show a.trace.size = a.trace.toList.length by simp, List.drop_left] at he
        exact clean ev (List.mem_append_left _ he) y kind hw
      · rw [root] at root'
        obtain ⟨rfl, _⟩ := Root.binding.inj root'
        exact ⟨fun _ => mid, fun _ => first⟩
  obtain ⟨es, trace, kept⟩ := run
  unfold stepEvents at clear
  rw [trace, show a.trace.size = a.trace.toList.length by simp, List.drop_left] at clear
  exact kept clear

end

/-! ## A part of a family -/

/-- A part of a family is at the payload of one entry. -/
theorem entry_of {x : CellPart} {cells : List Cell} (h : x.In cells) (family : x.sub ≠ []) :
    ∃ n, x.sub = [n, 0] := by
  obtain ⟨_, _, _, _, part⟩ := h
  unfold CellPlaces.Part at part
  split at part
  · exact absurd part.2 family
  · obtain ⟨n, _, _, eq⟩ := part
    exact ⟨n, eq⟩

/-- Every part of a cell that has a part inside its copy is inside it. -/
theorem family_of {x x' : CellPart} {cells : List Cell} (h : x.In cells) (h' : x'.In cells)
    (index : x'.index = x.index) (family : x.sub ≠ []) : x'.sub ≠ [] := by
  obtain ⟨cl, at_, _, _, part⟩ := h
  obtain ⟨cl', at', _, _, part'⟩ := h'
  rw [index, at_] at at'
  obtain rfl := Option.some.inj at'
  unfold CellPlaces.Part at part part'
  split at part
  · exact absurd part.2 family
  · rename_i many
    rw [many] at part'
    obtain ⟨n, _, _, eq⟩ := part'
    rw [eq]
    simp

/-! ## Which parts a join combines -/

/-- A join combines a part of a family only where some copy stores its entry. -/
theorem joined_stored {s : Store} {acts : List ActId} {x : CellPart} : ∀ {cells : List Cell} {i : Nat},
    x ∈ joinedParts s acts i cells →
      x.sub = [] ∨ ∃ n, x.sub = [n, 0] ∧ ∃ a ∈ acts, n ∈ s.storedKeys (copyPlace a x.index)
  | [], _, h => by cases h
  | c :: cells, i, h => by
    rcases List.mem_append.mp h with h | h
    · unfold Cell.joined at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .inl rfl
      · obtain ⟨n, mem, rfl⟩ := List.mem_map.mp h
        have kept := mem_withoutRepeats.mp (List.mem_filter.mp mem).1
        obtain ⟨a, ha, stored⟩ := List.mem_flatMap.mp kept
        exact .inr ⟨n, rfl, a, ha, stored⟩
    · exact joined_stored h

/-- A cell that is one place is always combined, and a part of a family where
some copy stores its entry. -/
theorem stored_joined {s : Store} {acts : List ActId} {x : CellPart} {cells : List Cell} (hx : x.In cells)
    (h : x.sub = [] ∨ ∃ n, x.sub = [n, 0] ∧ ∃ a ∈ acts, n ∈ s.storedKeys (copyPlace a x.index)) :
    x ∈ joinedParts s acts 0 cells := by
  obtain ⟨cl, at_, _, fam, part⟩ := hx
  refine mem_joinedParts at_ ?_
  rw [Nat.zero_add]
  obtain ⟨index, sub, cell, family⟩ := x
  dsimp only at at_ fam part h ⊢
  subst fam
  unfold CellPlaces.Part at part
  unfold Cell.joined
  cases many : cl.elements with
  | none =>
    rw [show cl.places.elements = none from many] at part
    obtain ⟨rfl, rfl⟩ := part
    exact List.mem_singleton.mpr rfl
  | some e =>
    rw [show cl.places.elements = some e from many] at part
    obtain ⟨n, takes, rfl, rfl⟩ := part
    rcases h with h | ⟨n', eq, a, ha, stored⟩
    · cases h
    · obtain rfl := (List.cons.inj eq).1
      exact List.mem_map.mpr ⟨n, List.mem_filter.mpr
        ⟨mem_withoutRepeats.mpr (List.mem_flatMap.mpr ⟨a, ha, stored⟩), takes⟩, rfl⟩

end CopyEntries
end Kernel
