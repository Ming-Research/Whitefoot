module

public import Whitefoot.PathStands
public import Whitefoot.StateRows
public import Whitefoot.StateProof.Writes.Observations
public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.StateProof.CallWrites.Places

/-!
# What a state and chapter 9 read of one value

Chapter 9 finds the places of a path of a function's row by its type cells
(`selStep`), and the states by the setting's fields, elements and slots
(`observePath`). These are the facts both readings share: what the words of a
value's descriptor are, that the words of a layout are only support, the offsets
of a range and the elements of a reference to one. `PlacesSeen` says from them
where each part a state observes lies.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace PlacesAgree

open Writes CallWrites

variable {σ : StateSetting} {T : Type}

/-! ## The store and a value in it -/

theorem below_twice (p : Place) (q r : Path) : (p.below q).below r = p.below (q ++ r) := by
  unfold Place.below
  simp only [List.append_assoc]

/-- What a place below one that holds a value holds. -/
theorem owned_below {st : Store} {p : Place} {a : Owned} (h : ownedAt st p = some a) (q : Path) :
    ownedAt st (p.below q) = a.at? q := by
  have e := ownedAt_suffix st p q
  rw [h] at e
  exact e

theorem held_of_owned {st : Store} {p : Place} {a : Owned} (h : ownedAt st p = some a) :
    st.get? p = some (.owned a) := by
  unfold ownedAt at h
  split at h
  · next e =>
    cases h
    exact e
  · cases h

theorem wordAt_eq {st : Store} {p : Place} {a : Owned} (h : ownedAt st p = some a) (i : Nat) :
    wordAt st p i = wordIn a i := by
  have e := owned_below h [i]
  unfold wordAt wordIn
  rw [← e]
  unfold ownedAt
  cases st.get? (p.below [i]) with
  | none => rfl
  | some x =>
    cases x with
    | owned w => cases w <;> rfl
    | _ => rfl

/-- The words the descriptor of a value gives. -/
theorem words_of {st : Store} {p : Place} {a : Owned} {n h c : Nat} (ha : ownedAt st p = some a)
    (hd : descriptor st p = some (n, h, c)) :
    wordIn a Layout.len = some n ∧ wordIn a Layout.head = some h ∧ wordIn a Layout.cap = some c := by
  unfold descriptor at hd
  rw [wordAt_eq ha, wordAt_eq ha, wordAt_eq ha] at hd
  split at hd
  · next hn hh hc =>
    cases hd
    exact ⟨hn, hh, hc⟩
  · cases hd

/-! ## Support -/

/-- A part that is only support, and that no reading of a row refuses. -/
def Supports (x : ObservedPart) : Prop := x.support = true ∧ x.typed = true ∧ x.backed = true

theorem supports_words (base : Path) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) :
    ∀ x ∈ layoutWords σ false base ty (some a) q, Supports x := by
  intro x hx
  rw [layoutWords_list] at hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, rfl, rfl⟩

theorem supports_slotWords (base : Path) (ty : σ.Ty) (a : Owned) (z : Int) :
    ∀ x ∈ slotWords σ base ty a z, Supports x := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, rfl, rfl⟩

/-! ## Paths and offsets -/

section Walk

variable {tc : TypeCells T} {pos : String → Sym → Prop} {val : Valuation} {st : Store} {idx : String → Option Int}

theorem walk_none : ∀ steps : List (StepR T), walkFrom tc val st none steps = none
  | [] => rfl
  | _ :: steps => walk_none steps

theorem walk_cons (x : Sel) (s : StepR T) (steps : List (StepR T)) :
    walkFrom tc val st (some x) (s :: steps) = walkFrom tc val st (selStep tc val st x s) steps := rfl

/-- The offsets of a row's range, its positions read by `idx`. -/
theorem interval_offsets (named : ∀ x s, pos x s → idx x = some ((val s : Nat) : Int)) {lo hi : String} {l h : Sym}
    (hl : pos lo l) (hh : pos hi h) :
    intervalOffsets idx lo hi = some (List.range' (val l) (val h - val l)) := by
  have t1 : ((val l : Nat) : Int).toNat = val l := by omega
  have t2 : (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat = val h - val l := by omega
  unfold intervalOffsets
  rw [named lo l hl, named hi h hh]
  show (if 0 ≤ ((val l : Nat) : Int) ∧ 0 ≤ ((val h : Nat) : Int) then
    some (List.range' ((val l : Nat) : Int).toNat (((val h : Nat) : Int) - ((val l : Nat) : Int)).toNat) else none) = _
  rw [ite_eq_left ⟨by omega, by omega⟩, t1, t2]

theorem offsets_range (lo hi : Nat) : offsets lo hi = List.range' lo (hi - lo) := by
  rw [offsets, List.range'_eq_map_range]
  exact List.map_congr_left fun k _ => Nat.add_comm k lo

/-! ## Through a reference to a range -/

theorem run_part (st : Store) (es : List Place) (i : Nat) :
    (projectRange st es).at? [i] = es[i]?.bind (ownedAt st) := by
  rw [projectRange_at]
  simp only [List.append_nil]

/-- What a subscript of a range observes: its element, after a mark. -/
theorem observe_run (st : Store) (es : List Place) {t u : σ.Ty} (hu : σ.element t = some u) (rest : ObservationPath)
    (base : Path) {i : Nat} (inside : i < es.length) :
    observePath σ idx (.index (Int.ofNat i) :: rest) base t (some (projectRange st es)) true =
      { absentPart base with number := some (Int.ofNat i) } ::
        observePath σ idx rest (base ++ [i]) u ((projectRange st es).at? [i]) false := by
  have ok : 0 ≤ Int.ofNat i ∧ (Int.ofNat i).toNat < (projectRange st es).partCount :=
    ⟨Int.natCast_nonneg i, by rw [projectRange_count]; exact inside⟩
  rw [observe_slot idx _ rest base t u _ hu, ite_eq_left ok]
  rfl

end Walk

end PlacesAgree
end StateProof
end Kernel
