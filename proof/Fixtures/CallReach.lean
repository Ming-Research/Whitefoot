import Fixtures.ArgumentRuns
import Whitefoot.PathStands
import Whitefoot.RegionReads
import Whitefoot.StateProof.Edges

/-!
# The places a call reaches along a written path [EFF-5, WIN-1]

`w` is a window of two elements in four slots, and a call removes elements at its end
(`w.last`). The path stands for each slot the removals reach, so the first element is a
place of it (`reached`), though `last` is the second while the arguments are evaluated.
A slot past the length holds nothing to remove and is no place of it (`free`), and the
window's length is none either (`length`): a row that removes names it by a path of its
own (`measured`).
-/

namespace CallReach

open Kernel
open OwnFixture (T cells)
open ArgumentRuns (window)

def w : Place := ⟨.constant "w", []⟩

def st : Store := { roots := [(w.root, .owned (window 2 4))] }

def types (_ : Root) : Option T := some "Slots<u64>"

def positions : Valuation := fun _ => 0

def slot (k : Nat) : Place := w.below [Layout.slots, k]

deriving instance DecidableEq for Sel

abbrev Reaches (steps : List (StepR T)) (p : Place) : Prop :=
  CallReaches cells types positions st (RegionReads.Shaped cells) (.one w) steps p

def last : List (StepR T) := [.part "Slots<u64>" .last]

theorem held : ownedAt st w = some (window 2 4) := by decide +kernel

theorem shaped (steps : List (StepR T)) (one : ∃ s, steps = [s] ∧ (s.baseTy? = some "Slots<u64>" ∨ s.baseTy? = none)) :
    FitsAlong cells positions st (RegionReads.Shaped cells) (.one w) steps := by
  obtain ⟨s, rfl, base⟩ := one
  refine ⟨fun q b a same is at_ => ?_, fun _ _ _ => trivial⟩
  cases same
  rcases base with base | base
  · rw [base] at is
    cases is
    rw [held] at at_
    cases at_
    show windowShapedExcept cells "Slots<u64>" (window 2 4) (fun _ => true) = true
    decide +kernel
  · rw [base] at is
    cases is

/-- What lies around a place of the window. -/
theorem around {path : Path} (each : ∀ n < path.length, (ownedAt st (w.below (path.take n))).isSome = true) (c : Place)
    (l : Path) (some_ : l ≠ []) (covers : (c.below l).covers (w.below path) = true) : (ownedAt st c).isSome = true := by
  obtain ⟨root, more, eq⟩ := StateProof.covers_iff.1 covers
  have root : c.root = w.root := root.symm
  have eq : (c.path ++ l) ++ more = path := eq
  have shorter : c.path.length < path.length := by
    rw [← eq]
    have := List.length_pos_iff.2 some_
    simp only [List.length_append]
    omega
  have here : c = w.below (path.take c.path.length) := by
    rw [← eq, List.append_assoc, List.take_left]
    cases c
    simp only [Place.below, w] at root ⊢
    rw [root]
    rfl
  rw [here]
  exact each _ shorter

/-- The first element, which a second removal takes. -/
theorem reached : Reaches last (slot 0) where
  stands := ⟨.elems w.run [slot 0, slot 1], ⟨by decide +kernel, by decide +kernel⟩, slot 0, List.mem_cons_self,
    by decide +kernel⟩
  variants := ⟨trivial, fun _ _ => trivial⟩
  fits := shaped _ ⟨_, rfl, .inl rfl⟩
  measures := by
    intro i m at_
    cases i with
    | zero => cases at_
    | succ => cases at_
  writable := .inl (by decide +kernel)
  around := around (by decide +kernel)

/-- The length, by the path a row names it by. -/
theorem measured : Reaches [.measure Layout.len] (w.below [Layout.len]) where
  stands := ⟨.one (w.below [Layout.len]), ⟨by decide +kernel, by decide +kernel⟩, w.below [Layout.len],
    List.mem_cons_self, by decide +kernel⟩
  variants := ⟨trivial, fun _ _ => trivial⟩
  fits := shaped _ ⟨_, rfl, .inr rfl⟩
  measures := by
    intro i m at_
    cases i with
    | zero => exact ⟨w, rfl⟩
    | succ => cases at_
  writable := .inr ⟨w, "Slots<u64>", "u64", by decide +kernel, by decide +kernel, rfl⟩
  around := around (by decide +kernel)

/-- A place outside the slots the removals reach. -/
theorem outside {p : Place} (apart : (slot 0).covers p = false) (apart' : (slot 1).covers p = false) :
    ¬ Reaches last p := by
  intro h
  obtain ⟨X, stands, q, mem, under⟩ := h.stands
  have walk : walkFrom cells positions st (some (.one w)) (stepsDuringCall last) =
      some (.elems w.run [slot 0, slot 1]) := by decide +kernel
  have eq := Option.some.inj (stands.2.symm.trans walk)
  subst eq
  have mem : q = slot 0 ∨ q = slot 1 := by simpa [Sel.places] using mem
  rcases mem with rfl | rfl
  · rw [apart] at under
    cases under
  · rw [apart'] at under
    cases under

theorem free : ¬ Reaches last (slot 2) := outside (by decide +kernel) (by decide +kernel)

theorem length : ¬ Reaches last (w.below [Layout.len]) := outside (by decide +kernel) (by decide +kernel)

end CallReach
