import Fixtures.SuffixCounterexamples
import Whitefoot.OwnProofs.ReleaseWalks

/-!
# A release walk under a slot map that repeats a slot (L4, block H)

A storage type with elements but no window, range, page or segment says
nothing to a judgment about its slot map. Where the map sends two offsets to
one slot, a value still fits the type, and its walk ends the one handle it
holds twice. `LawfulCells` therefore asks distinct slots of every type with an
element type.
-/

namespace SuffixCounter

open Kernel

/-- Type `0` stores handles, of type `2`, at the slots `slot` gives. -/
def handleCells (slot : Nat → Nat → Nat → Nat) : TypeCells Nat :=
  { suffixCells false (fun _ _ => none) slot with
    elem := fun t => if t == 0 then some 2 else none
    window := fun _ => false
    subscript := fun _ => { injective := false, reads := false, slot }
    handle := fun t => t == 2 }

def oneObject : ObjId := ([], 0)

/-- A storage of length 2 over the given slots. -/
def handleRun (slots : Parts) : Owned :=
  .agg false 0 (.full (word 2) (.full (word 2) (.full (word 0) (.full (.agg false 0 slots) .nil))))

/-- One handle in slot 0, and slot 1 empty. -/
def oneHandle : Owned := handleRun (.full (.handle oneObject) (.vacant .nil))

/-- A handle in each slot. -/
def twoHandles : Owned := handleRun (.full (.handle oneObject) (.full (.handle oneObject) .nil))

def repeating : TypeCells Nat := handleCells fun _ _ _ => 0

def separate : TypeCells Nat := handleCells fun _ _ i => i

-- Every offset selects slot 0: the value fits, and the walk names its handle twice.
#guard fitsTy repeating 0 oneHandle
#guard oneHandle.handles == [oneObject]
#guard releaseWalk repeating 0 oneHandle == [oneObject, oneObject]
-- Under distinct slots the same value does not fit, and a full one is walked once per handle.
#guard !fitsTy separate 0 oneHandle
#guard fitsTy separate 0 twoHandles
#guard releaseWalk separate 0 twoHandles == twoHandles.handles

theorem repeatingNotLawful : ¬ LawfulCells repeating := fun h =>
  absurd (h.slot_inj 0 rfl 0 2 0 1 (by decide) (by decide) rfl) (by decide)

/-- Declining to promise injectivity to a judgment does not by itself make a
type's cells unlawful. -/
theorem separateLawful : LawfulCells separate := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, fun _ h => absurd h Bool.false_ne_true, fun _ => rfl⟩
  · intro _ h
    exact absurd h Bool.false_ne_true
  · intro _ _ _ _
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro _ h
    exact absurd rfl h
  · intro _ h
    exact absurd h (Nat.lt_irrefl 0)
  · intro _ h
    exact absurd h Bool.false_ne_true
  · intro t ht
    have one : t = 1 := by simpa [separate, handleCells, suffixCells] using ht
    subst one
    exact ⟨rfl, rfl⟩

end SuffixCounter
