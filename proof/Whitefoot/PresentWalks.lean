module

public import Whitefoot.ArgumentPaths

/-!
# What the steps of a path select now

A path a call was given is read again in later stores of its activation. A
window its steps pass may have lost or gained elements by then, and a range
taken before may reach past the length. `WalkNow` says what the steps select
in such a store. Every range, at the end of the path or before it, selects what
is left of it below the length (`Sel.rangeBelow`). A step that goes on below a
window's `last` or `next` goes on in one slot, and which slot that is moves
with the length: from the `last` of one moment to any slot filled when the
call began. So a path that goes on there has one walk for each such slot
[WIN-2, EFF-5].
-/

@[expose] public section


namespace Kernel

variable {T : Type}

/-- Whether a window's part is the one slot at its end, which moves with the
length. -/
def WinPart.oneSlot : WinPart → Bool
  | .last | .next => true
  | _ => false

/-- What one step of a path selects now from `x`. `more` says whether the path
goes on after the step. -/
def StepNow (tc : TypeCells T) (val : Valuation) (st : Store) (more : Bool) (x : Sel) : StepR T → Sel → Prop
  | .range t lo hi, y => x.rangeBelow tc st t (val lo) (val hi) = some y
  | .part t w, y =>
    if (more && w.oneSlot) = true then
      ∃ z, formationStep tc val st x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
    else formationStep tc val st x (.part t w) = some y
  | s, y => formationStep tc val st x s = some y

/-- What the steps of a path select now from `x`. `more` says whether the path
goes on after them. -/
def WalkNow (tc : TypeCells T) (val : Valuation) (st : Store) (more : Bool) : Sel → List (StepR T) → Sel → Prop
  | x, [], y => y = x
  | x, s :: ss, y => ∃ z, StepNow tc val st (more || !ss.isEmpty) x s z ∧ WalkNow tc val st more z ss y

end Kernel
