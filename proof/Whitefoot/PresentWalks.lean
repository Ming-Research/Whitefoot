module

public import Whitefoot.OwnStatements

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

/-- What a range from `lo` up to `hi` of a selection holds below the
selection's present length, whether `hi` is at or below that length or past it.
Where a window lost elements since the range was accepted, the range no longer
meets its bound (`Sel.stepBound`), and these are the elements of it that are
still there. -/
def Sel.rangeBelow (tc : TypeCells T) (st : Store) (t : T) (lo hi : Nat) : Sel → Option Sel
  | .one q => (descriptor st q).bind fun (n, h, c) =>
      if !tc.segmented t && decide (n ≤ c) then
        some (.elems q.run (slotPlaces (tc.subscript t) q h c (offsets lo (min hi n))))
      else none
  | .elems b es => if b.keyed then none else some (.elems b ((es.drop lo).take (hi - lo)))

/-- Whether a window's part is the one slot at its end, which moves with the
length. -/
def WinPart.oneSlot : WinPart → Bool
  | .last | .next => true
  | _ => false

/-- Whether a step selects an ordered run of elements, whose own offsets the next
subscript or range counts. -/
def StepR.ordered : StepR T → Bool
  | .range .. | .page .. | .segment .. | .segAll _ => true
  | .part _ w => !w.oneSlot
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

/-- What one step of a path selects from `x`, listed: in one store where `call` is
false, a step that goes on below a window's `last` or `next` being in the slot it is
there, and during a whole call otherwise (`StepNow`). -/
def stepsAt (tc : TypeCells T) (val : Valuation) (st : Store) (call more : Bool) (x : Sel) : StepR T → List Sel
  | .range t lo hi => (x.rangeBelow tc st t (val lo) (val hi)).toList
  | .part t w =>
    if (more && w.oneSlot) = true then
      (formationStep tc val st x (.part t (if call then w.duringCall else w))).toList.flatMap fun z =>
        z.places.map Sel.one
    else (formationStep tc val st x (.part t w)).toList
  | s => (formationStep tc val st x s).toList

/-- What the steps of a path select from `x`, listed (`stepsAt`). -/
def walksAt (tc : TypeCells T) (val : Valuation) (st : Store) (call more : Bool) : Sel → List (StepR T) → List Sel
  | x, [] => [x]
  | x, s :: ss => (stepsAt tc val st call (more || !ss.isEmpty) x s).flatMap fun z =>
      walksAt tc val st call more z ss

theorem mem_stepsAt {tc : TypeCells T} {val : Valuation} {st : Store} {more : Bool} {x y : Sel} {s : StepR T} :
    y ∈ stepsAt tc val st true more x s ↔ StepNow tc val st more x s y := by
  cases s with
  | part t w =>
    show y ∈ (if (more && w.oneSlot) = true then
        (formationStep tc val st x (.part t w.duringCall)).toList.flatMap fun z => z.places.map Sel.one
      else (formationStep tc val st x (.part t w)).toList) ↔
      if (more && w.oneSlot) = true then
        ∃ z, formationStep tc val st x (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val st x (.part t w) = some y
    by_cases slot : (more && w.oneSlot) = true
    · rw [ite_eq_left slot, ite_eq_left slot]
      constructor
      · intro h
        obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp h
        obtain ⟨e, he, eq⟩ := List.mem_map.mp hy
        exact ⟨z, Option.mem_toList.mp hz, e, he, eq.symm⟩
      · intro ⟨z, hz, e, he, eq⟩
        exact List.mem_flatMap.mpr ⟨z, Option.mem_toList.mpr hz, List.mem_map.mpr ⟨e, he, eq.symm⟩⟩
    · rw [ite_eq_right slot, ite_eq_right slot]
      exact Option.mem_toList
  | _ => exact Option.mem_toList

/-- The list during a call holds what the steps select now. -/
theorem mem_walksAt {tc : TypeCells T} {val : Valuation} {st : Store} {more : Bool} {ss : List (StepR T)} :
    ∀ {x y : Sel}, y ∈ walksAt tc val st true more x ss ↔ WalkNow tc val st more x ss y := by
  induction ss with
  | nil => exact List.mem_singleton
  | cons s ss ih =>
    intro x y
    constructor
    · intro h
      obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp h
      exact ⟨z, mem_stepsAt.mp hz, ih.mp hy⟩
    · intro ⟨z, hz, hy⟩
      exact List.mem_flatMap.mpr ⟨z, mem_stepsAt.mpr hz, ih.mpr hy⟩

end Kernel
