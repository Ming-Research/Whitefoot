module

public import Whitefoot.ArgumentPaths
public import Whitefoot.Interfaces
public import Whitefoot.Realizes
public import Whitefoot.State

/-!
# A path of chapter 9 from what a parameter holds

A state reads a store part by part, and chapter 9 names places by paths. These say of
one path what both ask of the store: that each step meets its bounds and its shape
(`StandsFrom`), that the values it takes payloads of hold their variants
(`VariantsHeld`), and that the windows it counts slots in fit their types
(`FitsAlong`). `CallReaches` says all of it of a path a call writes, read as the call
reaches it.
-/

@[expose] public section


namespace Kernel

variable {T : Type}

/-- The selection the steps lead to, from another. -/
def walkFrom (tc : TypeCells T) (val : Valuation) (st : Store) (x : Option Sel) (steps : List (StepR T)) :
    Option Sel :=
  steps.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) x

/-- Whether the value at a selection holds the variant a payload step is taken
of, as chapter 7 asks of a place an access names (`Query.variant`). -/
def tagHeld (st : Store) : Sel → StepR T → Prop
  | .one p, .payload v _ => ∃ a, ownedAt st p = some a ∧ a.tag? = some v
  | _, _ => True

/-- Each payload step of a walk is taken of a value that holds its variant. -/
def VariantsHeld (tc : TypeCells T) (val : Valuation) (st : Store) : Sel → List (StepR T) → Prop
  | _, [] => True
  | x, s :: steps => tagHeld st x s ∧ ∀ y, selStep tc val st x s = some y → VariantsHeld tc val st y steps

/-- The steps lead now from `x` to `y` (`WalkNow`), each payload step taken of a value
that holds its variant. `more` says whether the path goes on after them. -/
def HeldWalk (tc : TypeCells T) (val : Valuation) (st : Store) (more : Bool) : Sel → List (StepR T) → Sel → Prop
  | x, [], y => y = x
  | x, s :: ss, y => tagHeld st x s ∧ ∃ z, StepNow tc val st (more || !ss.isEmpty) x s z ∧
      HeldWalk tc val st more z ss y

/-- `HeldWalk` by the listed steps (`stepsAt`): in the one store where `call` is false, so
that a path that goes on below a window's `last` or `next` is in the slot it is there, and
during a whole call otherwise. -/
def SelectsAt (tc : TypeCells T) (val : Valuation) (st : Store) (call more : Bool) : Sel → List (StepR T) → Sel → Prop
  | x, [], y => y = x
  | x, s :: ss, y => tagHeld st x s ∧ ∃ z, z ∈ stepsAt tc val st call (more || !ss.isEmpty) x s ∧
      SelectsAt tc val st call more z ss y

theorem selectsAt_call {tc : TypeCells T} {val : Valuation} {st : Store} {more : Bool} {ss : List (StepR T)} :
    ∀ {x y : Sel}, HeldWalk tc val st more x ss y → SelectsAt tc val st true more x ss y := by
  induction ss with
  | nil => exact id
  | cons s ss ih => exact fun ⟨tag, z, hz, rest⟩ => ⟨tag, z, mem_stepsAt.mpr hz, ih rest⟩

theorem HeldWalk.now {tc : TypeCells T} {val : Valuation} {st : Store} {more : Bool} {ss : List (StepR T)} :
    ∀ {x y : Sel}, HeldWalk tc val st more x ss y → WalkNow tc val st more x ss y := by
  induction ss with
  | nil => exact id
  | cons s ss ih => exact fun ⟨_, z, hz, rest⟩ => ⟨z, hz, ih rest⟩

/-- Each value a step of the path counts slots in fits the step's type, as far as
the values hold the variants the path is taken of. -/
def FitsAlong (tc : TypeCells T) (val : Valuation) (st : Store) (Fit : T → Owned → Prop) :
    Sel → List (StepR T) → Prop
  | _, [] => True
  | x, s :: ss => (∀ q b a, x = .one q → s.baseTy? = some b → ownedAt st q = some a → Fit b a) ∧
      (tagHeld st x s → ∀ y, StepNow tc val st (!ss.isEmpty) x s y → FitsAlong tc val st Fit y ss)

/-- The steps lead from `x` to `y`, each within its bounds and shape. -/
def StandsFrom [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (x : Sel) (ts : List (StepR T))
    (y : Sel) : Prop :=
  stepsHeld tc val st x ts = true ∧ walkFrom tc val st (some x) ts = some y

/-! ## A place a call writes -/

/-- Each measure a path takes is of one value, and of no range, whose length lies in no
place of the range. -/
def MeasuresOne (tc : TypeCells T) (val : Valuation) (st : Store) (x : Sel) (ts : List (StepR T)) : Prop :=
  ∀ i m, ts[i]? = some (.measure m) → ∀ z, WalkNow tc val st true x (ts.take i) z → ∃ c, z = .one c

/-- The place has a type, or it is the length of a window that has one: a call may write
a length, which has no type of its own. -/
def CallWritable (tc : TypeCells T) (rt : Root → Option T) (st : Store) (p : Place) : Prop :=
  (RowEdit.addressTy tc st rt p).isSome = true ∨
    ∃ c b e, RowEdit.addressTy tc st rt c = some b ∧ tc.elem b = some e ∧ p = c.below [Layout.len]

/-- The path `ts` from the selection `x` leads to the place `p`, where a window's end
stands for every slot a call's removals or appends reach (`stepsDuringCall`, and
`StepNow` where the path goes on below it): the path stands but for its ranges, which
select only the elements still in bounds (`HeldWalk`). The place `p` lies at or under
a place it selects, each measure it takes is of one value, `p` can be written by a call, and each value around `p` is there. -/
structure CallReaches [DecidableEq T] (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (st : Store)
    (Fit : T → Owned → Prop) (x : Sel) (ts : List (StepR T)) (p : Place) : Prop where
  stands : ∃ X, HeldWalk tc val st false x (stepsDuringCall ts) X ∧ ∃ q ∈ X.places, q.covers p = true
  fits : FitsAlong tc val st Fit x (stepsDuringCall ts)
  measures : MeasuresOne tc val st x (stepsDuringCall ts)
  writable : CallWritable tc rt st p
  around : ∀ c l, l ≠ [] → (c.below l).covers p = true → (ownedAt st c).isSome = true

end Kernel
