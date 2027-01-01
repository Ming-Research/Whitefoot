import Fixtures.Lowering
import Whitefoot.PathStands
import Whitefoot.RegionReads
import Whitefoot.Realizes

/-!
# Where an in-place update writes a call's result [OP-12, EFF-5]

A call updates `r^.x`, and `r` refers to the payload of the second variant of `choice`. The
path the row writes at goes through that payload (`path`), and must stand in the store the
call left (`ParametersReach.writtenBack`). It does when `choice` still holds the second
variant (`held`). When it holds the first one, each step still selects a place and the place
still has a type, so only the variant says that the path does not stand (`other_variant`).
-/

namespace ResultThroughPayload

open Kernel
open OwnFixture (T cells u)

def choice : Place := ⟨.constant "choice", []⟩

def types (_ : Root) : Option T := some "TokenOrCell"

def positions : Valuation := fun _ => 0

/-- The variant `tag`, with a payload of one field. -/
def value (tag : Nat) : Owned := .agg false tag (.full (.agg false 0 (.full (u 7) .nil)) .nil)

def st (tag : Nat) : Store := { roots := [(choice.root, .owned (value tag))] }

/-- The field `x` of the second variant's payload. -/
def path : List (StepR T) := [.payload 1 0, .field 0]

def written : Place := choice.below [0, 0]

/-- What the field asks of the path and of the place, for the store alone. -/
def Stands (now : Store) : Prop :=
  (RowEdit.addressTy cells now types written).isSome = true ∧
    StandsFrom cells positions now (.one choice) path (.one written) ∧
    VariantsHeld cells positions now (.one choice) path ∧
    FitsAlong cells positions now (RegionReads.Shaped cells) (.one choice) path

/-- The first step leads to the payload, and no other place. -/
theorem first_step {now : Store} {y : Sel} (step : selStep cells positions now (.one choice) (.payload 1 0) = some y) :
    y = .one (choice.below [0]) :=
  (Option.some.inj step).symm

theorem held : Stands (st 1) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, rfl⟩, ⟨⟨value 1, by decide +kernel, rfl⟩, fun y step => ?_⟩,
    ⟨fun q b a _ base => by cases base, fun _ y step => ?_⟩⟩
  · cases first_step step
    exact ⟨trivial, fun _ _ => trivial⟩
  · cases first_step step
    exact ⟨fun q b a _ base => by cases base, fun _ _ _ => trivial⟩

/-- With the first variant in the store only the variant is missing. -/
theorem other_variant : ¬ Stands (st 0) ∧ (RowEdit.addressTy cells (st 0) types written).isSome = true ∧
    StandsFrom cells positions (st 0) (.one choice) path (.one written) := by
  refine ⟨fun h => ?_, by decide +kernel, by decide +kernel, rfl⟩
  obtain ⟨_, here, tag⟩ := h.2.2.1.1
  have same : ownedAt (st 0) choice = some (value 0) := by decide +kernel
  cases same.symm.trans here
  cases tag

end ResultThroughPayload
