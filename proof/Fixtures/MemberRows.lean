import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Overlap

/-!
# A slot two stores agree at, under an aggregate and under a map (#1124)

A vacant slot of an aggregate and a consumed entry of a map exist and hold no
value, so stores that differ in just that agree at the slot (`agree`). A map
takes only `Option` values, so a write of an integer there succeeds in one
store and fails in the other. A write of an `Option` value and a consumption
succeed in both. `StorePut.Agrees` therefore adds to `PlaceAgrees` whether
the place is a map's entry.
-/

namespace Probe.MemberRows

open Kernel

def root : Root := .state ([], 0)
def slot : Place := ⟨root, [0]⟩

/-- An aggregate whose one slot is vacant. -/
def aggregate : Store := { roots := [(root, .owned (.agg false 0 (.vacant .nil)))] }

/-- A map whose first entry is consumed. -/
def keyed : Store := { roots := [(root, .owned (.keyed (.cell 0 .nil (.nil false))))] }

def number : Held := .owned (.int 64 false 7)

/-- `Some` of the integer. -/
def option : Held := .owned (.agg false 1 (.full (.int 64 false 7) .nil))

theorem agree : PlaceAgrees aggregate keyed slot := by
  refine ⟨by decide, ?_⟩
  rintro ⟨r, path⟩ covers
  obtain ⟨same, d, rest⟩ := ov_covers_iff.mp covers
  change r = root at same
  change [0] ++ d = path at rest
  subst same rest
  rfl

theorem parents : aggregate.selectsEntry slot = none ∧ keyed.selectsEntry slot = some false := by decide

theorem integer : (aggregate.put slot (some number)).isSome = true ∧
    (keyed.put slot (some number)).isSome = false := by decide

theorem optional : (aggregate.put slot (some option)).isSome = true ∧
    (keyed.put slot (some option)).isSome = true := by decide

theorem consumed : (aggregate.put slot none).isSome = true ∧
    (keyed.put slot none).isSome = true := by decide

end Probe.MemberRows
