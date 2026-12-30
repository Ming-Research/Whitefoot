import Fixtures.FoundReads
import Whitefoot.DescribeProof.Expressions.OffsetReads

/-!
# Offsets and places the comparison of a walk tells apart

An offset may be a value an earlier read gave: its name then has no node of its own and
still reads that value, of that value's type (`FormsProof.offset_later`). A walk that
moved a part of a place, and no whole binding, would read another value than the row
(`Walking.stays`). A place whose activation is gone is no place of the store, though the
store still lists a value at its root.
-/

namespace OffsetReads

open Kernel DescribeProof FoundReads.RangeParameter ChapterSettingCases

/-- Two reads of one version. -/
def again : State σ :=
  let st := ({} : State σ).addNode "entry i" (.ver .base) (MT.owned Ty.u64)
  (st.readVer "earlier" "entry i" []).readVer "later" "entry i" []

def number : SValuation := { values 1 with base := fun _ => some (u64V 1) }

#guard again.canon "later" == "earlier" && !again.has "later" && again.readsVal "later"
#guard decide (contentIn (evalAll σ number again) (again.canon "later") = some (.owned (u64V 1)))
#guard (again.tyOf (again.canon "later")).any fun t => typedHeld σ (.owned (u64V 1)) t
-- A value of another integer type is not one of the offset's.
#guard !((again.tyOf (again.canon "later")).any fun t => typedHeld σ (.owned (byte 1)) t)

/-- Moves every place below a binding to the second element of the array. -/
def redirect (p : Place) : Place := if p.path.isEmpty then p else base.below [Layout.slots, 1]

theorem keeps_bindings (act : ActId) (r : String) : redirect (Place.binding act r) = Place.binding act r := rfl
theorem moves_parts : ¬ ∀ p, redirect p = p := fun stays => absurd (stays (base.below [Layout.slots, 0])) (by decide)
#guard decide (store.get? (base.below [Layout.slots, 0]) = some (.owned (byte 5)))
#guard decide (store.get? (redirect (base.below [Layout.slots, 0])) = some (.owned (byte 6)))

/-- The array's store without its activation. -/
def orphan : Store := { store with acts := [] }
#guard (orphan.root? base.root).isSome && !orphan.rootExists base.root && store.rootExists base.root

end OffsetReads
