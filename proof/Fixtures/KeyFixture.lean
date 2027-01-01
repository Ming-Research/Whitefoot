import Whitefoot.Realizes
import Fixtures.OwnershipCounterexamples

/-! # Operand tables and access lists shared by the key fixtures -/

namespace KeyFixture
open Kernel OwnFixture

/-- The operand table with each listed place at its capture's index. Every
capture of these fixtures is below 16. -/
def operands (ps : List (Nat × RPlace T)) : Array (Option (RPlace T × Spell)) :=
  ((List.range 16).map fun n => (ps.lookup n).map fun p => (p, .bare)).toArray

/-- Compare whole accesses in order, their subjects included. -/
def sameAccesses (xs ys : List (SAccess T)) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) =>
    x.kind == y.kind && x.updateTarget == y.updateTarget && x.place == y.place &&
      decide (x.locs = y.locs) && decide (x.subject = y.subject)

def bindingRead (x : String) : SAccess T := ⟨.read, [bindingLoc x], false, none, none⟩

end KeyFixture
