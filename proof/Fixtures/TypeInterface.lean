import Whitefoot
import Fixtures.Chapter6

/-! Construction examples for the shared chapter 6 statements. -/

namespace Kernel.Modules.Fixtures

open Kernel.L3

-- FN-3 expands Key<K> to the type and the hash function, before the
-- following const and type. Each index counts only earlier peers.
private def groupKinds : List Kind :=
  let p := groupCall [tyN "SeedKey"]
  match (p.view constructedFile).decls.find? (·.name == "find") with
  | none => []
  | some d =>
    let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
    (expandParams sc (d.header.generics ++
      [{ name := "n", kind := "const", ty := tyP "u64" }, { name := "U" }])).map kindOf

#guard positions groupKinds == [⟨0, .ty, 0⟩, ⟨1, .fn, 0⟩, ⟨2, .const, 0⟩, ⟨3, .ty, 1⟩]
#guard ordinal? groupKinds .ty 1 == some 3
#guard ordinal? groupKinds .fn 1 == none

-- FN-6 uses the full position even when each kind has just one parameter.
#guard admitted [.ty, .const] [.ty, .const] 1 (.constant (.param 0))
#guard !admitted [.ty, .const] [.const, .ty] 0 (.constant (.param 0))
#guard !admitted groupKinds [.const, .ty, .fn, .ty] 2 (.formal .fn 0)
#guard admitted groupKinds groupKinds 1 (.formal .fn 0)
#guard !admitted groupKinds groupKinds 0 (.formal .fn 0)
#guard admitted groupKinds groupKinds 0 (.nominal (.prelude "Array") [.unit, .constant (.lit 2)])
#guard !admitted groupKinds groupKinds 0 (.nominal (.prelude "Array") [.unit, .constant (.param 0)])
#guard !admitted groupKinds groupKinds 1 (.function (.prel "f") [.function (.prel "g") [.formal .ty 0]])

-- OP-13 fixes the lengths. The word in part zero is the total element count.
private def totalWord (n : Nat) : Owned := .agg false 0 (.full (.int 64 false n) .nil)

#guard (List.range 4).map (checkedExtent (fun _ => some [2, 0, 3]) (totalWord 5)) ==
  [some (0, 2), some (2, 2), some (2, 5), none]
#guard checkedExtent (fun _ => some [1, 1, 3]) (totalWord 5) 1 == some (1, 2)
#guard checkedExtent (fun _ => some []) (totalWord 0) 0 == none
#guard checkedExtent (fun _ => some [0]) (totalWord 0) 0 == some (0, 0)
#guard checkedExtent (fun _ => some [2, 0, 3]) (totalWord 4) 0 == none
#guard checkedExtent (fun _ => some [2, 0, 3]) (totalWord 6) 0 == none
#guard checkedExtent (fun _ => none) (totalWord 0) 0 == none
#guard checkedExtent (fun _ => some [0]) .unit 0 == none

-- TYPE-1 and TYPE-12 determine both flags, even when the other cells
-- come from a record that marks every primitive as a handle.
private def projectedFlags (t : Ty) : Bool × Bool :=
  let inv := Inventory.of []
  let base := actualCells inv (fun _ => some [])
  let conflict := { base with primitive := fun _ => true, handle := fun _ => true }
  let tc := rowCells inv (pageFor inv) (fun _ => some []) conflict
  (tc.primitive t, tc.handle t)

#guard projectedFlags Ty.u64 == (true, false)
#guard projectedFlags (Ty.prelude "Shared" [Ty.u64]) == (false, true)
#guard projectedFlags Ty.bool == (false, false)

end Kernel.Modules.Fixtures
