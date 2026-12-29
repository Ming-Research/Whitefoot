import Whitefoot.ReadProgram.RegionProof
import Whitefoot.ReadProgram.ComponentsProof

/-! # The second selection in page_width needs a complete reading. -/

namespace Kernel.ReadProgram

private def pages := Ty.prelude "Paged" [Ty.u64]

#guard (regionOf (Inventory.of []) pages [.page "k"]).isSome
#guard (regionOf (Inventory.of []) pages [.page "k", .measure "len"]).isNone

private def lengthOnly : List (String × RowRegion) := [("p", { path := [], selection := .measure "len" })]

#guard regionsWritten lengthOnly [("p", [.measure "len"])]
#guard !regionsWritten lengthOnly [("p", [.measure "len"]), ("p", [.page "k", .measure "len"])]

#print axioms regionOf_code

end Kernel.ReadProgram
