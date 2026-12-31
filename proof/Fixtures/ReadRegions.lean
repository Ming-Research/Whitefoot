import Whitefoot.ReadProgram.RegionProof

/-! # The second selection in page_width needs a complete reading. -/

namespace Kernel.ReadProgram

private def pages := Ty.prelude "Paged" [Ty.u64]

#guard (regionOf (Inventory.of []) pages [.page "k"]).isSome
#guard (regionOf (Inventory.of []) pages [.page "k", .measure "len"]).isNone

private def lengthOnly : List (String × RowRegion) := [("p", { path := [], selection := .measure "len" })]

#guard regionsWritten lengthOnly [("p", [.measure "len"])]
#guard !regionsWritten lengthOnly [("p", [.measure "len"]), ("p", [.page "k", .measure "len"])]

private def readPages := readEntry (Inventory.of []) [("p", .ref (.one pages))]

#guard (([(.reads, "p", [".len"]), (.reads, "p", [".pages", "[k]", ".len"])] :
  List WrittenEntry).mapM readPages).isNone
#guard (([(.reads, "p", [".len"]), (.reads, "p", [".pages", "[k]"])] :
  List WrittenEntry).mapM readPages).isSome
#guard (readPages (.reads, "p", [".pages", ".len"])).any fun e =>
  e.entry.pageCount && e.region.rowTokens == some [".", "pages", ".", "len"] &&
    e.region.readWord.code == some [.measure "len"]

#print axioms regionOf_code
#print axioms RowEntry.spelling
#print axioms readRow_regions
#print axioms callableAt_regionsRead

end Kernel.ReadProgram
