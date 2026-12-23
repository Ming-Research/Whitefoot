import Whitefoot.OwnProofs.RowBoundary

/-!
# Part L4, block D: a row keeps the running frame in agreement

The statements about one row whose premises are all proved. They hold for
every program.
-/

namespace Kernel

/-- What a valid reference selects at the row's end fits its type. -/
theorem rowHeldFit : RowHeldFit :=
  RowHeldFit.rowHeldFit_of_occupied rowSelectedOccupied rowOuterEntryOccupied rowEntriesTyped openStateRootTyped

/-- A row leaves the running frame in agreement with the analysis's state
after its node. -/
theorem rowEventsAgreeShared : RowEventsAgreeShared :=
  RowHeldFit.rowEventsAgreeShared_of_open rowLastBinding RowInvalidation.rowInvalidationSound rowSelectionKept
    rowSelectedOccupied rowOuterEntryOccupied openStateRootTyped

end Kernel
