module

public import Whitefoot.OwnProofs.EntryKeySets

/-!
# Part L4, block D: a row keeps the running frame in agreement

`RowEventsAgreeShared`, whose premises are all proved, for every program.
-/

@[expose] public section


namespace Kernel

/-- A row leaves the running frame in agreement with the analysis's state
after its node. -/
theorem rowEventsAgreeShared : RowEventsAgreeShared :=
  RowHeldFit.rowEventsAgreeShared_of_open rowLastBinding RowInvalidation.rowInvalidationSound
    RowKeySets.rowSelectorsApart rowSelectionKept rowFrozenKept RowKeySets.rowFrozenLocated rowSelectedOccupied rowOuterEntryOccupied openStateRootTyped
    rowBoundarySelected

end Kernel
