module

public import Whitefoot.Execution

/-!
# The one heap and resource exhaustion (STOR-8, SCOPE-3)

There is one heap: no value names a store and no step takes an allocator as
an argument, so building a value that owns an allocation (`Owned.agg true`)
is an ordinary value of a row, and allocation fails in no step. Exhaustion is
not an input of the execution [EXEC-7]: it is the trusted base's, given to
the machine as a parameter of its own.
-/

@[expose] public section


namespace Kernel

-- spec STOR-8 0dd1214b9e80bc3a
/-- Resource exhaustion: the trusted base decides, for a strand and the
number of steps it has taken, that its next step meets exhaustion of the
heap, a stack or another resource. Exhaustion ends the program, so the
execution stops there: no strand takes a further step, and each that has not
completed is in the stop `exhausted` [EXEC-8]; no value is handed back, so no
place comes to hold a value whose owner has vanished. -/
abbrev Exhaust := StrandId → Nat → Bool

/-- The trusted base that never exhausts. -/
def Exhaust.never : Exhaust := fun _ _ => false

end Kernel
