import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# Rows between two adjacent levels

`SerialRows` says that a row matches a row one level down. It comes from
`stepStrand` at the two machines of a `LevelPair`. A row of the member that
takes the steps reads its own temporaries, which the run `LevelSite.varied`
gives in order, and a cell where the member reads its copy; what else it reads
the two machines share.
-/

namespace Kernel

/-- A row that goes on, steps on an object, makes a host call or takes an input,
and each step of an atomic statement, matches one step of the level below. -/
def SerialRows : Prop :=
  SerialStepsMatch .rows

end Kernel
