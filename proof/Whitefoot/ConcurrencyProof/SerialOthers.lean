import Whitefoot.ConcurrencyProof.SerialLevels

/-!
# The host's steps and contexts between two adjacent levels

`SerialOthers` says that the host's production of an outcome and its
termination, the resumption of a waiting host call, and the rows that start or
join contexts each match one a level down. No member makes a waiting call
[PAR-1, PAR-2], so the host's strands are the same at both levels.
-/

namespace Kernel

/-- A step of the host, the resumption of a waiting host call, and the row that
starts or joins a context matches one step of the level below. -/
def SerialOthers : Prop :=
  SerialStepsMatch .others

end Kernel
