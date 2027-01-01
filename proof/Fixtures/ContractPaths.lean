import Whitefoot.StateCallsAgree

/-!
# The contract paths of the two chapters, both ways (EFF-5)

`BoundaryRead.contract` asks that chapter 9 compare all that a state reads. The
converse, that it compare nothing else, is needed by no proof: a boundary that
compared more would refuse a call the specification accepts. The fixtures ask it of
the programs they read.
-/

namespace Kernel

/-- Whether a state that reads along `q` reads what chapter 9 compares along `p`: the
paths are one, with the length captured in both or in neither, or `q` reads the tag of
the value at `p`, which is all a test of a variant reads of it. -/
def readAlong (q p : Bool × List String) : Bool :=
  p == q || (!p.1 && tagPath q.2 && p.2.isPrefixOf q.2 && q.2.length == p.2.length + 4)

/-- The contract reads `qs` of the states and `ps` of chapter 9 name one another. -/
def contractsAgree (qs ps : List (Bool × List String)) : Bool :=
  contractsCompared qs ps && ps.all fun p => qs.any fun q => readAlong q p

end Kernel
