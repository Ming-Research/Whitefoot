import Whitefoot.DescribeStatements.Rows

namespace Kernel

variable {R : Reader}

/-- The states of the objects no strand holds are of their types and satisfy
their invariants still: each object is made with a value that does, and each atomic statement leaves
one that does, since acceptance derived both (#2011). An object an execution
starts with has one there: the trusted base says so of the type chapter 7
gives the object, and the two views' types match
(`DescribePremises.types`, `.bindings`), so of the type an atomic statement
on it reads. It takes from
`RowTakesActs` that the value a row makes an object with, and the state an
atomic statement leaves, are what the row's acts give. -/
def ObjectStatesKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed fun R src env start m prior => R.ObjectStatesHold src env start (m :: prior)

end Kernel
