module

public import Whitefoot.DescribeProof.Forms.Edges

/-!
# No atomic statement moves a part of a value (part L8, #2123)

An atomic statement names its handle and moves nothing, so its rows and edges are
those of the statement as it is written (`whole_atomic`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the acts `symEdgesOf` gives.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Opening

/-- An atomic statement moves no part of a value. -/
theorem whole_atomic {scope : List (String × String)} {s : Tree} (kind : s.prod = "atomic_stmt") :
    partMove? scope s = none := by
  simp [partMove?, endedOwners, rowExprs, kind]

end DescribeProof.Opening

end Kernel
