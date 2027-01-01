import Fixtures.ProgramCorrespondenceDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard [false,true].map (rowProbe ∘ prerequisite) ==
  [("[]", (true, []), some (true, false)), ("[]", (false, [22]), some (true, true))]
#guard ["[u64]","Run<u64>","Entries<u64>"].map (testRange ∘ selects) ==
  [("[]", (true, []), some [(true, true, some false)]), ("[]", (true, []), some [(true, true, some false)]),
   ("[]", (true, []), some [(true, true, some true)])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard [true,false].all fun a => domain (fields a) == "[]" && sample (fields a) == (false,[22])

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard [parameters "y",deadField true,deadField false].all fun p => functionChecks (R p) p
#guard !(R (parameters "x")).readable (parameters "x")
#guard sample unused == (false,[1,9])
#guard stepForms measuredClause == ([["other","field"]],[["other","measure"]])
#guard stepCounts measuredClause && !functionChecks (R measuredClause) measuredClause
#guard [measuredClause,unused,ParallelVariants.fill false,ParallelVariants.fill true].map clauseChecks ==
  [[true,true,true,true,true,true,true,true,true,false],
   [true,true,false,true,true,false,true,true,true,true],
   [true,true,true,true,true,true,true,true,true,false],
   [false,true,true,true,true,true,true,true,true,true]]

end ProgramReader
