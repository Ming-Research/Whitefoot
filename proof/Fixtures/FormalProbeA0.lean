import Fixtures.FormalProbeDefs

open Kernel.ReadProgram.Fixtures in
#eval FormalProbe.files ["results-in-order.ok", "direct-results.ok", "results-not-called.ok", "results-member.ok", "results-without-clauses.ok"]
