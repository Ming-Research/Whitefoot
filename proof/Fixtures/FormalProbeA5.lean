import Fixtures.FormalProbeDefs

open Kernel.ReadProgram.Fixtures in
#eval FormalProbe.all [
  ("caller", caller ["ensures r < 5_u64"] ["ensures r < 3_u64"] relies),
  ("smaller row", writing "fn put(at: &u64, by: u64) -> got: u64 pure contract {\n  ensures got <= by;\n} {\n  return by;\n}"),
  ("host", hosts), ("waits", waits " waits" started)]
