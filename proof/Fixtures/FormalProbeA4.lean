import Fixtures.FormalProbeDefs

open Kernel.ReadProgram.Fixtures in
#eval FormalProbe.all [
  ("uncalled raw actual", raw wide wide), ("uncalled raw actual refused", raw tight wide), ("unused entry", entry wide loose),
  ("no bindings", bundle "fn main() -> result: unit pure {\n  return unit;\n}\n"),
  ("supplied raw", usesSmall keepsFirst "place_back::<Slots<u64, 4>, u64>" ""),
  ("passed on", passed (under "7") (under "7")), ("generic field", inField wide wide (takes "Wrap<u64>")),
  ("entry of an instance", onlyBound wide "hold" "")]
