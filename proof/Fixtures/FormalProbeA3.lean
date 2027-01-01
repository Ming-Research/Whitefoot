import Fixtures.FormalProbeDefs

open Kernel.ReadProgram.Fixtures in
#eval FormalProbe.files ["recursion-passes-the-formal.ok", "direct-recursion.ok"] false
