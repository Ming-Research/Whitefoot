import Fixtures.FormalProbeDefs

open Kernel.ReadProgram.Fixtures in
#eval FormalProbe.files ["interface-twice-first.ok", "direct-twice.ok", "const-member-fits.ok", "const-member-tight.REL6", "member-in-scope-fits.ok", "member-of-binding-fits.ok"]
