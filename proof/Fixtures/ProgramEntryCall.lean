import Fixtures.ProgramEntryCallDefs

namespace ProgramReader.ReferenceStart
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard functionChecks (R source) source && SafetyControls.entryChecked (R source) source start
#guard let a := R source
       letI := a.bodyTypes source
       check (view source) (a.started source start formed) (a.functions source)

end ProgramReader.ReferenceStart
