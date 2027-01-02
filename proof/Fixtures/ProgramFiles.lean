import Fixtures.ProgramFilesDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

#guard [readBytes,closeFile].map fileCheck ==
  [(true,[true,true,true,true,true,true],true,true,[(true,["factory","file","destination"],3,["destination"])]),
   (true,[true,true,true,true,true,true],true,true,[(true,["factory"],1,[])])]

end ProgramReader

namespace ProgramReader
open Kernel

#guard [false,true].map recovered ==
  [some ([0],0,3,2,["factory","file","destination","file_offset","start","end"],some true),
   some ([0],0,1,1,["factory"],some true)]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram

/-- O8688. Change just the write of read_at in the fixture's copy of
the standard interface. The real interface remains an accepted control. -/
def suffixBytes :=
  let header := "-> result: Result<u64, ReadStop> writes(factory), writes(file), "
  filesWith (fsText.replace (header ++ "writes(destination) waits")
    (header ++ "writes(destination[start..end]) waits")) readSource

#guard readBytes.records != suffixBytes.records
#guard hostRecords readBytes && functionChecks (R readBytes) readBytes
#guard !hostRecords suffixBytes
#guard !(R suffixBytes).readable suffixBytes

/- The missing application is at the same source span as the one
resolved by the unchanged interface. -/
#guard
  let original := project (inputs readBytes none 64) readBytes
  let revised := readParallel (inputs suffixBytes none 64) suffixBytes
  match original.outer.calls, revised with
  | [c], .ok r => r.unread.any fun u =>
      u.site == c.site && (u.form matches .unreadApplication)
  | _, _ => false

end ProgramReader
