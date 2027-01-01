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
