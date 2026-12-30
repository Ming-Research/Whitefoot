import Fixtures.ProgramCorrespondence
namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

def timeCall (face : String) := inputOf (.bundle [mainFile])
    [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["time"]]
    [(mainFile,"fn main(clock: &std::time::Clock) -> result: std::time::Instant writes(clock) {
  let x = std::time::now(clock: clock);
  return x;
}
"),((Modules.Reader.stdDir,"modules.wfg"),"pkg::time: [];\n"),
      (libFile "time" "module.wfm",face)]

def clockFace := include_str "../../lib/std/time/module.wfm"
def clockCases := [timeCall clockFace, timeCall (clockFace.replace "current reading" "future reading")]

#guard clockCases.map hostRecords == [true,false]
#guard clockCases.map sample == [(true,[]),(false,[])]
#guard ((R (timeCall clockFace)).functions (timeCall clockFace)).any fun f =>
  f.host && ((R (timeCall clockFace)).declaration (timeCall clockFace) f.name).any fun (sig,_,types) =>
    sig.formed && sig.params.map (·.2.2) == [true] && types.length == 1
end ProgramReader
