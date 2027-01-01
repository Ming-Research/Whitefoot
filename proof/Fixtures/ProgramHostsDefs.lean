import Fixtures.ProgramCorrespondenceDefs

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

/-! ## Two calls of a host function -/

/-- A first reading of `clock`, and a second one of `other` or of the same
clock. -/
def twoReadings (second : String) := inputOf (.bundle [mainFile])
    [[],Modules.Reader.stdDir,Modules.Reader.stdDir ++ ["time"]]
    [(mainFile,"fn main(clock: &std::time::Clock, other: &std::time::Clock) -> result: std::time::Instant writes(clock)" ++
      (if second == "other" then ", writes(other)" else "") ++ " {
  let x = std::time::now(clock: clock);
  let y = std::time::now(clock: " ++ second ++ ");
  return x;
}
"),((Modules.Reader.stdDir,"modules.wfg"),"pkg::time: [];\n"),
      (libFile "time" "module.wfm",clockFace)]

/-- The number of linked declarations, what is unread, the sites, and for each
of the two calls whether its member is barred and how many of its accesses have
no place. -/
def callMembers (r : Parallel) :=
  let c := r.code.base
  (c.source.linked.length, r.unread.map (fun u => reprStr u.form), r.code.sites.map fun s => (s.first,s.count),
    (c.source.fn? "main").toList.flatMap fun f => [0,1].map fun n =>
      let v := (MemberCtx.of c.params c.source f [] (.statement [0] [n])).view
      (v.barred r.judges, (v.accesses.filter (·.place.isNone)).length))

def readingOf (p : SourceProgram) := readParallel (inputs p none 64) p

end ProgramReader
