import Fixtures.ProgramBodies
import Fixtures.ProgramFiles

namespace ProgramReader
open Kernel Kernel.ReadProgram

def rangesMatch (p : SourceProgram) : Bool :=
  let cs := (project (inputs p none 64) p).outer.calls
  !cs.isEmpty && cs.all fun c =>
    ((R p).params p |>.target c.caller c.offset).any fun t =>
      ((R p).declaration p t.name).any fun (s,_,_) =>
        t.params.all fun q => (s.ranges.lookup q.1).isSome == (q.2 == .rangeRef)

#guard [readBytes,closeFile,libraryOnly].all rangesMatch
end ProgramReader
