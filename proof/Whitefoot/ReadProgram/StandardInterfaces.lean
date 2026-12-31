module

@[expose] public section

namespace Kernel.ReadProgram

/-- PRE-2 identifies the supplied modules by their path in the standard
library. The texts are read from the library's files, which the static checks
compare with appendix B. -/
def hostInterface : List String → Option (String × List String)
  | ["time"] => some (include_str "../../../lib/std/time/module.wfm", [])
  | ["io"] => some (include_str "../../../lib/std/io/module.wfm", ["time"])
  | ["text"] => some (include_str "../../../lib/std/text/module.wfm", [])
  | ["fs"] => some (include_str "../../../lib/std/fs/module.wfm", ["io","text"])
  | ["net"] => some (include_str "../../../lib/std/net/module.wfm", ["io","time"])
  | ["process"] => some (include_str "../../../lib/std/process/module.wfm", ["io","text","fs","time"])
  | _ => none

end Kernel.ReadProgram
