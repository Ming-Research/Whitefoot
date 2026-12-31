import Whitefoot.ReadProgram.StandardInterfaces

open Kernel.ReadProgram

#guard hostInterface ["time"] == some (include_str "../../lib/std/time/module.wfm", [])
#guard hostInterface ["io"] == some (include_str "../../lib/std/io/module.wfm", ["time"])
#guard hostInterface ["text"] == some (include_str "../../lib/std/text/module.wfm", [])
#guard hostInterface ["fs"] == some (include_str "../../lib/std/fs/module.wfm", ["io","text"])
#guard hostInterface ["net"] == some (include_str "../../lib/std/net/module.wfm", ["io","time"])
#guard hostInterface ["process"] == some (include_str "../../lib/std/process/module.wfm", ["io","text","fs","time"])
