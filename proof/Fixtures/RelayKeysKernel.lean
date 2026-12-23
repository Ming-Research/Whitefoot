import Fixtures.RelayKeysCount

/-! The kernel's check of a prefix of the levels `RelayKeysCount.lean`
defines, with the clock and the process's peak memory between theorems. A
measurement for item #1209. -/

namespace RelayKeys

set_option Elab.async false

def stamp (tag : String) : IO Unit := do
  let status ← IO.FS.readFile "/proc/self/status"
  IO.println s!"relay kernel {tag} at {← IO.monoMsNow} ms; {(status.splitOn "\n").filter (·.startsWith "VmHWM")}"

#eval stamp "before"

theorem relay_levels12 : levels true 12 start = true := by decide +kernel

#eval stamp "after 12 levels"

theorem relay_levels20 : levels true 20 start = true := by decide +kernel

#eval stamp "after 20 levels"

end RelayKeys
