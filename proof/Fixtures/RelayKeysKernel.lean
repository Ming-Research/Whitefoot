import Fixtures.RelayKeysCount

/-! The kernel's check of the set `RelayKeysCount.lean` gathers, with the
process's peak memory before and after. A measurement for item #1209. -/

namespace RelayKeys

set_option Elab.async false

def stamp (tag : String) : IO Unit := do
  let status ← IO.FS.readFile "/proc/self/status"
  IO.println s!"relay kernel {tag} at {← IO.monoMsNow} ms; {(status.splitOn "\n").filter (·.startsWith "VmHWM")}"

#eval stamp "before"

theorem relay_closes : closes 1000 = true := by decide +kernel

#eval stamp "after"

end RelayKeys
