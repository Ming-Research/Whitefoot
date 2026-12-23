import Fixtures.RelayKeysDefs

/-! A measurement for item #1209: every level, compared only at equal numbers. -/

namespace RelayDefs

open Kernel

set_option Elab.async false

#eval stamp "before RelayKeysPrinted"

theorem RelayKeysPrinted : levelsL relayNode 100 startL = true := by decide +kernel

#eval stamp "after RelayKeysPrinted"

end RelayDefs
