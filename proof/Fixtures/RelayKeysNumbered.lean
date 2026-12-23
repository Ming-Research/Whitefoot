import Fixtures.RelayKeysKernel

/-! A measurement for item #1209: every level, compared only at equal numbers of steps. -/

namespace RelayKeys

open Kernel

set_option Elab.async false

#eval stamp "before RelayKeysNumbered"

theorem RelayKeysNumbered : levelsL relayNode 100 startL = true := by decide +kernel

#eval stamp "after RelayKeysNumbered"

end RelayKeys
