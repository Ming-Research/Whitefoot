import Fixtures.RelayKeysKernel

/-! A measurement for item #1209: every level, the frames compared first. -/

namespace RelayKeys

open Kernel

set_option Elab.async false

#eval stamp "before RelayKeysQuick"

theorem RelayKeysQuick : levelsQuick relayNode 100 start = true := by decide +kernel

#eval stamp "after RelayKeysQuick"

end RelayKeys
