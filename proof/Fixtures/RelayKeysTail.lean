import Fixtures.RelayKeysBare

/-! A measurement for item #1209: the levels from the twenty-third on, the earlier ones only followed. -/

namespace RelayKeys

open Kernel

set_option Elab.async false

#eval stamp "before RelayKeysTail"

theorem RelayKeysTail : levelsQuick relayNode 100 (advance 22 start) = true := by decide +kernel

#eval stamp "after RelayKeysTail"

end RelayKeys
