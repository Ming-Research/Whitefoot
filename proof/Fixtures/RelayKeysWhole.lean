import Fixtures.RelayKeysKernel

/-! The kernel's check of every level. A measurement for item #1209. -/

namespace RelayKeys

set_option Elab.async false

#eval stamp "before the whole"

theorem relay_levels : levels false 100 start = true := by decide +kernel

#eval stamp "after the whole"

end RelayKeys
