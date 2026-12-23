import Fixtures.RelayKeysQuick

/-! A measurement for item #1209: the same without the test at each machine. -/

namespace RelayKeys

open Kernel

set_option Elab.async false

#eval stamp "before RelayKeysBare"

theorem RelayKeysBare : levelsQuick (fun _ => true) 100 start = true := by decide +kernel

#eval stamp "after RelayKeysBare"

end RelayKeys
