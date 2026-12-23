import Fixtures.RelayKeysPrinted

/-! A measurement for item #1209: the same without the test. -/

namespace RelayDefs

open Kernel

set_option Elab.async false

#eval stamp "before RelayKeysPrintedBare"

theorem RelayKeysPrintedBare : levelsL (fun _ => true) 100 startL = true := by decide +kernel

#eval stamp "after RelayKeysPrintedBare"

end RelayDefs
