import Fixtures.FormalProbeDefs

open Kernel.ReadProgram.Fixtures in
#eval FormalProbe.files ["formal-writes-nothing.ok", "direct-writes-nothing.ok", "routes-in-another-order.ok", "direct-routes.ok"]
