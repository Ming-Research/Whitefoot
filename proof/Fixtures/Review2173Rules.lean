import Fixtures.Review2173RulesDefs

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

-- No instance of the generic function is reached, so nothing judges its move here (#2449).
#guard [false,true].map (fun g => let p := wrongMove g true; functionChecks (R p) p) == [false,true]
#guard ["u64","f64"].map concreteCarries == [some 1,some 0]
#guard [false,true].map (fun b => let p := concrete (if b then "f64" else "u64"); functionChecks (R p) p) == [true,true]
#guard ["reads(y), writes(x)", "reads(x), writes(y)", "pure"].map (fun x =>
  let p := bindingCase x; functionChecks (R p) p) == [true,false,false]
#guard ["missing(0_u64)", "(2_u64 < 1_u64)", "(0_u64 <= n)"].all fun x =>
  certTest (certCase x) == (false,true,"[]",[1])
#guard (certTest heldCase).1 && (certTest (certCase "")).1

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

#guard [indexBinding "i" "j" "i", indexBinding "j" "i" "i", indexBinding "k" "j" "k"].map
  (fun p => functionChecks (R p) p) == [true,false,true]
#guard rowByPosition [{ name := "a", ty := default },{ name := "b", ty := default }]
  [.lit "[b..a]",.lit ".a"] == [.lit "[#1..#0]",.lit ".a"]

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

#guard [false,true].map (fun m => let p := twoScopes m; functionChecks (R p) p) == [true,false]

end Review2173
