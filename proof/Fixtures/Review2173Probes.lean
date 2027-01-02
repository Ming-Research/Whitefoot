import Fixtures.Review2173ProbesDefs

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

#guard !typeInput.rowSubset reverseEffects formal
#guard !typeInput.rowSubset [.lit "writes",.binder "#0"] formal
#guard !typeInput.rowSubset [.lit "writes",.binder "#2"] formal

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram ProgramReader

#guard let p := moved true
       let r := project (inputs p none 64) p
       functionChecks (R p) p && !badAtFrame ⟨r.code,argStart,argFormed⟩ r.proves (r.code.nodeOf r.calls.points.bodies)

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram ProgramReader

-- Check the live frame as well as the absence of the bad answer.
#guard [false,true].all fun moves =>
  (atReturn moves).any fun (typed,_,ready,i,j,yes,generated,len,holds) =>
    typed && ready && i == 0 && j == (if moves then 2 else 1) &&
      !yes && !generated && len == (if moves then none else some 2) && holds == !moves
#guard typeInput.rowSubset [.lit "writes",.binder "#1"] formal
#guard typeInput.rowSubset [.lit "pure"] formal
#guard !typeInput.rowSubset [.lit "writes",.binder "#1",.lit ".left"]
  [.lit "writes",.binder "#1",.lit ".right"]

end Review2173
