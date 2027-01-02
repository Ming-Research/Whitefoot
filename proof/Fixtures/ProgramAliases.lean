import Fixtures.ProgramAliasesDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
local instance aliasGuardTyEq : DecidableEq Ty := Ty.decEq

#guard [true,false].map (sample ∘ beside) == [(true,[17]),(true,[])]
#guard [true,false].map (coarser ∘ beside) == [(true,false),(true,true)]
#guard [true,false].map (fun b =>
  let p := beside b
  let r := project (inputs p none 64) p
  letI := r.built.typeSys
  (functionChecks (R p) p,coarseCallsOk r.calls.functions r.calls.nodeStates)) == [(true,false),(true,true)]
#eval show IO Unit from do
  let results := [true,false].map (sample ∘ oneArray)
  unless results == [(true,[17]),(true,[])] do
    throw (IO.userError s!"copy_at: {reprStr results}")
#guard [true,false].all fun a =>
  (stages (oneArray a)).isEmpty

end ProgramReader
