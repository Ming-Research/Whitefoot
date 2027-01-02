import Fixtures.Review2173ReadingDefs

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader

-- A generic function is judged at its instances. With none it is no judgment
-- of the reader's, and the program still gets a verdict.
#guard [0,1].map (fun d => observations (divProgram true d)) == [(true,true,1,1),(true,true,1,1)]
#guard [0,1].map (fun d => let o := observations (divInstance d); (o.1,o.2.1)) == [(false,true),(true,true)]
#guard !(observations (divProgram false 0)).1
#guard functionChecks (R stale) stale
#guard [ParallelLaws.loneReturn, ParallelLaws.pair,reference,ParallelVariants.indexed,ParallelPaths.constantIndex].all
  fun p => functionChecks (R p) p
#guard ["first","second","third"].all fun x => byName graphProgram x |>.2.1
#guard !(R ParallelLaws.emptyBody).readable ParallelLaws.emptyBody
#guard !(programReader ParallelLaws.pair none 0).readable ParallelLaws.pair

end Review2173

namespace Review2173
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ProgramReader ParallelPaths

#guard (problems ParallelVariants.indexed).contains (2,4,"Kernel.Sym.at 1",true,false) && mapped ParallelVariants.indexed 2 4
#guard (problems constantIndex).contains (2,0,"Kernel.Sym.at 0",false,true) && mapped constantIndex 2 0
#guard released ParallelLaws.pair == [("main",[2],0,["y@[1]", "x@[0]"])]
#guard functionChecks (R (beside true)) (beside true) && coarser (beside true) == (true,false)
#guard rowProbe (prerequisite false) == ("[]", (true, []), some (true, false))
#guard rootedChecks "x#" == (true,true,[(true,true)])
#guard continuation ordinary == some (0,[1],[some 1],some ("main",1),none)
#guard continuation middle == some (0,[6],[some 1],some ("main",1),none)
-- The constant comparison in branch is decided before either arm [OP-5].
#guard !functionChecks (R branch) branch
#guard [swaps "u8",swaps "u64",libraryOnly,middle].all fun p => functionChecks (R p) p

end Review2173
