import Fixtures.ProgramReaderDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelLaws
open Kernel.SafetyControls (headersPass headersAccepted isAccept eq_accept)

#guard checksPass (R loneReturn) loneReturn
#guard checksPass (R pair) pair
#guard !(R emptyBody).readable emptyBody
#guard !checksPass (R invalid) invalid
#guard !checksPass (R bad) bad
#guard [echo,times,ParallelRuntime.flat,ParallelRuntime.inner].all fun p => (R p).readable p
#guard [("first", 1), ("second", 2), ("third", 2)].all fun (fn, n) =>
  ((selected fn).source entries |>.fn? "main").any fun f => f.body.length == n
#guard !(selected "keep").readable entries
#guard ((R formed).invariantFailures formed).isEmpty
#guard [publicWrite,duplicate,constantOnly,wrongField].all fun p =>
  !((R p).invariantFailures p).isEmpty

open ArrivalValues

#guard !(mapped ParallelVariants.indexed 2 3)
#guard (problems ParallelVariants.indexed).contains (2,3,"Kernel.Sym.at 0",true,false)
#guard (problems ParallelPaths.constantIndex).contains (2,0,"Kernel.Sym.at 0",false,true)
#guard (problems ParallelPaths.same).contains (0,5,"Kernel.Sym.at 0",true,false)
#guard (problems ParallelVariants.indexed).contains (2,4,"Kernel.Sym.at 1",true,false)
#guard mapped ParallelVariants.indexed 2 4
#guard mapped ParallelPaths.constantIndex 2 0
#guard [ParallelPaths.constantIndex,ParallelPaths.same,formed].all fun p => checksPass (R p) p

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram ParallelLaws

#guard [loneReturn,pair,echo,times,ParallelVariants.indexed,ParallelRuntime.flat,ParallelRuntime.inner].all
  fun p => (staticChecks p).all id
#guard [echo,ParallelVariants.indexed].all fun p => checksPass (R p) p
#guard released pair == [("main",[2],0,["y@[1]", "x@[0]"])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard (externals outside).map Prod.snd == [([true],1,true)]
#guard (externals supplies).map Prod.snd ==
  [([true,false],2,true),([true,false],2,true),([],0,true),([],0,true),([true],1,true)]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard (targetModes "Shared<u64>").2 == (some false,some false,none)
#guard (targetModes "SharedRead<u64>").2 == (some true,some false,none)
#guard (targetModes "u64").2.2.1 == none

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

-- Both modes read the handle and enter the block. A guard still needs
-- its own control and access reading before the body can be judged.
#guard [atomicSource "Shared<u64>",atomicSource "SharedRead<u64>",formed].map domain ==
  ["[]", "[]", "[]"]
#guard ["Shared<u64>", "SharedRead<u64>"].all fun kind =>
  domain (atomicSource kind " when value^ == 0_u64") ==
    reprStr [ReadBodies.Unread.form "unread call body: control flow"]

-- No body of a repeatable function is judged, so the word alone takes the
-- verdict away [REP-1].
#guard [""," repeatable"].map (fun w => domain (repeatableSource w)) == ["[]","[]"]
#guard [""," repeatable"].map (fun w => (R (repeatableSource w)).readable (repeatableSource w)) == [true,false]
#guard checksPass (R (repeatableSource "")) (repeatableSource "")

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelLaws

#guard ([bad,invalid,loneReturn].map (fun p => (domain p,(R p).readable p, checksPass (R p) p)),
  [graphProgram,graphKeep].map fun p => ["first","second","third"].map (byName p)) ==
    ([("[]", true, false), ("[]", true, false), ("[]", true, true)],
     List.replicate 2 [(true, true, some 1), (true, true, some 2), (true, true, some 1)])

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard [true,false].all fun generic =>
  let p := ParallelVariants.fill generic
  !((R p).certified p).isEmpty && stepCounts p && !checksPass (R p) p

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures ParallelPaths

#guard [trip, middle, branch, afterReturn, same, swapped, mix, structArg, deep, repeated,
  constantIndex, boundIndex, ParallelVariants.owned, ParallelVariants.nested,
  ParallelExecution.fromMain true, ParallelExecution.fromMain false, formed].map sample ==
  [(true, []), (true, []), (true, []), (false, [22]), (true, []), (true, []), (true, []), (true, []), (false, []),
   (true, []), (true, []), (false, []), (false, []), (true, []), (true, []), (false, [22]), (true, [])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard ([movePart,implicitDrop,lengthRead false,lengthRead true,reference,swaps "u8",swaps "u64",
  signatureKinds "[u64]",signatureKinds "Run<u64>",signatureKinds "Entries<u64>"].map
    fun p => (domain p,sample p)) ==
  [("[]", true, []), ("[]", true, []), ("[]", true, []), ("[]", false, [21]), ("[]", true, []), ("[]", true, []),
   ("[]", true, []), ("[]", false, [22]), ("[]", false, [22]), ("[]", false, [22])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open Kernel.SafetyControls (isAccept)

-- Probe the front end separately from the chapter checks.
#guard [graphProgram,entries].map frontChecks ==
  [(true,[true,true,true],true),(true,[false,true,true],true)]

end ProgramReader
