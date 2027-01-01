import Fixtures.ProgramBodiesDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#eval show IO Unit from do
  let p := constantCall
  let a := R p
  letI := a.bodyTypes p
  throw (IO.userError (reprStr (
    SafetyControls.isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p)),
    accepted (a.cells p) (a.answers p) (a.bodies p),
    (a.functions p).map fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).isNone,
    (a.invariantFailures p).isEmpty)))
#guard [leafCall true, leafCall false, fieldCall "a", fieldCall "b",recurse, repeatCall,constantCall,
  contracts,constants,twice,relying false,requiring "3_u64",savedOffset, ParallelVariants.boxed false,
  ParallelVariants.boxed true].map checks ==
  [(true,false,[22]),(true,false,[22]),(true,false,[17,22]),(true,false,[22]),(false,false,[]),
   (true,true,[]),(true,false,[]),(true,false,[22]),(true,true,[]),(false,false,[]),(true,true,[]),
   (true,true,[]),(true,true,[]),(false,false,[]),(false,false,[])]
#guard ([leafCall true, leafCall false, writePair true, writePair false, fieldCall "b"].map
  fun p => (checks p, callVerdicts p)) ==
  [((true,false,[22]),some ["EFF-1"]),((true,false,[22]),some ["EFF-1"]),
   ((true,true,[]),some []),((true,true,[]),some []),((true,false,[22]),some ["EFF-1"])]

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

#guard [discardResult true,discardResult false].all fun p => checks p == (true,true,[])
#guard [outside,supplies].map hostChecks ==
  [(true,false,[(true,true)]),(true,false,List.replicate 5 (true,true))]

open Modules.Fixtures.Forms (inputOf mainFile libFile)

/- The second interface's postcondition reads through a reference that the
function writes, so its declaration withholds the program's verdict. -/
#guard probes.map (fun p => (R p).readable p) == [true,false,true]
#guard probes.all fun p =>
  ((R p).functions p).all fun f => ((R p).declaration p f.name).all fun (s,_,_) => s.formed
#guard probes.map (fun p => checksPass (R p) p) == [false,false,true]
#guard probes.map (fun p => checksPass (packageOnly p) p) == [true,false,true]
#guard probes.map selectsHost == [false,true,false]

end ProgramReader
