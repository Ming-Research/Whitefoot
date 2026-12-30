import Fixtures.ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

def files (source : String) : SourceProgram :=
  inputOf (.bundle [mainFile])
    ([[],Modules.Reader.stdDir] ++ ["time","io","text","fs"].map (fun n => Modules.Reader.stdDir ++ [n]))
    [(mainFile,source),((Modules.Reader.stdDir,"modules.wfg"),
      "pkg::time: [];\npkg::io: [pkg::time];\npkg::text: [];\npkg::fs: [pkg::io, pkg::text];\n"),
     (libFile "time" "module.wfm",include_str "../../lib/std/time/module.wfm"),
     (libFile "io" "module.wfm",include_str "../../lib/std/io/module.wfm"),
     (libFile "text" "module.wfm",include_str "../../lib/std/text/module.wfm"),
     (libFile "fs" "module.wfm",include_str "../../lib/std/fs/module.wfm")]

def readBytes := files "fn main(factory: &std::io::HandleFactory, file: &std::fs::ReadFile, destination: &[u8]) -> result: Result<u64, std::io::ReadStop> writes(factory), writes(file), writes(destination) waits {
  let x = std::fs::read_at(factory: factory, file: file, destination: destination, file_offset: 0_u64, start: 0_u64, end: 0_u64);
  return x;
}
"

def closeFile := files "fn main(factory: &std::io::HandleFactory, file: std::fs::ReadFile) -> result: Result<unit, std::io::IoError> writes(factory) waits {
  let x = std::fs::close_read(factory: factory, file: move file);
  return x;
}
"

def fileCheck (p : SourceProgram) :=
  let a := R p
  (p.binds,p.records.map record,a.readable p,checksPass a p,(a.functions p).filterMap fun f =>
    (a.declaration p f.name).map fun (s,_,w) =>
      (s.formed,((a.setting p).rowWrites s.fn).map Prod.fst,w.length,s.ranges.map Prod.fst))

#guard [readBytes,closeFile].map fileCheck ==
  [(true,[true,true,true,true,true,true],true,true,[(true,["factory","file","destination"],3,["destination"])]),
   (true,[true,true,true,true,true,true],true,true,[(true,["factory"],1,[])])]
end ProgramReader

namespace ProgramReader
open Kernel

def callerPlace (x : String) : Place := .binding ([],0) x

def fileStart (closing : Bool) : EntryStart :=
  let ps := if closing then [("factory",Held.ref (callerPlace "f")),("file",Held.owned .unit)]
    else [("factory",Held.ref (callerPlace "f")),("file",Held.ref (callerPlace "r")),
      ("destination",Held.range (callerPlace "b").run [])]
  { args := boundArgs (if closing then ["factory"] else ["factory","file","destination"]) ps
    caller := [("f",.unit),("r",.unit),("b",.unit)] }

/-- Run to the first host row. The parameter values test the control and
write targets, without claiming the abstract handles are trusted inputs. -/
def beforeHost (a : Reader) (p : SourceProgram) :
    Nat → Machine SourcePt → Option (SPos × Nat × Nat × Nat × List String × Option Bool)
  | 0, _ => none
  | n+1,m => do
    let st ← m.strand? []
    let f ← st.frames.head?
    match execRow st.reach (Code.rowAt (a.code p) f.point f.act) m.store [] with
    | .ok store _ (.host fn args _ _ writes _) =>
      let roots := a.hostArguments p f.point f.act store
      let (sig, _, _) ← a.declaration p fn
      let targets := hostTargets? (a.setting p) roots (((a.setting p).rowWrites sig.fn).map Prod.fst)
      return (f.point.pos, f.point.phase,args.length,writes.length,roots.map (·.name),
        targets.map fun ts => decide (ts.map Prod.fst = writes))
    | _ => beforeHost a p n (← stepBy (a.code p) {} m [])

def recovered (closing : Bool) :=
  let p := if closing then closeFile else readBytes
  let a := R p
  beforeHost a p 8 (a.startOf p (fileStart closing))

#guard [false,true].map recovered ==
  [some ([0],0,3,2,["factory","file","destination","file_offset","start","end"],some true),
   some ([0],0,1,1,["factory"],some true)]

end ProgramReader
