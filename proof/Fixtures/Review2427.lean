import Fixtures.ReadingEdges
import Fixtures.ReadingAfter
import Fixtures.ReadingRows

namespace Kernel.Review2427
open ReadProgram ReadProgram.Fixtures ReadProgram.Probes
local instance : DecidableEq Ty := Ty.decEq

def checked := boundary "1_u64 +checked 2_u64"
def simple := bundle "fn main() -> result: unit pure {\n  return unit;\n}\n"
def guarded := bundle "fn main(s: &Segments<u64>, i: u64) -> result: unit reads(s) {\n  if i < s^.len {\n    let r = &s^[i];\n  }\n  return unit;\n}\n"
def twice := small "let x = 1_u64;\n  let y = &x;\n  let z = &y;"
def passBad := bundle "fn main() -> result: u64 pure {\n  return 1_u8;\n}\n"
def recordsOK (p : SourceProgram) := p.binds && p.records.all fun (_,kind,bytes) =>
  match judgeRecord kind bytes with
  | .derived tr _ => canonical tr bytes && (giveFailures tr).isEmpty
  | _ => false

def check (p : SourceProgram) : List String := Id.run do
  let mut out := []
  if !recordsOK p then out := "record" :: out
  match Modules.Fixtures.runProbeAt given.fuel (ReadRecords.readProgram p) with
  | .accept => pure ()
  | .reject r => out := r.rule :: out
  | _ => out := "module" :: out
  if !complete p then out := "partial" :: out
  let .ok r := readParallel given p | return out
  let results :=
    let ps := r.calls.points
    let fs := r.calls.functions
    let st := r.calls.nodeStates
    letI := r.built.typeSys
    let pr := fun k j q =>
      let name := (ps.bodies.parts[k]?.map Prod.fst).getD ""
      (fs.fn? name).any fun f => ((st name j).withRow f.boundary).pr q
    (accepted r.calls.cells pr ps.bodies.prog, fs.all fun f => (fnCheck fs (st f.name) f).isNone)
  if !results.1 then out := "ownership" :: out
  if !results.2 then out := "calls" :: out
  if !r.code.sites.isEmpty || !r.certified.isEmpty then out := "sites" :: out
  return out ++ (refused p).map Prod.fst

def matrix := [simple,checked,guarded,Probes.segments,twice,passBad,wrongBorrow,wrongResult,
  constParam,runArray "[Run<u64>]",wrapped "1_u8",Probes.repeatedNames,ReadingExample.times] ++ afters
#guard [simple,checked,guarded].all fun p => (check p).isEmpty
#guard check Probes.segments == ["state"]
#guard (matrix.drop 3).all fun p => !(check p).isEmpty
#guard infixConflict checked
#guard (afters.map check).all fun ds => ds.contains "calls"
#guard check twice == ["ownership","unformed step"]
#guard check passBad == ["calls"]
#guard check wrongResult == ["calls","flow"]
end Kernel.Review2427
