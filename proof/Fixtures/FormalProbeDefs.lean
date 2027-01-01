import Fixtures.FormalCalls
import Fixtures.ProgramHostsDefs
import Fixtures.ProgramReaderDefs

namespace FormalProbe
open Kernel Kernel.ReadProgram ProgramReader
open Kernel.SafetyControls (headersPass headersAccepted isAccept)
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)
local instance : DecidableEq Ty := Ty.decEq

private def checks (a : Reader) (p : SourceProgram) : List String :=
  letI := a.bodyTypes p
  let c := a.symbolic p
  let st := statesOf c (a.derives p)
  ([("readable", a.readable p), ("invariants", (a.invariantFailures p).isEmpty), ("binds", p.binds),
    ("records", p.records.all record),
    ("modules", isAccept (Modules.check a.moduleParams (a.fuel p) a.select a.judgments a.instances a.suppliedDecl (a.modules p))),
    ("ownership", accepted (a.cells p) (a.answers p) (a.bodies p)),
    ("calls", (a.functions p).all fun f => (fnCheck (a.functions p) (a.nodeStates p f.name) f).isNone),
    ("flow", (incompleteFlow (a.params p) (a.source p) c st).isEmpty),
    ("missing", (missingCalls (a.params p) (a.stateParams p) (a.source p) c).isEmpty),
    ("unformedCalls", (unformedCalls c st).isEmpty), ("unformedSteps", (unformedSteps c (a.derives p) st).isEmpty),
    ("headers", headersPass c (a.derives p)), ("callRej", (callRejections c (a.derives p)).isEmpty),
    ("states", (stateRejections (a.stateParams p) (a.source p) c (a.derives p)).isEmpty),
    ("contexts", (sourceRejections (a.params p) (a.source p) (a.typing p)).isEmpty),
    ("bindings", (bindingRejections (a.derives p) (a.bindings p)).isEmpty),
    ("all", checksPass a p)].filter (!·.2)).map (·.1)

private def report (name text : String) : IO String := do
  let p := Kernel.ReadProgram.Fixtures.processBundle text
  let a := R p
  let failed := checks a p
  let bs := (bindingRejections (a.derives p) (a.bindings p)).map fun (s, f) => s ++ " " ++ Kernel.ReadProgram.Fixtures.faultText f
  let n := (a.bindings p).length
  let rules := (Kernel.ReadProgram.Fixtures.refusedBy p)
  let unread := if a.readable p then "" else match readParallel (inputs p none 64) p with
    | .ok r => "ok:" ++ reprStr r.unread
    | .error es => "error:" ++ reprStr es
  return s!"PROBE {name} | {failed} | {n} bindings {bs} | {rules} | {unread.take 500}"

def runAll (names : List String) (dir : String) : IO Unit := do
  let mut out := ""
  for f in names do
    let t ← IO.monoMsNow
    let line ← report f (← IO.FS.readFile s!"{dir}/{f}.wf")
    out := out ++ s!"{line} [{(← IO.monoMsNow) - t} ms]\n"
  throw (IO.userError out)
end FormalProbe
