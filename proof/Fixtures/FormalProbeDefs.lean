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

def say (name : String) (p : SourceProgram) (full : Bool := true) : IO String := do
  let t ← IO.monoMsNow
  let a := R p
  let unread := match readParallel (inputs p none 64) p with
    | .ok r => s!"unread {reprStr (r.unread.map fun u => u.form)}, members {(r.memberFailures.map fun fs => fs.map fun (f : Failure) => f.form)}, contracts {r.contractFailures.map fun (f : Failure) => f.form}, fit {r.declarationsFit} {r.referencesFit} {r.repeatableAbsent}"
    | .error es => s!"error {reprStr es}"
  let bs := (bindingRejections (a.derives p) (a.bindings p)).map fun (s, f) => s ++ " " ++ Kernel.ReadProgram.Fixtures.faultText f
  let why := if full then reprStr (checks a p) else "light"
  return s!"PROBE {name} | {why} | bindings {bs} | readable {a.readable p} | {unread} [{(← IO.monoMsNow) - t} ms]\n"

def all (ps : List (String × SourceProgram)) (full : Bool := true) : IO Unit := do
  let mut out := ""
  for (n, p) in ps do out := out ++ (← say n p full)
  throw (IO.userError out)

/-- The text of a program with a `main` that returns `unit`. -/
def plain (text : String) : SourceProgram := Kernel.ReadProgram.Fixtures.bundle
  ((text.replace "-> status: std::process::ExitStatus pure" "-> result: unit pure").replace "return std::process::exit_status(code: 0_u8);" "return unit;")

def files (names : List String) (full : Bool := true) : IO Unit := do
  let ps ← names.mapM fun f => do return (f, plain (← IO.FS.readFile s!"Fixtures/FormalProbe/{f}.wf"))
  all ps full
end FormalProbe
