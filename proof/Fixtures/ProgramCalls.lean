import Fixtures.ProgramCallables
import Whitefoot.ReadProgram.Calls

/-!
# Calls read from records (FN-2, EFF-5)

The names of the calls in the record must be the names the supplied
declarations have. Paths with and without a field in common distinguish a
rejection for overlap from a failure to resolve the paths.
-/

namespace Kernel.ReadProgram.Fixtures

def entryTargets (src : SourceProgram) : Option (List String) := do
  let b := builtOf given src
  let o := outerOf b
  let main ← b.callable? "main"
  let (_, _, d) ← Modules.definitionOf b.parts.raw main.inst.fn
  d.writtenCalls.mapM fun (_, c) => callTarget b o main.inst c

#guard entryTargets constants == some [ReadRecords.instanceName fThree]
#guard (entryTargets supplies).any fun ns =>
  ns.length == 5 && ns.eraseDups.length == 5 && ns.all fun n => (suppliedIn supplies).any (·.1 == n)

/-- The same call reads one field and writes the other, or reads and writes
the same field. The parameter names and caller's fields are deliberately
different. -/
def fieldCall (field : String) : SourceProgram := bundle
  ("struct Pair {\n  a: u64;\n  b: u64;\n}\n\nfn put(dst: &u64, src: &u64) -> result: unit writes(dst), reads(src) {\n  set dst^ = src^;\n  return unit;\n}\n\nfn main(p: &Pair) -> result: unit writes(p) {\n  put(dst: &p^.a, src: &p^." ++ field ++ ");\n  return unit;\n}\n")

def fieldComparison (field : String) : Option (Option Eff5Fail) := do
  let b := builtOf given (fieldCall field)
  let main ← b.callable? "main"
  let (_, _, d) ← Modules.definitionOf b.parts.raw main.inst.fn
  let (_, c) ← d.writtenCalls.head?
  let o := outerOf b
  let target ← callTarget b o main.inst c
  let callee ← (b.callable? target).bind b.boundary?
  let t ← (main.params.lookup "p").bind referentOf
  let root : SRoot := .refParam "p"
  let read (p : Modules.PlaceW) : Option ActualPlaces := do
    let [.referent, .field f] := p.steps | none
    guard (p.base == "p")
    return { paths := [⟨root, [.field f]⟩] }
  let site ← callAt target callee c read (fun _ => none)
  let st : OverlapAt Ty := { tc := b.relationInput.cells, pr := fun _ => false, opened := [],
    resolve := fun p => resolvePath b.relationInput (fun r => if r == root then some t else none)
      (fun _ => none) (fun _ _ => none) p }
  letI := b.typeSys
  return eff5Check st callee site

#guard fieldComparison "b" == some none
#guard fieldComparison "a" == some (some
  ⟨⟨true, .mk (.refParam "p") [.field "a"]⟩, ⟨false, .mk (.refParam "p") [.field "a"]⟩⟩)

end Kernel.ReadProgram.Fixtures
