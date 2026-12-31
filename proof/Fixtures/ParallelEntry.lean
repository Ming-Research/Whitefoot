import Whitefoot.ReadProgram.ParallelLaws
import Fixtures.SuppliedSites
import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.ProgramSource
import Fixtures.SharedOffsets
import Whitefoot.LaunchSteps
import Whitefoot.LaunchAnswers

namespace ParallelEntry
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def input (t : String) (loop : Bool) := bundle ("fn test(a: &" ++ t ++ ") -> result: unit reads(a) {
" ++ (if loop then "  for (
    i in 0_u64..2_u64,
    apart(x, y) {
    }
  ) {
    let k = i;
  }
" else "  let x = 1_u64;
  let y = 2_u64;
") ++ "  return unit;
}

fn main() -> result: unit pure {
  return unit;
}
")

def entryNames (t : String) (loop : Bool) (expected : List String) : Bool := Id.run do
  let .ok r := readParallel given (input t loop) | return false
  let src := r.code.base.source
  let site := siteStateParams src r.code.base.params
  let some f := src.fns.find? (·.params == ["a"]) | return false
  let some s := r.code.sites.head? | return false
  return r.unread.isEmpty == !expected.isEmpty && s.fn == f.name && (SiteTypes.read src).ready f.name &&
    r.answers == (if expected.isEmpty then none else some (if loop then [none] else [])) &&
    (r.params.entry f).map (fun sig => sig.params.map Prod.fst) == some ["a"] &&
    (site.entry f).map (fun sig => sig.params.map Prod.fst) == some expected &&
    sitePermitted r.code.base.params src s

#guard [false, true].all fun lp => entryNames "u64" lp ["a"] &&
  entryNames "Result<u64, u64>" lp [] && entryNames "Array<u64, 8>" lp ["a"]

-- Check the corrected payload law and the input assumptions on the original example.
#guard let src := SharedOffsets.program "lo"
       let t := MT.owned (Ty.prelude "Result" [Ty.u64, Ty.u64])
       let σ := siteStateSetting src
       src.structs.isEmpty && src.enums.isEmpty && src.linked.isEmpty &&
       (σ.payloadField t "Ok" "value").any fun (_,u) =>
         σ.sameTy u (.owned Ty.u64) && (σ.partSteps t).any fun (s,v) => s == .payload "Ok" "value" && σ.sameTy u v
end ParallelEntry

namespace ParallelEntry
open Kernel Kernel.ReadProgram Kernel.Prelude

example : ChapterMeasureInside := chapterMeasureInside
example : ChapterProjectionRowSlots := chapterProjectionRowSlots

private def realWindow : Option Bool := do
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let put ← specializationOf "place_back" [slots,byte]
  let d ← linkedDecl put.fn put.contract (some put.fn.name)
  let withRow := fun row => windowsRead { SharedOffsets.program "lo" with linked := [("put",row)] }
  return withRow d && !withRow {d with effects := []} && !withRow {d with params := []}

#guard realWindow == some true
#guard windowsRead (SharedOffsets.program "lo")
example {src : Source} (read : windowsRead src = true) :
    WindowRecords.RecordRows (siteStateSetting src) := siteRecords read
end ParallelEntry
