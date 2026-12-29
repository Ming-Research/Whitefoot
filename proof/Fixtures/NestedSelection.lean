import Fixtures.MemberProbe
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.ReferencePrefixes

/-! # A taken member launches a run through an outer array reference -/

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

def lines : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  DerivedSites.array "a" 2,
  "  let r = &a[1_u64];",
  "  if 1_u64 == 1_u64 {",
  "    let v = r^;",
  "    let k = 4_u64;",
  "  }",
  "  let z = 3_u64;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

def items : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lines))
def source := readSource (.node "program" (CTree.toTreeList items))
def inner : SourceSite := { fn := "main", first := [2, 0, 0], count := 2 }
def code : SiteCode := ⟨MemberProbe.codeOf source, [{ fn := "main", first := [2], count := 2 }, inner]⟩
def subject : Started SiteCode := ⟨code, {}, EntryStart.formed_empty⟩
def env := MemberProbe.taking.unordered
def a := binderName "a" [0]
def r := binderName "r" [1]
def base := Place.binding ([], 0) a

def probe : Nat → M → List String
  | 0, _ => []
  | n + 1, m => Id.run do
    let s : StepSource := .strand (if m.members.isEmpty then [] else [0])
    let some f := rowFrame? m s | return ["no frame"]
    let info := s!"{reprStr f.act} {f.point.pos} phase {f.point.phase} owner {reprStr (owner f a)} r {reprStr (m.store.root? (.binding f.act r))}"
    let some next := stepAt subject env m s | return [info, "no step"]
    return info :: probe n next

#eval show IO Unit from do
  throw <| IO.userError (reprStr ((code.outerReferences inner).map (fun x => (x.1, x.2.map (fun q => q.map (·.toTargetPlace))))) ++ "\n" ++
    "\n".intercalate (probe 12 (Machine.start subject)))

end NestedSelection
