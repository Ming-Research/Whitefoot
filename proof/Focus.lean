import Whitefoot.SourceSites
namespace DerivedSites
open Kernel
def programOf (lines : List String) : Source := readSource (.node "program" (judgedItems (linesBytes lines)))
def mainOf (body : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;",
    "fn main() -> status: std::process::ExitStatus pure {"] ++
    body ++ ["  return exit_status(code: 0_u8);", "}"])
def words : List String := ["  let x = 0_u64;", "  let y = 0_u64;"]
end DerivedSites
namespace SiteCertificates
open Kernel
def fill (steps body : List String) : Source :=
  readSource (.node "program" (judgedItems (linesBytes ([
    "fn fill(a: &Array<u64, 64>, words: u64, count: u64) -> result: unit writes(a) contract {",
    "  requires 1_u64 <= words;",
    "  requires words <= 65536_u64;",
    "  requires count <= 4294967296_u64;",
    "} {",
    "  for (",
    "    i in 0_u64..count,",
    "    apart(p, q) {"] ++ steps.map ("      " ++ ·) ++ [
    "    }",
    "  ) {"] ++ body.map ("    " ++ ·) ++ [
    "  }",
    "  return unit;",
    "}"]))))
def row : List String := ["use words times (p + 1_u64 <= q);"]
def guarded (x : String) : List String := ["if " ++ x ++ " < 64_u64 {", "  set a^[" ++ x ++ "] = i;", "}"]
end SiteCertificates
open Kernel
def show' (src : Source) (fn : String) (outer : List SoloMember) (m : SoloMember) : IO Unit := do
  match src.fn? fn with
  | none => IO.println "no fn"
  | some f =>
    let c := MemberCtx.of secondCaseParams src f outer m
    IO.println s!"owesNothing {c.owesNothing} waits {c.waits} leaves {c.leaves} binds {c.bindsReference} calls {c.boundaries.length}"
    for a in c.accesses do IO.println s!"  access {reprStr a.use} {reprStr a.place} {a.own} {a.defines}"
    IO.println s!"unproved {m.unproved secondCaseParams src f (soloCode secondCaseParams src f (outer ++ [m]))} following {reprStr (following f.body [2])}"
    IO.println s!"nodes {reprStr (c.nodes.map fun (p, n) => (p, n.prod, formOf n, n.kids.length))}"
def facts (src : Source) (fn : String) (m : SoloMember) (p : SPos) : IO Unit := do
  match src.fn? fn with
  | none => IO.println "no fn"
  | some f =>
    let c := soloCode secondCaseParams src f [m]
    for (q, st) in statesOf c (siteDerives src) do
      if q.pos == p then
        IO.println s!"state {reprStr q}"
        for n in st.nodes do IO.println s!"  node {n.name}"
        for x in st.facts do IO.println s!"  fact {x.id} plain {x.plain} {match x.stated with | .rel r => r.names | .range _ => []}"
#eval show' (DerivedSites.mainOf (DerivedSites.words ++ ["  if true {", "    set x = 1_u64;", "  }", "  set y = 2_u64;"])) "main" [] (.statement [2] [2])
#eval show' (SiteCertificates.fill SiteCertificates.row ("let o = words * i;" :: SiteCertificates.guarded "o")) "fill" [] (.iteration [0])
#eval facts (SiteCertificates.fill SiteCertificates.row ("let o = words * i;" :: SiteCertificates.guarded "o")) "fill" (.iteration [0]) [0, 0, 0]
