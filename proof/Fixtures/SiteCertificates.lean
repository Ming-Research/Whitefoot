import Whitefoot.SourceSites

/-! # The certificates of whole programs

Each program holds one loop with a separation certificate. Its verdict
(`CertifiedAt.verdict`) is compared with the one listed: that it holds, the rule
a rejection cites, or none where this reading does not form what [PAR-3]
judges. A holding certificate makes its loop a site unless another of [PAR-1]'s
conditions refuses it. -/

namespace SiteCertificates

open Kernel

/-- `fill` writes elements of an array from a loop with the steps `steps` in
its certificate. The lines `after` follow it. -/
def fill (steps body : List String) (before after : List String := []) : Source :=
  readSource (.node "program" (judgedItems (linesBytes (before ++ [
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
    "}"] ++ after))))

def row : List String := ["use words times (p + 1_u64 <= q);"]
def guarded (x : String) : List String := ["if " ++ x ++ " < 64_u64 {", "  set a^[" ++ x ++ "] = i;", "}"]

/-- What is listed of a verdict, and whether the loop is a site. -/
def outcome (src : Source) : List (String × Bool) :=
  (certifiedOf src).map fun l =>
    (match l.verdict secondCaseParams src with
      | .unread => "none"
      | .holds => "holds"
      | .rejected r => r.rule,
     (sitesOf secondCaseParams src).any fun s => s.form == .certified && s.fn == l.f.name && s.first == l.loop)

def expected : List (String × Source × List (String × Bool)) := [
  ("the binder's element", fill [] (guarded "i"), [("holds", true)]),
  ("one element", fill [] ["set a^[0_u64] = i;"], [("PAR-3", false)]),
  ("the next iteration's element",
    fill [] (["let k = i + 1_u64;", "if k < 64_u64 {", "  let seen = a^[k];", "}"] ++ guarded "i"),
    [("PAR-3", false)]),
  ("a step where the basis decides", fill ["use (p + 1_u64 <= q);"] (guarded "i"), [("PRF-1", false)]),
  ("a row's first element, by its step", fill row ("let o = words * i;" :: guarded "o"), [("holds", true)]),
  ("the same without the step", fill [] ("let o = words * i;" :: guarded "o"), [("PAR-3", false)]),
  ("the next row's first element",
    fill row ["let o = words * i;", "if o < 64_u64 {", "  let e = o + words;", "  if e < 64_u64 {",
      "    let seen = a^[e];", "  }", "  set a^[o] = i;", "}"], [("PAR-3", false)]),
  ("an iteration that returns",
    fill [] (guarded "i" ++ ["if i == 9_u64 {", "  return unit;", "}"]), [("holds", false)]),
  ("an element no fact bounds", fill [] ["set a^[i] = i;"], [("none", false)])]

#eval show IO Unit from do
  let problems := expected.filterMap fun (what, src, listed) =>
    let got := outcome src
    if got == listed then none
    else
      let full := (certifiedOf src).map fun l => reprStr (l.verdict secondCaseParams src)
      some s!"{what}: {got}, {full}"
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCertificates
