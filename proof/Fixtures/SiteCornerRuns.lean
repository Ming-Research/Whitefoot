import Fixtures.SiteCornersTesting

namespace SiteCornersTesting
open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

/-- The only site is inside a repeatable callee [REP-1, PAR-1]. Both
members must deliver their values before the return reads them. -/
private def repeatablePair : Program where
  name := "independent bindings in a repeatable function"
  source := programOf [
    "alias exit_status = std::process::exit_status;",
    "fn pair(x: u64) -> result: u64 pure repeatable {",
    "  let a = x +wrap 1_u64;",
    "  let b = x +wrap 2_u64;",
    "  return a +wrap b;",
    "}",
    "fn main() -> status: std::process::ExitStatus pure {",
    "  let value = pair(x: 3_u64);",
    "  return exit_status(code: 0_u8);",
    "}"]
  watch := [("value", [0], u64V 9)]
  among := [([0], 2, .run)]

#guard (repeatablePair.source.fn? "pair").any (·.repeatable)
#guard sitesOf params repeatablePair.source == [{ fn := "pair", first := [0], count := 2 }]

def runs : List Program := [
  { name := "two calls whose loops are sites",
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn run(r: &u64, v: u64) -> result: unit writes(r) {", array "c" 2] ++ times 2 ["    set c[i] = v;"] ++
      ["  let last = c[1_u64];", "  set r^ = last;", "  return unit;", "}",
        "fn main() -> status: std::process::ExitStatus pure {"] ++ words ++
      ["  run(r: &x, v: 4_u64);", "  run(r: &y, v: 5_u64);", "  return exit_status(code: 0_u8);", "}"]),
    watch := [("x", [0], u64V 4), ("y", [1], u64V 5)] },
  { name := "a loop that is a site inside one that is",
    source := mainOf (array "a" 4 :: times 2 (["    let o = i * 2_u64;", "    for (j in 0_u64..2_u64) {",
      "      let k = o + j;", "      set a[k] = i;", "    }"])),
    watch := [("a", [0], cells [0, 0, 1, 1])] },
  { name := "elements in the opposite order",
    source := mainOf (array "a" 3 :: times 3 ["    let k = 2_u64 - i;", "    set a[k] = i;"]),
    watch := [("a", [0], cells [2, 1, 0])] },
  { name := "the even and the odd element of a pair",
    source := mainOf (array "a" 4 :: times 2 ["    let k = i * 2_u64;", "    let m = k + 1_u64;", "    set a[k] = 7_u64;",
      "    set a[m] = i;"]),
    watch := [("a", [0], cells [7, 0, 7, 1])] },
  { name := "an iteration with a loop that is left",
    source := mainOf (array "a" 2 :: times 2 ["    let j = 0_u64;", "    loop {", "      if j == 2_u64 {", "        break;",
      "      }", "      set j = j +wrap 1_u64;", "    }", "    set a[i] = j;"]),
    watch := [("a", [0], cells [2, 2])] },
  { name := "a site reached twice",
    source := mainOf (array "a" 3 :: "  let n = 0_u64;" :: "  loop {" :: "    if n == 2_u64 {" :: "      break;" ::
      "    }" :: (times 3 ["    set a[i] = n;"]).map ("  " ++ ·) ++ ["    set n = n +wrap 1_u64;", "  }"]),
    watch := [("a", [0], cells [1, 1, 1])] },
  { name := "a run inside an iteration, through two parameters",
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn both(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit writes(a), writes(b) {"] ++
      times 3 ["    set a^[i] = i;", "    set b^[i] = 7_u64;"] ++
      ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3, array "b" 3,
        "  both(a: &a, b: &b);", "  return exit_status(code: 0_u8);", "}"]),
    watch := [("a", [0], cells [0, 1, 2]), ("b", [1], cells [7, 7, 7])] },
  { name := "the next element by a wrapping sum",
    source := mainOf (array "a" 4 ::
      times 3 ["    let k = i +wrap 1_u64;", "    if k < 4_u64 {", "      set a[k] = i;", "    }"]),
    watch := [("a", [0], cells [0, 0, 1, 2])] },
  { name := "a loop that ends the block of a branch",
    source := mainOf [array "a" 2, "  let x = 0_u64;", "  if x == 0_u64 {", "    set x = 3_u64;",
      "    for (i in 0_u64..2_u64) {", "      set a[i] = 8_u64;", "    }", "  }"],
    watch := [("a", [0], cells [8, 8]), ("x", [1], u64V 3)] },
  { name := "a move beside a declaration",
    source := mainOf [array "a" 2, "  let b = move a;", "  let c = 1_u64;"],
    watch := [("b", [1], cells [0, 0]), ("c", [2], u64V 1)] },
  { name := "a call given a reference to what the statement before it declares",
    source := look "pure" [],
    watch := [("x", [0], u64V 4)] }]

/-- A site each of `runs` has to have, in their order. -/
def sitesOfRuns : List (SPos × SiteForm) := [([2], .run), ([1, 0, 1], .loop), ([1], .loop), ([1, 0, 1], .run), ([1], .loop),
  ([2, 0, 1], .loop), ([0, 0, 0], .run), ([1], .loop), ([2, 0, 1], .loop), ([1], .run),
  ([0], .run)]

/-- Iterations that declare a reference (`Program.refers`). -/
def referring : List Program := [
  { name := "an offset a reference captured",
    source := mainOf (array "a" 3 ::
      times 3 ["    let k = i;", "    let r = &a[k];", "    set k = 0_u64;", "    set r^ = i;"]),
    watch := [("a", [0], cells [0, 1, 2])], among := [([1], 1, .loop)], refers := true },
  { name := "an element of a parameter by a reference of the iteration",
    source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
      (times 3 ["    let s = &r^[i];", "    set s^ = i;"]) [],
    watch := [("a", [0], cells [0, 1, 2])], among := [([0], 1, .loop)], refers := true }]

#eval show IO Unit from do
  let problems :=
    ((runs.zip sitesOfRuns).filter fun (p, q, form) => !hasSite p.source q form).map (fun (p, _) =>
      s!"{p.name}: {reprStr (derived p.source)}") ++
    (if runs.length == sitesOfRuns.length then [] else ["a run without its site"]) ++
    wrong repeatablePair ++ runs.flatMap wrong ++ referring.flatMap wrong
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCornersTesting
