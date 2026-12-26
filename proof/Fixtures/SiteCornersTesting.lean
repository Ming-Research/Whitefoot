import Fixtures.MemberProbe

/-! # Corner cases of derived sites and certificates

The references are the sentences of `spec/next/kernel-spec.md`, and for the
executions the source run in order, which [PAR-1] says an overlapped one may
not differ from.

`allowed` are certificates that [PAR-3] holds: a rejection of one is a verdict
the draft does not give, and no verdict is only a limit of the reading. Most of
them rest on the branch an access lies in, which [PAR-1] counts. `overlapping`
are certificates whose iterations may touch one element: none may hold, and
without its certificate no such loop may be a site. `runs` are run overlapped
and in order (`MemberProbe.wrong`). -/

namespace SiteCornersTesting

open Kernel DerivedSites MemberProbe
open SiteCertificates (fill guarded)

/-- The verdict on the one certificate of a program, with what it names. -/
def verdictOf (src : Source) : Option CertificateVerdict :=
  match certifiedOf src with
  | [l] => some (l.verdict secondCaseParams src)
  | _ => none

/-- What a call gives with a postcondition, and what it writes with a row. -/
def helpers : List String :=
  ["fn same(k: u64) -> result: u64 pure contract {", "  ensures result == k;", "} {", "  return k;", "}",
    "fn put(s: &u64, v: u64) -> result: unit writes(s) {", "  set s^ = v;", "  return unit;", "}"]

/-- Certificates that hold, by their steps, their loops' bodies and what
stands before the loop. -/
def allowed : List (String × List String × List String × List String) := [
  ("one element written by one iteration only", [], ["if i == 1_u64 {", "  set a^[0_u64] = i;", "}"], []),
  ("the first element read by the first iteration only", [],
    ["if i == 0_u64 {", "  let seen = a^[0_u64];", "}"] ++ guarded "i", []),
  ("the same read after the write", [], guarded "i" ++ ["if i == 0_u64 {", "  let seen = a^[0_u64];", "}"], []),
  ("one element through a reference formed before the branch that uses it", [],
    ["let r = &a^[0_u64];", "if i == 1_u64 {", "  set r^ = i;", "}"], []),
  ("an outer offset used by one iteration only", [], ["if i == 1_u64 {", "  set a^[k] = i;", "}"], ["  let k = 5_u64;"]),
  ("an outer offset in a reference formed before the branch", [],
    ["let r = &a^[k];", "if i == 1_u64 {", "  set r^ = i;", "}"], ["  let k = 5_u64;"]),
  ("elements in the opposite order", [], ["if i < 64_u64 {", "  let k = 63_u64 - i;", "  set a^[k] = i;", "}"], []),
  ("the even and the odd element of a pair", [],
    ["if i < 32_u64 {", "  let k = i * 2_u64;", "  let m = k + 1_u64;", "  set a^[k] = i;", "  set a^[m] = i;", "}"], []),
  ("a read above every write", [],
    ["if i < 32_u64 {", "  let k = i + 32_u64;", "  let seen = a^[k];", "  set a^[i] = seen;", "}"], []),
  ("the binder's value by a call", [], "let k = same(k: i);" :: guarded "k", []),
  ("an element a call writes", [], ["if i < 64_u64 {", "  put(s: &a^[i], v: i);", "}"], []),
  ("a whole row written by an inner loop", SiteCertificates.row,
    ["let o = words * i;", "if o < 64_u64 {", "  for (j in 0_u64..words) {", "    let at = o + j;"] ++
      (guarded "at").map ("    " ++ ·) ++ ["  }", "}"], [])]

/-- Loops of which two iterations may touch one element, one writing it. -/
def overlapping : List (String × List String) := [
  ("two neighbours", ["if i < 63_u64 {", "  let k = i + 1_u64;", "  set a^[i] = i;", "  set a^[k] = i;", "}"]),
  ("half the binder", ["let k = i / 2_u64;"] ++ guarded "k"),
  ("the binder's parity", ["let k = i % 2_u64;"] ++ guarded "k"),
  ("an inner binder's element", ["for (j in 0_u64..3_u64) {", "  set a^[j] = i;", "}"]),
  ("an offset one branch moves", ["let k = 0_u64;", "if i == 1_u64 {", "  set k = 1_u64;", "}", "set a^[k] = i;"]),
  ("an offset captured before it changes",
    ["let k = 0_u64;", "let r = &a^[k];", "set k = i;", "set r^ = i;"]),
  ("an element a call writes", ["put(s: &a^[0_u64], v: i);"]),
  ("one element written by two iterations of a branch", ["if i < 2_u64 {", "  set a^[0_u64] = i;", "}"]),
  ("the first element read by every iteration but the first",
    ["if i != 0_u64 {", "  let seen = a^[0_u64];", "}"] ++ guarded "i")]

/-- The same loop without a certificate. -/
def plain (body : List String) : Source :=
  programOf (helpers ++ ["fn fill(a: &Array<u64, 64>, count: u64) -> result: unit writes(a) {",
    "  for (i in 0_u64..count) {"] ++ body.map ("    " ++ ·) ++ ["  }", "  return unit;", "}"])

def certificates : List String :=
  (allowed.filterMap fun (what, steps, body, first) =>
    match verdictOf (fill steps body helpers (first := first)) with
    | none => some s!"{what}: no certificate read"
    | some (.rejected r) => some s!"{what}: rejected, {reprStr r}"
    | _ => none) ++
  overlapping.filterMap fun (what, body) =>
    match verdictOf (fill [] body helpers) with
    | none => some s!"{what}: no certificate read"
    | some .holds => some s!"{what}: holds"
    | _ => none

/-- Which verdicts were given, for the log. -/
def given : List String :=
  allowed.map fun (what, steps, body, first) =>
    s!"{what}: {match verdictOf (fill steps body helpers (first := first)) with
      | some .holds => "holds" | some .unread => "unread" | some (.rejected _) => "rejected" | none => "none"}"

/-- Sites of statements and loops that must not be derived: a run or a loop
at the position. -/
def refused : List (String × Source × SPos × SiteForm) :=
  overlapping.map (fun (what, body) => (what, plain body, [0], .loop)) ++ [
  ("a read of what the next statement writes", mainOf (words ++ ["  set x = y;", "  set y = 1_u64;"]), [2], .run),
  ("an offset the next statement writes",
    mainOf ([array "a" 3, "  let x = 0_u64;", "  set a[x] = 1_u64;", "  set x = 1_u64;"]), [2], .run),
  ("a condition the next statement writes",
    mainOf (words ++ ["  if x == 0_u64 {", "    set y = 1_u64;", "  }", "  set x = 2_u64;"]), [2], .run),
  ("a loop's bound the next statement writes",
    mainOf ([array "a" 3, "  let n = 3_u64;", "  let z = 0_u64;", "  for (i in 0_u64..n) {", "    let k = i;", "  }",
      "  set n = 1_u64;"]), [3], .run),
  ("an argument the next statement writes",
    programOf (helpers ++ ["fn main() -> result: u64 pure {"] ++ words ++
      ["  put(s: &x, v: y);", "  set y = 1_u64;", "  return y;", "}"]), [2], .run)]

def runs : List Program := [
  { name := "two calls whose loops are sites",
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn run(r: &Array<u64, 3>, v: u64) -> result: unit writes(r) {"] ++ times 3 ["    set r^[i] = v;"] ++
      ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3, array "b" 3,
        "  run(r: &a, v: 4_u64);", "  run(r: &b, v: 5_u64);", "  return exit_status(code: 0_u8);", "}"]),
    watch := [("a", [0], cells [4, 4, 4]), ("b", [1], cells [5, 5, 5])] },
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
  { name := "an offset a reference captured",
    source := mainOf (array "a" 3 :: times 3 ["    let k = i;", "    let r = &a[k];", "    set k = 0_u64;", "    set r^ = i;"]),
    watch := [("a", [0], cells [0, 1, 2])] },
  { name := "a run inside an iteration, through two parameters",
    source := programOf (["alias exit_status = std::process::exit_status;",
      "fn both(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit writes(a), writes(b) {"] ++
      times 3 ["    set a^[i] = i;", "    set b^[i] = 7_u64;"] ++
      ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3, array "b" 3,
        "  both(a: &a, b: &b);", "  return exit_status(code: 0_u8);", "}"]),
    watch := [("a", [0], cells [0, 1, 2]), ("b", [1], cells [7, 7, 7])] },
  { name := "a loop that ends the block of a branch",
    source := mainOf [array "a" 2, "  let x = 0_u64;", "  if x == 0_u64 {", "    set x = 3_u64;",
      "    for (i in 0_u64..2_u64) {", "      set a[i] = 8_u64;", "    }", "  }"],
    watch := [("a", [0], cells [8, 8]), ("x", [1], u64V 3)] },
  { name := "a move beside a declaration",
    source := mainOf [array "a" 2, "  let b = move a;", "  let c = 1_u64;"],
    watch := [("b", [1], cells [0, 0]), ("c", [2], u64V 1)] }]

def hasSite (src : Source) (p : SPos) (form : SiteForm) : Bool :=
  (sitesOf secondCaseParams src).any fun s => s.first == p && s.form == form

/-- What differs of an in-order execution, for the log. -/
def detail (p : Program) : String :=
  let c := p.code
  let ps := placesOf p.watch
  let start := Machine.start c
  match reference p, along c ({} : Env).unordered (fun _ _ => 0) (fun _ => true) ps fuel true [] start with
  | some (vs, r), some (_, vs', m) =>
    s!"values {vs == vs'}, ended {r.ended == m.ended}, history {decide ((history m.trace).map Event.proj = (history r.trace).map Event.proj)}, races {racesE m.trace.toList}, roots {reprStr (r.store.roots.map (·.1))} and {reprStr (m.store.roots.map (·.1))}"
  | _, _ => "no end"

def inner (body : List String) : Source := mainOf (array "a" 3 :: times 3 body)
def probes : List Program := [
  ⟨"literal", mainOf (array "a" 3 :: ["  for (i in 0_u64..1_u64) {", "    let r = &a[0_u64];", "    set r^ = i;", "  }"]), [("a", [0], cells [0, 0, 0])], false, some [{ fn := "main", first := [1], form := .loop }]⟩,
  ⟨"binder", inner ["    let r = &a[i];", "    set r^ = i;"], [("a", [0], cells [0, 1, 2])], false, none⟩,
  ⟨"kept", inner ["    let k = i;", "    let r = &a[k];", "    set r^ = i;"], [("a", [0], cells [0, 1, 2])], false, none⟩,
  ⟨"moved", inner ["    let k = i;", "    set k = 0_u64;", "    set a[i] = i;"], [("a", [0], cells [0, 1, 2])], false, none⟩]

#eval show IO Unit from do
  IO.println ("\n".intercalate given)
  let problems := certificates ++
    ((refused.filter fun (_, src, p, form) => hasSite src p form).map fun x => s!"{x.1}: a site") ++
    ((refused.filter fun (_, src, _, _) => src.fns.isEmpty).map fun x => s!"{x.1}: does not read") ++
    (runs.flatMap wrong) ++
    (probes.map fun p => s!"PROBE {p.name}: {(wrong p).map (·.take 60)} {(detail p).take 6000}") ++
    (runs.map fun p => s!"SITES {p.name}: {reprStr (derived p.source)}")
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end SiteCornersTesting
