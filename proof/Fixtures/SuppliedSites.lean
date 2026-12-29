import Fixtures.CallForms
import Whitefoot.SourceSites

/-! # Overlap of calls with linked declarations [PAR-1] -/

namespace SuppliedSites

open Kernel Kernel.Prelude

/-- Compare the full linked rows with the two declarations in appendix A.
The reader must retain the read even though it changes no version. -/
def projections : Option Bool := do
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let put ← specializationOf "place_back" [slots, byte]
  let read ← specializationOf "shared_share" [byte]
  let p ← linkedDecl put.fn put.contract (some put.fn.name)
  let r ← linkedDecl read.fn read.contract (some read.fn.name)
  let len : RowRegion := { path := [], selection := .measure "len" }
  let next : RowRegion := { path := [], selection := .window "next" }
  return p.effects == [(true, "window", len), (true, "window", next)] &&
    r.effects == [(false, "shared", { path := [] })]

#guard projections == some true

private def describe (l : CallForms.Linked) (f : SourceFn) (m : SoloMember) : String :=
  let c := MemberCtx.of l.prm l.src f [] m
  let acc := c.accesses.map fun a => (a.use, a.place.map fun p => (p.place, p.mayHold))
  let errors := m.unproved l.prm l.src f (soloCode l.prm l.src f [m])
  s!"{f.name} {m.region} {repr (c.tys.map fun (x,t) => (x,t.text))} {repr acc} wait {c.waits} leave {c.leaves} binds {c.bindsReference} boundary {repr c.boundaries} proved {c.proved} {repr errors}"

/-- Keep a failed link distinct from a denied permission. -/
def together (lines : List String) (picks : List CallForms.Pick) (fn : String) (i : Nat) : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf lines) picks
  let f ← l.src.fn? fn
  guard (stmtAt f.body [i + 1]).isSome
  dbg_trace "{describe l f (.statement [i] [i])}\n{describe l f (.statement [i] [i+1])}"
  return (sitesOf l.prm l.src).any fun s =>
    s.fn == fn && s.form == .run && s.positions.contains [i] && s.positions.contains [i + 1]

/-- Either window can take both values in order. Only distinct windows
separate the two writes of length and next slot. -/
def appendPair (other : String) : Option Bool :=
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let make : CallForms.Pick := ("slots_new", [byte], [.lit 2])
  let put : CallForms.Pick := ("place_back", [slots, byte], [])
  together (CallForms.mainOf [
    "  let a = slots_new::<u8, 2>();",
    "  let b = slots_new::<u8, 2>();",
    "  place_back(window: &a, value: 7_u8);",
    s!"  place_back(window: &{other}, value: 8_u8);",
    CallForms.exits "0_u8"]) [make, make, put, put] "main" 2

/-- A clock reading writes the clock. Another reading of the same clock
must follow it, but an independent binding need not. -/
def clockPair (rhs : String) : Option Bool :=
  together (["fn sample(c: &std::time::Clock) -> result: unit writes(c) {",
    "  let a = std::time::now(clock: c);", s!"  let b = {rhs};",
    "  return unit;", "}", ""] ++ CallForms.mainOf [CallForms.exits "0_u8"]) [] "sample" 0

private def helper (lines : List String) : List String :=
  lines ++ ["  return unit;", "}", ""] ++ CallForms.mainOf [CallForms.exits "0_u8"]

def parameterPair : Option Bool :=
  let byte := Ty.int 8 false
  let slots := Ty.prelude "Slots" [byte] [.lit 2]
  let put : CallForms.Pick := ("place_back", [slots, byte], [])
  together (helper [
    "fn put(a: &Slots<u8, 2>, b: &Slots<u8, 2>) -> result: unit writes(a), writes(b) contract {",
    "  requires a^.len < a^.cap;", "  requires b^.len < b^.cap;", "} {",
    "  place_back(window: a, value: 7_u8);",
    "  place_back(window: b, value: 8_u8);"]) [put, put] "put" 0

def ringPair : Option Bool :=
  let byte := Ty.int 8 false
  let ring := Ty.prelude "Ring" [byte] [.lit 2]
  together (CallForms.mainOf [
    "  let r = ring_new::<u8, 2>();",
    "  place_front(window: &r, value: 1_u8);",
    "  place_back(window: &r, value: 2_u8);",
    "  let b = 0_u8;", CallForms.exits "0_u8"])
    [("ring_new", [byte], [.lit 2]), ("place_front", [ring, byte], []),
     ("place_back", [ring, byte], [])] "main" 2

def waiting : Option Bool := do
  let l ← CallForms.link (FirstCaseCorners.textOf (helper [
    "fn pause(d: std::time::Instant, c: &std::time::CancelWatch) -> result: unit reads(c) waits {",
    "  let t = std::time::sleep_until(deadline: d, cancel: c);", "  let x = 0_u8;"]))
  let f ← l.src.fn? "pause"
  let ctx := MemberCtx.of l.prm l.src f [] (.statement [0] [0])
  let [(_, call)] := ctx.nodes.filter fun n => n.2.prod == "call" | none
  let target ← instanceAt l.prm f.name call
  return target.waits && ctx.waits && !(sitesOf l.prm l.src).any (·.fn == f.name)

/-- Whether each iteration reads a different clock or all read clock zero.
An empty certificate asks for the same separation as an obligation. -/
def clockLoop (index : String) (cert : Bool) : Option CallForms.Linked :=
  let header := if cert then
    ["  for (", "    i in 0_u64..2_u64,", "    apart(p, q) {", "    }", "  ) {"]
    else ["  for (i in 0_u64..2_u64) {"]
  CallForms.link (FirstCaseCorners.textOf (helper
    (["fn sample(c: &Array<std::time::Clock, 2>) -> result: unit writes(c) {"] ++ header ++
      [s!"    let t = std::time::now(clock: &c^[{index}]);", "  }"])))

def loopSiteOf (index : String) : Option Bool := do
  let l ← clockLoop index false
  let f ← l.src.fn? "sample"
  guard (stmtAt f.body [0]).isSome
  return (sitesOf l.prm l.src).any fun s => s.fn == f.name && s.form == .loop && s.first == [0]

def certificateOf (index : String) : Option CertificateVerdict := do
  let l ← clockLoop index true
  let [loop] := certifiedOf l.src | none
  dbg_trace "{describe l loop.f (.iteration loop.loop)} {repr (loop.unfollowed l.prm l.src)}"
  let verdict := loop.verdict l.prm l.src
  guard (verdict == loop.verdictTable l.prm l.src)
  return verdict

#eval show IO Unit from do
  let cases := [("same window", appendPair "a", false),
    ("same clock", clockPair "std::time::now(clock: c)", false),
    ("distinct windows", appendPair "b", true),
    ("clock and literal", clockPair "0_u8", true),
    ("window parameters", parameterPair, true),
    ("wrapped append", ringPair, true),
    ("waiting host", waiting, true),
    ("distinct clocks", loopSiteOf "i", true),
    ("one clock", loopSiteOf "0_u64", false)]
  let errors := cases.filterMap fun (label, actual, expected) =>
    match actual with
    | none => some (label ++ ": missing linked pair")
    | some got => if got == expected then none else some s!"{label}: expected {expected}, got {got}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors))

#eval show IO Unit from do
  let independent := certificateOf "i"
  let conflict := certificateOf "0_u64"
  unless independent == some .holds && (match conflict with
    | some (.rejected r) => r.rule == "PAR-3"
    | _ => false) do
    throw (IO.userError s!"expected holds and PAR-3, got {repr independent} and {repr conflict}")

end SuppliedSites
