import Fixtures.MemberProbe.Programs
import Fixtures.OuterReferencesTesting
import Whitefoot.SiteLaunches

/-! # Accesses through outer references, on the machine

The reference is the source run in order, which [PAR-1] says an overlapped
execution may not differ from, and [REF-1]: a reference holds the place it was
formed for. Each program is run in order and with its sites taken
(`MemberProbe.wrong`), and at each launch on the way, one inside a member
included, each outer reference has to hold what its view's location selects
(`holdsFormed`), as `SiteReferencesFormed` says. -/

namespace OuterReferencesRunTesting

open Kernel DerivedSites MemberProbe
open OuterReferencesTesting (sixth helped rowsOf partsOf besideElement)

/-- The outer references of the sites that a machine's strands launch now, each
with whether it holds a place listed for it, by the ledger `L`. -/
def held (c : SiteCode) (L : Ledger) (m : Machine SourcePt) : List (String × Bool) :=
  m.strands.flatMap fun st =>
    match st.frames.head? with
    | none => []
    | some f =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [], c.siteAt f.point with
      | .ok _ _ (.overlap ..), some s =>
        let ledger := L.atLaunch c.base.params c.base.source f
        (c.outerReferences s).map fun (r, q) =>
          (r, holdsFormed ledger (siteStore c.base.source ledger m f) f.act r q)
      | _, _ => []

/-- What the launches of an execution with every site taken say of the outer
references, by the ledger its steps leave. -/
def heldAlong (c : SiteCode) : Nat → Ledger → Machine SourcePt → List (String × Bool)
  | 0, _, _ => [("out of steps", false)]
  | n + 1, L, m =>
    held c L m ++
      match (stepSources m).findSome? fun s => (stepAt c taking.unordered m s).map (s, ·) with
      | some (s, m') => heldAlong c n (L.step c.base.params c.base.source m s m') m'
      | none => []

/-- The programs, each with how many outer references its launches name at the
least. -/
def programs : List (Program × Nat) := [
  ({ name := "a run formed before the loop and again in each iteration",
     source := sixth (["  let lo = 1_u64;", "  let m = lo + 1_u64;", "  let r = &a[m..6_u64];"] ++
       times 2 ["    let n = lo + 1_u64;", "    let q = &a[n..6_u64];", "    let v = r^[i];", "    let u = v +wrap 5_u64;",
         "    set q^[i] = u;"]),
     watch := [("a", [0], cells [0, 0, 5, 5, 0, 0])], among := [([4], 1, .loop)], refers := true }, 1),
  ({ name := "two elements of one part of one run",
     source := partsOf "0_u64..4_u64" "0_u64..4_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0,
     watch := [("a", [0], cells [0, 2, 1, 0, 0, 0])], among := [([5], 2, .run)] }, 2),
  ({ name := "an element of a run beside another", source := besideElement "r^[2_u64]",
     watch := [("a", [0], cells [0, 0, 0, 1, 2, 0])], among := [([3], 2, .run)] }, 2),
  ({ name := "elements of a run in a loop that moves the binding it was formed from",
     source := sixth ["  let lo = 1_u64;", "  let k = lo;", "  let r = &a[k..6_u64];", "  loop {", "    if 3_u64 <= k {",
       "      break;", "    }", "    let q = &a[lo..6_u64];", "    set r^[1_u64] = 1_u64;", "    set q^[0_u64] = 2_u64;",
       "    set k = k +wrap 1_u64;", "  }"],
     watch := [("a", [0], cells [0, 2, 1, 0, 0, 0])], among := [([4, 0, 2], 3, .run)], refers := true }, 4),
  ({ name := "two calls, each given a reference to an element",
     source := helped ["  let e = &a[0_u64];", "  let g = &a[1_u64];", "  put(s: e, v: 1_u64);", "  put(s: g, v: 2_u64);"],
     watch := [("a", [0], cells [1, 2, 0, 0, 0, 0])], among := [([3], 2, .run)] }, 2),
  ({ name := "a loop over each row", source := rowsOf 2,
     watch := [("a", [0], cells [0, 0, 1, 1, 0, 0])], among := [([1, 0, 3], 1, .loop)], refers := true }, 2),
  ({ name := "a run with no element, and one the iterations write",
     source := sixth (["  let r = &a[2_u64..2_u64];", "  let q = &a[1_u64..4_u64];"] ++
       times 2 ["    let z = r;", "    set q^[i] = 1_u64;"]),
     watch := [("a", [0], cells [0, 1, 1, 0, 0, 0])], among := [([3], 1, .loop)], refers := true }, 2),
  ({ name := "elements of a run of a parameter",
     source := given (array "a" 3) "&Array<u64, 3>) -> result: unit writes(r)"
       ["  let s = &r^[1_u64..3_u64];", "  let e = &s^[0_u64];", "  set e^ = 4_u64;", "  set s^[1_u64] = 5_u64;"] [],
     watch := [("a", [0], cells [0, 4, 5])], among := [([2], 2, .run)] }, 2),
  ({ name := "a loop that copies a run of one parameter to another",
     source := programOf (["alias exit_status = std::process::exit_status;",
       "fn pour(a: &Array<u64, 3>, b: &Array<u64, 3>) -> result: unit reads(b), writes(a) {",
       "  let r = &b^[1_u64..3_u64];"] ++ times 2 ["    let v = r^[i];", "    set a^[i] = v;"] ++
       ["  return unit;", "}", "fn main() -> status: std::process::ExitStatus pure {", array "a" 3,
         "  let b = array_filled::<u64, 3>(value: 5_u64);", "  set b[2_u64] = 6_u64;", "  pour(a: &a, b: &b);",
         "  return exit_status(code: 0_u8);", "}"]),
     watch := [("a", [0], cells [5, 6, 0])], among := [([1], 1, .loop)] }, 1),
  ({ name := "two loops through references, each a site inside a member",
     source := mainOf ([array "a" 3, array "b" 3, "  let r = &a[1_u64..3_u64];", "  let q = &b;"] ++
       times 2 ["    set r^[i] = i;"] ++ times 2 ["    set q^[i] = 7_u64;"]),
     watch := [("a", [0], cells [0, 0, 1]), ("b", [1], cells [7, 7, 0])],
     among := [([4], 2, .run), ([4], 1, .loop), ([5], 1, .loop)] }, 4)]

/-- Statements that write one element through equal parts of two runs: run
overlapped by hand, they end otherwise. -/
def control : Program × SourceSite :=
  ({ name := "one element through equal parts of two runs",
     source := partsOf "0_u64..4_u64" "1_u64..5_u64" "1_u64..3_u64" "1_u64..3_u64" 1 0,
     watch := [("a", [0], cells [0, 0, 2, 0, 0, 0])] }, { fn := "main", first := [5], count := 2 })

#eval show IO Unit from do
  let problems := (programs.flatMap fun (p, _) => wrong p) ++
    (programs.filterMap fun (p, n) =>
      let hs := heldAlong p.code fuel {} (Machine.start p.code)
      if n ≤ hs.length && hs.all (·.2) then none else some s!"{p.name}: {reprStr hs}") ++
    (if differs control.1 control.2 then [] else [s!"{control.1.name}: no schedule ends otherwise"])
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

end OuterReferencesRunTesting
