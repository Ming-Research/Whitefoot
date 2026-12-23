import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners
import Fixtures.FirstCaseStates
import Whitefoot.StateAcceptance

/-!
# Steps the rows or the symbolic code lack (#1843)

A length read as a value, a reference to an element of a run taken through a
local reference, an element and a length of a range step outside a borrow, a
reference parameter bound again, and a shared object's handle that no binding
takes. Each run is compared with its symbolic code at every step, and each
point's transfer is formed and goes on.

What each program gives is read off the draft: the length of a run is the
difference of the endpoints its formation captured [REF-4], an array's its
`N` [TYPE-12]; a reference through a reference names the place that one's
path extends to [REF-1]; `v[lo..hi][i]` is the element `v[lo + i]` [OP-4,
REF-4]; a referent root stands for the place the caller passed [STATE-3,
STATE-6]; and a handle no binding takes is released at the statement's end
[STOR-3, SHARE-1].
-/

namespace DeclaredPlaces.MissingStepsTesting

open Kernel Fixture

private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int) := []

private def ranTo (text : String) : List String :=
  (treeOf text).toList.flatMap fun tree =>
    let o := Kernel.run ({ source := readSource tree, params } : SourceCode) {} 900
    if FirstCaseCorners.endsWith (some o) 0 then [] else [FirstCaseCorners.shown (some o)]

private def Trial.failures (t : Trial) : List String :=
  (ranTo t.text).map (s!"{t.what}: " ++ ·) ++ problems t.what t.text ++ unfinished t.what t.text ++
    t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}"

private def report (what : String) (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

private def plain (what decls : String) (body : List String) (holds : List (String × SPos × Int)) : Trial :=
  { what, text := program decls (body.map ("  " ++ ·)), holds }

private def ones := "let v = array_filled::<u64, 3>(value: 1_u64);"
private def part := "let part = &v[1_u64..3_u64];"

/-! ## Lengths -/

private def totalDecl := fnText "total(part: &[u64]) -> made: u64 reads(part)"
  ["let sum = 0_u64;", "for (i in 0_u64..part^.len) {", "  let x = part^[i];", "  set sum = sum +wrap x;", "}", "return sum;"]

#eval report "lengths" [
  plain "the length of an array" "" [ones, "let n = v.len;", "let m = n;"] [("n", [1], 3)],
  plain "the length of an array through a reference" "" [ones, "let h = &v;", "let n = h^.len;", "let m = n;"] [("n", [2], 3)],
  plain "the length of a run" "" [ones, part, "let n = part^.len;", "let m = n;"] [("n", [2], 2)],
  plain "a loop over a run by its length" totalDecl [ones, "let x = total(part: &v[1_u64..3_u64]);", "let y = x;"] [("x", [1], 2)],
  plain "the length of a range step" "" [ones, "let n = v[1_u64..3_u64].len;", "let m = n;"] [("n", [1], 2)]]

/-! ## An element of a run through a local reference -/

private def bumpDecl := fnText "bump(slot: &u64) -> made: u64 writes(slot)" ["set slot^ = 9_u64;", "return slot^;"]

#eval report "elements of a local run" [
  plain "control: an element of an array through a reference" "" [ones, "let h = &v;", "let slot = &h^[1_u64];", "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = a;"]
    [("a", [4], 9)],
  plain "an element of a run through a reference" "" [ones, part, "let slot = &part^[0_u64];", "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = a;"]
    [("a", [4], 9)],
  plain "an element of a run read through a reference" "" [ones, part, "let slot = &part^[0_u64];", "let a = slot^;", "let b = a;"] [("a", [3], 1)],
  plain "an element of a run passed to a call" bumpDecl [ones, part, "let x = bump(slot: &part^[0_u64]);", "let a = v[1_u64];", "let b = a;"]
    [("x", [2], 9), ("a", [3], 9)]]

/-! ## An element of a range step -/

#eval report "elements of a range step" [
  plain "read" "" [ones, "set v[1_u64] = 9_u64;", "let a = v[1_u64..3_u64][0_u64];", "let b = a;"] [("a", [2], 9)],
  plain "written" "" [ones, "set v[1_u64..3_u64][0_u64] = 9_u64;", "let a = v[1_u64];", "let b = a;"] [("a", [2], 9)],
  plain "borrowed" "" [ones, "let slot = &v[1_u64..3_u64][0_u64];", "set slot^ = 9_u64;", "let a = v[1_u64];", "let b = a;"] [("a", [3], 9)]]

/-! ## A reference parameter bound again -/

private def rebound := program (fnText "through(a: &u64, b: &u64) -> made: u64 reads(a), writes(b)"
  ["let old = a^;", "set a = b;", "set a^ = 9_u64;", "return old;"])
  ["  let x = 3_u64;", "  let y = 5_u64;", "  let r = through(a: &x, b: &y);", "  let p = x;", "  let q = y;", "  let s = q;"]

#eval report "a reference parameter bound again"
  [{ what := "written after", text := rebound, holds := [("r", [2], 3), ("p", [3], 3), ("q", [4], 9)] }]

/-- The run of `rebound` where `a^` is placed by the reference `a` held at
the activation's first arrival, kept beside it in the store under a name of
its own. -/
private def placedAtEntry : List String :=
  (treeOf rebound).toList.flatMap fun tree =>
    let src := readSource tree
    let code : SourceCode := { source := src, params }
    let ms := machines code
    let kept := fun (m : Machine SourcePt) =>
      let acts := (m.strands.flatMap fun st => st.frames.map (·.act)).eraseDups
      let more := acts.filterMap fun act =>
        (ms.findSome? fun n => n.store.get? (Place.binding act "a")).map fun h => (Root.binding act "a at entry", h)
      { m with store := { m.store with roots := m.store.roots ++ more } }
    runProblemsOf code
      ({ src, sym := symOf tree, derives := srcDerives, hist := fun _ => (),
         referent := fun r => if r == "a^" then some "a at entry" else referentBinding r } :
        FactsSpec (sourceStateSettingOf (typeDeclsOf tree))) kept

#eval show IO Unit from do
  unless placedAtEntry.isEmpty do throw (IO.userError ("placed by the entry's reference:\n" ++ "\n".intercalate placedAtEntry))

/-! ## A handle no binding takes -/

private def sharedMain (before body : List String) : String :=
  FirstCaseCorners.textOf (before ++ ["fn main() -> status: std::process::ExitStatus pure waits {",
    "  let cell = shared_new::<u8>(value: 3_u8);"] ++ body ++ ["  return std::process::exit_status(code: 0_u8);", "}"])

private def sharedFailures (what text : String) : List String :=
  match FirstCaseCorners.sourceOf text with
  | none => [s!"{what}: the text derives no tree"]
  | some src =>
    let prm := FirstCaseCorners.releasing [("main", binderName "cell" [0]), ("main", binderName "more" [1])]
    let o := Kernel.run ({ source := src, params := prm } : SourceCodeK) {} 4000
    let sym := Kernel.srcCode prm (Kernel.stateParamsOf prm src) src
    (if FirstCaseCorners.endsWith (some o) 0 then [] else [s!"{what}: {FirstCaseCorners.shown (some o)}"]) ++
      (incompleteFlow prm src sym (Kernel.statesOf sym Kernel.firstCaseDerives)).map fun p => s!"{what}: no edge at {reprStr p}"

#eval show IO Unit from do
  let bad := sharedFailures "control: a share a binding takes" (sharedMain [] ["  let more = shared_share::<u8>(shared: &cell);"]) ++
    sharedFailures "a share that is a statement" (sharedMain [] ["  shared_share::<u8>(shared: &cell);"]) ++
    sharedFailures "a creation that is a statement" (sharedMain [] ["  shared_new::<u8>(value: 4_u8);"]) ++
    sharedFailures "a share in a result list"
      (sharedMain ["fn two(cell: &Shared<u8>) -> (handle: Shared<u8>, count: u8) pure {",
        "  return shared_share::<u8>(shared: cell), 1_u8;", "}", ""] ["  let (more, count) = two(cell: &cell);"])
  unless bad.isEmpty do throw (IO.userError ("handles no binding takes:\n" ++ "\n".intercalate bad))

end DeclaredPlaces.MissingStepsTesting
