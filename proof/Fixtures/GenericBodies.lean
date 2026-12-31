import Fixtures.ProgramBindings
import Fixtures.ReadBodies

/-!
# Generic bodies no judgment reads as written, and bindings (FN-2, FN-4, REL-6)

Each program below is refused by the draft. The first list holds a fault in
the body of a generic function, with no instance or at an instance where the
fault does not show. The expected `[]` is the open gap that #2449 closes, and
the controls hold the same fault where a judgment reads it. The second holds
an actual that does not refine the formal it is bound to, which the judgment of
bindings refuses.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- What chapters 6, 7, 9 and 11 and the judgment of bindings refuse of a
program, and what is unread. -/
def refusedBy (src : SourceProgram) : List String :=
  let b := builtOf given src
  let own := match readPoints b (outerOf b) [] with
    | none => ["7 unread"]
    | some ps =>
      let tc := b.relationInput.cells
      letI : DecidableEq Ty := Ty.decEq
      ((checkOwnership tc (fun _ _ _ => false) ps.bodies.prog).map fun r => "7 " ++ r.rule).eraseDups
  (typingRefusals src).map ("6 " ++ ·) ++ own ++
    ((callVerdicts src).getD ["unread"]).map ("9 " ++ ·) ++
    ((refused src).map fun r => "11 " ++ r.1) ++
    (bindingRefusals src).map fun r => s!"REL-6 {r.1} at {r.2}"

def refuses (name : String) (src : SourceProgram) (expected : List String) : IO Unit :=
  let got := refusedBy src
  demand (if got == expected then [] else [s!"{name}: {got}, not {expected}\n"])

/-- A function `f` beside a main that runs `calls`. -/
def beside (decls calls : String) : SourceProgram := bundle
  (decls ++ "\nfn main() -> result: unit pure {\n" ++ calls ++ "  return unit;\n}\n")

def need : String := "fn need(n: u64) -> result: unit pure contract {\n  requires n < 5_u64;\n} {\n  return unit;\n}\n\n"

/-! ## The written body [FN-2] -/

#eval refuses "a parameter without drop that is dropped, at u64"
  (processBundle (include_str "../../tests/conformance/cases/prov6-neg-a-linear-bounded-body-drops-its-value.wf")) []
#eval refuses "the same with no instance" (beside "fn f<T>(x: T) -> result: unit pure {\n  return unit;\n}\n" "") []
#eval refuses "control: a nodrop struct dropped"
  (beside "nodrop struct L {\n  n: u64;\n}\n\nfn f(x: L) -> result: unit pure {\n  return unit;\n}\n" "") ["7 PROV-6"]
#eval refuses "a move of a copy value, at u64"
  (beside "fn f<T: drop>(value: T, n: u64) -> result: u64 pure {\n  let m = move n;\n  return m;\n}\n"
    "  let x = f::<u64>(value: 1_u64, n: 2_u64);\n") []
#eval refuses "a write the body does not make, with no instance"
  (beside "fn f<T: drop>(value: T, p: &u64) -> result: unit writes(p) {\n  return unit;\n}\n" "") []
#eval refuses "control: that write in an ordinary function"
  (beside "fn f(p: &u64) -> result: unit writes(p) {\n  return unit;\n}\n" "") ["9 EFF-2"]
#eval refuses "a requirement not met, with no instance"
  (beside (need ++ "fn f<T: drop>(value: T) -> result: unit pure {\n  let x = need(n: 9_u64);\n  return unit;\n}\n") "") []
#eval refuses "control: that call in an ordinary function"
  (beside (need ++ "fn f() -> result: unit pure {\n  let x = need(n: 9_u64);\n  return unit;\n}\n") "") ["11 requirement"]

/-! ## The binding of an actual to a formal [FN-4, REL-6] -/

#eval refuses "a weaker postcondition at a binding declaration"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-weaker-ensures-does-not-refine.wf"))
  ["REL-6 Kernel.PlaceKind.postcondition 0 at hash = constant_hash;"]
#eval refuses "a stronger requirement at a raw argument"
  (beside (need ++ "fn apply<fn op(n: u64) -> r: unit pure>() -> result: unit pure {\n  return unit;\n}\n")
    "  let x = apply::<fn need>();\n") ["REL-6 Kernel.PlaceKind.requirement 0 at fn need>();"]

end Kernel.ReadProgram.Fixtures
