import Fixtures.ProgramStates
import Whitefoot.ReadProgram.Bindings

/-!
# Bindings judged on the data read from a program (FN-4, REL-6)

Each program is read from its text alone. What a binding is refused for is
given with the line it is written at. The expected verdicts are those of the
conformance manifest, or are worked out by hand from the draft's rules.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- What a binding is refused for: the clause and its place in its list. -/
def faultText : SiteFault → String
  | .obligation (.holds k i _ _) => s!"{reprStr k} {i}"
  | .obligation (.routed i _ _) => s!"postcondition {i} on its route"
  | .obligation (.defined k i _) | .obligation (.scopedDefined k i _ _) => s!"a read of {reprStr k} {i}"
  | .obligation (.entails ..) => "a premise"
  | .unread what => "unread " ++ what
  | _ => "another fault"

def boundIn (src : SourceProgram) : BindingReading :=
  let b := builtOf given src
  let o := outerOf b
  bindingsOf b o (rowInputs b o (selectedOf b)) src

/-- Each refused binding, with the line it is written at. -/
def bindingRefusals (src : SourceProgram) : List (String × String) :=
  let sites := (bindingsWritten (builtOf given src) src).map (·.site)
  (boundIn src).rejections.map fun (at_, fault) =>
    (faultText fault, ((sites.find? (siteName · == at_)).map (lineAt src)).getD "nowhere")

/-- A program whose bindings are `count`, of which these are refused. -/
def binds (name : String) (src : SourceProgram) (count : Nat) (expected : List (String × String)) : IO Unit :=
  let n := (boundIn src).bound.length
  let got := bindingRefusals src
  demand (if n == count && got == expected && (typingRefusals src).isEmpty then [] else
    [s!"{name}: {n} bindings, {got}, not {count} and {expected}; chapter 6 refuses {typingRefusals src}\n"])

/-! ## Contracts [FN-4, REL-6] -/

/-- A function bound at an entry that nothing uses. -/
def entry (member actual : String) : SourceProgram := bundle
  ("interface Stage {\n  fn op" ++ member ++ ";\n}\n\nfn act" ++ actual ++
    " {\n  return n;\n}\n\nbinding Acting : Stage {\n  op = act;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

/-- The same function bound at a raw argument of an application. -/
def raw (member actual : String) : SourceProgram := bundle
  ("fn act" ++ actual ++ " {\n  return n;\n}\n\nfn apply<fn op" ++ member ++
    ">() -> result: unit pure {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = apply::<fn act>();\n  return unit;\n}\n")

def wide : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 9_u64;\n  ensures r <= 9_u64;\n}"
def tight : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 5_u64;\n  ensures r <= 5_u64;\n}"
def loose : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 20_u64;\n  ensures r <= 5_u64;\n  ensures r <= 20_u64;\n}"

#eval binds "an entry of the same contract" (entry wide wide) 1 []
#eval binds "an entry that requires less and promises more" (entry wide loose) 1 []
#eval binds "an entry that requires more" (entry wide tight) 1 [("Kernel.PlaceKind.requirement 0", "op = act;")]
#eval binds "an entry that promises less" (entry tight wide) 1 [("Kernel.PlaceKind.postcondition 0", "op = act;")]
#eval binds "an argument of the same contract" (raw wide wide) 1 []
#eval binds "an argument that requires more" (raw wide tight) 1 [("Kernel.PlaceKind.requirement 0", "fn act>();")]
#eval binds "an argument that promises less" (raw tight wide) 1 [("Kernel.PlaceKind.postcondition 0", "fn act>();")]

end Kernel.ReadProgram.Fixtures
