import Fixtures.ProgramCalls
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

/-- A program whose bindings are `count`, of which these are refused. FN-4's
own conditions are left out: the fixtures' types compare two effect rows by
their tokens, so they refuse an actual that writes a part of what its formal
writes (`L3Params.rowSubset`). -/
def binds (name : String) (src : SourceProgram) (count : Nat) (expected : List (String × String)) : IO Unit :=
  let n := (boundIn src).bound.length
  let got := bindingRefusals src
  demand (if n == count && got == expected && ((typingRefusals src).filter (· != "FN-4")).isEmpty then [] else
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

/-! ## A formal passed on, and a binding nothing instantiates -/

/-- `middle` passes its own formal on to `inner`. The formal it passes is
judged by its own contract, whatever the call in `main` binds to it. -/
def passed (own next : String) : SourceProgram := bundle
  ("fn act" ++ tight ++ " {\n  return n;\n}\n\nfn inner<fn op" ++ next ++
    ">() -> result: unit pure {\n  return unit;\n}\n\nfn middle<fn op" ++ own ++
    ">() -> result: unit pure {\n  let x = inner::<fn op>();\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = middle::<fn act>();\n  return unit;\n}\n")

def under (promise : String) : String := "(n: u64) -> r: u64 pure contract {\n  requires n <= 5_u64;\n  ensures r <= " ++ promise ++ "_u64;\n}"

#eval binds "a formal passed on under the same contract" (passed (under "7") (under "7")) 2 []
#eval binds "a formal that promises less than the next, though the function meets it" (passed (under "7") (under "5")) 2
  [("Kernel.PlaceKind.postcondition 0", "fn op>();")]
-- the gap of generic bodies without an instance (#2449)
#eval binds "a formal passed on by a function without an instance"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-parameter-passes-on-an-unbounded-read.wf")) 0 []

/-! ## Type invariants [REL-3] -/

def small : String := "struct Small {\n  n: u64;\n  invariant low(s): s.n <= 15_u64;\n}\n\n"

def usesSmall (formal actual more : String) : SourceProgram := bundle
  (small ++ more ++ "fn apply<fn op" ++ formal ++ ">() -> result: unit pure {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let x = apply::<fn " ++
    actual ++ ">();\n  return unit;\n}\n")

#eval binds "a function with a body gives its result's invariant"
  (usesSmall "() -> r: Small pure" "make" "fn make() -> r: Small pure {\n  return Small(n: 3_u64);\n}\n\n") 1 []

def lastOf : String := "(w: &Slots<Small, 4>) -> r: Small writes(w) contract {\n  requires w^.len > 0_u64;\n}"

#eval binds "a window operation gives no invariant of the element it hands over"
  (usesSmall lastOf "take_back::<Slots<Small, 4>, Small>" "") 1
  [("Kernel.PlaceKind.typeInvariant 0", "fn take_back::<Slots<Small, 4>, Small>>();")]

def closing (promise : String) : String :=
  "(cell: Shared<Small>) -> r: Option<Small> pure waits contract {\n  ensures when Some(value: s): s.n " ++ promise ++ ";\n}"

#eval binds "a close gives the state's invariant" (usesSmall (closing "< 16_u64") "shared_close::<Small>" "") 1 []
#eval binds "a close gives no more than the state's invariant" (usesSmall (closing "<= 14_u64") "shared_close::<Small>" "") 1
  [("postcondition 0 on its route", "fn shared_close::<Small>>();")]

/-! ## The operation table's row [OP-17] -/

/-- A formal that keeps the first element of a window it may write whole. -/
def keepsFirst : String := "(w: &Slots<u64, 4>, v: u64) -> r: unit writes(w) contract {\n  requires w^.len > 0_u64;\n  requires w^.len < w^.cap;\n  ensures w^[0_u64] == entry(w)^[0_u64];\n}"

#eval binds "a window operation keeps the elements its row keeps"
  (usesSmall keepsFirst "place_back::<Slots<u64, 4>, u64>" "") 1 []
#eval binds "a function of the same row promises nothing of them"
  (usesSmall keepsFirst "rewrite" "fn rewrite(w: &Slots<u64, 4>, v: u64) -> r: unit writes(w) contract {\n  requires w^.len > 0_u64;\n} {\n  set w^[0_u64] = v;\n  return unit;\n}\n\n") 1
  [("a read of Kernel.PlaceKind.postcondition 0", "fn rewrite>();")]

/-! ## The conformance cases

Each case is refused exactly where the manifest gives a rejection under REL-6.
The derivation does not derive some relations over lengths, for a binding as
for a body, so the cases that rest on one are not listed (S5-PREMISES/2267.md). -/

/-- Whether a binding of a program is refused, all of them being read. -/
def verdict (name : String) (src : SourceProgram) (refusedThere : Bool) : IO Unit :=
  let r := boundIn src
  let got := bindingRefusals src
  let unread := got.any fun x => "unread".isPrefixOf x.1
  demand (if !r.bound.isEmpty && !unread && got.isEmpty != refusedThere then [] else
    [s!"{name}: {r.bound.length} bindings, {got}, which should be {if refusedThere then "refused" else "accepted"}\n"])

#eval verdict "fn4-neg-weaker-ensures-does-not-refine"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-weaker-ensures-does-not-refine.wf")) true
#eval verdict "fn4-neg-enum-different-variant-route"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-enum-different-variant-route.wf")) true
#eval verdict "fn4-neg-enum-missing-route-promise"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-enum-missing-route-promise.wf")) true
#eval verdict "fn4-pos-routed-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-routed-frame-binding.wf")) false
#eval verdict "fn4-pos-cross-parameter-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-cross-parameter-frame-binding.wf")) false
#eval verdict "fn4-pos-pure-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-pure-frame-binding.wf")) false
#eval verdict "fn4-neg-written-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-written-frame-binding.wf")) true
#eval verdict "fn4-neg-descendant-write-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-descendant-write-frame-binding.wf")) true
#eval verdict "fn4-neg-different-place-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-different-place-frame-binding.wf")) true
#eval verdict "fn4-pos-indexed-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-indexed-frame-binding.wf")) false
#eval verdict "fn4-neg-index-alias-frame-binding"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-index-alias-frame-binding.wf")) true
-- the element's index has no bound, so the read has no value at the exit
#eval binds "fn4-neg-a-promise-reads-an-unbounded-element"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-promise-reads-an-unbounded-element.wf")) 1
  [("a read of Kernel.PlaceKind.postcondition 0", "width = zero;")]
#eval verdict "fn4-neg-a-promise-without-that-requirement"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-promise-without-that-requirement.wf")) true
#eval verdict "fn4-pos-a-promise-under-the-members-requirement"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-promise-under-the-members-requirement.wf")) false
#eval verdict "fn4-pos-an-unwritten-struct-is-unchanged"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-an-unwritten-struct-is-unchanged.wf")) false
#eval verdict "fn4-neg-a-written-struct-is-not-unchanged"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-a-written-struct-is-not-unchanged.wf")) true
#eval verdict "fn4-pos-two-elements-of-one-argument"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-two-elements-of-one-argument.wf")) false
#eval verdict "fn4-pos-a-range-guarantee-bound-to-a-function-formal"
  (processBundle (include_str "../../tests/conformance/cases/fn4-pos-a-range-guarantee-bound-to-a-function-formal.wf")) false
#eval verdict "fn4-neg-an-actual-guaranteeing-less-than-the-formal"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-an-actual-guaranteeing-less-than-the-formal.wf")) true
#eval verdict "fn4-neg-an-actual-requiring-more-than-the-formal"
  (processBundle (include_str "../../tests/conformance/cases/fn4-neg-an-actual-requiring-more-than-the-formal.wf")) true

-- PROBE
def probeOf (text : String) : IO Unit :=
  demand [toString (refused (bundle (text ++ "\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"))) ++ "\n"]
#eval probeOf "struct Row {\n  left: Slots<u8, 2>;\n  right: u64;\n}\n\nfn touch(table: &Array<Row, 2>, i: u64, j: u64) -> result: unit writes(table) contract {\n  requires i < 2_u64;\n  requires j < 2_u64;\n  ensures table^[i].left.len == entry(table)^[i].left.len;\n} {\n  set table^[j].right = 1_u64;\n  return unit;\n}"
#eval probeOf "struct Row {\n  left: Slots<u8, 2>;\n  right: u64;\n}\n\nfn update(t: &Array<Row, 2>, k: u64) -> result: unit writes(t[k].right) contract {\n  requires k < 2_u64;\n} {\n  set t^[k].right = 1_u64;\n  return unit;\n}\n\nfn touch(table: &Array<Row, 2>, i: u64, j: u64) -> result: unit writes(table) contract {\n  requires i < 2_u64;\n  requires j < 2_u64;\n  ensures table^[i].left.len == entry(table)^[i].left.len;\n} {\n  update(t: table, k: j);\n  return unit;\n}"
#eval probeOf "struct Row {\n  left: u64;\n  right: u64;\n}\n\nfn update(t: &Array<Row, 2>, k: u64) -> result: unit writes(t[k].right) contract {\n  requires k < 2_u64;\n} {\n  set t^[k].right = 1_u64;\n  return unit;\n}\n\nfn touch(table: &Array<Row, 2>, i: u64, j: u64) -> result: unit writes(table) contract {\n  requires i < 2_u64;\n  requires j < 2_u64;\n  ensures table^[i].left == entry(table)^[i].left;\n} {\n  update(t: table, k: j);\n  return unit;\n}"

end Kernel.ReadProgram.Fixtures
