import Whitefoot.ReadProgram.Reader
import Fixtures.ReadPrograms
import Whitefoot.ReadProgram.Constants
import Whitefoot.ReadProgram.Source

/-!
# The source with one function for each instance

`sourceOf` on small whole programs, read from their text. Each expected text
is written from the draft's rules on instances [FN-2, FN-6] and on names
[TYPE-6], with the names the readers give, never from the source it gives.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.ReadProgram
open Kernel.Modules.Fixtures (fixtureParams l3Fixture)
open Kernel.Modules.Fixtures.Forms (inputOf mainFile library libraryDirs)
open Kernel.ReadRecords (instanceName)

/-- The parameters, the function `run` of the root module being the entry a
module program's build selects. -/
def given : Given := { modules := fixtureParams, types := l3Fixture, fuel := 64, entry := some (.decl ⟨[], []⟩ "run") }

open Kernel.Modules Kernel.Modules.Fixtures in
/-- Local reader probes use the machine to exercise arbitrary function
signatures. Check their process rejection separately so it cannot mask
a failure in module checking or in a concrete instance of the body. -/
def localComposition (src : SourceProgram) : Modules.Verdict :=
  let raw := ReadRecords.readProgram src
  let p := typedProgram given src
  match boundUnit p with
  | .input why => .input why
  | .reject r => .reject r
  | .ok u =>
    match (namedEntries p).findSome? (entryFunctionFailure p) with
    | some r => .reject r
    | none =>
      composeEntries fixtureParams given.fuel (selectFor raw)
        (chapter6Judgments fixtureParams l3Fixture)
        (perFunction (chapter6InstanceCheck fixtureParams l3Fixture))
        fixtureSupplied p u (namedEntries p)

def refusedProcess (src : SourceProgram) : Bool :=
  match Modules.Fixtures.runProbe (ReadRecords.readProgram src) with
  | .reject r => r.rule == "PROG-3"
  | _ => false

/-- A bundle of one record. -/
def bundle (text : String) : SourceProgram := inputOf (.bundle [mainFile]) [[]] [(mainFile, text)]

/-- A module program: the root with `run`, the entry, and modules `a` and `b`,
each of one interface and one record. -/
def modules (root aFace a bFace b : String) : SourceProgram :=
  inputOf (.graph []) [[], ["a"], ["b"]]
    [(([], "modules.wfg"), "pkg::a: [];\npkg::b: [];\npkg: [pkg::a, pkg::b];\n\nentry main = pkg::run;\n"),
     (([], "module.wfm"), "public fn run() -> result: unit pure doc \"Runs.\";\n"), (([], "main.wf"), root),
     ((["a"], "module.wfm"), aFace), ((["a"], "a.wf"), a), ((["b"], "module.wfm"), bFace), ((["b"], "b.wf"), b)]

def texts (t : Tree) : List String := t.tokens.map (·.text)

/-- The tokens of the function of a name. -/
def functionText (src : SourceProgram) (name : String) : Option (List String) :=
  ((sourceOf given src).decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name).map texts

def formsOf (src : SourceProgram) : List ReadRecords.Form := (unreadSource given src).map (·.form)

/-! ## A local binding beside a const parameter of its spelling -/

def constants : SourceProgram := bundle
  "fn f<const n: u64>() -> result: u64 pure {\n  let k = n;\n  return k;\n}\n\nfn main() -> result: unit pure {\n  let n = 1_u64;\n  let m = f::<3>();\n  return unit;\n}\n"

def bundleModuleOf (src : SourceProgram) : Modules.ModId := ⟨(ReadRecords.readProgram src).ownRoot, []⟩

def fThree : Modules.Inst := ⟨.decl (bundleModuleOf constants) "f", [[.const 3]], []⟩

#guard formsOf constants == []
#guard unitInstances given constants == [⟨.decl (bundleModuleOf constants) "main", [], []⟩, fThree]
#guard functionText constants "main" == some
  ["fn", "main", "(", ")", "->", "result", ":", "unit", "pure", "{", "let", "n", "=", "1_u64", ";", "let", "m", "=",
    instanceName fThree, "(", ")", ";", "return", "unit", ";", "}"]
#guard functionText constants (instanceName fThree) == some
  ["fn", instanceName fThree, "(", ")", "->", "result", ":", "u64", "pure", "{", "let", "k", "=",
    "3_u64", ";", "return", "k", ";", "}"]
#guard concreteOf given constants (instanceName fThree)
#guard !concreteOf given constants "main"

/-! ## Two modules with a function, a constant and a type of one spelling -/

def twice : SourceProgram := modules
  "alias A = pkg::a::S;\n\nfn run() -> result: unit pure {\n  let x = pkg::a::get();\n  let y = pkg::b::get();\n  let s = A(p: x);\n  let t = pkg::b::S(q: y);\n  return unit;\n}\n"
  "public struct S {\n  public p: u64;\n}\n\npublic fn get() -> result: u64 pure doc \"Gives one.\";\n"
  "const size: u64 = 1_u64;\n\nfn get() -> result: u64 pure {\n  return size;\n}\n"
  "public struct S {\n  public q: u64;\n}\n\npublic fn get() -> result: u64 pure doc \"Gives two.\";\n"
  "const size: u64 = 2_u64;\n\nfn get() -> result: u64 pure {\n  return size;\n}\n"

def moduleA : Modules.ModId := ⟨[], ["a"]⟩
def moduleB : Modules.ModId := ⟨[], ["b"]⟩
def getOf (m : Modules.ModId) : String := instanceName ⟨.decl m "get", [], []⟩

#guard formsOf twice == []
#guard functionText twice "main" == some
  ["fn", "main", "(", ")", "->", "result", ":", "unit", "pure", "{", "let", "x", "=", getOf moduleA, "(", ")", ";",
    "let", "y", "=", getOf moduleB, "(", ")", ";", "let", "s", "=", nominalName (.program moduleA "S"), "(", "p", ":",
    "x", ")", ";", "let", "t", "=", nominalName (.program moduleB "S"), "(", "q", ":", "y", ")", ";", "return", "unit",
    ";", "}"]
#guard [(moduleA, "1_u64"), (moduleB, "2_u64")].all fun (m, value) => functionText twice (getOf m) == some
  ["fn", getOf m, "(", ")", "->", "result", ":", "u64", "pure", "{", "return", value, ";", "}"]
#guard (sourceOf given twice).structs ==
  [(nominalName (.program moduleA "S"), ["p"]), (nominalName (.program moduleB "S"), ["q"])]

/-! ## The table of constants -/

def tableOf (src : SourceProgram) : List (ConstId × Ty × Option Int) :=
  (constantsOf (partsOf given src)).map fun c => (c.id, c.type, c.int?)

-- the parameter `n` and the binding `n` of `main` do not meet
#guard tableOf constants == [(.parameter fThree "n", .int 64 false, some 3)]
#guard constantTable (constantsOf (partsOf given constants)) "n" matches none
-- each module's `size` has its own value
#guard tableOf twice == [(.named (.decl moduleA "size"), .int 64 false, some 1),
  (.named (.decl moduleB "size"), .int 64 false, some 2)]

/-- A function at two values of its parameter, read in a clause and by the body;
and a constant of an array, read at an element. -/
def reads : SourceProgram := bundle
  "const table: Array<u8, 2> = [1_u8, 2_u8];\n\nfn at<const n: u64>(x: u64) -> result: u64 pure contract {\n  requires x < n;\n} {\n  let y = x < n;\n  return n;\n}\n\nfn main() -> result: unit pure {\n  let a = at::<3>(1_u64);\n  let b = at::<5>(1_u64);\n  let c = table[0_u64];\n  return unit;\n}\n"

def atOf (n : Nat) : Modules.Inst := ⟨.decl (bundleModuleOf reads) "at", [[.const n]], []⟩

#guard [3, 5].all fun n => functionText reads (instanceName (atOf n)) == some
  ["fn", instanceName (atOf n), "(", "x", ":", "u64", ")", "->", "result", ":", "u64", "pure", "contract", "{",
    "requires", "x", "<", constantName (.parameter (atOf n) "n"), ";", "}", "{", "let", "y", "=", "x", "<",
    s!"{n}_u64", ";", "return", s!"{n}_u64", ";", "}"]
-- the element of the constant is what the rows cannot read
#guard formsOf reads == [.constantPlace]
#guard (tableOf reads).map (·.2.2) == [none, some 3, some 5]

/-! ## Types, literals and variants at two instances -/

def generic : SourceProgram := bundle
  "enum Pick<T: copy> {\n  First(value: T);\n  Second();\n}\n\nfn zero<T: Int>() -> result: Pick<T> pure {\n  let z = 0_T;\n  return Pick<T>::First(value: z);\n}\n\nfn main() -> result: unit pure {\n  let a = zero::<u8>();\n  let b = zero::<u64>();\n  return unit;\n}\n"

def zeroAt (ty : String) : Modules.Inst := ⟨.decl (bundleModuleOf generic) "zero", [[.head ty 0]], []⟩
def pick : String := nominalName (.program (bundleModuleOf generic) "Pick")

#guard formsOf generic == []
#guard ["u8", "u64"].all fun ty => functionText generic (instanceName (zeroAt ty)) == some
  ["fn", instanceName (zeroAt ty), "(", ")", "->", "result", ":", pick, "<", ty, ">", "pure", "{", "let", "z", "=",
    "0_" ++ ty, ";", "return", pick, "<", ty, ">", "::", "First", "(", "value", ":", "z", ")", ";", "}"]

-- a `move` of a place whose type at the instance has copy is a read of it [FN-2]
def moved : SourceProgram := bundle
  "struct Both<T: drop> {\n  left: T;\n  right: T;\n}\n\nfn first<T: drop>(p: Both<T>, q: Both<T>) -> result: T pure {\n  let l = move p.left;\n  let Both(left: a, ..) = move q;\n  let k = move l;\n  return move a;\n}\n\nfn main() -> result: unit pure {\n  let p = Both<u8>(left: 1_u8, right: 2_u8);\n  let q = Both<u8>(left: 1_u8, right: 2_u8);\n  let a = first::<u8>(p: p, q: q);\n  let b = box_new::<u8>(value: 1_u8);\n  let c = box_new::<u8>(value: 1_u8);\n  let d = box_new::<u8>(value: 1_u8);\n  let e = box_new::<u8>(value: 1_u8);\n  let r = Both<Box<u8>>(left: move b, right: move c);\n  let s = Both<Box<u8>>(left: move d, right: move e);\n  let g = first::<Box<u8>>(p: move r, q: move s);\n  return unit;\n}\n"

/-- The operands of each instance in statement order, including the
destructuring and the use of its binder. -/
private def firstBody (ty : Modules.TyRef) : Option (List String) := do
  let name := instanceName ⟨.decl (bundleModuleOf moved) "first", [ty], []⟩
  return (← functionText moved name).dropWhile (· != "{")

private def bothName := nominalName (.program (bundleModuleOf moved) "Both")

#guard formsOf moved == []
#guard firstBody [.head "u8" 0] == some
  ["{", "let", "l", "=", "p", ".", "left", ";", "let", bothName, "(", "left", ":", "a", ",", "..", ")", "=", "q", ";",
   "let", "k", "=", "l", ";", "return", "a", ";", "}"]
#guard firstBody [.head "Box" 1, .head "u8" 0] == some
  ["{", "let", "l", "=", "move", "p", ".", "left", ";", "let", bothName, "(", "left", ":", "a", ",", "..", ")", "=", "move",
   "q", ";", "let", "k", "=", "move", "l", ";", "return", "move", "a", ";", "}"]

-- [OWN-16, FN-2] The same two sites exchange copy and consumption
-- between instances, including the use nested in a conditional.
private def swappedMoves := bundle
  "fn keep<A: drop, B: drop>(x: A, y: B, flag: Bool) -> result: unit pure {\n  if flag {\n    let a = move x;\n  }\n  let b = move y;\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  let p = box_new::<u8>(value: 1_u8);\n  let q = box_new::<u8>(value: 2_u8);\n  keep::<u8, Box<u8>>(x: 3_u8, y: move p, flag: true);\n  keep::<Box<u8>, u8>(x: move q, y: 4_u8, flag: false);\n  return unit;\n}\n"

private def swappedBody (args : List Modules.TyRef) : Option (List String) := do
  let name := instanceName ⟨.decl (bundleModuleOf swappedMoves) "keep", args, []⟩
  return (← functionText swappedMoves name).dropWhile (· != "{")

#guard formsOf swappedMoves == []
#guard swappedBody [[.head "u8" 0], [.head "Box" 1, .head "u8" 0]] == some
  ["{", "if", "flag", "{", "let", "a", "=", "x", ";", "}", "let", "b", "=", "move", "y", ";", "return", "unit", ";", "}"]
#guard swappedBody [[.head "Box" 1, .head "u8" 0], [.head "u8" 0]] == some
  ["{", "if", "flag", "{", "let", "a", "=", "move", "x", ";", "}", "let", "b", "=", "y", ";", "return", "unit", ";", "}"]

-- a prelude variant is written alone
def optional : SourceProgram := bundle
  "fn some_of<T: copy>(x: T) -> result: Option<T> pure {\n  return Some<T>(value: x);\n}\n\nfn main() -> result: unit pure {\n  let a = some_of::<u8>(1_u8);\n  return unit;\n}\n"

def someAt : String := instanceName ⟨.decl (bundleModuleOf optional) "some_of", [[.head "u8" 0]], []⟩

#guard formsOf optional == []
#guard functionText optional someAt == some
  ["fn", someAt, "(", "x", ":", "u8", ")", "->", "result", ":", "Option", "<", "u8", ">", "pure", "{", "return", "Some",
    "<", "u8", ">", "(", "value", ":", "x", ")", ";", "}"]

def textOf (src : SourceProgram) : String := (src.records.head?.map fun r => asciiText r.2.2).getD ""

/-- A type that stands for a parameter and names another twice: its words have
one place in the text. -/
def paired : SourceProgram := bundle
  "struct Two<A: copy, B: copy> {\n  a: A;\n  b: B;\n}\n\nfn both<T: copy>(x: T) -> result: Two<T, T> pure {\n  return Two<T, T>(a: x, b: x);\n}\n\nfn main() -> result: unit pure {\n  let a = both::<u8>(1_u8);\n  let b = both::<u64>(1_u64);\n  return unit;\n}\n"

-- no two tokens share an offset, in one declaration or in two
#guard formsOf paired == []
#guard [generic, paired].all fun src =>
  let starts := (sourceOf given src).decls.flatMap fun d => d.tokens.map (·.start)
  starts.length > 60 && starts.eraseDups.length == starts.length
/-- Original byte intervals in token order. Each type or constructor
replacement takes the interval of the complete written type or callee. -/
abbrev Spans := List (Nat × Nat)

def genericNominal : Spans :=
  [(0,4), (5,9), (9,10), (10,11), (11,12), (13,17), (17,18), (19,20), (23,28), (28,29), (29,34), (34,35), (36,37), (37,38), (38,39), (42,48),
   (48,49), (49,50), (50,51), (52,53)]

def genericInstance : Spans :=
  [(55,57), (58,62), (70,71), (71,72), (73,75), (76,82), (82,83), (84,91), (84,91), (84,91), (84,91), (92,96),
   (97,98), (101,104), (105,106), (107,108), (109,112), (112,113), (116,122), (123,137), (123,137), (123,137),
   (123,137), (123,137), (123,137), (137,138), (138,143), (143,144), (145,146), (146,147), (147,148),
   (149,150)]

def genericMain : Spans :=
  [(152,154), (155,159), (159,160), (160,161), (162,164), (165,171), (171,172), (173,177), (178,182),
   (183,184), (187,190), (191,192), (193,194), (195,199), (205,206), (206,207), (207,208), (211,214),
   (215,216), (217,218), (219,223), (230,231), (231,232), (232,233), (236,242), (243,247), (247,248),
   (249,250)]

def pairedNominal : Spans :=
  [(0,6), (7,10), (10,11), (11,12), (12,13), (14,18), (18,19), (20,21), (21,22), (23,27), (27,28), (29,30),
   (33,34), (34,35), (36,37), (37,38), (41,42), (42,43), (44,45), (45,46), (47,48)]

def pairedInstance : Spans :=
  [(50,52), (53,57), (66,67), (67,68), (68,69), (70,71), (71,72), (73,75), (76,82), (82,83), (84,93), (84,93),
   (84,93), (84,93), (84,93), (84,93), (94,98), (99,100), (103,109), (110,119), (110,119), (110,119),
   (110,119), (110,119), (110,119), (119,120), (120,121), (121,122), (123,124), (124,125), (126,127),
   (127,128), (129,130), (130,131), (131,132), (133,134)]

def pairedMain : Spans :=
  [(136,138), (139,143), (143,144), (144,145), (146,148), (149,155), (155,156), (157,161), (162,166),
   (167,168), (171,174), (175,176), (177,178), (179,183), (189,190), (190,194), (194,195), (195,196),
   (199,202), (203,204), (205,206), (207,211), (218,219), (219,224), (224,225), (225,226), (229,235),
   (236,240), (240,241), (242,243)]

def tokenOrigins (src : SourceProgram) (fn : String) (nom body entry : Spans)
    (shift : Bool := false) (exchange : Bool := false) : Bool :=
  let atType := fun ty => Modules.Inst.mk (.decl (bundleModuleOf src) fn) [[.head ty 0]] []
  let main : Modules.Inst := ⟨.decl (bundleModuleOf src) "main", [], []⟩
  let ds := (sourceOf given src).decls
  let check := fun (d : Tree) (owner : Option Modules.Inst) (expected : Spans) =>
    d.tokens.length == expected.length && (d.tokens.zip expected).all fun (t, lo, hi) =>
      let start := if shift && t.text == "u8" then lo + 1 else lo
      originOf given src t.start t.stop == some (owner, ⟨mainFile, start, hi⟩)
  let forFn := fun name owner spans => ds.any fun d =>
    d.prod == "fn_decl" && (readFn d).name == name && check d (some owner) spans
  ds.length == 4 && (ds.any fun d => d.prod != "fn_decl" && check d none nom) &&
    forFn "main" main entry &&
    forFn (instanceName (atType "u8")) (atType (if exchange then "u64" else "u8")) body &&
    forFn (instanceName (atType "u64")) (atType "u64") body

#guard tokenOrigins generic "zero" genericNominal genericInstance genericMain
#guard tokenOrigins paired "both" pairedNominal pairedInstance pairedMain
#guard !tokenOrigins generic "zero" genericNominal genericInstance genericMain true
#guard !tokenOrigins paired "both" pairedNominal pairedInstance pairedMain false true

/-- Both files bind Chosen to a variant called First. -/
def variantAliases : SourceProgram :=
  let face := "public enum Pick { First(); Second(); }\n"
  let file := fun m => "alias Chosen = pkg::" ++ m ++ "::Pick::First;\n" ++
    "fn get() -> result: Pick pure { return Chosen(); }\n"
  modules "fn run() -> result: unit pure { return unit; }\n" face (file "a") face (file "b")

def chose (file owner : Modules.ModId) : Bool :=
  let ty := nominalName (.program file "Pick")
  let ctor := nominalName (.program owner "Pick")
  functionText variantAliases (getOf file) == some
    ["fn", getOf file, "(", ")", "->", "result", ":", ty, "pure", "{", "return", ctor, "::", "First", "(", ")", ";", "}"]

#guard formsOf variantAliases == []
#guard chose moduleA moduleA && chose moduleB moduleB
#guard !chose moduleA moduleB && !chose moduleB moduleA

/-! ## What is reported -/

-- an uncalled generic function is listed, and is no unread form
def uncalled : SourceProgram := bundle
  "fn keep<T>(x: T) -> result: T pure {\n  return x;\n}\n\nfn other() -> result: unit pure {\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"
#guard formsOf uncalled == []
#guard uninstantiated given uncalled == [.decl (bundleModuleOf uncalled) "keep"]
#guard (unitInstances given uncalled).map (·.fn.name) == ["main", "other"]

-- a callee that names nothing, and a walk that does not end within the fuel
#guard formsOf (bundle "fn main() -> result: unit pure {\n  let x = absent();\n  return unit;\n}\n") == [.unresolvedCallee]
#guard ((unreadSource { given with fuel := 1 } constants).map (·.form)).contains .unfinishedWalk

/-! ## The process signature before selecting a body -/

namespace Process

open Kernel.Modules
open Kernel.Modules.Fixtures (bundleProgram runProbe)
open Kernel.Modules.Fixtures.Forms (file recordOf)

def program (text : String) := bundleProgram file (recordOf text)

def reports (text : String) := (signatureReports given (program text)).map fun (stage, r) =>
  (stage, r.rule, r.site.start, r.site.stop)

def statusBody := " -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
def generic := "fn main<T: drop>()" ++ statusBody
def nullary := "fn main()" ++ statusBody

#guard reports generic == [(.signatureClosure, "PROG-3", 3, 7)]
#guard reports "fn main() -> status: unit pure {\n  return unit;\n}\n" == [(.signatureClosure, "PROG-3", 3, 7)]
#guard reports nullary == []
#guard match runProbe (program generic) with
  | .reject r => r.rule == "PROG-3" && r.site == ⟨file, 3, 7⟩
  | _ => false
#guard match runProbe (program nullary) with
  | .accept => true
  | _ => false

#guard reports "fn helper() -> result: unit pure { return unit; }" == []
#guard reports ("fn main(x: u8)" ++ statusBody) == [(.signatureClosure, "PROG-3", 3, 7)]
#guard reports "fn main() -> (a: u8, b: u8) pure { return 1_u8, 2_u8; }" ==
  [(.signatureClosure, "PROG-3", 3, 7)]
#guard reports "alias Status = std::process::ExitStatus; fn main() -> s: Status pure { return std::process::exit_status(code: 0_u8); }" == []

end Process

/-! ## The entry the build selects [PROG-3, MOD-9] -/

open Kernel.Modules.Reader (stdDir)

/-- Two named entries, a private alternative and an unselected generic.
The process function has an interface and no source body. -/
def entryGraph (secondResult : String) (extra : String := "") (aliases : String := "") : SourceProgram :=
  inputOf (.graph []) [[], stdDir, stdDir ++ ["process"]]
    [(([], "modules.wfg"), "pkg: [std::process];\n\nentry one = pkg::first;\n\nentry two = pkg::second;\n"),
     ((stdDir, "modules.wfg"), "pkg::process: [];\n"),
     ((stdDir ++ ["process"], "module.wfm"),
      "public opaque nocopy struct ExitStatus {\n}\n\npublic struct Inputs {\n  drivers: u64;\n}\n\npublic fn exit_status(code: u8) -> result: ExitStatus pure doc \"Reports code.\";\n"),
     (([], "module.wfm"),
      aliases ++ "public fn first() -> result: std::process::ExitStatus pure doc \"One.\";\n\npublic fn second() -> result: " ++
      secondResult ++ " pure doc \"Two.\";\n"),
     (([], "main.wf"),
      "fn first() -> result: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n\n" ++
      "fn second() -> result: std::process::ExitStatus pure {\n  let x = 2_u8;\n  return std::process::exit_status(code: x);\n}\n\n" ++
      "fn third() -> result: std::process::ExitStatus pure {\n  let x = 3_u8;\n  return std::process::exit_status(code: x);\n}\n\n" ++
      "fn keep<T: copy>(x: T) -> result: T pure {\n  return x;\n}\n" ++ extra)]

def entries := entryGraph "std::process::ExitStatus"

/-- These probes judge only the private declaration's signature. -/
def privateReports (params : String) :=
  let src := { entries with records := entries.records.map fun record =>
    if record.1 == mainFile then
      (mainFile, .source, ("fn run(" ++ params ++ ")" ++ Process.statusBody).toUTF8.toList.map (·.toNat))
    else record }
  (signatureReports given (ReadRecords.readProgram src)).map (·.2.rule)

#guard privateReports "invocation: std::process::Inputs" == []
#guard privateReports "invocation: &std::process::Inputs" == ["PROG-3"]
#guard privateReports "a: std::process::Inputs, b: std::process::Inputs" == ["PROG-3"]

def selecting (name : String) : Given := { given with entry := some (.decl ⟨[], []⟩ name) }

-- The same typed records are judged with and without the private selection.
open Kernel.Modules Kernel.Modules.Fixtures in
def graphVerdict (src : SourceProgram) (selected : Option DeclRef) : Modules.Verdict :=
  let p := typedProgram given src
  check fixtureParams given.fuel (selectFor p) (chapter6Judgments fixtureParams l3Fixture)
    (perFunction (chapter6InstanceCheck fixtureParams l3Fixture)) fixtureSupplied p selected

def privateVerdict (selected : Option Modules.DeclRef) : Modules.Verdict :=
  graphVerdict (entryGraph "std::process::ExitStatus"
    "\nfn main() -> result: unit pure {\n  return unit;\n}\n") selected

#guard privateVerdict none == .accept
#guard privateVerdict (selecting "first").entry == .accept
#guard match privateVerdict (selecting "main").entry with
  | .reject r => r.rule == "PROG-3" && r.site.file == mainFile && r.site.stop == r.site.start + 4
  | _ => false

-- Use the full module judgment so that MOD-15 also compares the
-- interface alias with the qualified spelling in the definition.
def aliasedEntry := entryGraph "Status" "" "alias Status = std::process::ExitStatus;\n\n"

#guard graphVerdict aliasedEntry (selecting "second").entry == .accept
#guard graphVerdict entries (selecting "third").entry == .accept
#guard match graphVerdict (entryGraph "unit") (selecting "first").entry with
  | .reject r => r.rule == "PROG-3" && r.site.file == ([], "module.wfm")
  | _ => false

def privateInputs := entryGraph "std::process::ExitStatus"
  ("\nfn main(invocation: std::process::Inputs)" ++ Process.statusBody)

#guard graphVerdict privateInputs (selecting "main").entry == .accept
#guard graphVerdict (entryGraph "std::process::ExitStatus" ("\n" ++ Process.generic))
  (selecting "first").entry == .accept

-- A private homonym has the right short name and field, but a
-- different declaration. Only selecting the function makes it an entry.
def homonymEntry := entryGraph "std::process::ExitStatus"
  ("\nstruct Inputs {\n  drivers: u64;\n}\n\nfn main(invocation: Inputs)" ++ Process.statusBody)

#guard graphVerdict homonymEntry (selecting "first").entry == .accept
#guard match graphVerdict homonymEntry (selecting "main").entry with
  | .reject r => r.rule == "PROG-3" && r.site.file == mainFile
  | _ => false

def mainText (g : Given) (src : SourceProgram) : Option (List String) :=
  ((sourceOf g src).decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == "main").map texts

def expectedMain (localValue : Option String) : List String :=
  let exit := instanceName ⟨.decl ⟨stdDir, ["process"]⟩ "exit_status", [], []⟩
  ["fn", "main", "(", ")", "->", "result", ":", nominalName (.host "std::process::ExitStatus"), "pure", "{"] ++
  (match localValue with | none => [] | some x => ["let", "x", "=", x, ";"]) ++
  ["return", exit, "(", "code", ":", if localValue.isSome then "x" else "0_u8", ")", ";", "}"]

#guard ["first", "second", "third"].all fun f =>
  signatureReports (selecting f) (ReadRecords.readProgram entries) == [] && unreadSource (selecting f) entries == []
#guard mainText (selecting "first") entries == some (expectedMain none)
#guard mainText (selecting "second") aliasedEntry == some (expectedMain (some "2_u8"))
#guard [("second", "2_u8"), ("third", "3_u8")].all fun (f, x) =>
  mainText (selecting f) entries == some (expectedMain (some x))
#guard ["first", "second", "third"].all fun f =>
  (sourceOf (selecting f) entries).fns.length == 3 && (unitInstances (selecting f) entries).length == 4

-- A different named entry still participates when the build selects first.
#guard (signatureReports (selecting "first") (ReadRecords.readProgram (entryGraph "unit"))).map
  (fun r => (r.1, r.2.rule)) == [(.signatureClosure, "PROG-3")]
#guard (signatureReports (selecting "keep") (ReadRecords.readProgram entries)).map
  (fun r => (r.1, r.2.rule)) == [(.signatureClosure, "PROG-3")]
-- a generic function, one of no body and none at all start nothing
#guard [selecting "keep", selecting "absent", { given with entry := none }].all fun g =>
  ((unreadSource g entries).map (·.form)) == [.unselectedEntry]

end Kernel.ReadProgram.Fixtures

namespace Kernel.Review2427Third

open ReadProgram ReadProgram.Fixtures

def results (fields vals : String) := bundle ("fn main() -> (" ++ fields ++ ") pure {\n  return " ++ vals ++ ";\n}\n")

end Kernel.Review2427Third

namespace Kernel.DescriptorPrograms

open ReadProgram ReadProgram.Fixtures

def sample (kind expr : String) : SourceProgram := bundle
  ("fn inspect(s: &" ++ kind ++ "<u64>, i: u64) -> result: unit reads(s) {\n  let r = " ++ expr ++
   ";\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

end Kernel.DescriptorPrograms

namespace Kernel.DescriptorPrograms

open ReadProgram ReadProgram.Fixtures

def programWith (param sel : String) (isPage direct : Bool) := bundle (
  "fn size(x: " ++ param ++ ") -> result: u64 reads(x) {\n  return x^.len;\n}\n\n" ++
  "fn main() -> result: u64 pure {\n" ++
  (if isPage then
    "  let s = box_paged_new::<u64>(capacity: 2_u64);\n  place_back(window: &s.inner, value: 8_u64);\n"
   else
    "  let ns = array_filled::<u64, 2>(value: 3_u64);\n  let s = box_segments_filled::<u64>(lengths: &ns[0_u64..2_u64], value: 7_u64);\n") ++
  (if direct then "  return size(x: &s.inner" ++ sel ++ ");\n"
   else "  let r = &s.inner" ++ sel ++ ";\n  return r^.len;\n") ++ "}\n")

def program := programWith "&[u64]"

end Kernel.DescriptorPrograms

namespace Kernel.ReadProgram.Probes

open Fixtures

def small (body : String) := bundle ("fn main() -> result: unit pure {\n  " ++ body ++ "\n  return unit;\n}\n")

def wrapped (v : String) := bundle ("struct Boxed {\n  low: u64;\n}\n\nfn main() -> result: unit pure {\n  let p = Boxed(low: " ++ v ++ ");\n  let Boxed(low: a) = move p;\n  return unit;\n}\n")

def many := bundle "fn main() -> (a: u8, b: u64) pure {\n  return 1_u8, 2_u64;\n}\n"

def segments := bundle "fn inspect(s: &Segments<u64>, i: u64) -> result: unit reads(s) {\n  let r = &s^[i];\n  return unit;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n"

end Kernel.ReadProgram.Probes

namespace Kernel.Review2424Again

open ReadProgram ReadProgram.Fixtures

def setup (page : Bool) := if page then
    "  let s = box_paged_new::<u8>(capacity: 5_u64);\n  place_back(window: &s.inner, value: 8_u8);\n  place_back(window: &s.inner, value: 9_u8);\n"
  else
    "  let ns = array_filled::<u64, 3>(value: 2_u64);\n  set ns[1_u64] = 0_u64;\n  let s = box_segments_filled::<u8>(lengths: &ns[0_u64..3_u64], value: 7_u8);\n"

def variant (sel : String) (finish : String) (kind := "&[u8]") :=
  bundle ("fn size(x: " ++ kind ++ ") -> result: u64 reads(x) {\n  return x^.len;\n}\n\nfn main() -> result: u64 pure {\n" ++
    setup (sel.contains "pages") ++ finish.replace "$" ("&s.inner" ++ sel) ++ "\n}\n")

def vsel := ["[2_u64]",".all",".pages[0_u64]","[1_u64]"]

def direct := "  return size(x: $);"

end Kernel.Review2424Again

namespace Kernel.Review2427Again

open ReadProgram.Fixtures

def generic (ty arg expr : String) := bundle
  ("fn process<T: Int>(x: T) -> result: T pure {\n  return " ++ expr ++ ";\n}\n\nfn main() -> result: unit pure {\n  let z = process::<" ++ ty ++ ">(x: " ++ arg ++ ");\n  return unit;\n}\n")

end Kernel.Review2427Again

namespace Kernel.Review2427

open ReadProgram.Fixtures

def shadow (first last : String) := bundle ("const x: u8 = 2_u8;\n\nfn main(" ++ first ++ ") -> result: unit pure {\n  " ++ last ++ "\n  return unit;\n}\n")

def canonicalTimes := bundle "fn main() -> result: unit pure {\n  for (i in 2_u64..4_u64) {\n    let x = i * i;\n    let y = i;\n  }\n  return unit;\n}\n"

end Kernel.Review2427

namespace Kernel.Review2427

open ReadProgram ReadProgram.Fixtures

def guarded := bundle "fn main(s: &Segments<u64>, i: u64) -> result: unit reads(s) {\n  if i < s^.len {\n    let r = &s^[i];\n  }\n  return unit;\n}\n"

end Kernel.Review2427

namespace Kernel.ReadProgram.Fixtures

def privateGraph := entryGraph "std::process::ExitStatus"
  "\nfn main() -> result: unit pure {\n  return unit;\n}\n"

def moduleVerdict (a : Reader) (src : SourceProgram) : Modules.Verdict :=
  Modules.check a.moduleParams (a.fuel src) a.select a.judgments a.instances a.suppliedDecl
    (a.modules src) a.selectedEntry

def readerVerdict (src : SourceProgram) (name : String) : Modules.Verdict :=
  moduleVerdict (reader (selecting name) src.stdRoot) src

-- Omitting just the build selection loses the private signature failure.
#guard moduleVerdict { reader (selecting "main") privateGraph.stdRoot with selectedEntry := none }
  privateGraph == .accept
#guard readerVerdict privateInputs "main" == .accept
#guard readerVerdict privateGraph "first" == .accept
#guard readerVerdict privateGraph "third" == .accept
#guard match readerVerdict privateGraph "main" with
  | .reject r => r.rule == "PROG-3" && r.site.file == Kernel.Modules.Fixtures.Forms.mainFile &&
      r.site.stop == r.site.start + 4
  | _ => false
#guard match readerVerdict (entryGraph "unit") "first" with
  | .reject r => r.rule == "PROG-3" && r.site.file == ([], "module.wfm")
  | _ => false

/-! A wrong entry beside a second fault [DIAG-4]. `entryGraph "unit"` already
has one of interface correspondence: the definition of `second` differs. -/

def rejectedBy (src : SourceProgram) (rule : String) : Bool :=
  match readerVerdict src "first" with
  | .reject r => r.rule == rule
  | _ => false

-- A fault of the semantic stage is reported only beside fitting entries.
def layoutFault := "\nstruct Loop {\n  next: Loop;\n}\n"
#guard rejectedBy (entryGraph "std::process::ExitStatus" layoutFault) "TYPE-2"
#guard rejectedBy (entryGraph "unit" layoutFault) "PROG-3"

-- MOD-14 is of the same stage, so the first of the two in the source is
-- reported: the private name at byte 54 and the entry at byte 180, then the
-- entry first.
def hidden := "struct Hidden {\n  value: u8;\n}\n\n"
def leak := "public fn leak(value: Hidden) -> result: unit"
#guard rejectedBy (entryGraph "unit" "" (hidden ++ leak ++ " pure doc \"Leaks.\";\n\n")) "MOD-14"
#guard rejectedBy (entryGraph ("unit pure doc \"Two.\";\n\n" ++ leak) "" hidden) "PROG-3"

end Kernel.ReadProgram.Fixtures
