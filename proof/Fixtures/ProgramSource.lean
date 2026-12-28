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

-- a prelude variant is written alone
def optional : SourceProgram := bundle
  "fn some_of<T: copy>(x: T) -> result: Option<T> pure {\n  return Some<T>(value: x);\n}\n\nfn main() -> result: unit pure {\n  let a = some_of::<u8>(1_u8);\n  return unit;\n}\n"

def someAt : String := instanceName ⟨.decl (bundleModuleOf optional) "some_of", [[.head "u8" 0]], []⟩

#guard formsOf optional == []
#guard functionText optional someAt == some
  ["fn", someAt, "(", "x", ":", "u8", ")", "->", "result", ":", "Option", "<", "u8", ">", "pure", "{", "return", "Some",
    "<", "u8", ">", "(", "value", ":", "x", ")", ";", "}"]

/-- Every token but a name the reader gives and those of `written` leads back to
its own bytes in the text, and every token to the instance of its function. -/
def leadsBack (src : SourceProgram) (text : String) (written : List String) : Bool :=
  let chars := text.toList
  (sourceOf given src).decls.all fun d =>
    let own := (readFn d).name
    d.tokens.all fun t => match originOf given src t.start t.stop with
      | some (i, site) =>
        (d.prod != "fn_decl" || i.any fun i => own == "main" || instanceName i == own) &&
          (t.text.toList.head? == some '@' || written.contains t.text ||
            charsText ((chars.drop site.start).take (site.stop - site.start)) == t.text)
      | none => false

/-- What stands in the place of a type, a literal and a construction's name. -/
def writtenAnew : List String := ["0_u8", "0_u64", "u8", "u64", "<", ">", "::", "First"]

def textOf (src : SourceProgram) : String := (src.records.head?.map fun r => asciiText r.2.2).getD ""

#guard leadsBack generic (textOf generic) writtenAnew
-- the same check of another text fails
#guard !leadsBack generic (" " ++ textOf generic) writtenAnew
/-- A type that stands for a parameter and names another twice: its words have
one place in the text. -/
def paired : SourceProgram := bundle
  "struct Two<A: copy, B: copy> {\n  a: A;\n  b: B;\n}\n\nfn both<T: copy>(x: T) -> result: Two<T, T> pure {\n  return Two<T, T>(a: x, b: x);\n}\n\nfn main() -> result: unit pure {\n  let a = both::<u8>(1_u8);\n  let b = both::<u64>(1_u64);\n  return unit;\n}\n"

-- no two tokens share an offset, in one declaration or in two
#guard formsOf paired == []
#guard [generic, paired].all fun src =>
  let starts := (sourceOf given src).decls.flatMap fun d => d.tokens.map (·.start)
  starts.length > 60 && starts.eraseDups.length == starts.length
#guard leadsBack paired (textOf paired) ["u8", "u64", "<", ">", ","]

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

/-! ## The entry the build selects [PROG-3, MOD-9] -/

/-- A graph with two entries, and a third function that none names. -/
def entries : SourceProgram :=
  inputOf (.graph []) [[]]
    [(([], "modules.wfg"), "pkg: [];\n\nentry one = pkg::first;\nentry two = pkg::second;\n"),
     (([], "module.wfm"), "public fn first() -> result: unit pure doc \"One.\";\n\npublic fn second() -> result: unit pure doc \"Two.\";\n"),
     (([], "main.wf"),
      "fn first() -> result: unit pure {\n  return unit;\n}\n\nfn second() -> result: unit pure {\n  let x = 2_u8;\n  return unit;\n}\n\nfn third() -> result: unit pure {\n  let x = 3_u8;\n  return unit;\n}\n\nfn keep<T: copy>(x: T) -> result: T pure {\n  return x;\n}\n")]

def selecting (name : String) : Given := { given with entry := some (.decl ⟨[], []⟩ name) }

def mainText (g : Given) (src : SourceProgram) : Option (List String) :=
  ((sourceOf g src).decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == "main").map texts

-- each entry gives a source that starts at it, a function the graph does not name included
#guard ["first", "second", "third"].all fun f => unreadSource (selecting f) entries == []
#guard mainText (selecting "first") entries == some
  ["fn", "main", "(", ")", "->", "result", ":", "unit", "pure", "{", "return", "unit", ";", "}"]
#guard [("second", "2_u8"), ("third", "3_u8")].all fun (f, x) => mainText (selecting f) entries == some
  ["fn", "main", "(", ")", "->", "result", ":", "unit", "pure", "{", "let", "x", "=", x, ";", "return", "unit", ";", "}"]
#guard ["first", "second", "third"].all fun f =>
  (sourceOf (selecting f) entries).fns.length == 3 && (unitInstances (selecting f) entries).length == 3
-- a generic function, one of no body and none at all start nothing
#guard [selecting "keep", selecting "absent", { given with entry := none }].all fun g =>
  ((unreadSource g entries).map (·.form)) == [.unselectedEntry]

end Kernel.ReadProgram.Fixtures
