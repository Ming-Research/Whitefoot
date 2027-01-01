import Fixtures.Chapter6
import Fixtures.ReadForms
import Whitefoot.Prelude.Read
import Whitefoot.ReadRecords.InstanceNames

/-!
# Programs read from their bytes

`readProgram` and its list of unread forms on small build inputs, the
judgments of chapter 6 on records the reader gives, and the names of
instances.
-/

namespace Kernel.Modules.Fixtures.Forms

open Kernel.Modules
open Kernel.ReadRecords (readProgram unreadProgram rejectedProgram instanceName unitName calledInstance)

/-! ## The bound unit's unread forms -/

def inputOf (main : Main) (dirs : List DirId) (files : List (FileId × String))
    (present : List (FileId × String) := files) : SourceProgram :=
  { host := { dirs, files := files.map (·.1) }, stdRoot := Reader.stdDir, main,
    records := present.map fun (f, s) => (f, if f.2 == "modules.wfg" then .graph else .source, bytesOf s) }

def mainFile : FileId := ([], "main.wf")
def libFile (m n : String) : FileId := (Reader.stdDir ++ [m], n)

/-- A bundle whose `main` calls `callee`. -/
def callerText (callee : String) : FileId × String :=
  (mainFile, "fn main() -> result: unit pure {\n  " ++ callee ++ "();\n  return unit;\n}\n")

/-- A library of two modules, the second with an `atomic` statement in a
body. -/
def library : List (FileId × String) :=
  [((Reader.stdDir, "modules.wfg"), "pkg::a: [];\npkg::b: [];\n"),
   (libFile "a" "module.wfm", "public fn g() -> result: unit pure doc \"Gives unit.\";\n"),
   (libFile "b" "module.wfm", "public fn h() -> result: unit pure doc \"Gives unit.\";\n"),
   (libFile "b" "b.wf", "fn h() -> result: unit pure {\n  atomic x = &y {\n    g(entry(x));\n  }\n  return unit;\n}\n")]

def libraryDirs : List DirId := [[], Reader.stdDir, Reader.stdDir ++ ["a"], Reader.stdDir ++ ["b"]]

/-- The unread forms of a bundle calling `callee`, each with its file, when
the build gives the records `keep` leaves. -/
def leftUnread (callee : String) (present : List (FileId × String) → List (FileId × String) := id) :
    List (FileId × ReadRecords.Form) :=
  let files := callerText callee :: library
  (unreadProgram (inputOf (.bundle [mainFile]) libraryDirs files (present files))).map fun u => (u.site.file, u.form)

def without (f : FileId) (l : List (FileId × String)) : List (FileId × String) := l.filter (·.1 != f)
def twice (f : FileId) (l : List (FileId × String)) : List (FileId × String) := l ++ l.filter (·.1 == f)

-- a module the bundle does not reach leaves nothing, whatever its records are
#guard leftUnread "std::a::g" == []
#guard leftUnread "std::a::g" (without (libFile "b" "b.wf")) == []
#guard leftUnread "std::a::g" (twice (libFile "b" "module.wfm")) == []
-- one that it reaches gives its forms and its files without one record
#guard leftUnread "std::b::h" == [(libFile "b" "b.wf", .entryPlace)]
#guard leftUnread "std::b::h" (without (libFile "b" "b.wf")) == [(libFile "b" "b.wf", .missingRecord)]
#guard leftUnread "std::b::h" (twice (libFile "b" "b.wf")) == [(libFile "b" "b.wf", .repeatedRecord)]
#guard leftUnread "std::a::g" (without (libFile "a" "module.wfm")) == [(libFile "a" "module.wfm", .missingRecord)]
#guard leftUnread "std::a::g" (twice (Reader.stdDir, "modules.wfg")) == [((Reader.stdDir, "modules.wfg"), .repeatedRecord)]
#guard leftUnread "std::a::g" (twice mainFile) == [(mainFile, .repeatedRecord)]
#guard leftUnread "std::a::g" (without mainFile) == [(mainFile, .missingRecord)]

/-- A module program of two packages' worth of files: the root module and
`pkg::b`, whose body has the form. -/
def moduleInput (present : List (FileId × String) → List (FileId × String) := id) : SourceProgram :=
  let files : List (FileId × String) :=
    [(([], "modules.wfg"), "pkg::b: [];\npkg: [pkg::b];\n"),
     (([], "module.wfm"), "public fn run() -> result: unit pure doc \"Runs.\";\n"),
     (([], "main.wf"), "fn run() -> result: unit pure {\n  pkg::b::h();\n  return unit;\n}\n"),
     ((["b"], "module.wfm"), "public fn h() -> result: unit pure doc \"Gives unit.\";\n"),
     ((["b"], "b.wf"), "fn h() -> result: unit pure {\n  let t = spawn g();\n  return unit;\n}\n")]
  inputOf (.graph []) (([] : DirId) :: ["b"] :: libraryDirs.drop 1) (files ++ library) (present (files ++ library))

#guard (unreadProgram moduleInput).map (fun u => (u.site.file, u.form)) == []
#guard (unreadProgram (moduleInput (without (["b"], "b.wf")))).map (·.form) == [.missingRecord]
#guard (readProgram moduleInput).graphs.map (·.1) == [[], Reader.stdDir]
#guard (readProgram moduleInput).records.length == 7

private def bumpPrefix : String :=
  "fn bump(p: &u32) -> old: u32 reads(p), writes(p) {\n  set p^ = 1_u32;\n  return "

/-- A bundle whose `main.wf` is a function with `entry(p)` in its body, the
program of the case `rel5-neg-an-entry-former-in-a-body`'s kind. -/
def entryInBody : SourceProgram :=
  inputOf (.bundle [mainFile]) libraryDirs
    ((mainFile, bumpPrefix ++ "entry(p)^;\n}\n" ++
      "fn main() -> result: unit pure {\n  return unit;\n}\n") :: library)

-- the specification rejects the form [REL-5], and the program stays unaccepted
#guard rejectedProgram entryInBody ==
  [("REL-5", ⟨mainFile, bumpPrefix.utf8ByteSize, (bumpPrefix ++ "entry(p)").utf8ByteSize⟩)]
#guard (unreadProgram entryInBody).map (·.form) == [.entryPlace]
#guard (rejectedProgram moduleInput).isEmpty

/-- The record reader can find an entry former inside an atomic statement. -/
def atomicPrefix : String :=
  "fn f(cell: &Shared<u32>, p: &u32) -> result: unit reads(cell), reads(p) waits {\n  atomic a = &cell^ {\n    set a^ = "

def atomicInput (rhs : String) : SourceProgram :=
  inputOf (.bundle [mainFile]) libraryDirs
    ((mainFile, atomicPrefix ++ rhs ++ ";\n  }\n  return unit;\n}\nfn main() -> result: unit pure {\n  return unit;\n}\n") :: library)

#guard (unreadProgram (atomicInput "p^")).map (·.form) == []
#guard (rejectedProgram (atomicInput "p^")).isEmpty
#guard (rejectedProgram (atomicInput "entry(p)^")) ==
  [("REL-5", ⟨mainFile, atomicPrefix.utf8ByteSize, (atomicPrefix ++ "entry(p)").utf8ByteSize⟩)]

private def atomicInvariantPrefix : String :=
  "fn f(cell: &Shared<u32>, p: &u32) -> result: unit reads(cell), writes(p) waits {\n  atomic a = &cell^ {\n    invariant held: "

private def atomicInvariantInput (lhs : String) : SourceProgram :=
  inputOf (.bundle [mainFile]) libraryDirs
    ((mainFile, atomicInvariantPrefix ++ lhs ++ " == p^;\n    set a^ = p^;\n  }\n  set p^ = 1_u32;\n  return unit;\n}\nfn main() -> result: unit pure {\n  return unit;\n}\n") :: library)

-- An invariant in an atomic body still has only the current version
-- of p's referent [REL-5 condition 2, MSR-3].
#guard (unreadProgram (atomicInvariantInput "p^")).map (·.form) == []
#guard (rejectedProgram (atomicInvariantInput "p^")).isEmpty
#eval show IO Unit from do
  let actual := rejectedProgram (atomicInvariantInput "entry(p)^")
  let start := atomicInvariantPrefix.utf8ByteSize
  let stop := (atomicInvariantPrefix ++ "entry(p)").utf8ByteSize
  unless actual == [("REL-5", ⟨mainFile, start, stop⟩)] do
    throw (IO.userError s!"expected REL-5 over entry(p), got {reprStr actual}")

-- The same holds of every proof form outside a postcondition: a statement's
-- invariant and a loop header's.
private def invariantPrefix (header : Bool) : String :=
  "fn f(p: &u32) -> result: unit writes(p) {\n  " ++ (if header then "loop (\n    " else "") ++ "invariant held: "

private def invariantInput (header : Bool) (lhs : String) : SourceProgram :=
  inputOf (.bundle [mainFile]) libraryDirs
    ((mainFile, invariantPrefix header ++ lhs ++ " == p^" ++ (if header then "\n  ) {\n    break;\n  }" else ";") ++
      "\n  set p^ = 1_u32;\n  return unit;\n}\nfn main() -> result: unit pure {\n  return unit;\n}\n") :: library)

#guard [false, true].all fun header => (unreadProgram (invariantInput header "p^")).isEmpty
#guard [false, true].all fun header => rejectedProgram (invariantInput header "entry(p)^") ==
  [("REL-5", ⟨mainFile, (invariantPrefix header).utf8ByteSize, (invariantPrefix header ++ "entry(p)").utf8ByteSize⟩)]

private def apartPrefix : String :=
  "fn f(p: &u64) -> result: unit writes(p) {\n  for (\n    i in 0_u64..2_u64,\n    apart(a, b) {\n      use ("

private def apartInput (lhs : String) : SourceProgram :=
  inputOf (.bundle [mainFile]) libraryDirs
    ((mainFile, apartPrefix ++ lhs ++ " <= 0_u64);\n    }\n  ) {\n    set p^ = 1_u64;\n  }\n  return unit;\n}\nfn main() -> result: unit pure {\n  return unit;\n}\n") :: library)

#guard (rejectedProgram (apartInput "p^")).isEmpty
#guard rejectedProgram (apartInput "entry(p)^") ==
  [("REL-5", ⟨mainFile, apartPrefix.utf8ByteSize, (apartPrefix ++ "entry(p)").utf8ByteSize⟩)]

/-- A file at the place of the bundle's interface is no record of it
[MOD-2]. -/
def besideInterface : Program :=
  readProgram (inputOf (.bundle [mainFile]) libraryDirs
    (callerText "std::a::g" :: (([], "module.wfm"), "struct T {\n  a: u8;\n}\n") :: library))

#guard (besideInterface.view ([], "module.wfm")).items.isEmpty
#guard (besideInterface.view mainFile).decls.map (·.name) == ["main"]

/-! ## Verdicts on read records -/

def headText : String :=
  "alias ExitStatus = std::process::ExitStatus; alias exit_status = std::process::exit_status; "

def mainText : String := " fn main() -> status: ExitStatus pure { return exit_status(code: 0_u8); }"

def programOf (src : String) : Program := bundleProgram file (recordOf (headText ++ src ++ mainText))

/-- The rule and the condition a read program is refused by. -/
def refusal (src : String) : Option (String × Option String) :=
  match runProbe (programOf src) with
  | .reject r => some (r.rule, r.payload.head?)
  | _ => none

def accepted (src : String) : Bool := match runProbe (programOf src) with
  | .accept => true
  | _ => false

/-- A function that introduces an interface of `header` with `args`. -/
def introduces (args : String) (header : String := "T") : String :=
  s!"interface G<{header}> \{ } struct U \{ a: u8; } fn use_it<interface G<{args}>>() -> result: unit pure \{ return unit; }"

-- an introduction writes fresh names alone [FN-3]
#guard accepted (introduces "A")
#guard accepted (introduces "A, n" "T, const n: u8")
#guard refusal (introduces "Box<u8>") == some ("FN-3", some "condition 3")
#guard refusal (introduces "pkg::U") == some ("FN-3", some "condition 3")
#guard refusal (introduces "fn main") == some ("FN-3", some "condition 3")
#guard refusal (introduces "u8") == some ("FN-3", some "condition 3")
-- as many names as the header takes do not make up for another argument
#guard refusal (introduces "A, Box<u8>") == some ("FN-3", some "condition 3")

/-- A body that passes a truth operation's result to a parameter of a type. -/
def passesTruth (ty : String) : String :=
  s!"fn takes(x: {ty}) -> r: unit pure \{ return unit; } fn both_of(a: Bool, b: Bool) -> r: unit pure " ++
  "{ let t = band(a, b); let u = takes(x: t); return u; }"

-- a truth operation of a body is an operation, whose result has its row's type
#guard accepted (passesTruth "Bool")
#guard refusal (passesTruth "u8") == some ("TYPE-5", some "condition 4")

-- GRAM-12, TYPE-5 and TYPE-7 use the live bound in both kinds of match.
private def integerMatch (bound mode operand : String) : String :=
  "fn pick<N: " ++ bound ++ ">(x: " ++ mode ++ "N) -> result: u8 " ++
  (if mode == "" then "pure" else "reads(x)") ++
  " { let y = match " ++ operand ++
  " { 0_N => { give 0_u8; } else => { give 1_u8; } } return y; }"

#guard accepted (integerMatch "Int" "" "x")
#guard accepted (integerMatch "Int" "&" "x^")
#guard refusal (integerMatch "Int" "&" "x") == some ("TYPE-7", some "condition 1")
#guard refusal (integerMatch "copy" "" "x") == some ("TYPE-5", some "condition 4")

/-- The rule a program is refused by, with the text at the rejection. -/
private def refusedAt (src : String) : Option (String × String) :=
  match runProbe (programOf src) with
  | .reject r => some (r.rule, String.ofList (((headText ++ src).toList.drop r.site.start).take (r.site.stop - r.site.start)))
  | _ => none

private def guarded (ty guard value : String) : String :=
  s!"fn f(c: Shared<{ty}>) -> result: unit pure waits \{ atomic v = &c when {guard} \{ set v^ = {value}; } return unit; }"

private def branching (ty condition : String) : String :=
  s!"fn f(x: {ty}) -> result: u8 pure \{ if {condition} \{ return 1_u8; } return 0_u8; }"

-- A guard has the condition judgment of a branch [SHARE-2]: an owned `Bool`
-- [OP-5], and TYPE-7 alone for a `Bool` read without its referent step.
-- A borrow is refused from its `&`.
#guard accepted (guarded "Bool" "v^" "False()")
#guard refusedAt (guarded "Bool" "v" "False()") == some ("TYPE-7", "v")
#guard refusedAt (guarded "Bool" "&v^" "False()") == some ("OP-5", "&v^")
#guard refusedAt (guarded "u64" "v^" "1_u64") == some ("OP-5", "v^")
#guard refusedAt (guarded "u64" "v" "1_u64") == some ("OP-5", "v")
#guard accepted (branching "Bool" "x")
#guard refusedAt (branching "u64" "x") == some ("OP-5", "x")

/-- A binding that applies an interface whose parameter has a bound. -/
private def applies (bound argument : String) : String :=
  s!"nodrop struct Token \{ id: u64; } struct Wrapper \{ ticket: Token; } struct Plain \{ id: u64; } " ++
  s!"interface Inspect<T: {bound}> \{ } binding Chosen : Inspect<{argument}> \{ }"

-- The application a binding implements meets its interface's bounds [FN-2].
#guard accepted (applies "drop" "Plain")
#guard refusedAt (applies "drop" "Token") == some ("FN-2", "Inspect<Token>")
#guard refusedAt (applies "drop" "Wrapper") == some ("FN-2", "Inspect<Wrapper>")
#guard accepted (applies "copy" "u8")
#guard refusedAt (applies "Int" "Plain") == some ("FN-2", "Inspect<Plain>")

/-! ## PRE-1's functions

`Prelude.readFunction` reads the bodyless declarations of the PRE-1 fence for
the supplied boundary. `readItem` gives the same names and headers, and the
written place of each type parameter besides. -/

-- a field is no binder where a result has its name
#guard ((Prelude.derivedFunctions.getD []).find? (·.name == "key_set_bytes")).any fun x =>
  x.header.clauses.any fun
    | .ensures ts => ts.getLast? == some (.lit "bytes")
    | _ => false

/-- The name and header `readItem` gives a fence's declaration, without the
places of its type parameters. -/
def fenceHeader (item : Tree) : Option (String × Sig) :=
  match (ReadRecords.readItem mainFile item).1 with
  | .decl d => some (d.name, { d.header with generics := d.header.generics.map ({ · with site := none }) })
  | _ => none

def fenceItems : List Tree := ((Prelude.parseFence Prelude.functionLines).map Tree.kids).getD []

#guard fenceItems.length == 47
#guard fenceItems.all fun i => (Prelude.readFunction i).isSome &&
  fenceHeader i == (Prelude.readFunction i).map fun x => (x.name, x.header)

/-! ## What the comparison with a transcription finds -/

def text : String := "struct S { a: Slots<u8, 4>; } fn f(x: p::T) -> r: u64 pure { return 1_u64; }"

/-- Whether section C of `runs` would refuse `written` for the text. -/
def refused (written : RecordView) : Bool := !(Records.differences written (recordOf text)).isEmpty

def onDecls (g : DeclView → DeclView) : RecordView := (recordOf text).mapDecls g

#guard !refused (recordOf text)
#guard (Records.textFaults (bytesOf text) (recordOf text)).isEmpty
-- a field's type, a site, a use and a span of a type argument, each changed
#guard refused (onDecls fun d => { d with fields := d.fields.map ({ · with ty := tyP "u16" }) })
#guard refused (onDecls fun d => { d with site := { d.site with stop := d.site.stop - 1 } })
#guard refused { recordOf text with uses := [] }
#guard refused (onDecls fun d => { d with argumentSites := d.argumentSites.map fun (k, x) =>
  (k, { x with argument := { x.argument with start := x.argument.start + 1 } }) })
-- the spans of type arguments may be left out
#guard !refused (onDecls fun d => { d with argumentSites := [] })
-- a table's span that covers other text
#guard !(Records.textFaults (bytesOf (" " ++ text)) (recordOf text)).isEmpty

/-! ## The names of instances [FN-2, FN-6] -/

def namedText : String :=
  "fn keep<T>(value: T) -> result: T pure { return move value; } " ++
  "fn through<T>(value: T) -> result: T pure { let kept = keep::<T>(value: move value); return move kept; } " ++
  "fn both() -> result: unit pure { let a = keep::<u8>(value: 1_u8); let b = keep::<u64>(value: 1_u64); " ++
  "let c = keep::<u8>(value: 2_u8); let d = through::<u8>(value: 3_u8); let e = main(); return unit; }"

def named : Program := (programOf namedText).typed fixtureParams l3Fixture

def bothRef : DeclRef := .decl rootMod "both"
def both : Inst := ⟨bothRef, [], []⟩

def reached : List Inst := (closure fixtureParams 100 named bothRef).map (·.1)

/-- The instance each call of an instance's body selects, by the call's
written place. -/
def selected (i : Inst) : List (Option Inst) :=
  let calls := match definitionOf named i.fn with
    | some (_, _, d) => d.writtenCalls.map fun (x : Nat × CallW) => x.2.site
    | none => []
  calls.map (calledInstance fixtureParams named i)

def keepOf (t : String) : Inst := ⟨.decl rootMod "keep", [prim t], []⟩
def throughOf (t : String) : Inst := ⟨.decl rootMod "through", [prim t], []⟩
def mainInst : Inst := ⟨.decl rootMod "main", [], []⟩

#guard selected both == [some (keepOf "u8"), some (keepOf "u64"), some (keepOf "u8"), some (throughOf "u8"), some mainInst]
-- a generic caller's call names the instance its own actuals give
#guard selected (throughOf "u8") == [some (keepOf "u8")]
-- each instance reached has a name of its own, and the entry alone is `main`
#guard [both, keepOf "u8", keepOf "u64", throughOf "u8", mainInst].all reached.contains
#guard (reached.map (unitName both)).eraseDups.length == reached.length
#guard reached.filter (unitName both · == "main") == [both]
#guard unitName mainInst mainInst == "main" && unitName both mainInst != "main"
-- the functions two modules give one name
#guard instanceName ⟨.decl ⟨[], ["a"]⟩ "helper", [], []⟩ != instanceName ⟨.decl ⟨[], ["b"]⟩ "helper", [], []⟩
#guard instanceName ⟨.decl ⟨["a"], []⟩ "helper", [], []⟩ != instanceName ⟨.decl ⟨[], ["a"]⟩ "helper", [], []⟩
#guard instanceName ⟨.prel "place_back", [prim "u8"], []⟩ != instanceName ⟨.prel "place_back", [prim "u64"], []⟩
#guard instanceName ⟨bothRef, [], [keepOf "u8"]⟩ != instanceName ⟨bothRef, [], [keepOf "u64"]⟩

end Kernel.Modules.Fixtures.Forms
