import Fixtures.ReadPrograms

/-!
# What later rules find in records read from source

Each expected value comes from `spec/kernel-spec.md` or from a
conformance case, never from the reader. `ReadForms` shows
each form of the grammar alone; these programs put forms beside each other
and judge the result by the rules that read it.
-/

namespace Kernel.Modules.Fixtures.ReadRecordsTesting

open Kernel.Modules
open Kernel.Modules.Fixtures.Forms
open Kernel.ReadRecords (readProgram unreadProgram readItem unitName calledInstance)

/-! ## A generic literal's suffix names a type parameter [FORM-5, MOD-15]

MOD-15 compares two contracts after "renaming generic and contract-local
binders consistently", and in `0_T` the suffix is the type parameter T
[FORM-5]. The first two pairs are the records of the cases
`mod7-pos-generic-literal-suffix-renamed`, a run case, and
`mod7-neg-generic-literal-suffix-differs`, which it rejects by MOD-15. -/

def dataFile : FileId := (["data"], "f.wf")

/-- What MOD-15 reports of module `data` with an interface and one
implementation record. -/
def correspondence (iface definition : String) : Option (List String) :=
  let files : List (FileId × String) :=
    [(graphFile, "pkg::data: [];\n\nentry main = pkg::data::main;\n"), (dataIface, iface), (dataFile, definition)]
  let p := readProgram (inputOf (.graph []) [[], ["data"]] files)
  if (p.view dataIface).decls.length == 1 && (p.view dataFile).decls.length == 1 then
    some ((mod15 fixtureParams p dataMod).map (·.rule)) else none

def declared (generics param clause : String) : String :=
  s!"public fn positive<{generics}>(x: {param}) -> r: unit pure contract \{\n  {clause}\n} doc \"Carries a contract.\";\n"

def defined (generics param clause : String) : String :=
  s!"fn positive<{generics}>(x: {param}) -> r: unit pure contract \{\n  {clause}\n} \{\n  return unit;\n}\n"

/-- What MOD-15 reports of two contracts over a parameter of the first type
parameter, whatever the layout of their text. -/
def unnamed (generics clause generics' clause' : String) : Option (List String) :=
  let first (g : String) : String := (g.take 1).toString
  let one (f : FileId) (head g c tail : String) : FileId × RecordView :=
    (f, L3.SourceRecord.assemble ((itemsOf s!"{head} positive<{g}>(x: {first g}) -> r: unit pure contract \{ {c} } {tail}").map (readItem f)))
  let p := moduleProgram [[], ["data"]] [graphFile, dataIface, dataFile]
    { rows := [row ["data"] []], entries := [entryOf "main" ["data", "main"] false] }
    [one dataIface "public fn" generics clause "doc \"Carries a contract.\";", one dataFile "fn" generics' clause' "{ return unit; }"]
  if (p.view dataIface).decls.length == 1 && (p.view dataFile).decls.length == 1 then
    some ((mod15 fixtureParams p dataMod).map (·.rule)) else none

-- the case mod7-pos-generic-literal-suffix-renamed
#guard correspondence (declared "T: Int" "T" "requires x > 0_T;") (defined "U: Int" "U" "requires x > 0_U;") == some []
-- the case mod7-neg-generic-literal-suffix-differs
#guard correspondence
    "public fn below<T: Int, U: Int>(x: u64) -> r: unit pure contract {\n  define low = 0_T;\n  requires low <= low;\n} doc \"Carries a contract.\";\n"
    "fn below<T: Int, U: Int>(x: u64) -> r: unit pure contract {\n  define low = 0_U;\n  requires low <= low;\n} {\n  return unit;\n}\n"
  == some ["MOD-15"]
-- one spelling, two parameters: the definition exchanges the two names
#guard correspondence (declared "T: Int, U: Int" "T" "requires x > 0_T;") (defined "U: Int, T: Int" "U" "requires x > 0_T;")
  == some ["MOD-15"]
-- a generic literal is one atom, so its definition is erased [MOD-15]
#guard correspondence (declared "T: Int" "T" "define low = 0_T; requires x > low;") (defined "U: Int" "U" "requires x > 0_U;")
  == some []
#guard correspondence (declared "T: Int" "T" "define low = 0_T; requires x > low;") (defined "U: Int" "U" "requires x > 1_U;")
  == some ["MOD-15"]
-- a suffix is renamed in a range clause, a truth operation, a definition that is no atom and a function parameter's contract
#guard [("T: Int", "requires forall all(i in 0_T .. x): bnot(i == 1_T);", "U: Int", "requires forall all(j in 0_U .. x): bnot(j == 1_U);"),
    ("T: Int", "define low = 0_T; define next = low + 1_T; requires x > next;", "U: Int", "define up = 0_U + 1_U; requires x > up;"),
    ("T: Int, fn h(y: T) -> s: T pure contract { requires y > 0_T; }", "requires h(x) == g::<fn h>(x);",
      "U: Int, fn k(y: U) -> s: U pure contract { requires y > 0_U; }", "requires k(x) == g::<fn k>(x);")].all
  fun (a, c, b, d) => unnamed a c b d == some []
#guard unnamed "T: Int, U: Int, fn h(y: T) -> s: T pure contract { requires y > 0_T; }" "requires x == x;"
    "T: Int, U: Int, fn h(y: T) -> s: T pure contract { requires y > 0_U; }" "requires x == x;" == some ["MOD-15"]
-- a primitive suffix is no name: another type's literal is another token
#guard unnamed "T: Int" "requires g(x) == 0_u8;" "U: Int" "requires g(x) == 0_u8;" == some []
#guard unnamed "T: Int" "requires g(x) == 0_u8;" "U: Int" "requires g(x) == 0_u16;" == some ["MOD-15"]
-- the same names, and a renaming with no such literal
#guard correspondence (declared "T: Int" "T" "requires x > 0_T;") (defined "T: Int" "T" "requires x > 0_T;") == some []
#guard correspondence (declared "T: Int" "T" "requires x > 0_T;") (defined "T: Int" "T" "requires x > 1_T;") == some ["MOD-15"]
#guard correspondence (declared "T: Int" "T" "requires x == x;") (defined "U: Int" "U" "requires x == x;") == some []
-- a range clause's variables are renamed and its name is not [MOD-15]
def ranged (name i : String) : String := s!"requires forall {name}({i} in 0_u64 .. x): {i} < x;"
#guard correspondence (declared "T" "u64" (ranged "all" "i")) (defined "T" "u64" (ranged "all" "j")) == some []
#guard correspondence (declared "T" "u64" (ranged "all" "i")) (defined "T" "u64" (ranged "each" "i")) == some ["MOD-15"]

/-! ## A function argument names a function wherever it is written [FN-3]

"A function argument [admits] an ordinary function or a function parameter
[TYPE-6]", so a path to a type's name with no member after it is looked up
among the functions, in a contract and in an invariant as in a type. -/

/-- The domains a text's record looks the path `p::D` up in. -/
def domainsOf (src : String) : List Domain :=
  (usesOf src).filterMap fun (d, q, _) => if q == pathOf (.ident "p") ["D"] then some d else none

/-- The single names a function's contract writes that it does not declare,
each with its domain. -/
def headerNames (src : String) : List (Domain × String) :=
  (recordOf src).decls.flatMap fun d => d.clientNames.filterMap fun (u, _) => match u.kind with
    | .path dom q => q.single?.map (dom, ·)
    | _ => none

#guard domainsOf "struct S { a: A<fn p::D>; }" == [.callable]
#guard domainsOf "fn f() -> r: unit pure { let x = g::<fn p::D>(); }" == [.callable]
#guard domainsOf "fn f(a: u8) -> r: unit pure contract { requires g::<fn p::D>(a) == a; } { }" == [.callable]
#guard domainsOf "fn f(a: u8) -> r: unit pure { invariant i: g::<fn p::D>(a) < a; }" == [.callable]
#guard domainsOf "struct S { a: u8; invariant i(s): g::<fn p::D>(s) < s; }" == [.callable]
-- one name is looked up as a function there too, and the suffix of a generic literal as a type
#guard headerNames "fn f(a: u8) -> r: unit pure contract { requires g::<fn D>(a) == 0_E; } { }" ==
  [(.callable, "g"), (.callable, "D"), (.typeName, "E")]
-- explicit arguments after it, and an application of its own, change nothing
#guard domainsOf "fn f(a: u8) -> r: unit pure contract { requires g::<fn p::D::<u8>, u8>(a) == a; } { }" == [.callable]
#guard domainsOf "fn f(a: u8) -> r: unit pure contract { requires g::<fn p::D<u8>>(a) == a; } { }" == [.callable]
-- the function argument of an argument, of a member's call and of a group's application
#guard domainsOf ("fn f(a: u8) -> r: unit pure contract { requires G<fn p::D>::m::<fn p::D, fn g::<fn p::D>>(a) == a; } { }") ==
  [.callable, .callable, .callable]
-- the group before a member is one, and so is a construction's type
#guard domainsOf "fn f(a: u8) -> r: unit pure contract { requires g::<fn p::D::m>(a) == a; } { }" == [.typeName]
#guard domainsOf "fn f(a: u8) -> r: unit pure contract { requires p::D(b: a) == a; } { }" == [.typeName]

/-! ## Which names of a clause are binders [REL-3, FN-3, TYPE-6]

A clause may use its own signature's parameters, results and definitions, its
declaration's generic parameters and its range variables, each in its own
scope. -/

/-- The binders and the paths of a clause, in written order. -/
def sorted : Clause → List (Bool × String)
  | .requires e | .ensures e | .define _ e => e.filterMap fun
    | .binder b => some (true, b)
    | .path q => some (false, q.text)
    | .lit _ => none

/-- Every clause of an item: its function parameters' and members', then its
own. -/
def clausesOf (src : String) : List (List (Bool × String)) :=
  (itemsOf src).flatMap fun n => match (readItem file n).1 with
    | .decl d => ((d.header.generics.filterMap (·.fnSig)).flatMap (·.clauses) ++ d.members.flatMap (·.sig.clauses) ++
        d.header.clauses).map sorted
    | _ => []

def b (n : String) : Bool × String := (true, n)
def q (n : String) : Bool × String := (false, n)

-- a function parameter's contract sees its own names and the list's, and the function's sees none of its names
#guard clausesOf ("fn f<T, const n: u64, fn g(x: T) -> r: T pure contract { define d = x; requires y == n; ensures r == d; }, " ++
    "fn h(y: u64) -> s: u64 pure contract { requires g(y) == x; }>(a: u64) -> o: u64 pure contract { requires a == x; " ++
    "ensures o == h(r); };") ==
  [[b "x"], [q "y", b "n"], [b "r", b "d"], [b "g", b "y", q "x"], [b "a", q "x"], [b "o", b "h", q "r"]]
-- a group introduction declares its fresh names alone [FN-3]
#guard clausesOf ("fn f<interface G<K, n>>(a: u64) -> o: u64 pure contract { requires g::<K, L, n, m>(a) == n; };") ==
  [[q "g", b "K", q "L", b "n", q "m", b "a", b "n"]]
-- an interface's header reaches its members, and one member's names no other
#guard clausesOf ("interface I<T, const n: u64> { fn m1(a: u64) -> r: u64 pure contract { requires g::<T>(a) == n; }; " ++
    "fn m2(c: u64) -> s: u64 pure contract { requires a == c; }; }") ==
  [[q "g", b "T", b "a", b "n"], [q "a", b "c"]]
-- a range variable is a binder of its own clause alone
#guard clausesOf ("fn f(a: u64) -> o: u64 pure contract { requires forall all(i in 0_u64 .. a): i < a; requires i < a; };") ==
  [[b "all", b "i", b "a", b "i", b "a"], [q "i", b "a"]]

/-! ## Group introductions of a nominal [FN-3] -/

/-- A struct that introduces an interface of one header parameter. -/
def nominal (header args : String) : String :=
  s!"interface G<{header}> \{ } struct U \{ a: u8; } struct S<interface G<{args}>> \{ b: u8; }"

#guard Forms.accepted (nominal "T" "A")
#guard Forms.accepted (nominal "const n: u64" "k")
#guard ["Box<u8>", "pkg::U", "fn main", "7"].all fun a =>
  refusal (nominal "T" a) == some ("FN-3", some "condition 3")
#guard ["k + 1", "7", "u8", "fn G::m"].all fun a =>
  refusal (nominal "const n: u64" a) == some ("FN-3", some "condition 3")

/-! ## The instance a call through a parameter selects [FN-2, FN-6]

At an instance a call of a function parameter is a call of the function the
instance was given. -/

def throughText : String :=
  "fn inc(x: u8) -> r: u8 pure { return x; } fn dec(x: u8) -> r: u8 pure { return x; } " ++
  "fn same<T: copy>(x: T) -> r: T pure { return x; } " ++
  "fn apply<fn h(x: u8) -> r: u8 pure>(x: u8) -> r: u8 pure { let y = h(x: x); return y; } " ++
  "fn top() -> r: unit pure { let a = apply::<fn inc>(x: 1_u8); let b = apply::<fn dec>(x: 1_u8); " ++
  "let c = apply::<fn same::<u8>>(x: 1_u8); return unit; }"

def through : Program := (programOf throughText).typed fixtureParams l3Fixture

def called (i : Inst) : List (Option Inst) :=
  let calls := match definitionOf through i.fn with
    | some (_, _, d) => d.writtenCalls.map fun (x : Nat × CallW) => x.2.site
    | none => []
  calls.map (calledInstance fixtureParams through i)

def plain (n : String) : Inst := ⟨.decl rootMod n, [], []⟩
def applied (i : Inst) : Inst := ⟨.decl rootMod "apply", [], [i]⟩
def sameAt : Inst := ⟨.decl rootMod "same", [prim "u8"], []⟩

#guard called (plain "top") == [some (applied (plain "inc")), some (applied (plain "dec")), some (applied sameAt)]
#guard [plain "inc", plain "dec", sameAt].all fun i => called (applied i) == [some i]
#guard ([plain "inc", plain "dec", sameAt].map fun i => unitName (plain "top") (applied i)).eraseDups.length == 3

/-! ## The unread list reaches a bound package [MOD-11, PROG-2] -/

/-- A program in `app` that binds the package in `geo` when `binds` says so,
whose body uses an entry former outside a postcondition [REL-5]. -/
def packaged (binds : Bool) (present : List (FileId × String) → List (FileId × String) := id) : SourceProgram :=
  let app : DirId := ["app"]
  let geo : DirId := ["geo"]
  let files : List (FileId × String) :=
    [((app, "modules.wfg"), if binds then "package geo = \"../geo\";\n\npkg: [geo];\n" else "pkg: [];\n"),
     ((app, "module.wfm"), "public fn run() -> result: unit pure doc \"Runs.\";\n"),
     ((app, "main.wf"), "fn run() -> result: unit pure {\n  return unit;\n}\n"),
     ((geo, "modules.wfg"), "pkg: [];\n"),
     ((geo, "module.wfm"), "public fn go() -> result: unit pure doc \"Goes.\";\n"),
     ((geo, "go.wf"), "fn go() -> result: unit pure {\n  let t = entry(x)^;\n  return unit;\n}\n")]
  inputOf (.graph app) [[], app, geo] files (present files)

def leftIn (s : SourceProgram) : List (FileId × ReadRecords.Form) := (unreadProgram s).map fun u => (u.site.file, u.form)

#guard (match boundUnit (readProgram (packaged true)) with
  | .ok u => u.recordOrder.length == 4
  | _ => false)
#guard leftIn (packaged true) == [((["geo"], "go.wf"), .entryPlace)]
#guard leftIn (packaged false) == []
#guard leftIn (packaged true (without (["geo"], "go.wf"))) == [((["geo"], "go.wf"), .missingRecord)]
#guard leftIn (packaged false (without (["geo"], "go.wf"))) == []
#guard (leftIn (packaged true (twice (["geo"], "modules.wfg")))).contains ((["geo"], "modules.wfg"), .repeatedRecord)

-- TYPE-6 gives each variant its own field inventory. MOD-5 checks the
-- selected one, even when the other variant has a field of the same name.
private def armAccess (reverse expose : Bool) : Option (List String) := do
  let a := "Known(public code: u8); "
  let b := "Hidden(code: u8); "
  let iface := "public enum Outcome { " ++ (if reverse then b ++ a else a ++ b) ++ " }"
  let arm := if expose then "code: secret" else ".."
  let body := "fn inspect(x: pkg::data::Outcome) -> result: u8 pure { match x { " ++
    "Known(code: answer) => { return answer; } Hidden(" ++ arm ++ ") => { return 0_u8; } } }"
  let files := [(graphFile, "pkg::data: [];\npkg: [pkg::data];\n"), (dataIface, iface),
                (rootIface, ""), (rootMain, body)]
  let p := readProgram (inputOf (.graph []) [[], ["data"]] files)
  let typed := p.typed fixtureParams l3Fixture
  let [d] := (typed.view rootMain).decls | none
  guard (d.stmts.length == 3)
  return (mod5 typed rootMod).map (·.rule)

#guard armAccess false false == some []
#guard armAccess true false == some []
#guard armAccess false true == some ["MOD-5"]
#guard armAccess true true == some ["MOD-5"]

/-- At the end of the branch the next statement is outside the scope of
pair. Check the selection at its own source site [MOD-5]. -/
private def lastInvariant (field : String) : Option (List String) := do
  let iface := "public struct Pair { public left: u8; right: u8; }"
  let body := "fn check(x: pkg::data::Pair, b: Bool) -> result: unit pure { if b { " ++
    "let pair = x; invariant small: pair." ++ field ++ " == 0_u8; } return unit; }"
  let files := [(graphFile, "pkg::data: [];\npkg: [pkg::data];\n"), (dataIface, iface),
                (rootIface, ""), (rootMain, body)]
  let p := (readProgram (inputOf (.graph []) [[], ["data"]] files)).typed fixtureParams l3Fixture
  let [d] := (p.view rootMain).decls | none
  guard ((d.typingIn rootMod).uses.any fun u => u.role == .invariant && sliced body u.site == field)
  return (mod5 p rootMod).map (·.rule)

#guard lastInvariant "left" == some []
#guard lastInvariant "right" == some ["MOD-5"]

private def rowAccess (pub : Bool) (field : String) : Option (List String) := do
  let iface := "public struct Pair { public left: u8; right: u8; } " ++
    (if pub then "public " else "") ++ "fn check(x: &Pair) -> result: unit reads(x." ++ field ++ ") doc \"Reads.\";"
  let files := [(graphFile, "pkg: [];\n"), (rootIface, iface)]
  let p := (readProgram (inputOf (.graph []) [[]] files)).typed fixtureParams l3Fixture
  let [_, d] := (p.view rootIface).decls | none
  guard ((d.typingIn rootMod).uses.any fun u => u.role == .effectRow && sliced iface u.site == field)
  return (mod14 fixtureParams p rootMod).map (·.rule)

#guard rowAccess true "left" == some []
#guard rowAccess true "right" == some ["MOD-14"]
#guard rowAccess false "right" == some []

/-- Each pair changes just the field. Even a positive control must resolve
the selected field in the right role, at its own token. -/
private def annotationPair (role : Role) (source : String → String) : Bool :=
  ["left", "right"].all fun field => Id.run do
    let iface := "public struct Pair { public left: u8; right: u8; }"
    let body := source field
    let files := [(graphFile, "pkg::data: [];\npkg: [pkg::data];\n"), (dataIface, iface),
                  (rootIface, ""), (rootMain, body)]
    let p := (readProgram (inputOf (.graph []) [[], ["data"]] files)).typed fixtureParams l3Fixture
    let [d] := (p.view rootMain).decls | return false
    let [u] := (d.typingIn rootMod).uses.filter (fun u => u.role == role && sliced body u.site == field) | return false
    let faults := (mod5 p rootMod).map fun r => (r.rule, r.site)
    return faults == (if field == "left" then [] else [("MOD-5", u.site)])

#guard annotationPair .contract fun f =>
  "fn check(p: pkg::data::Pair) -> result: unit pure contract { define ok = p." ++ f ++
  " == 0_u8; } { return unit; }"
#guard annotationPair .invariant fun f =>
  "struct Outer { pair: pkg::data::Pair; invariant small(o): o.pair." ++ f ++ " == 0_u8; }"
#guard annotationPair .invariant fun f =>
  "fn check(p: pkg::data::Pair) -> result: unit pure { loop (invariant small: p." ++ f ++
  " == 0_u8) { break; } return unit; }"
#guard annotationPair .certificateStep fun f =>
  "fn check(p: pkg::data::Pair) -> result: unit pure { invariant ok: 0_u8 == 0_u8 { use rule(p." ++
  f ++ "); } return unit; }"
#guard annotationPair .certificateStep fun f =>
  "fn check(p: pkg::data::Pair) -> result: unit pure { for (i in 0_u64 .. 1_u64, apart (i, j) { use rule(p." ++
  f ++ "); }) { } return unit; }"
#guard annotationPair .effectRow fun f =>
  "fn check(p: &pkg::data::Pair) -> result: unit reads(p." ++ f ++ ") { return unit; }"
#guard annotationPair .contract fun f =>
  "fn check(xs: &[pkg::data::Pair]) -> result: unit reads(xs) contract { requires xs^[0_u64]." ++
  f ++ " == 0_u8; } { return unit; }"
#guard annotationPair .contract fun f =>
  "fn check(p: pkg::data::Pair) -> result: pkg::data::Pair pure contract { ensures result." ++
  f ++ " == 0_u8; } { return p; }"
#guard annotationPair .fnFormal fun f =>
  "interface Check { fn check(p: &pkg::data::Pair) -> result: unit reads(p." ++ f ++ "); }"
#guard annotationPair .fnFormal fun f =>
  "fn check<fn test(p: pkg::data::Pair) -> result: unit pure contract { requires p." ++
  f ++ " == 0_u8; }>() -> result: unit pure { return unit; }"

/-- A routed binder selects its payload even when only the public leaf
is read in the postcondition. -/
private def routeAccess (reverse pub : Bool) (v : String) : Option (List (String × String)) := do
  let a := "Known(public item: Pair); "
  let b := "Hidden(item: Pair); "
  let iface := "public struct Pair { public left: u8; } public enum Outcome { " ++
    (if reverse then b ++ a else a ++ b) ++ " } " ++ (if pub then "public " else "") ++
    "fn get() -> result: Outcome pure contract { ensures when " ++ v ++
    "(item: pair): pair.left == 0_u8; } doc \"Returns a pair.\";"
  let files := [(graphFile, "pkg: [];\n"), (rootIface, iface)]
  let p := (readProgram (inputOf (.graph []) [[]] files)).typed fixtureParams l3Fixture
  let [_, _, d] := (p.view rootIface).decls | none
  guard (((d.typingIn rootMod).uses.map fun u => sliced iface u.site) == ["item", "left"])
  return (mod14 fixtureParams p rootMod).map fun r => (r.rule, sliced iface r.site)

#guard [true, false].all fun rev =>
  routeAccess rev true "Known" == some [] &&
  routeAccess rev true "Hidden" == some [("MOD-14", "item")] &&
  routeAccess rev false "Hidden" == some []

private def nullaryArm (edge : Bool) : Option (List String) := do
  let graph := "pkg::data: [];\npkg::api: [pkg::data];\npkg: [pkg::api" ++
    (if edge then ", pkg::data" else "") ++ "];\n"
  let files := [(graphFile, graph), (dataIface, "public enum Shape { Blank(); }"),
    ((["api"], "module.wfm"), "public fn shape() -> result: pkg::data::Shape pure doc \"Makes one.\";"),
    (rootIface, ""), (rootMain, "fn check() -> result: unit pure { let x = pkg::api::shape(); " ++
      "match x { Blank() => { return unit; } } }")]
  let p := (readProgram (inputOf (.graph []) [[], ["data"], ["api"]] files)).typed fixtureParams l3Fixture
  let [d] := (p.view rootMain).decls | none
  guard ((d.typingIn rootMod).uses.any fun u => match u.kind with
    | .destructure _ (some "Blank") [] _ => true
    | _ => false)
  return (mod5 p rootMod).map (·.rule)

#guard nullaryArm false == some ["MOD-5"]
#guard nullaryArm true == some []

end Kernel.Modules.Fixtures.ReadRecordsTesting
