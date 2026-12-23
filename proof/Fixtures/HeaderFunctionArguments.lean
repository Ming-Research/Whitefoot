import Fixtures.Chapter6Testing
import Fixtures.VerdictInputs

/-! # MOD-15 on function arguments of a header's types

A public function's declaration and its definition write the same function
argument inside a parameter's type, or two different ones. MOD-15 compares
them after resolving every alias to its identity and renaming the generic
binders consistently. So a member `B::run` is known by its group and its own
name, whatever other function of the module is called `run`, and a function
parameter is known by its position.

Every program is written in the source format, and the other judgments of
chapters 5 and 6 report nothing on it, so each verdict is MOD-15's. -/

namespace Kernel.Modules.Fixtures.HeaderFunctionArguments

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

private def at' (a b : Nat) : Site := ⟨rootIface, a, b⟩

private def callable : FnSigW := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

/-- `struct S<fn apply() -> r: unit pure> { public x: u8 }`. -/
private def holder : DeclView :=
  { kind := .struct, name := "S", isPublic := true, generic := true, site := at' 0 9,
    header := { generics := [{ name := "apply", kind := "fn", fnSig := some callable }] },
    fields := [{ name := "x", ty := tyP "u8", isPublic := true, site := at' 2 4 }] }

/-- `interface n { fn run() -> r: unit pure; }`. -/
private def group (n : String) (a : Nat) : DeclView :=
  { ifaceView n [{ name := "run", sig := callable, site := at' (a + 2) (a + 6) }] (at' a (a + 9)) with
    isPublic := true }

/-- `binding n: I { run = h; }`. -/
private def bound (n h : String) (a : Nat) : DeclView :=
  { bindingView n "I" [] [{ member := "run", fn := here h, site := at' (a + 2) (a + 5) }] (at' a (a + 9)) with
    isPublic := true }

/-- `fn n() -> r: unit pure`. -/
private def helper (n : String) (a : Nat) : DeclView :=
  { kind := .func, name := n, isPublic := true, doc := true, site := at' a (a + 9),
    header := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } }

/-- A module that declares `f` with the header `declared` and defines it with
`defined`. `extra` are further declarations of the interface record, and
`aliases` the alias header of the implementation record. -/
private def program (declared defined : Sig) (extra : List DeclView) (aliases : List ItemView := []) : Program :=
  let declaration : DeclView :=
    { kind := .func, name := "f", isPublic := true, doc := true, generic := !declared.generics.isEmpty,
      header := declared, site := at' 90 99 }
  let definition : DeclView :=
    { fnDef "f" rootMain 50 70 [retAtom (lit "0" "u8" (mainAt 80 84)) (mainAt 73 85)] defined with
      generic := !defined.generics.isEmpty }
  let decls : List DeclView :=
    [holder, group "I" 10, bound "B" "h" 20, bound "C" "k" 30, helper "h" 40, helper "k" 50] ++ extra ++ [declaration]
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := decls.map ItemView.decl }),
      (rootMain, { items := aliases ++ [.decl definition] })] }

/-- `fn f<gs>(x: S<fn q>) -> result: u8 pure`. -/
private def taking (gs : List Generic) (q : Path) : Sig :=
  { u8Sig with params := [{ name := "x", ty := [.name (here "S") 1, .fnArg q 0] }], generics := gs }

private def run (g : String) : Path := ⟨.here, [g, "run"]⟩
private def parameter (n : String) : Generic := { name := n, kind := "fn", fnSig := some callable }
private def introduction (i : String) : Generic := { name := i, kind := "interface", group := some (here i) }

private def judged (p : Program) : Bool :=
  let t := p.typed fixtureParams l3Fixture
  (p.records.all fun (f, r) => r.decls.all fun d =>
    SourceRecord.paths f r d && SourceRecord.shape d && SourceRecord.kindShape d) &&
  ((tagged (chapter5Judgments fixtureParams) t rootMod).all fun x => x.2.rule == "MOD-15") &&
  (moduleStaged fixtureParams l3Fixture t.untyped rootMod).isEmpty &&
  (type6Inventory fixtureParams l3Fixture t.untyped rootMod).isEmpty

private def corresponds (p : Program) : Bool := (mod15 fixtureParams p rootMod).isEmpty

/-- The definition is refused at its first parameter. -/
private def differs (p : Program) : Bool :=
  (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
    [("MOD-15", mainAt 50 70, ["parameter 1"])]

/-! ## Members of a group -/

private def same : Program := program (taking [] (run "B")) (taking [] (run "B")) [helper "run" 60]
#guard judged same
#guard corresponds same

-- `S<fn B::run>` against `S<fn C::run>`, with no function `run`.
private def members : Program := program (taking [] (run "B")) (taking [] (run "C")) []
#guard judged members
#guard differs members

-- The same two headers beside a function `run`.
private def membersBesideRun : Program :=
  program (taking [] (run "B")) (taking [] (run "C")) [helper "run" 60]
#guard judged membersBesideRun
#guard differs membersBesideRun

-- `S<fn B::run>` against `S<fn run>`.
private def memberAndFunction : Program :=
  program (taking [] (run "B")) (taking [] (here "run")) [helper "run" 60]
#guard judged memberAndFunction
#guard differs memberAndFunction

-- `S<fn B::run>` against `S<fn h>`, where `B` selects `h`. The definition
-- repeats the header as written, and expanding a binding is no step of the
-- comparison.
private def memberAndSelected : Program :=
  program (taking [] (run "B")) (taking [] (here "h")) []
#guard judged memberAndSelected
#guard differs memberAndSelected

-- `S<fn B::run>` against `S<fn E::run>`, where both bindings select `h`.
private def membersSelectingOne : Program :=
  program (taking [] (run "B")) (taking [] (run "E")) [bound "E" "h" 70]
#guard judged membersSelectingOne
#guard differs membersSelectingOne

-- `S<fn B::run>` against `S<fn D::run>`, where the definition's record has
-- `alias D = pkg::B;`.
private def aliasedMember : Program :=
  program (taking [] (run "B")) (taking [] (run "D")) [] [pathAlias "D" true ["B"] rootMain 0 18]
#guard judged aliasedMember
#guard corresponds aliasedMember

-- `f<interface I, interface J>(x: S<fn I::run>)` against
-- `f<interface I, interface J>(x: S<fn J::run>)`, beside a function `run`.
private def forwardedMembers : Program :=
  let gs := [introduction "I", introduction "J"]
  program (taking gs (run "I")) (taking gs (run "J")) [group "J" 70, helper "run" 60]
#guard judged forwardedMembers
#guard differs forwardedMembers

/-! ## Variants

A variant is known by its enum and its own name too, whether a clause writes
it after its enum, after an alias of its enum or as an alias of its own. -/

private def withVariant : Program :=
  program (taking [] (run "B")) (taking [] (run "B"))
    [{ kind := .enum, name := "Sign", isPublic := true, variants := ["Neg", "Pos"], site := at' 70 79 }]
    [pathAlias "Mark" true ["Sign"] rootMain 0 9, pathAlias "Minus" true ["Sign", "Neg"] rootMain 10 19]

private def named (cs : List String) : String := identity fixtureParams withVariant rootMod rootMain ⟨.here, cs⟩

#guard corresponds withVariant
#guard named ["Minus"] == named ["Sign", "Neg"]
#guard named ["Mark", "Neg"] == named ["Sign", "Neg"]
#guard named ["Sign", "Pos"] != named ["Sign", "Neg"]
#guard named ["Minus"] != "Minus"

/-! ## Function parameters -/

-- `f<fn a, fn b>(x: S<fn a>)` against `f<fn b, fn a>(x: S<fn a>)`.
private def swapped : Program :=
  program (taking [parameter "a", parameter "b"] (here "a")) (taking [parameter "b", parameter "a"] (here "a")) []
#guard judged swapped
#guard differs swapped

-- `f<fn a>(x: S<fn a>)` against `f<fn b>(x: S<fn b>)`.
private def renamed : Program :=
  program (taking [parameter "a"] (here "a")) (taking [parameter "b"] (here "b")) []
#guard judged renamed
#guard corresponds renamed

/-! ## Clauses and effect rows

A callable and a value of one spelling do not compete [TYPE-6], so a
function parameter may share the name of a parameter, a const parameter or a
contract definition. A clause names the function parameter where it calls it
or writes it after `fn`, and the value everywhere else. An effect row names
values alone. -/

private def constant64 (n : String) : Generic := { name := n, kind := "const", ty := tyP "u64" }

private def countRef : Param := { name := "n", kind := "&", ty := tyP "u64" }
private def totalRef : Param := { name := "m", kind := "&", ty := tyP "u64" }
private def reading (n : String) : List STok := [.lit "reads", .lit "(", .binder n, .lit ")"]
private def positive (n : String) : Clause := .requires [.binder n, .lit ">", .lit "0"]
private def call (n : String) : List STok := [.binder n, .lit "(", .lit ")"]

/-- `fn f<gs>(n: u64, m: u64) -> result: u8 pure contract { cs }`. -/
private def counted (gs : List Generic) (cs : List Clause) : Sig :=
  { u8Sig with params := [{ name := "n", ty := tyP "u64" }, { name := "m", ty := tyP "u64" }], generics := gs,
               clauses := cs }

private def differsAt (what : String) (p : Program) : Bool :=
  (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) == [("MOD-15", mainAt 50 70, [what])]

-- `f<fn n>(n: u64, m: u64) requires n > 0` against
-- `f<fn m>(n: u64, m: u64) requires m > 0`.
private def clauseValues : Program :=
  program (counted [parameter "n"] [positive "n"]) (counted [parameter "m"] [positive "m"]) []
#guard judged clauseValues
#guard differsAt "contract clause 1" clauseValues

-- `f<fn n, const n: u64>(x: u8) requires n > 0` against
-- `f<fn a, const n: u64>(x: u8) requires n > 0`.
private def clauseConst (a : String) : Sig :=
  { u8Sig with params := [{ name := "x", ty := tyP "u8" }], generics := [parameter a, constant64 "n"],
               clauses := [positive "n"] }
private def clauseConstKept : Program := program (clauseConst "n") (clauseConst "a") []
#guard judged clauseConstKept
#guard corresponds clauseConstKept

-- `f<fn n>(n: &u64, m: &u64) reads(n)` against `f<fn m>(n: &u64, m: &u64) reads(m)`.
private def rowSig (n : String) : Sig :=
  { u8Sig with params := [countRef, totalRef], generics := [parameter n], row := reading n }
private def rowValues : Program := program (rowSig "n") (rowSig "m") []
#guard judged rowValues
#guard differsAt "the effect row" rowValues

/-- `f<fn n, fn c sig>() -> result: u8 pure`. -/
private def withSignature (n : String) (sig : FnSigW) : Sig :=
  { u8Sig with generics := [parameter n, { name := "c", kind := "fn", fnSig := some sig }] }

-- `f<fn n, fn c(n: &u64, m: &u64) -> r: unit reads(n)>` against
-- `f<fn m, fn c(n: &u64, m: &u64) -> r: unit reads(m)>`.
private def nestedRow (n : String) : Sig :=
  withSignature n { callable with params := [countRef, totalRef], row := reading n }
private def nestedRowValues : Program := program (nestedRow "n") (nestedRow "m") []
#guard judged nestedRowValues
#guard differsAt "generic 2" nestedRowValues

-- `f<fn n, fn c(n: u64, m: u64) -> r: unit pure requires n > 0>` against
-- `f<fn m, fn c(n: u64, m: u64) -> r: unit pure requires m > 0>`.
private def nestedClause (n : String) : Sig :=
  withSignature n { callable with params := (counted [] []).params, clauses := [positive n] }
private def nestedClauseValues : Program := program (nestedClause "n") (nestedClause "m") []
#guard judged nestedClauseValues
#guard differsAt "generic 2" nestedClauseValues

-- `f<fn n>(n: u64, m: u64) requires n() > n` against
-- `f<fn a>(n: u64, m: u64) requires a() > n`.
private def calling (gs : List String) (a : String) : Sig :=
  counted (gs.map parameter) [.requires (call a ++ [.lit ">", .binder "n"])]
private def calledRenamed : Program := program (calling ["n"] "n") (calling ["a"] "a") []
#guard judged calledRenamed
#guard corresponds calledRenamed

-- `f<fn a, fn b>(..) requires a() > n` against `f<fn b, fn a>(..) requires a() > n`.
private def calledSwapped : Program := program (calling ["a", "b"] "a") (calling ["b", "a"] "a") []
#guard judged calledSwapped
#guard differsAt "contract clause 1" calledSwapped

-- `f<fn n>(..) requires g::<fn n>(n) > 0`, `n` written after `fn` and as a
-- value, against `f<fn a>(..) requires g::<fn a>(n) > 0`; then the function
-- parameters `a` and `b` swapped.
private def passing (gs : List String) (a : String) : Sig :=
  counted (gs.map parameter)
    [.requires [.path (here "g"), .lit "::", .lit "<", .lit "fn", .binder a, .lit ">", .lit "(", .binder "n", .lit ")",
      .lit ">", .lit "0"]]
private def generic : DeclView :=
  { helper "g" 60 with
    generic := true
    header := { generics := [parameter "w"], params := [{ name := "x", ty := tyP "u64" }],
                results := [{ name := "r", ty := tyP "u64" }], row := [.lit "pure"] } }
private def passedRenamed : Program := program (passing ["n"] "n") (passing ["a"] "a") [generic]
#guard judged passedRenamed
#guard corresponds passedRenamed
private def passedSwapped : Program := program (passing ["a", "b"] "a") (passing ["b", "a"] "a") [generic]
#guard judged passedSwapped
#guard differsAt "contract clause 1" passedSwapped

-- `f<fn v>(..) define v = n + 1; requires v > v();` against
-- `f<fn a>(..) define v = n + 1; requires v > a();`.
private def defining (a : String) : Sig :=
  counted [parameter a] [.define "v" [.binder "n", .lit "+", .lit "1"], .requires ([.binder "v", .lit ">"] ++ call a)]
private def definedBeside : Program := program (defining "v") (defining "a") []
#guard judged definedBeside
#guard corresponds definedBeside

-- `f<fn p>(..) requires forall p(x in 0..n): x >= 0` against the same with
-- `fn q`: the range clause's name before `(` is no call.
private def ranged (p : String) : Sig :=
  counted [parameter p]
    [.requires [.lit "forall", .binder "p", .lit "(", .binder "x", .lit "in", .lit "0", .lit "..", .binder "n",
      .lit ")", .lit ":", .binder "x", .lit ">=", .lit "0"]]
private def rangeName : Program := program (ranged "p") (ranged "q") []
#guard judged rangeName
#guard corresponds rangeName

/-! A range clause's variables and a route's binders are visible in their
clause alone [REL-3], so renaming one in one clause is consistent although
another clause binds the same spelling. -/

-- `requires forall p(x in 0..n): x >= 0; requires forall r(x in 0..m): x >= 0;`
-- against the same with `y` as the second clause's variable.
private def over (name x hi : String) : Clause :=
  .requires [.lit "forall", .binder name, .lit "(", .binder x, .lit "in", .lit "0", .lit "..", .binder hi, .lit ")",
    .lit ":", .binder x, .lit ">=", .lit "0"]
private def rangeVariables : Program :=
  program (counted [] [over "p" "x" "n", over "r" "x" "m"]) (counted [] [over "p" "x" "n", over "r" "y" "m"]) []
#guard judged rangeVariables
#guard corresponds rangeVariables

-- `requires forall p(x in 0..n, y in 0..m): x > y` against `y > x`.
private def ordered (a b : String) : Clause :=
  .requires [.lit "forall", .binder "p", .lit "(", .binder "x", .lit "in", .lit "0", .lit "..", .binder "n", .lit ",",
    .binder "y", .lit "in", .lit "0", .lit "..", .binder "m", .lit ")", .lit ":", .binder a, .lit ">", .binder b]
private def rangeSwapped : Program := program (counted [] [ordered "x" "y"]) (counted [] [ordered "y" "x"]) []
#guard judged rangeSwapped
#guard differsAt "contract clause 1" rangeSwapped

-- `ensures when Some(value: v): v > n; ensures when Some(value: v): v > m;`
-- against the same with `w` as the second route's binder.
private def routed (v than : String) : Clause :=
  .ensures [.lit "when", .path (here "Some"), .lit "(", .lit "value", .lit ":", .binder v, .lit ")", .lit ":",
    .binder v, .lit ">", .binder than]
private def routeBinders : Program :=
  program (counted [] [routed "v" "n", routed "v" "m"]) (counted [] [routed "v" "n", routed "w" "m"]) []
#guard judged routeBinders
#guard corresponds routeBinders

-- `define v = n; define w = v; requires w > 0;` against `requires n > 0;`, and
-- against `requires m > 0;`.
private def chained : List Clause := [.define "v" [.binder "n"], .define "w" [.binder "v"], positive "w"]
private def chainedAtom : Program := program (counted [] chained) (counted [] [positive "n"]) []
#guard judged chainedAtom
#guard corresponds chainedAtom
private def chainedOther : Program := program (counted [] chained) (counted [] [positive "m"]) []
#guard judged chainedOther
#guard differsAt "contract clause 1" chainedOther

/-! ## A qualifier that names no group

FN-3 condition 1: the qualifier of a member is a group use, and its failed
lookup is refused, whatever function of the module has the member's name. -/

private def rules (p : Program) : List String :=
  let t := p.typed fixtureParams l3Fixture
  (moduleStaged fixtureParams l3Fixture t.untyped rootMod).map (·.2.rule)

private def qualified (g : String) (extra : List DeclView) : Program :=
  program (taking [] (run g)) (taking [] (run g)) extra

#guard rules (qualified "B" [helper "run" 60]) == []
-- `S<fn S::run>`, where `S` is a struct.
#guard rules (qualified "S" []) == ["FN-3", "FN-3"]
#guard rules (qualified "S" [helper "run" 60]) == ["FN-3", "FN-3"]
-- `S<fn N::run>`, where nothing is named `N`.
#guard rules (qualified "N" []) == ["FN-3", "FN-3"]
#guard rules (qualified "N" [helper "run" 60]) == ["FN-3", "FN-3"]

/-! ## A member in a constant's initializer

`const item: S<fn B::run> = S::<fn B::run>(x: 1_u8);` is well formed whether
or not the module has a function `run`. -/

private def typeArgument : Site := at' 113 122
private def initializerArgument : Site := at' 127 136

/-- `const item: S<fn t::run> = S::<fn v::run>(x: 1_u8);`. -/
private def constant (t v : String) : DeclView :=
  { constItem "item" [.name (here "S") 1, .fnArg (run t) 0]
      [.construct (here "S") [[.fnArg (run v) 0]] none ["x"], .num 1 "u8"] (at' 100 140) with
    isPublic := true, rawArgSites := [(0, typeArgument), (1, initializerArgument)] }

private def constantReports (t v : String) (extra : List DeclView) : List Rejection :=
  let p := (program (taking [] (run "B")) (taking [] (run "B")) (extra ++ [constant t v])).typed fixtureParams l3Fixture
  (moduleStaged fixtureParams l3Fixture p.untyped rootMod).map (·.2)

/-- The function arguments FN-3 refuses. -/
private def refused (rs : List Rejection) : List Site := (rs.filter (·.rule == "FN-3")).map (·.site)

#guard constantReports "B" "B" [] == []
#guard constantReports "B" "B" [helper "run" 60] == []
-- `const item: S<fn B::run> = S::<fn N::run>(x: 1_u8);`: nothing is named `N`.
#guard refused (constantReports "B" "N" []) == [initializerArgument]
#guard refused (constantReports "B" "N" [helper "run" 60]) == [initializerArgument]
-- The type names `N` too.
#guard refused (constantReports "N" "N" []) == [typeArgument, initializerArgument]
#guard refused (constantReports "N" "N" [helper "run" 60]) == [typeArgument, initializerArgument]

end Kernel.Modules.Fixtures.HeaderFunctionArguments
