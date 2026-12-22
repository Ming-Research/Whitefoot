import Fixtures.Chapter6Testing
import Fixtures.VerdictInputs

/-! # MOD-15 and FN-3 on function arguments: positions, aliases and sites

The expected verdicts come from `spec/next/kernel-spec.md`. MOD-15 compares
two headers "after resolving every alias to its identity and renaming generic
and contract-local binders consistently". FN-3 condition 1 refuses a group use
whose lookup fails, and TYPE-6 lets a callable and a value share a spelling.
`HeaderFunctionArguments` has the plain cases. These programs move the function
argument to other positions, reach its group through a module, and put a
function named `run`, the member's own name, beside each qualified use. -/

namespace Kernel.Modules.Fixtures.HeaderFunctionArgumentsTesting

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

private def at' (a b : Nat) : Site := ⟨rootIface, a, b⟩

private def callable (params : List Param := []) : FnSigW :=
  { params, results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

private def fnP (n : String) (params : List Param := []) : Generic :=
  { name := n, kind := "fn", fnSig := some (callable params) }
private def constP (n : String) : Generic := { name := n, kind := "const", ty := tyP "u64" }

private def record (n : String) (g : Generic) (a : Nat) : DeclView :=
  { kind := .struct, name := n, isPublic := true, generic := true, site := at' a (a + 9), header := { generics := [g] },
    fields := [{ name := "x", ty := tyP "u8", isPublic := true, site := at' (a + 2) (a + 4) }] }

private def group (n : String) (s : Site) (gs : List Generic := []) : DeclView :=
  { ifaceView n [{ name := "run", sig := callable [], site := { s with start := s.start + 1 } }] s gs with
    isPublic := true }

private def bound (n : String) (fn : Path) (s : Site) : DeclView :=
  { bindingView n "I" [] [{ member := "run", fn, site := { s with start := s.start + 1 } }] s with isPublic := true }

private def helper (n : String) (s : Site) (gs : List Generic := []) : DeclView :=
  { kind := .func, name := n, isPublic := true, doc := true, generic := !gs.isEmpty, site := s,
    header := { generics := gs, results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } }

/-- `struct S<fn apply() -> r: unit pure>`, `struct A<const w: u64>`,
`interface I`, `binding B: I { run = h; }` and `binding C: I { run = k; }`. -/
private def base : List DeclView :=
  [record "S" (fnP "apply") 100, record "A" (constP "w") 110, group "I" (at' 120 129),
    bound "B" (here "h") (at' 130 139), bound "C" (here "k") (at' 140 149), helper "h" (at' 150 159),
    helper "k" (at' 160 169)]

private def besideRun : List DeclView := [helper "run" (at' 170 179)]

/-- Module `data` declares its own `I`, `h`, `run` and `binding B`. -/
private def dataRecord : RecordView :=
  let s (a : Nat) : Site := ⟨dataIface, a, a + 9⟩
  { items := [group "I" (s 0), bound "B" (here "h") (s 10), helper "h" (s 20), helper "run" (s 30)].map .decl }

private def groupUses (f : FileId) (qs : List Path) : List Use := qs.map fun q => useAt f (.path .typeName q) 500 509

/-- The root module declares `f` with `declared` and defines it with
`defined`. `ia`, `da` are the two records' aliases, `iu`, `du` the groups they
name through a module. -/
private def program (declared defined : Sig) (extra : List DeclView := []) (ia da : List ItemView := [])
    (iu du : List Path := []) : Program :=
  let declaration : DeclView :=
    { kind := .func, name := "f", isPublic := true, doc := true, generic := !declared.generics.isEmpty,
      header := declared, site := at' 400 409 }
  let definition : DeclView :=
    { fnDef "f" rootMain 50 70 [retAtom (lit "0" "u8" (mainAt 80 84)) (mainAt 73 85)] defined with
      generic := !defined.generics.isEmpty }
  { host := { dirs := [[], ["data"]], files := [graphFile, rootIface, rootMain, dataIface] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row ["data"] [], row [] [pkgP ["data"]]] })], main := .graph [],
    records := [(rootIface, { items := ia ++ (base ++ extra ++ [declaration]).map .decl, uses := groupUses rootIface iu }),
      (rootMain, { items := da ++ [.decl definition], uses := groupUses rootMain du }), (dataIface, dataRecord)] }

/-- `fn f<gs>(x1: ty1, ..) -> result: u8 pure`. -/
private def head (gs : List Generic) (tys : List TyW) : Sig :=
  { u8Sig with generics := gs, params := (indexed tys).map fun (i, t) => { name := s!"x{i}", ty := t } }

/-- `S<fn ..>`. -/
private def s (arg : TyW) : TyW := .name (here "S") 1 :: arg
private def fn (q : Path) : TyW := [.fnArg q 0]
private def member (g : String) : Path := ⟨.here, [g, "run"]⟩

private def staged (p : Program) : List (Stage × Rejection) :=
  moduleStaged fixtureParams l3Fixture (p.typed fixtureParams l3Fixture).untyped rootMod

/-- The source format holds, and nothing but MOD-15 is reported. -/
private def judged (p : Program) : Bool :=
  let t := p.typed fixtureParams l3Fixture
  (p.records.all fun (f, r) => r.decls.all fun d =>
    SourceRecord.paths f r d && SourceRecord.shape d && SourceRecord.kindShape d) &&
  ((tagged (chapter5Judgments fixtureParams) t rootMod).all fun x => x.2.rule == "MOD-15") &&
  (staged p).isEmpty && (type6Inventory fixtureParams l3Fixture t.untyped rootMod).isEmpty

/-- What MOD-15 reports at the definition: nothing, or its first difference. -/
private def difference (p : Program) : List (List String) := (mod15 fixtureParams p rootMod).map (·.payload)

/-! ## Function parameters in other positions -/

-- `f<fn a, fn b>(x: S<fn g::<fn a>>)`: an argument of a function argument.
private def nested (gs : List Generic) (a : String) : Sig :=
  head gs [s [.fnArg (here "g") 1, .fnArg (here a) 0]]
private def generic : List DeclView := [helper "g" (at' 180 189) [fnP "w"]]

private def nestedRenamed : Program := program (nested [fnP "a"] "a") (nested [fnP "b"] "b") generic
#guard judged nestedRenamed
#guard difference nestedRenamed == []

private def nestedSwapped : Program :=
  program (nested [fnP "a", fnP "b"] "a") (nested [fnP "b", fnP "a"] "a") generic
#guard judged nestedSwapped
#guard difference nestedSwapped == [["parameter 1"]]

-- `f<fn a, fn b, fn c(y: S<fn a>) -> r: unit pure>()`: the signature of a
-- later function parameter.
private def later (gs : List String) (a : String) : Sig := head (gs.map fnP ++ [fnP "c" [{ name := "y", ty := s (fn (here a)) }]]) []

private def laterRenamed : Program := program (later ["a"] "a") (later ["d"] "d")
#guard judged laterRenamed
#guard difference laterRenamed == []

private def laterSwapped : Program := program (later ["a", "b"] "a") (later ["b", "a"] "a")
#guard judged laterSwapped
#guard difference laterSwapped == [["generic 3"]]

-- `f<fn a, fn b>() -> result: S<fn a>`. The body returns a `u8`, so only
-- MOD-15 is read.
private def giving (gs : List String) (a : String) : Sig :=
  { head (gs.map fnP) [] with results := [{ name := "result", ty := s (fn (here a)) }] }
#guard difference (program (giving ["a"] "a") (giving ["b"] "b")) == []
#guard difference (program (giving ["a", "b"] "a") (giving ["b", "a"] "a")) == [["result 1"]]

/-! ## A callable and a value of one spelling [TYPE-6] -/

-- `f<fn n, const n: u64>(x: S<fn n>, y: A<n>)` against
-- `f<fn a, const b: u64>(x: S<fn a>, y: A<b>)`.
private def both (a b : String) : Sig :=
  head [fnP a, constP b] [s (fn (here a)), tyN "A" [cTerm (.name b)]]
private def oneSpelling : Program := program (both "n" "n") (both "a" "b")
#guard judged oneSpelling
#guard difference oneSpelling == []

-- `f<fn n>(x: S<fn n>, y: A<n>)` against `f<fn m>(x: S<fn m>, y: A<n>)`,
-- where `n` in `A<n>` is the module's constant.
private def besideConst (a : String) : Sig := head [fnP a] [s (fn (here a)), tyN "A" [cTerm (.name "n")]]
private def moduleConst : List DeclView :=
  [{ constItem "n" (tyP "u64") [.num 4 "u64"] (at' 190 199) with isPublic := true }]
private def constantKept : Program := program (besideConst "n") (besideConst "m") moduleConst
#guard judged constantKept
#guard difference constantKept == []

-- `f<const h: u64>(x: S<fn h>, y: A<h>)` against
-- `f<const m: u64>(x: S<fn h>, y: A<m>)`: `fn h` is the module's function.
private def besideFunction (b : String) : Sig := head [constP b] [s (fn (here "h")), tyN "A" [cTerm (.name b)]]
private def functionKept : Program := program (besideFunction "h") (besideFunction "m")
#guard judged functionKept
#guard difference functionKept == []

/-! ## Groups reached through an alias or a module -/

private def taking (q : Path) : Sig := head [] [s (fn q)]
private def viaPkg : Path := pkgP ["data", "B", "run"]
private def viaAlias : Path := ⟨.ident "d", ["B", "run"]⟩
private def dataAlias : ItemView := pathAlias "d" false ["data"] rootMain 0 9

-- `fn pkg::data::B::run` against `fn D::run` with `alias D = pkg::data::B;`.
private def importedGroup : Program :=
  program (taking viaPkg) (taking (member "D")) besideRun [] [pathAlias "D" true ["data", "B"] rootMain 0 9]
    [pkgP ["data", "B"]]
#guard judged importedGroup
#guard difference importedGroup == []

-- The same against `fn d::B::run` with `alias d = pkg::data;`.
private def importedModule : Program :=
  program (taking viaPkg) (taking viaAlias) besideRun [] [dataAlias] [pkgP ["data", "B"]] [⟨.ident "d", ["B"]⟩]
#guard judged importedModule
#guard difference importedModule == []

-- `fn B::run` of this module against `fn pkg::data::B::run`.
private def twoModules : Program :=
  program (taking (member "B")) (taking viaPkg) besideRun [] [] [] [pkgP ["data", "B"]]
#guard judged twoModules
#guard difference twoModules == [["parameter 1"]]

-- `f<interface I>(x: S<fn I::run>)` against `f<interface J>(x: S<fn J::run>)`
-- with `alias J = pkg::I;`.
private def introducing (i : String) : Sig :=
  head [{ name := i, kind := "interface", group := some (here i) }] [s (fn (member i))]
private def aliasedInterface : Program :=
  program (introducing "I") (introducing "J") besideRun [] [pathAlias "J" true ["I"] rootMain 0 9]
#guard judged aliasedInterface
#guard difference aliasedInterface == []

-- `f<interface Key<K>, interface Key<L>>(x: S<fn Key<K>::run>)`: one
-- interface introduced twice, told apart by the application's binders.
private def applied (ks : List String) (k : String) : Sig :=
  head (ks.map fun b => { name := "Key", kind := "interface", group := some (here "Key"), binders := [b] })
    [s [.fnArg (member "Key") 0 1, .name (here k) 0]]
private def key : List DeclView := besideRun ++ [group "Key" (at' 180 189) [{ name := "T" }]]

private def appliedRenamed : Program := program (applied ["K", "L"] "K") (applied ["M", "N"] "M") key
#guard judged appliedRenamed
#guard difference appliedRenamed == []

private def appliedSwapped : Program := program (applied ["K", "L"] "K") (applied ["L", "K"] "K") key
#guard judged appliedSwapped
#guard difference appliedSwapped == [["parameter 1"]]

/-! ## FN-3 on a binding's entry

`binding E: I { run = N::run; }`: nothing is named `N`, whatever function has
the member's name. -/

private def entry (q : Path) (extra : List DeclView) : List Rejection :=
  (staged (program (head [] []) (head [] []) (extra ++ [bound "E" q (at' 200 209)]))).map (·.2)

#guard entry (member "B") [] == []
#guard entry (member "B") besideRun == []
#guard (entry (member "N") []).any (·.rule == "FN-3")
#guard entry (member "N") besideRun == entry (member "N") []

/-! ## Function arguments of a constant's initializer -/

/-- `const item: S<t> = S::<v>(x: 1_u8);`. -/
private def constant (t v : TyW) (extra : List DeclView) (ia : List ItemView := []) (iu : List Path := []) :
    List Rejection :=
  let item : DeclView :=
    { constItem "item" (s t) [.construct (here "S") [v] none ["x"], .num 1 "u8"] (at' 210 250) with isPublic := true }
  (staged (program (head [] []) (head [] []) (extra ++ [item]) ia [] iu)).map (·.2)

private def through (q : Path) : TyW := [.fnArg (here "g") 1, .fnArg q 0]

#guard constant (fn (here "h")) (fn (here "h")) [] == []
-- Through an alias of the group, and through its module.
#guard constant (fn (member "D")) (fn (member "D")) [] [pathAlias "D" true ["B"] rootIface 0 9] == []
#guard constant (fn viaPkg) (fn viaPkg) [] [] [pkgP ["data", "B"]] == []
-- `S<fn g::<fn B::run>>`: the member is an argument of a function argument.
#guard constant (through (member "B")) (through (member "B")) generic == []
#guard constant (through (member "B")) (through (member "B")) (generic ++ besideRun) == []
#guard (constant (through (member "B")) (through (member "N")) (generic ++ besideRun)).any (·.rule == "FN-3")
-- FN-3 expands a binding's member to the function it selects before an
-- instance is formed, so `fn B::run` and `fn h` give one type.
#guard constant (fn (member "B")) (fn (here "h")) [] == []
-- `B` selects `h` and `C` selects `k`, so `S<fn B::run>` and `S<fn C::run>` are
-- two types, whatever function has the member's name.
#guard constant (fn (member "B")) (fn (member "C")) [] != []
#guard constant (fn (member "B")) (fn (member "C")) besideRun == constant (fn (member "B")) (fn (member "C")) []
-- A function of the member's name changes no report of an unknown group.
#guard constant (fn (member "B")) (fn (member "N")) besideRun == constant (fn (member "B")) (fn (member "N")) []
#guard constant (fn (member "N")) (fn (member "N")) besideRun == constant (fn (member "N")) (fn (member "N")) []

/-! ## Callables, values and range names in a contract

A callable and a value of one spelling do not compete [TYPE-6], so each keeps
its own binder wherever the contract writes it: in a postcondition, in a
definition, in a type argument, beside a range clause, or in the contract of
a later function parameter. MOD-15 is judged before the types of a clause, so
the called functions return `unit` as the others of this file do. -/

/-- `fn f<gs>(n: u64, m: u64) -> result: u8 pure contract { cs }`. -/
private def contracted (gs : List Generic) (cs : List Clause) : Sig :=
  { u8Sig with generics := gs, clauses := cs,
               params := [{ name := "n", ty := tyP "u64" }, { name := "m", ty := tyP "u64" }] }
private def callOf (a : String) : List STok := [.binder a, .lit "(", .lit ")"]
private def over (a : List STok) (b : String) : List STok := a ++ [.lit ">", .binder b]

-- `f<fn n>(..) ensures n() > n` against `f<fn a>(..) ensures a() > n`.
private def ensured (a v : String) : Sig := contracted [fnP a] [.ensures (over (callOf a) v)]
private def ensuredRenamed : Program := program (ensured "n" "n") (ensured "a" "n")
#guard judged ensuredRenamed
#guard difference ensuredRenamed == []
-- `f<fn n>(..) ensures n() > n` against `f<fn m>(..) ensures m() > m`: the
-- calls correspond and the values do not.
private def ensuredValues : Program := program (ensured "n" "n") (ensured "m" "m")
#guard judged ensuredValues
#guard difference ensuredValues == [["contract clause 1"]]

-- `f<fn n, fn m>(..) requires n > m` against `f<fn m, fn n>(..) requires n > m`:
-- the clause names no function parameter.
private def valuesOnly (gs : List String) : Sig := contracted (gs.map fnP) [.requires (over [.binder "n"] "m")]
private def functionsSwapped : Program := program (valuesOnly ["n", "m"]) (valuesOnly ["m", "n"])
#guard judged functionsSwapped
#guard difference functionsSwapped == []

-- `define v = n() + n; requires v > m;` beside `fn n`, against the same with
-- `a()` beside `fn a`, and with `m() + m` beside `fn m`.
private def compound (a v : String) : Sig :=
  contracted [fnP a] [.define "v" (callOf a ++ [.lit "+", .binder v]), .requires (over [.binder "v"] "m")]
private def compoundRenamed : Program := program (compound "n" "n") (compound "a" "n")
#guard judged compoundRenamed
#guard difference compoundRenamed == []
private def compoundValues : Program := program (compound "n" "n") (compound "m" "m")
#guard judged compoundValues
#guard difference compoundValues == [["contract clause 1"]]

-- `define v = n; requires v() > v;` beside `fn v`, against `requires a() > n;`
-- beside `fn a`: only the value `v` is the definition.
private def erasedBeside : Program :=
  program (contracted [fnP "v"] [.define "v" [.binder "n"], .requires (over (callOf "v") "v")])
    (contracted [fnP "a"] [.requires (over (callOf "a") "n")])
#guard judged erasedBeside
#guard difference erasedBeside == []

-- `f<fn i, const i: u64>(..) requires g::<fn i, i>(n) > m` against
-- `f<fn a, const b: u64>(..) requires g::<fn a, b>(n) > m`, and against
-- `f<fn i, const i: u64, const j: u64>` that passes `j` for `i`.
private def picking : List DeclView := [helper "g" (at' 180 189) [fnP "w", constP "c"]]
private def argued (gs : List Generic) (a b : String) : Sig :=
  contracted gs [.requires (over [.path (here "g"), .lit "::", .lit "<", .lit "fn", .binder a, .lit ",", .binder b,
    .lit ">", .lit "(", .binder "n", .lit ")"] "m")]
private def arguedRenamed : Program :=
  program (argued [fnP "i", constP "i"] "i" "i") (argued [fnP "a", constP "b"] "a" "b") picking
#guard judged arguedRenamed
#guard difference arguedRenamed == []
private def arguedOther : Program :=
  program (argued [fnP "i", constP "i", constP "j"] "i" "i") (argued [fnP "i", constP "i", constP "j"] "i" "j") picking
#guard judged arguedOther
#guard difference arguedOther == [["contract clause 1"]]

-- `f<fn a, fn b, fn c(n: u64) -> r: unit pure requires n() > n>`, where `n` is
-- the called parameter: renamed, then with the two parameters swapped.
private def laterCalls (gs : List String) (a : String) : Sig :=
  let c : FnSigW := { callable [{ name := "n", ty := tyP "u64" }] with clauses := [.requires (over (callOf a) "n")] }
  head (gs.map fnP ++ [{ name := "c", kind := "fn", fnSig := some c }]) []
private def laterCallsRenamed : Program := program (laterCalls ["n"] "n") (laterCalls ["a"] "a")
#guard judged laterCallsRenamed
#guard difference laterCallsRenamed == []
private def laterCallsSwapped : Program := program (laterCalls ["n", "a"] "n") (laterCalls ["a", "n"] "n")
#guard judged laterCallsSwapped
#guard difference laterCallsSwapped == [["generic 3"]]

-- `requires B::run() > n` against a member of an alias of `B`, and against
-- the member of `C`, beside a function `run`. The group is the path, and the
-- member's name is no use of a lexical name.
private def memberCall (g : String) : Sig :=
  contracted [] [.requires (over [.path (here g), .lit "::", .lit "run", .lit "(", .lit ")"] "n")]
private def memberCallAliased : Program :=
  program (memberCall "B") (memberCall "D") besideRun [] [pathAlias "D" true ["B"] rootMain 0 9]
#guard judged memberCallAliased
#guard difference memberCallAliased == []
private def memberCallOther : Program := program (memberCall "B") (memberCall "C") besideRun
#guard judged memberCallOther
#guard difference memberCallOther == [["contract clause 1"]]

/-- `requires forall p(x in 0..hi): x >= 0;`. -/
private def range (hi : List STok) : Clause :=
  .requires ([.lit "forall", .binder "p", .lit "(", .binder "x", .lit "in", .lit "0", .lit ".."] ++ hi ++
    [.lit ")", .lit ":", .binder "x", .lit ">=", .lit "0"])

-- `forall p(x in 0..p())` beside `fn p` against `forall p(x in 0..q())`
-- beside `fn q`: the first `p` is the clause's name and the second a call.
private def rangeCalls (a : String) : Sig := contracted [fnP a] [range (callOf a)]
private def rangeCallsRenamed : Program := program (rangeCalls "p") (rangeCalls "q")
#guard judged rangeCallsRenamed
#guard difference rangeCallsRenamed == []

/-! A range clause's name is an invariant name, a domain apart from the
lexical names [TYPE-6, REL-3], so it is no use of a const parameter or of a
contract definition of its spelling. In each pair both headers name the
clause `p`, and only the const parameter or the definition is renamed. -/

-- `f<const p: u64>(..) requires forall p(x in 0..n): x >= 0` against the same
-- with `const q`.
private def rangeConst (c : String) : Sig := contracted [constP c] [range [.binder "n"]]
private def rangeBesideConst : Program := program (rangeConst "p") (rangeConst "q")
#guard judged rangeBesideConst
#guard difference rangeBesideConst == []

-- `define p = n + 1; requires forall p(x in 0..p): x >= 0;` against the same
-- with the definition named `v`.
private def rangeCompound (d : String) : Sig :=
  contracted [] [.define d [.binder "n", .lit "+", .lit "1"], range [.binder d]]
private def rangeBesideCompound : Program := program (rangeCompound "p") (rangeCompound "v")
#guard judged rangeBesideCompound
#guard difference rangeBesideCompound == []

-- `define p = n; requires forall p(x in 0..p): x >= 0;` against
-- `requires forall p(x in 0..n): x >= 0;`.
private def rangeBesideAtom : Program :=
  program (contracted [] [.define "p" [.binder "n"], range [.binder "p"]]) (contracted [] [range [.binder "n"]])
#guard judged rangeBesideAtom
#guard difference rangeBesideAtom == []

/-! ## The binders of one clause beside the contract's definitions

A range variable is visible in its clause alone, and a definition in the later
definitions and clauses of its contract [REL-3]. -/

/-- `requires forall name(x in 0..hi): x >= 0;`. -/
private def bounded (name x hi : String) : Clause :=
  .requires [.lit "forall", .binder name, .lit "(", .binder x, .lit "in", .lit "0", .lit "..", .binder hi, .lit ")",
    .lit ":", .binder x, .lit ">=", .lit "0"]
private def plusOne (d v : String) : Clause := .define d [.binder v, .lit "+", .lit "1"]
private def pair (a b : List Clause) : Program := program (contracted [] a) (contracted [] b)

-- `forall x(x in 0..n): x >= 0` against `forall x(y in 0..n): y >= 0`: the
-- clause's name is not its variable.
private def nameAndVariable : Program := pair [bounded "x" "x" "n"] [bounded "x" "y" "n"]
#guard judged nameAndVariable
#guard difference nameAndVariable == []

-- Two definitions and a range that ends at one of them: the definitions
-- renamed, then the range ending at the other.
private def ending (d e hi x : String) : List Clause := [plusOne d "n", plusOne e "m", bounded "p" "z" d, bounded "r" x hi]
private def endingRenamed : Program := pair (ending "d" "e" "e" "z") (ending "u" "v" "v" "y")
#guard judged endingRenamed
#guard difference endingRenamed == []
private def endingOther : Program := pair (ending "d" "e" "e" "z") (ending "d" "e" "d" "z")
#guard judged endingOther
#guard difference endingOther == [["contract clause 4"]]

-- `define d = n + 1; define e = m + 1; define w = d; requires w > n;` against
-- the same without `w`, and against `define w = e`.
private def sharing (w : String) : List Clause :=
  [plusOne "d" "n", plusOne "e" "m", .define "w" [.binder w], .requires (over [.binder "w"] "n")]
private def compoundShared : Program :=
  pair (sharing "d") [plusOne "d" "n", plusOne "e" "m", .requires (over [.binder "d"] "n")]
#guard judged compoundShared
#guard difference compoundShared == []
private def compoundSharedOther : Program := pair (sharing "d") (sharing "e")
#guard judged compoundSharedOther
#guard difference compoundSharedOther == [["contract clause 3"]]

-- `f<fn c(n: u64) -> r: unit pure requires forall p(x in 0..n): x >= 0; requires
-- forall r(x in 0..n): x >= 0>`: the second variable renamed in a function
-- parameter's own contract.
private def innerRanges (x : String) : Sig :=
  let c : FnSigW := { callable [{ name := "n", ty := tyP "u64" }] with
    clauses := [bounded "p" "x" "n", bounded "q" x "n"] }
  head [{ name := "c", kind := "fn", fnSig := some c }] []
private def innerRangesRenamed : Program := program (innerRanges "x") (innerRanges "y")
#guard judged innerRangesRenamed
#guard difference innerRangesRenamed == []

end Kernel.Modules.Fixtures.HeaderFunctionArgumentsTesting
