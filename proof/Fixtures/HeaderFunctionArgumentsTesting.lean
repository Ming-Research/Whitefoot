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

/-- `struct S<fn apply() -> r: unit pure>`, `struct A<const n: u64>`,
`interface I`, `binding B: I { run = h; }` and `binding C: I { run = k; }`. -/
private def base : List DeclView :=
  [record "S" (fnP "apply") 100, record "A" (constP "n") 110, group "I" (at' 120 129),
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
-- `fn C::run` is `k`, another type's argument.
#guard constant (fn (member "B")) (fn (member "C")) [] != []
-- A function of the member's name changes no report of an unknown group.
#guard constant (fn (member "B")) (fn (member "N")) besideRun == constant (fn (member "B")) (fn (member "N")) []
#guard constant (fn (member "N")) (fn (member "N")) besideRun == constant (fn (member "N")) (fn (member "N")) []

end Kernel.Modules.Fixtures.HeaderFunctionArgumentsTesting
