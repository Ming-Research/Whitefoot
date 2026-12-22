import Fixtures.Chapter6Testing

/-!
# Independent tests of function arguments in nominal types

The references are the rules of `spec/next/kernel-spec.md`. Most programs
come in pairs: one that the rules accept, and one that differs from it in a
function argument alone. `Fixtures/NominalFunctions.lean` holds the direct
cases; these reach the comparison through other forms.
-/

namespace Kernel.Modules.Fixtures.NominalFunctionsTesting

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-! ## Parts of the programs -/

/-- `fn name<gs>(params) -> result: u8 pure { return 1_u8; }`, at `a`. -/
private def u8Fn (name : String) (a : Nat) (gs : List Generic := []) (params : List Param := []) : ItemView :=
  .decl (fnView name { u8Sig with generics := gs, params }
    [retAtom (lit "1" "u8" (cat (a + 3) (a + 6))) (cat (a + 2) (a + 7))] (cat a (a + 1)))

/-- `fn name<gs>(params) -> result: u8 pure { return c; }`, at `a`. -/
private def calls (name : String) (a : Nat) (gs : List Generic) (params : List Param) (c : CallW) : ItemView :=
  .decl (fnView name { u8Sig with generics := gs, params } [stmt (.ret [.call c]) (cat (a + 2) (a + 9))] (cat a (a + 1)))

private def fnW (name : String) (args : List TyW := []) : TyW := .fnArg (here name) args.length :: args.flatten

/-- `fn A::run` and its like: a member of the group `g`. -/
private def memberW (g m : String) : TyW := [.fnArg ⟨.here, [g, m]⟩ 0]

private def tT : Generic := { name := "T" }
private def nC : Generic := { name := "n", kind := "const", ty := tyP "u64" }

private def struct1 (name : String) (gs : List Generic) (fields : List (String × TyW)) (a : Nat) : ItemView :=
  .decl { kind := .struct, name, site := cat a (a + 1), header := { generics := gs },
          fields := (indexed fields).map fun (i, (n, t)) =>
            { name := n, ty := t, site := cat (a + 2 + 3 * i) (a + 4 + 3 * i) } }

private def tag : ItemView := struct1 "Tag" [u8Formal "work"] [("value", tyP "u8")] 60
private def tagW (f : TyW) : TyW := tyN "Tag" [f]

/-- `fn name<gs>(t: &ty) -> result: u8`. -/
private def refParam (ty : TyW) (name : String := "t") : Param := { name, kind := "&", ty }
private def takes (ty : TyW) (gs : List Generic := []) : ItemView := u8Fn "take" 70 gs [refParam ty]

private def one1 (a : Nat) : AtomW := lit "1" "u8" (cat a (a + 3))

/-- `let x = head<bare>(field: value);`, at `a`. -/
private def build (x head field : String) (bare : List TyW) (value : AtomW) (a : Nat) : StmtW :=
  letCall x { callW (here head) (cat (a + 1) (a + 8)) [(field, value)] with bare } (cat a (a + 9))

/-- `let x = take::<targs>(t: &p);`, at `a`. -/
private def callTake (p : String) (a : Nat) (targs : List TyW := []) (scope : List Nat := []) : StmtW :=
  letCall "seen" (callW (here "take") (cat (a + 1) (a + 8)) [("t", .borrow (place p (cat (a + 2) (a + 4))))] targs)
    (cat a (a + 9)) scope

private def base : List ItemView :=
  [u8Fn "one" 10, u8Fn "two" 20, calls "via" 40 [u8Formal "work"] [] (callW (here "work") (cat 43 48)),
   u8Fn "same" 50 [tT], u8Fn "gen" 150 [nC], tag]

private def program (decls : List ItemView) (body : List StmtW) : Program :=
  constructed (base ++ decls ++ [mainWith body])

private def refusedBy (rule cond : String) (p : Program) : Bool :=
  match runProbe p with
  | .reject r => r.rule == rule && r.payload.head? == some cond
  | _ => false

private def mismatch : Program → Bool := refusedBy "TYPE-5" "condition 4"

/-- `take(t: &want)` receives a `head<got>`, whose field `value` is a `u8`. -/
private def passes (decls : List ItemView) (head : String) (want got : List TyW) (gs : List Generic := [])
    (targs : List TyW := []) : Program :=
  program (decls ++ [takes (tyN head want) gs]) [build "t" head "value" got (one1 803) 800, callTake "t" 830 targs]

/-! ## The list is ordered, and each kind counts [FN-2, FN-3] -/

private def pair : ItemView := struct1 "Duo" [u8Formal "a", u8Formal "b"] [("value", tyP "u8")] 100

#guard Chapter6Testing.accepted (passes [pair] "Duo" [fnW "one", fnW "two"] [fnW "one", fnW "two"])
#guard mismatch (passes [pair] "Duo" [fnW "one", fnW "two"] [fnW "two", fnW "one"])
#guard mismatch (passes [pair] "Duo" [fnW "one", fnW "two"] [fnW "one", fnW "one"])

/-- `struct Mixed<fn a, T, const n: u64, fn b> { value: T; }`. -/
private def mixed : ItemView :=
  struct1 "Mixed" [u8Formal "a", tT, nC, u8Formal "b"] [("value", tyN "T")] 100
private def mixedArgs (a : String) (n : Nat) (b : String) : List TyW := [fnW a, tyP "u8", cTerm (.num n), fnW b]

#guard Chapter6Testing.accepted (passes [mixed] "Mixed" (mixedArgs "one" 3 "two") (mixedArgs "one" 3 "two"))
#guard mismatch (passes [mixed] "Mixed" (mixedArgs "one" 3 "two") (mixedArgs "one" 3 "one"))
#guard mismatch (passes [mixed] "Mixed" (mixedArgs "one" 3 "two") (mixedArgs "two" 3 "two"))
#guard mismatch (passes [mixed] "Mixed" (mixedArgs "one" 3 "two") (mixedArgs "one" 4 "two"))

/-! ## A function's own arguments [FN-2, FN-3, CONST-1] -/

-- Its type argument is part of it.
#guard Chapter6Testing.accepted (passes [] "Tag" [fnW "same" [tyP "u8"]] [fnW "same" [tyP "u8"]])
#guard mismatch (passes [] "Tag" [fnW "same" [tyP "u8"]] [fnW "same" [tyP "u16"]])
#guard mismatch (passes [] "Tag" [fnW "same" [tagW (fnW "one")]] [fnW "same" [tagW (fnW "two")]])

-- Its const argument is a value, not a spelling: `1 + 2` and a const of value
-- 3 are 3.
#guard Chapter6Testing.accepted (passes [] "Tag" [fnW "gen" [cTerm (.num 3)]] [fnW "gen" [cOp (.num 1) "+" (.num 2)]])
#guard Chapter6Testing.accepted (passes [constU64 "three" [.num 3 "u64"] 170] "Tag"
  [fnW "gen" [cTerm (.num 3)]] [fnW "gen" [cTerm (.name "three")]])
#guard mismatch (passes [] "Tag" [fnW "gen" [cTerm (.num 3)]] [fnW "gen" [cTerm (.num 4)]])

-- A parameter inside it takes the call's argument: `take<const n>(t: &Tag<fn
-- gen::<n + 1>>)` at 2, `take<T>(t: &Tag<fn same::<T>>)` at u8 and
-- `take<fn w>(t: &Tag<fn via::<fn w>>)` at `one`.
private def grownConst (got : Nat) : Program :=
  passes [] "Tag" [fnW "gen" [cOp (.name "n") "+" (.num 1)]] [fnW "gen" [cTerm (.num got)]] [nC] [cTerm (.num 2)]
#guard Chapter6Testing.accepted (grownConst 3)
#guard mismatch (grownConst 2)
private def typed (got : String) : Program :=
  passes [] "Tag" [fnW "same" [tyN "T"]] [fnW "same" [tyP got]] [tT] [tyP "u8"]
#guard Chapter6Testing.accepted (typed "u8")
#guard mismatch (typed "u16")
private def inVia (got : String) : Program :=
  passes [] "Tag" [fnW "via" [fnW "w"]] [fnW "via" [fnW got]] [u8Formal "w"] [fnW "one"]
#guard Chapter6Testing.accepted (inVia "one")
#guard mismatch (inVia "two")

/-! ## Groups leave no trace in the type [FN-3] -/

private def groups : List ItemView :=
  let row (n f : String) (a : Nat) : ItemView :=
    .decl (bindingView n "I" [] [{ member := "run", fn := here f, site := cat (a + 2) (a + 8) }] (cat a (a + 1)))
  [.decl (ifaceView "I" [{ name := "run", sig := u8FnSig, site := cat 92 98 }] (cat 90 91)),
   row "A" "one" 100, row "B" "two" 110, struct1 "Keyed" [iGroup] [("value", tyP "u8")] 120]

-- `fn A::run` is the function its entry selects.
#guard Chapter6Testing.accepted (passes groups "Tag" [memberW "A" "run"] [fnW "one"])
#guard mismatch (passes groups "Tag" [memberW "B" "run"] [fnW "one"])
-- A group and a raw function that expand to one list give one type.
#guard Chapter6Testing.accepted (passes groups "Keyed" [tyN "A"] [fnW "one"])
#guard mismatch (passes groups "Keyed" [tyN "A"] [fnW "two"])
-- `take<interface I>(t: &Tag<fn I::run>)` and `(t: &Keyed<I>)`, called at A.
#guard Chapter6Testing.accepted (passes groups "Tag" [memberW "I" "run"] [fnW "one"] [iGroup] [tyN "A"])
#guard mismatch (passes groups "Tag" [memberW "I" "run"] [fnW "two"] [iGroup] [tyN "A"])
#guard Chapter6Testing.accepted (passes groups "Keyed" [tyN "I"] [tyN "A"] [iGroup] [tyN "A"])
#guard mismatch (passes groups "Keyed" [tyN "I"] [tyN "B"] [iGroup] [tyN "A"])
-- The group's function follows another function parameter in the list.
#guard Chapter6Testing.accepted (passes groups "Tag" [memberW "I" "run"] [fnW "one"] [u8Formal "w", iGroup] [fnW "two", tyN "A"])
#guard mismatch (passes groups "Tag" [memberW "I" "run"] [fnW "two"] [u8Formal "w", iGroup] [fnW "two", tyN "A"])

/-! ## Where a type is derived [TYPE-5, OWN-13, ERR-3, SET-1] -/

private def exit0 (a : Nat) : StmtW := exitWith "0" (cat a (a + 9))

/-- `enum E<fn w> { V(tag: Tag<fn w>); }`; `main` matches an `E<fn got>` and
passes the payload to `take(t: &Tag<fn one>)`. -/
private def payload (got : String) : Program :=
  program
    [.decl { kind := .enum, name := "E", variants := ["V"], site := cat 100 101, header := { generics := [u8Formal "w"] },
             fields := [{ name := "tag", ty := tagW (fnW "w"), variant := some "V", site := cat 102 104 }] },
     takes (tagW (fnW "one"))]
    [build "i" "Tag" "value" [fnW got] (one1 803) 800,
     letCall "e" { callW (here "E") (cat 811 818) [("tag", rd "i" (cat 813 815))] (member := some "V") with
       bare := [fnW got] } (cat 810 819),
     stmt (.matchS (.atom (rd "e" (cat 821 822)))
       [{ head := .variant "V" [("tag", "x")] false, inner := 0, site := cat 823 828 }]) (cat 820 829),
     callTake "x" 830 [] [0]]
#guard Chapter6Testing.accepted (payload "one")
#guard mismatch (payload "two")

/-- `let Outer(tag: x) = o;` of an `Outer<fn got>`. -/
private def unpacked (got : String) : Program :=
  program [struct1 "Outer" [u8Formal "w"] [("tag", tagW (fnW "w"))] 100, takes (tagW (fnW "one"))]
    [build "i" "Tag" "value" [fnW got] (one1 803) 800, build "o" "Outer" "tag" [fnW got] (rd "i" (cat 813 815)) 810,
     stmt (.letDestr (here "Outer") [] [("tag", "x")] false (place "o" (cat 823 824)) true) (cat 820 829),
     callTake "x" 830]
#guard Chapter6Testing.accepted (unpacked "one")
#guard mismatch (unpacked "two")

/-- `fn give() -> r: res`, whose body builds a `Tag<fn got>`. -/
private def give (got : String) (res : TyW) (ret : List ExprW) : ItemView :=
  .decl (fnView "give" { results := [{ name := "r", ty := res }], row := [.lit "pure"] }
    [build "x" "Tag" "value" [fnW got] (one1 183) 180, stmt (.ret ret) (cat 190 199)] (cat 178 179))

private def returned (got : String) : Program :=
  program [give got (tagW (fnW got)) [.atom (rd "x" (cat 192 193))], takes (tagW (fnW "one"))]
    [letCall "t" (callW (here "give") (cat 801 808)) (cat 800 809), callTake "t" 830]
#guard Chapter6Testing.accepted (returned "one")
#guard mismatch (returned "two")

/-- `set t = u;`, `t` a `Tag<fn one>` and `u` a `Tag<fn got>`. -/
private def assigned (got : String) : Program :=
  program [] [build "t" "Tag" "value" [fnW "one"] (one1 803) 800, build "u" "Tag" "value" [fnW got] (one1 813) 810,
    stmt (.assign (place "t" (cat 822 823)) (.atom (rd "u" (cat 825 826))) true) (cat 820 829)]
#guard Chapter6Testing.accepted (assigned "one")
#guard mismatch (assigned "two")

/-- `const c: Tag<fn got> = Tag<fn got>(value: 1_u8);`, passed as `&c`. -/
private def fromConst (got : String) : Program :=
  program [takes (tagW (fnW "one")),
    .decl { kind := .constDecl, name := "c", constTy := tagW (fnW got),
            cvalue := [.construct (here "Tag") [fnW got] none ["value"], .num 1 "u8"], site := cat 200 220 }]
    [callTake "c" 830]
#guard Chapter6Testing.accepted (fromConst "one")
#guard mismatch (fromConst "two")

/-- `fn mid(t: &form<Tag<fn got>>)` passes its reference to `take`, whose
parameter names a run of `Tag<fn one>` [TYPE-8]. -/
private def runs (paged : Bool) (got : String) : Program :=
  let run := fun t : TyW => if paged then tyN "Run" [t] else .run :: t
  program [takes (run (tagW (fnW "one"))),
    calls "mid" 100 [] [refParam (run (tagW (fnW got)))]
      (callW (here "take") (cat 103 108) [("t", rd "t" (cat 105 106))])] []
#guard Chapter6Testing.accepted (runs false "one")
#guard mismatch (runs false "two")
#guard Chapter6Testing.accepted (runs true "one")
#guard mismatch (runs true "two")

/-! ## Signatures of functions [FN-4, FN-5] -/

private def callback (ty : TyW) : FnSigW := { u8FnSig with params := [refParam ty] }
private def callbackFormal (ty : TyW) : Generic := { name := "cb", kind := "fn", fnSig := some (callback ty) }

/-- `apply<fn w, fn cb(t: &Tag<fn w>) -> u8>()` at `one` and a function whose
parameter is `&Tag<fn got>`. -/
private def actual (got : String) : Program :=
  program [u8Fn "apply" 100 [u8Formal "w", callbackFormal (tagW (fnW "w"))], takes (tagW (fnW got))]
    [callStmt "apply" [fnW "one", fnW "take"] 800]
#guard Chapter6Testing.accepted (actual "one")
#guard refusedBy "FN-4" "condition 1" (actual "two")

/-- `binding B : H<Tag<fn one>> { go = take; }` of `interface H<T> { fn go(t:
&T) -> result: u8 pure; }`. -/
private def entered (got : String) : Program :=
  program [.decl (ifaceView "H" [{ name := "go", sig := callback (tyN "T"), site := cat 92 98 }] (cat 90 91) [tT]),
    .decl (bindingView "B" "H" [tagW (fnW "one")] [{ member := "go", fn := here "take", site := cat 102 108 }] (cat 100 101)),
    takes (tagW (fnW got))] []
#guard Chapter6Testing.accepted (entered "one")
#guard refusedBy "FN-4" "condition 1" (entered "two")

/-- `use<fn a, fn b, fn cb(t: &Tag<fn a>) -> u8>(t: &Tag<fn got>)` returns
`cb(t: t)`: two parameters are two functions at the symbolic instance. -/
private def symbolic (got : String) : Program :=
  program [calls "use" 100 [u8Formal "a", u8Formal "b", callbackFormal (tagW (fnW "a"))] [refParam (tagW (fnW got))]
    (callW (here "cb") (cat 103 108) [("t", rd "t" (cat 105 106))])] []
#guard Chapter6Testing.accepted (symbolic "a")
#guard mismatch (symbolic "b")

/-- `use<interface H<K>>(t: &Tag<fn got>)` returns `H::go(t: t)`, whose member
takes `&Tag<fn one>`. -/
private def memberCalled (got : String) : Program :=
  program [.decl (ifaceView "I" [{ name := "go", sig := callback (tagW (fnW "one")), site := cat 92 98 }] (cat 90 91)),
    calls "use" 100 [iGroup] [refParam (tagW (fnW got))]
      (callW (here "I") (cat 103 108) [("t", rd "t" (cat 105 106))] (member := some "go"))] []
#guard Chapter6Testing.accepted (memberCalled "one")
#guard mismatch (memberCalled "two")

/-- `outer<fn a, fn b, fn cb(t: &Tag<fn a>) -> u8>()` calls `apply::<fn sent,
fn cb>()`: a forwarded parameter fills the signature as a function does. -/
private def forwarded (sent : String) : Program :=
  program [u8Fn "apply" 100 [u8Formal "w", callbackFormal (tagW (fnW "w"))],
    unitGeneric "outer" [u8Formal "a", u8Formal "b", callbackFormal (tagW (fnW "a"))] 300
      [callStmt "apply" [fnW sent, fnW "cb"] 302]] []
#guard Chapter6Testing.accepted (forwarded "a")
#guard refusedBy "FN-4" "condition 1" (forwarded "b")

/-- `apply<interface I, fn cb(t: &Tag<fn I::run>) -> u8>()` at `A`, whose
entry is `one`, and `take(t: &Tag<fn got>)`. -/
private def grouped (got : String) : Program :=
  program (groups ++ [u8Fn "apply" 200 [iGroup, callbackFormal (tagW (memberW "I" "run"))], takes (tagW (fnW got))])
    [callStmt "apply" [tyN "A", fnW "take"] 800]
#guard Chapter6Testing.accepted (grouped "one")
#guard refusedBy "FN-4" "condition 1" (grouped "two")

/-- `x: &Tag<fn apply::<fn one, fn take>>`, whose function argument has an
application of its own. -/
private def innerActual (got : String) : Program :=
  program [u8Fn "apply" 100 [u8Formal "w", callbackFormal (tagW (fnW "w"))], takes (tagW (fnW got)),
    u8Fn "holds" 200 [] [refParam (tagW (fnW "apply" [fnW "one", fnW "take"])) "x"]] []
#guard Chapter6Testing.accepted (innerActual "one")
#guard refusedBy "FN-4" "condition 1" (innerActual "two")

/-- `let t = propagate give();` in a function of the same failure type, `give`
giving `Result<Tag<fn got>, u8>`; `t` goes to `take(t: &Tag<fn one>)`. -/
private def propagated (got : String) : Program :=
  let ok := fun (args : List TyW) (v : AtomW) (a : Nat) =>
    { callW (here "Result") (cat a (a + 7)) [("value", v)] (member := some "Ok") with bare := args }
  let res := [tagW (fnW got), tyP "u8"]
  program [give got (tyN "Result" res) [.call (ok res (rd "x" (cat 193 194)) 191)], takes (tagW (fnW "one")),
    .decl (fnView "mid" { results := [{ name := "r", ty := tyN "Result" [tyP "u8", tyP "u8"] }], row := [.lit "pure"] }
      [stmt (.letProp "t" (.call (callW (here "give") (cat 212 218)))) (cat 211 219), callTake "t" 220,
       stmt (.ret [.call (ok [tyP "u8", tyP "u8"] (one1 233) 231)]) (cat 230 239)] (cat 208 209))] []
#guard Chapter6Testing.accepted (propagated "one")
#guard mismatch (propagated "two")

/-! ## A function is its declaration, not its name [TYPE-6, MOD-4] -/

/-- Module `data` publishes `one`; the root module declares its own `one` and
the alias `uno` of `data`'s. `take(t: &Tag<fn want>)` receives a
`Tag<fn got>`. -/
private def modules (want got : Path) : Program :=
  let w := fun q : Path => tagW [.fnArg q 0]
  let fn := fun name a hdr body => fnDef name rootMain a (a + 1) body hdr
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [.decl { kind := .func, name := "one", isPublic := true, doc := true, header := u8Sig,
                                     site := ⟨dataIface, 0, 18⟩ }] }),
     (dataSign, { items := [.decl (fnDef "one" dataSign 0 10 [retAtom (lit "2" "u8" (signAt 12 16)) (signAt 11 17)])] }),
     (rootMain, { items := [exitAlias rootMain 0 4, exitFnAlias rootMain 5 9, pathAlias "uno" false ["data", "one"] rootMain 10 14,
        .decl (fn "one" 20 u8Sig [retAtom (lit "1" "u8" (mainAt 23 26)) (mainAt 22 27)]),
        .decl { kind := .struct, name := "Tag", site := mainAt 30 31, header := { generics := [u8Formal "work"] },
                fields := [{ name := "value", ty := tyP "u8", site := mainAt 32 36 }] },
        .decl (fn "take" 40 { u8Sig with params := [refParam (w want)] } [retAtom (lit "1" "u8" (mainAt 43 46)) (mainAt 42 47)]),
        .decl (mainDef rootMain 50 51
          [letCall "t" { callW (here "Tag") (mainAt 61 68) [("value", lit "1" "u8" (mainAt 63 66))] with bare := [[.fnArg got 0]] }
             (mainAt 60 69),
           letCall "seen" (callW (here "take") (mainAt 71 78) [("t", .borrow (place "t" (mainAt 73 75)))]) (mainAt 70 79),
           exitWith "0" (mainAt 80 90)])] }),
     (rootIface, rootInterface rootIface)]

#guard Chapter6Testing.accepted (modules (here "one") (here "one"))
#guard Chapter6Testing.accepted (modules (pkgP ["data", "one"]) (here "uno"))
#guard mismatch (modules (here "one") (pkgP ["data", "one"]))
#guard mismatch (modules (here "uno") (here "one"))

/-! ## Instances and keys [FN-2, MOD-17] -/

/-- The keys of `pass<T>` in `main`'s closure, where `main` runs `body`. -/
private def passes_ (decls : List ItemView) (body : List StmtW) : List Inst :=
  let p := (program (unitGeneric "pass" [tT] 300 :: decls) body).typed fixtureParams l3Fixture
  ((closure fixtureParams probeFuel p (.decl bundleModule "main")).map Prod.fst).filter (·.fn == .decl bundleModule "pass")

/-- `fn outer<g>() { pass::<Tag<f>>(); }`, called at `at_`, beside a direct
call of `pass::<Tag<direct>>`. -/
private def twice (g : Generic) (f : TyW) (at_ direct : TyW) : Nat :=
  (passes_ [unitGeneric "outer" [g] 330 [callStmt "pass" [tagW f] 332]]
    [callStmt "outer" [at_] 800, callStmt "pass" [tagW direct] 820]).length

-- One list is one instance, whether a caller's argument or the call writes it.
#guard twice (u8Formal "w") (fnW "w") (fnW "one") (fnW "one") == 1
#guard twice (u8Formal "w") (fnW "w") (fnW "one") (fnW "two") == 2
#guard twice (u8Formal "w") (fnW "via" [fnW "w"]) (fnW "one") (fnW "via" [fnW "one"]) == 1
#guard twice (u8Formal "w") (fnW "w") (fnW "via" [fnW "one"]) (fnW "via" [fnW "one"]) == 1
#guard twice (u8Formal "w") (fnW "w") (fnW "gen" [cTerm (.num 3)]) (fnW "gen" [cTerm (.num 3)]) == 1
#guard twice tT (fnW "same" [tyN "T"]) (tyP "u8") (fnW "same" [tyP "u8"]) == 1
#guard twice tT (fnW "same" [tyN "T"]) (tyP "u8") (fnW "same" [tyP "u16"]) == 2
#guard twice nC (fnW "gen" [cTerm (.name "n")]) (cTerm (.num 3)) (fnW "gen" [cTerm (.num 3)]) == 1
#guard twice nC (fnW "gen" [cTerm (.name "n")]) (cTerm (.num 3)) (fnW "gen" [cTerm (.num 4)]) == 2

/-! ## A function argument holds nothing [TYPE-2, FN-2, TYPE-12, FN-6] -/

-- `struct S { tag: Tag<fn same::<S>>; }` holds a `u8` and no `S`.
#guard Chapter6Testing.accepted (program [struct1 "S" [] [("tag", tagW (fnW "same" [tyN "S"]))] 100] [])
#guard refusedBy "TYPE-2" "condition 4"
  (program [struct1 "S" [] [("tag", tyN "Option" [tyN "S"])] 100] [])
-- A pair stops the cycle at another function as it does at another type.
#guard Chapter6Testing.accepted (program [struct1 "S" [u8Formal "w"] [("next", tyN "Box" [tyN "S" [fnW "one"]])] 100] [])

/-- `struct D nodrop`, and `keep<T: copy>` at `Tag<fn same::<D>>` or `D`. -/
private def kept (arg : TyW) : Program :=
  program [nodropD, unitGeneric "keep" [{ name := "T", bound := some "copy" }] 300] [callStmt "keep" [arg] 800]
#guard Chapter6Testing.accepted (kept (tagW (fnW "same" [tyN "D"])))
#guard refusedBy "FN-2" "condition 2" (kept (tyN "D"))

/-- `fn loop<g>() { loop::<arg>(); }`. -/
private def recursive (g : Generic) (arg : TyW) : Program :=
  program [unitGeneric "again" [g] 300 [callStmt "again" [arg] 302]] []
#guard Chapter6Testing.accepted (recursive tT (tagW (fnW "one")))
#guard rejectsBy (recursive tT (tagW (fnW "same" [tyN "T"]))) "FN-6"
#guard rejectsBy (recursive nC (cOp (.name "n") "+" (.num 1))) "FN-6"

/-! ## A type that does not read in full is never silent

A run inside a type argument, and a function with arguments that do not fit,
give no full type, and each is a fault of its own rule. -/

#guard rejectsBy (program [takes (tyN "Option" [tyN "Run" [tyP "u8"]])] []) "TYPE-8"
#guard rejectsBy (program [takes (tagW (fnW "same" [tyN "Run" [tyP "u8"]]))] []) "TYPE-8"
#guard rejectsBy (program [takes (tagW (fnW "one" [tyP "u8"]))] []) "FN-3"
#guard rejectsBy (program [takes (tagW (fnW "same"))] []) "FN-3"
#guard rejectsBy (program [takes (tagW (fnW "same" [cTerm (.num 1)]))] []) "FN-3"

/-- Every report of a module, chapter 5's judgments included. -/
private def reports (p : Program) : List (String × Option String) :=
  (tagged (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3Fixture)
    (p.typed fixtureParams l3Fixture) bundleModule).map fun (_, r) => (r.rule, r.payload.head?)

/-- `apply<fn w, fn cb(t: &Tag<fn formal>) -> u8>()` at a `w` that names no
function and `take(t: &Tag<fn two>)`. -/
private def besideMissing (formal : String) : List (String × Option String) :=
  reports (program [u8Fn "apply" 100 [u8Formal "w", callbackFormal (tagW (fnW formal))], takes (tagW (fnW "two"))]
    [callStmt "apply" [fnW "missing", fnW "take"] 800])

-- A signature that names the missing function has no instance to compare
-- [FN-4], and another signature is compared as ever.
#guard besideMissing "w" == [("FN-3", some "condition 1")]
#guard besideMissing "two" == [("FN-3", some "condition 1")]
#guard (besideMissing "one").contains ("FN-4", some "condition 1")

/-- `struct Cell { content: ty; }` in a bundle that opens with the heap
declaration. -/
private def heapFree (ty : TyW) : Program :=
  bundleProgram constructedFile { items := .heap (cat 0 1) :: caseAliases (cat 1 2) (cat 2 3) ++ base ++
    [struct1 "Cell" [] [("content", ty)] 100, mainWith []] }

private def namesHeap (ty : TyW) : Bool := (reports (heapFree ty)).any (·.1 == "PROG-5")

-- PROG-5 reads the written type's own row: `Box<...>` keeps its storage on the
-- heap whatever its argument is.
#guard Chapter6Testing.accepted (heapFree (tagW (fnW "one")))
#guard namesHeap (tyN "Box" [tagW (fnW "one")])
#guard namesHeap (tyN "Box" [tyN "Option" [tyN "Run" [tyP "u64"]]])
#guard namesHeap (tyN "Box" [tagW (fnW "missing")])
-- "a type argument included": one a function argument writes too.
#guard namesHeap (tagW (fnW "same" [tyN "Box" [tyP "u8"]]))
#guard !namesHeap (tagW (fnW "same" [tyP "u8"]))

/-- `struct Both<T, U: copy>` as a field's type, at a nested run and `N`,
which has no copy. -/
private def bothFaults (first : TyW) : List (String × Option String) :=
  reports (withMain [nocopyN, tag,
    struct1 "Both" [{ name := "T" }, { name := "U", bound := some "copy" }] [("value", tyP "u8")] 100,
    struct1 "Cell" [] [("content", tyN "Both" [first, tyN "N"])] 120])

-- The second argument's fault is its own, whatever the first one's is.
#guard (bothFaults (tyP "u8")).contains ("FN-2", some "condition 2")
#guard (bothFaults (tyN "Option" [tyN "Run" [tyP "u8"]])).contains ("FN-2", some "condition 2")

/-! ## A declared type that does not read has no uses to compare [DIAG-4]

The fault is reported where the type is written. What a use of the parameter,
field or const holds is not known, so the use has nothing to disagree with. -/

/-- A declared type that does not read, with the one rule that refuses it. -/
private def unread : List (String × TyW) :=
  [("FN-3", tagW (fnW "one" [tyP "u8"])), ("FN-3", tagW (fnW "missing")), ("TYPE-8", tyN "Option" [tyN "Run" [tyP "u8"]])]

/-- Each program reports the fault of its declared type and nothing else. -/
private def once (p : TyW → Program) : Bool :=
  unread.all fun (rule, ty) => (reports (p ty)).map (·.1) == [rule]

private def builtTag : StmtW := build "t" "Tag" "value" [fnW "one"] (one1 803) 800

#guard once fun ty => program [takes ty] []
-- `take(t: &t)`, whose parameter is written `t: &ty`.
#guard once fun ty => program [takes ty] [builtTag, callTake "t" 830]
-- `return t^.value;` and `return take(t: t);` of a parameter `t: &ty`.
#guard once fun ty => program [.decl (fnView "first" { u8Sig with params := [refParam ty] }
  [retAtom (rd "t" (cat 103 105) [.referent, .field "value"]) (cat 102 109)] (cat 100 101))] []
#guard once fun ty => program [takes (tagW (fnW "one")), calls "mid" 100 [] [refParam ty]
  (callW (here "take") (cat 103 108) [("t", rd "t" (cat 105 106))])] []
-- `match o { Some(value: x) => { let y = x; } None() => {} }` of `o: ty`.
#guard once fun ty => program [.decl (fnView "pick" { u8Sig with params := [{ name := "o", ty }] }
  [stmt (.matchS (.atom (rd "o" (cat 103 104)))
     [{ head := .variant "Some" [("value", "x")] false, inner := 0, site := cat 105 108 },
      { head := .variant "None" [] false, inner := 1, site := cat 114 116 }]) (cat 102 120),
   stmt (.letE "y" (.atom (rd "x" (cat 110 111)))) (cat 109 112) [0],
   retAtom (one1 123) (cat 122 127)] (cat 100 101))] []

/-- `struct Holder { inner: ty; }`. -/
private def holder (ty : TyW) : ItemView := struct1 "Holder" [] [("inner", ty)] 100
private def builtHolder : StmtW := build "h" "Holder" "inner" [] (rd "t" (cat 813 815)) 810

-- `Holder(inner: t)`, then the field read, borrowed, stored and taken apart.
#guard once fun ty => program [holder ty] [builtTag, builtHolder]
#guard once fun ty => program [holder ty] [builtTag, builtHolder,
  stmt (.letE "v" (.atom (rd "h" (cat 823 825) [.field "inner", .field "value"]))) (cat 820 829)]
#guard once fun ty => program [holder ty, takes (tagW (fnW "one"))] [builtTag, builtHolder,
  letCall "seen" (callW (here "take") (cat 821 828) [("t", .borrow (place "h" (cat 823 825) [.field "inner"]))]) (cat 820 829)]
#guard once fun ty => program [holder ty] [builtTag, builtHolder,
  stmt (.assign (place "h" (cat 822 823) [.field "inner"]) (.atom (one1 825)) true) (cat 820 829)]
#guard once fun ty => program [holder ty, takes (tagW (fnW "one"))] [builtTag, builtHolder,
  stmt (.letDestr (here "Holder") [] [("inner", "x")] false (place "h" (cat 823 824)) true) (cat 820 829), callTake "x" 830]

private def tagValue (args : List TyW := [fnW "one"]) : List CVTok := [.construct (here "Tag") args none ["value"], .num 1 "u8"]
private def item (name : String) (ty : TyW) (value : List CVTok) (a : Nat) : ItemView :=
  .decl { kind := .constDecl, name, constTy := ty, cvalue := value, site := cat a (a + 9) }

-- `const c: ty = Tag<fn one>(value: 1_u8);`, alone, named by a body and named
-- by another const.
#guard once fun ty => program [item "c" ty tagValue 200] []
#guard once fun ty => program [item "c" ty tagValue 200, takes (tagW (fnW "one"))] [callTake "c" 830]
#guard once fun ty => program [holder (tagW (fnW "one")), item "c" ty tagValue 200,
  item "d" (tyN "Holder") [.construct (here "Holder") [] none ["inner"], .ident "c"] 220] []
-- `const d: Holder = Holder(inner: Tag<fn one>(value: 1_u8));`.
#guard once fun ty => program [holder ty, item "d" (tyN "Holder") (.construct (here "Holder") [] none ["inner"] :: tagValue) 220] []
-- The list of a construction does not read, and its type does.
#guard (reports (program [item "c" (tagW (fnW "one")) (tagValue [fnW "one" [tyP "u8"]]) 200] [])).map (·.1) == ["FN-3"]

-- A fault beside an unread type is still reported: another argument, another
-- const, and a const that is written.
#guard (reports (program [u8Fn "two2" 100 [] [refParam (tagW (fnW "one" [tyP "u8"])) "t", { name := "n", ty := tyP "u8" }]]
  [builtTag, letCall "r" (callW (here "two2") (cat 821 828)
    [("t", .borrow (place "t" (cat 822 823))), ("n", lit "1" "u16" (cat 824 827))]) (cat 820 829)])).contains
  ("TYPE-5", some "condition 4")
#guard (reports (program [item "c" (tagW (fnW "one" [tyP "u8"])) tagValue 200, item "other" (tyP "u8") [.num 1 "u16"] 220] [])).any
  (·.1 == "CONST-2")
#guard (reports (program [item "c" (tagW (fnW "one" [tyP "u8"])) tagValue 200]
  [stmt (.assign (place "c" (cat 802 803) [.field "value"]) (.atom (one1 805)) true) (cat 800 809)])).any (·.1 == "CONST-2")

/-- `interface I { fn run() -> result: u8 pure; }`, a binding of `I` for each
name in `cycle`, whose entry selects `run` of the next one and the last one's
of the first, and `consts`. -/
private def onCycle (cycle : List String) (consts : List ItemView) : List (String × Option String) :=
  let targets := cycle.drop 1 ++ cycle.take 1
  let binding (i : Nat) (name target : String) : ItemView :=
    .decl (bindingView name "I" []
      [{ member := "run", fn := ⟨.here, [target, "run"]⟩, site := cat (102 + 10 * i) (108 + 10 * i) }]
      (cat (100 + 10 * i) (101 + 10 * i)))
  reports (program (.decl (ifaceView "I" [{ name := "run", sig := u8FnSig, site := cat 92 98 }] (cat 90 91)) ::
    (indexed (cycle.zip targets)).map (fun (i, (name, target)) => binding i name target) ++ consts) [])

private def cycleReport : String × Option String := ("FN-3", some "condition 7")

-- `const c: Tag<fn B::run> = Tag<fn one>(value: 1_u8);`, where `B` is on a
-- cycle of bindings. No declaration has a report of its own, and the type does
-- not read.
#guard onCycle ["B"] [] == [cycleReport]
#guard onCycle ["B"] [item "c" (tagW (memberW "B" "run")) tagValue 200] == [cycleReport]
#guard onCycle ["A", "B"] [item "c" (tagW (memberW "B" "run")) tagValue 200] == [cycleReport, cycleReport]
#guard onCycle ["B"] [holder (tagW (fnW "one")), item "c" (tagW (memberW "B" "run")) tagValue 200,
  item "d" (tyN "Holder") [.construct (here "Holder") [] none ["inner"], .ident "c"] 220] == [cycleReport]
-- Another const's fault is still reported beside the cycle.
#guard (onCycle ["B"] [item "c" (tagW (memberW "B" "run")) tagValue 200, item "other" (tyP "u8") [.num 1 "u16"] 220]).map (·.1) ==
  ["FN-3", "CONST-2"]

/-- Module `data` publishes `one`, `Tag` and `struct Holder { inner: Tag<fn
one::<args>>; }`; the root module builds a `Holder` in `main` and, `named`, in a
const. -/
private def heldElsewhere (args : List TyW) (named : Bool) : Program :=
  let name := fun n : String => pkgP ["data", n]
  let at_ := fun a => (⟨dataIface, a, a + 5⟩ : Site)
  let oneW : TyW := [.fnArg (name "one") 0]
  let held : List CVTok := [.construct (name "Holder") [] none ["inner"], .construct (name "Tag") [oneW] none ["value"], .num 1 "u8"]
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [
        .decl { kind := .func, name := "one", isPublic := true, doc := true, header := u8Sig, site := at_ 0 },
        .decl { kind := .struct, name := "Tag", isPublic := true, site := at_ 10, header := { generics := [u8Formal "work"] },
                fields := [{ name := "value", isPublic := true, ty := tyP "u8", site := at_ 16 }] },
        .decl { kind := .struct, name := "Holder", isPublic := true, site := at_ 30,
                fields := [{ name := "inner", isPublic := true, ty := tagW (fnW "one" args), site := at_ 36 }] }] }),
     (dataSign, { items := [.decl (fnDef "one" dataSign 0 10 [retAtom (lit "2" "u8" (signAt 12 16)) (signAt 11 17)])] }),
     (rootMain, { items := [exitAlias rootMain 0 4, exitFnAlias rootMain 5 9] ++
        (if named then
          [.decl { kind := .constDecl, name := "d", constTy := [.name (name "Holder") 0], cvalue := held, site := mainAt 20 40 }]
         else []) ++
        [.decl (mainDef rootMain 50 51
          [letCall "t" { callW (name "Tag") (mainAt 61 68) [("value", lit "1" "u8" (mainAt 63 66))] with bare := [oneW] } (mainAt 60 69),
           letCall "h" (callW (name "Holder") (mainAt 71 78) [("inner", rd "t" (mainAt 73 75))]) (mainAt 70 79),
           exitWith "0" (mainAt 80 90)])] }),
     (rootIface, rootInterface rootIface)]

#guard [false, true].all fun named => Chapter6Testing.accepted (heldElsewhere [] named)
#guard !Chapter6Testing.accepted (heldElsewhere [tyP "u8"] false)
#guard (reports (heldElsewhere [tyP "u8"] false)).isEmpty

end Kernel.Modules.Fixtures.NominalFunctionsTesting
