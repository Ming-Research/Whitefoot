import Fixtures.Chapter6Testing

/-!
# Function arguments in a nominal type's identity

FN-2 and FN-3 of `spec/next/kernel-spec.md` make two applications of one
nominal the same instance only at one expanded type, const and function
list. A value of one application is therefore no argument for a parameter
of the other, which TYPE-5 condition 4 refuses. Each program is accepted
when both applications select one function, so its other parts are valid.
-/

namespace Kernel.Modules.Fixtures.NominalFunctions

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def code (name v : String) (a : Nat) : ItemView :=
  .decl (fnView name u8Sig [retAtom (lit v "u8" (cat (a + 3) (a + 6))) (cat (a + 2) (a + 7))] (cat a (a + 1)))

/-- `fn via<fn work>() -> result: u8 pure { return work(); }`. -/
private def via : ItemView :=
  .decl (fnView "via" { u8Sig with generics := [u8Formal "work"] }
    [stmt (.ret [.call (callW (here "work") (cat 43 48))]) (cat 42 49)] (cat 40 41))

private def fnW (name : String) (args : List TyW := []) : TyW := .fnArg (here name) args.length :: args.flatten

/-- `struct Tag<fn work> { value: u8; }`. -/
private def tag : ItemView :=
  .decl { kind := .struct, name := "Tag", site := cat 60 61, header := { generics := [u8Formal "work"] },
          fields := [{ name := "value", ty := tyP "u8", site := cat 62 66 }] }

/-- `fn name<gs>(t: &ty) -> result: u8 pure { return 0_u8; }`. -/
private def takes (name : String) (gs : List Generic) (ty : TyW) : ItemView :=
  .decl (fnView name { u8Sig with generics := gs, params := [{ name := "t", kind := "&", ty }] }
    [retAtom (lit "0" "u8" (cat 73 76)) (cat 72 77)] (cat 70 71))

/-- `let t = head<bare>(field: value);`. -/
private def build (name head field : String) (bare : List TyW) (value : AtomW) (a : Nat) : StmtW :=
  letCall name { callW (here head) (cat (a + 1) (a + 8)) [(field, value)] with bare } (cat a (a + 9))

/-- `main` runs `make`, then `let code = take::<targs>(t: &t.steps);` and
returns that status. -/
private def program (decls : List ItemView) (make : List StmtW) (targs : List TyW := []) (steps : List PStep := []) :
    Program :=
  constructed ([code "one" "1" 10, code "two" "2" 20, via, tag] ++ decls ++
    [.decl (mainView (make ++
      [letCall "code" (callW (here "take") (cat 831 848) [("t", .borrow (place "t" (cat 840 846) steps))] targs)
         (cat 830 849),
       exitWithBinder "code" (cat 850 870) (cat 860 864)]) (cat 780 790))])

private def one_u8 : AtomW := lit "1" "u8" (cat 803 806)

/-- `take(t: &Tag<want>)` receives a `Tag<got>`. -/
private def raw (want got : TyW) : Program :=
  program [takes "take" [] (tyN "Tag" [want])] [build "t" "Tag" "value" [got] one_u8 800]

private def refused (p : Program) : Bool :=
  match runProbe p with
  | .reject r => r.rule == "TYPE-5" && r.payload.head? == some "condition 4"
  | _ => false

#guard Chapter6Testing.accepted (raw (fnW "one") (fnW "one"))
#guard refused (raw (fnW "one") (fnW "two"))

-- A function argument's own arguments are part of the application.
#guard Chapter6Testing.accepted (raw (fnW "via" [fnW "one"]) (fnW "via" [fnW "one"]))
#guard refused (raw (fnW "via" [fnW "one"]) (fnW "via" [fnW "two"]))

/-- `interface I { fn run() -> result: u8 pure; }`, `Keyed<interface I>`,
and the bindings `A` and `B`, whose entries are `one` and `entry`;
`take(t: &Keyed<A>)` receives a `Keyed<B>`. A group's name is no part of
the type [FN-3], so the two agree when the entries do. -/
private def bound (entry : String) : Program :=
  let row (n f : String) (a : Nat) : ItemView :=
    .decl (bindingView n "I" [] [{ member := "run", fn := here f, site := cat (a + 2) (a + 8) }] (cat a (a + 1)))
  program
    [.decl (ifaceView "I" [{ name := "run", sig := u8FnSig, site := cat 92 98 }] (cat 90 91)),
     row "A" "one" 100, row "B" entry 110,
     .decl { kind := .struct, name := "Keyed", site := cat 120 121, header := { generics := [iGroup] },
             fields := [{ name := "value", ty := tyP "u8", site := cat 122 126 }] },
     takes "take" [] (tyN "Keyed" [tyN "A"])]
    [build "t" "Keyed" "value" [tyN "B"] one_u8 800]

#guard Chapter6Testing.accepted (bound "one")
#guard refused (bound "two")

/-- `take<fn w>(t: &Tag<fn w>)`, called as `take::<fn want>`. The
parameter's type takes the call's function argument. -/
private def generic (want got : String) : Program :=
  program [takes "take" [u8Formal "w"] (tyN "Tag" [fnW "w"])]
    [build "t" "Tag" "value" [fnW got] one_u8 800] [fnW want]

#guard Chapter6Testing.accepted (generic "one" "one")
#guard refused (generic "one" "two")

/-- `struct Outer<fn w> { tag: Tag<fn w>; }`. A field's type takes the
function argument of the value that holds it. -/
private def field (want got : String) : Program :=
  program
    [.decl { kind := .struct, name := "Outer", site := cat 130 131, header := { generics := [u8Formal "w"] },
             fields := [{ name := "tag", ty := tyN "Tag" [fnW "w"], site := cat 132 138 }] },
     takes "take" [] (tyN "Tag" [fnW want])]
    [build "inner" "Tag" "value" [fnW got] one_u8 800,
     build "t" "Outer" "tag" [fnW got] (rd "inner" (cat 813 818)) 810] (steps := [.field "tag"])

#guard Chapter6Testing.accepted (field "one" "one")
#guard refused (field "one" "two")

private def tagged (f : String) : Kernel.L3.Argument :=
  .nominal (.program rootMod "Tag") [.function (.decl rootMod f) []]

-- Two instances of a function that differ in a function argument of a
-- nominal argument are two [FN-2], so they have two keys.
#guard Kernel.L3.encoding.pack ⟨.decl rootMod "f", [tagged "one"]⟩ !=
  Kernel.L3.encoding.pack ⟨.decl rootMod "f", [tagged "two"]⟩

/-- `struct Cover<T> { value: u8; }`. -/
private def cover : ItemView :=
  .decl { kind := .struct, name := "Cover", site := cat 140 141, header := { generics := [{ name := "T" }] },
          fields := [{ name := "value", ty := tyP "u8", site := cat 142 146 }] }

/-- `take(t: &Cover<Tag<fn want>>)` receives a `Cover<Tag<fn got>>`. -/
private def nested (want got : String) : Program :=
  let arg := fun f => tyN "Cover" [tyN "Tag" [fnW f]]
  program [cover, takes "take" [] (arg want)] [build "t" "Cover" "value" [tyN "Tag" [fnW got]] one_u8 800]

#guard Chapter6Testing.accepted (nested "one" "one")
#guard refused (nested "one" "two")

/-- `main` calls `pass::<Tag<fn one>>()` and `pass::<Tag<fn second>>()`. -/
private def instances (second : String) : Program :=
  constructed [code "one" "1" 10, code "two" "2" 20, tag, unitGeneric "pass" [{ name := "T" }] 300,
    mainWith [callStmt "pass" [tyN "Tag" [fnW "one"]] 800, callStmt "pass" [tyN "Tag" [fnW second]] 820]]

private def passKeys (second : String) : List Inst :=
  let p := (instances second).typed fixtureParams l3Fixture
  ((closure fixtureParams probeFuel p (.decl bundleModule "main")).map Prod.fst).filter
    (·.fn == .decl bundleModule "pass")

private def passKey (f : String) : Inst :=
  Kernel.L3.encoding.pack ⟨.decl bundleModule "pass",
    [.nominal (.program bundleModule "Tag") [.function (.decl bundleModule f) []]]⟩

-- One instance for each type argument [FN-2].
#guard Chapter6Testing.accepted (instances "two")
#guard passKeys "one" == [passKey "one"]
#guard passKeys "two" == [passKey "one", passKey "two"]

-- An instance's key gives its type back, with the function arguments at
-- every depth.
#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture (instances "two")
  let one : Kernel.FnTy := .fn (.decl bundleModule "one") [] [] []
  let t : Kernel.Ty := .named (.program bundleModule "Tag") [] []
    [.fn (.decl bundleModule "via") [.named (.program bundleModule "Tag") [] [] [one]] [.lit 3] [one]]
  Kernel.instanceArgs inv 1 [t.toTyRef 0] == some ([t], [])

private def reported (p : Program) : List (String × Option String) :=
  (moduleReports fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) bundleModule).map fun (_, r) =>
    (r.rule, r.payload.head?)

-- A function argument that names nothing keeps its one report [FN-3].
#guard reported (withMain [tag, takes "take" [] (tyN "Tag" [fnW "missing"])]) == [("FN-3", some "condition 1")]

/-- The reports of `struct Holder { value: ty; }`, whose field is written at
`cat 156 158`, each with its site. -/
private def holding (ty : TyW) : List (String × Site × List String) :=
  let p := withMain [tag, cover, structOf "Holder" [("value", ty)] 150]
  (moduleReports fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) bundleModule).map fun (_, r) =>
    (r.rule, r.site, r.payload)

/-- Exactly one report of FN-3 condition 1 at the field, which names the
function, and one that `other` admits. -/
private def besideMissing (ty : TyW) (other : String × Site × List String → Bool) : Bool :=
  let rs := holding ty
  let lost := fun (rule, site, payload) =>
    rule == "FN-3" && site == cat 156 158 && payload.take 2 == ["condition 1", "missing"]
  rs.length == 2 && rs.countP lost == 1 && rs.countP other == 1

-- A type that does not read in full, because a function argument names
-- nothing, is still a form with no place [TYPE-8].
#guard besideMissing (tyN "Run" [tyN "Tag" [fnW "missing"]]) fun (rule, site, payload) =>
  rule == "TYPE-8" && site == cat 156 158 && payload.getLast? == some "field" &&
    (payload.head?.map (·.startsWith "Run<")).getD false

-- Such a type still fills one type position [FN-2 condition 1].
#guard besideMissing (tyN "Cover" [tyN "Tag" [fnW "missing"], tyP "u8"]) fun (rule, site, payload) =>
  rule == "FN-2" && site == cat 156 158 &&
    payload == ["condition 1", (DeclId.program bundleModule "Cover").text, "[type]", "[type, type]"]

/-- `fn count<const n: ty>() -> result: u8`. -/
private def counted (ty : TyW) : Program :=
  withMain [code "one" "1" 10, tag,
    .decl (fnView "count" { u8Sig with generics := [{ name := "n", kind := "const", ty }] }
      [retAtom (lit "0" "u8" (cat 73 76)) (cat 72 77)] (cat 70 71))]

-- A const parameter's type is an integer type [CONST-1 condition 5], and a
-- function argument in that type changes nothing.
#guard reported (counted (tyP "u8")) == []
#guard reported (counted (tyN "Tag" [fnW "one"])) == [("CONST-1", some "condition 5")]
#guard reported (counted (tyN "Option" [tyP "u8"])) == [("CONST-1", some "condition 5")]

/-- `fn f<T>(x: &T<Run<u8>>)`. -/
private def applied (args : List TyW) : Program :=
  withMain [takes "f" [{ name := "T" }] (tyN "T" args)]

-- A type parameter takes no argument [FN-2 condition 1], and a run in the
-- argument leaves that report as it is.
#guard reported (applied [tyP "u8"]) == [("FN-2", some "condition 1")]
#guard reported (applied [tyN "Run" [tyP "u8"]]) == [("FN-2", some "condition 1")]

/-! ## Header counts beside a function argument that names nothing

`Tag<fn missing>` does not read in full and still fills one type position,
so every list that is compared with a header keeps its report. -/

/-- The module's reports, but for the one of `missing` that each program has. -/
private def besideLost (p : Program) : Option (List (String × List String)) :=
  let rs := (moduleReports fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) bundleModule).map
    fun (_, r) => (r.rule, r.payload)
  let lost := fun (r : String × List String) => r.1 == "FN-3" && r.2.take 2 == ["condition 1", "missing"]
  if rs.countP lost == 1 then some (rs.filter (!lost ·)) else none

private def lostTag : TyW := tyN "Tag" [fnW "missing"]

/-- `main` runs `s` and returns. -/
private def running (decls : List ItemView) (s : StmtW) : Program :=
  constructed ([code "one" "1" 10, tag, cover] ++ decls ++ [mainWith [s]])

private def pass : ItemView := unitGeneric "pass" [{ name := "T" }] 300

-- A call of a source function and of a prelude function [FN-2 condition 1].
#guard besideLost (running [pass] (callStmt "pass" [lostTag] 800)) == some []
#guard besideLost (running [pass] (callStmt "pass" [lostTag, tyP "u8"] 800)) ==
  some [("FN-2", ["condition 1", "pass", "[type]", "[type, type]"])]
#guard besideLost (running [] (callStmt "box_new" [lostTag, tyP "u8"] 800)) ==
  some [("FN-2", ["condition 1", "box_new", "[type]", "[type, type]"])]

-- The bound of the second parameter is judged beside a first argument that
-- does not read in full [FN-2 condition 2].
#guard (besideLost (running [nocopyN, unitGeneric "both" [{ name := "T" }, { name := "U", bound := some "copy" }] 300]
    (callStmt "both" [lostTag, tyN "N"] 800))).any fun rs =>
  rs.map (fun r => (r.1, r.2.head?)) == [("FN-2", some "condition 2")]

-- An operation's row takes no third argument [OP-7].
#guard (besideLost (running [] (letCall "x"
    (callW (here "cvt") (cat 800 805) [("x", one_u8)] [lostTag, tyP "u8", tyP "u8"]) (cat 800 806)))).any
  fun rs => rs.map Prod.fst == ["OP-7"]

-- A construction, and one of an opaque type, which also has no value
-- [TYPE-5 condition 6, TYPE-2 condition 1].
#guard besideLost (running [] (build "t" "Cover" "value" [lostTag] one_u8 800)) == some []
#guard besideLost (running [] (build "t" "Cover" "value" [lostTag, tyP "u8"] one_u8 800)) ==
  some [("TYPE-5", ["condition 6", (DeclId.program bundleModule "Cover").text, "[type]", "[type, type]"])]
#guard (besideLost (running [] (build "t" "Slots" "value" [lostTag, tyP "u8"] one_u8 800))).any
  fun rs => rs.map (fun r => (r.1, r.2.head?)) ==
    [("TYPE-2", some "condition 1"), ("TYPE-5", some "condition 6")]

/-- `const c: Cover<Tag<fn one>> = Cover<args>(value: 1_u8);`. -/
private def initialized (args : List TyW) : Program :=
  withMain [code "one" "1" 10, tag, cover,
    .decl { kind := .constDecl, name := "c", constTy := tyN "Cover" [tyN "Tag" [fnW "one"]],
            cvalue := [.construct (here "Cover") args none ["value"], .num 1 "u8"], site := cat 400 420 }]

-- The construction a const item writes [TYPE-5 condition 6].
#guard (besideLost (initialized [lostTag, tyP "u8"])).any fun rs => rs.contains
  ("TYPE-5", ["condition 6", (DeclId.program bundleModule "Cover").text, "[type]", "[type, type]"])

/-- `interface J<T> { fn run() -> result: u8 pure; }` and
`binding B : J<args> { entries }`. -/
private def binds (args : List TyW) (entries : List BindEntry) : Program :=
  withMain [code "one" "1" 10, tag,
    .decl (fnView "same" { u8Sig with generics := [{ name := "T" }] }
      [retAtom (lit "0" "u8" (cat 73 76)) (cat 72 77)] (cat 70 71)),
    .decl (ifaceView "J" [{ name := "run", sig := u8FnSig, site := cat 92 98 }] (cat 90 91) [{ name := "T" }]),
    .decl (bindingView "B" "J" args entries (cat 100 101))]

private def entry (f : String) (targs : List TyW := []) (member : String := "run") : BindEntry :=
  { member, fn := here f, targs, site := cat 102 108 }

-- A binding's application [FN-3 condition 3], its table once the
-- application's kinds agree [conditions 4 and 5], and an entry's own
-- arguments [FN-2 condition 1].
#guard besideLost (binds [lostTag] [entry "one"]) == some []
#guard besideLost (binds [lostTag, tyP "u8"] [entry "one"]) ==
  some [("FN-3", ["condition 3", "J", "[type]", "[type, type]"])]
#guard besideLost (binds [lostTag] [entry "one" (member := "other")]) ==
  some [("FN-3", ["condition 4", "other", "unknown"])]
#guard besideLost (binds [lostTag] []) == some [("FN-3", ["condition 5", "run"])]
#guard besideLost (binds [tyP "u8"] [entry "same" [lostTag, tyP "u8"]]) ==
  some [("FN-2", ["condition 1", "same", "[type]", "[type, type]"])]

/-- `fn f(x: &Tag<fn same::<args>>)`. -/
private def nestedList (args : List TyW) : Program :=
  withMain [tag, .decl (fnView "same" { u8Sig with generics := [{ name := "T" }] }
    [retAtom (lit "0" "u8" (cat 73 76)) (cat 72 77)] (cat 70 71)),
    unitGeneric "f" [] 300 (params := [{ name := "x", kind := "&", ty := tyN "Tag" [fnW "same" args] }])]

-- A function argument's own list, by its length and by its kinds
-- [FN-3 condition 6].
#guard besideLost (nestedList [lostTag]) == some []
#guard besideLost (nestedList [lostTag, tyP "u8"]) ==
  some [("FN-3", ["condition 6", "same", "2 of 1 arguments"])]

/-! ## An elaborated type's function count -/

-- FN-2 condition 1 counts the functions of a type as it does its types and
-- consts.
#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture (instances "two")
  let id := DeclId.program bundleModule "Tag"
  let one : Kernel.FnTy := .fn (.decl bundleModule "one") [] [] []
  let check := fun fs => (instantiationFaults inv [] default (.named id [] [] fs)).map fun r => (r.rule, r.payload)
  let bad := fun (n : Nat) => [("FN-2", ["condition 1", id.text, "0 type, 0 const and 1 function parameters",
    s!"0 type, 0 const and {n} function arguments"])]
  check [one] == [] && check [] == bad 0 && check [one, one] == bad 2

end Kernel.Modules.Fixtures.NominalFunctions
