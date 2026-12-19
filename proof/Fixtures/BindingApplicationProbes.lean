import Fixtures.Chapter6

/-! # Probes of the binding cycle and const parameter TYPE-8 judgments

Hand-written records that exercise FN-3 condition 7 when functions share
the spelling of the bindings on a cycle, and TYPE-8 [spec/next TYPE-8] for
const parameter types of structs, interfaces and functions whose other
written types also hold raw function arguments. Each expected report is
read from the draft's rule text: FN-3 condition 7 rejects each binding on a
cycle of binding expansions, payload the cycle; TYPE-8 rejects each form
whose Placement cell is `none` at the complete type that writes it, payload
the form and its position. -/

namespace Kernel.Modules.Fixtures

open Kernel.Modules

private def runU8 : TyW := tyN "Run" [tyP "u8"]

private def only8 (p : Program) (d : DeclView) : List Staged × List Staged :=
  let keep (rs : List Staged) := rs.filter (·.2.rule == "TYPE-8")
  (keep (argumentFaultsOf p d), keep (Kernel.moduleStaged fixtureParams l3Fixture p Kernel.bundleModule))

private def reports8 (p : Program) (d : DeclView) (expected : List Staged) : Bool :=
  let (local8, module8) := only8 p d
  local8 == expected && module8 == expected

private def at8 (s : Site) (form position : String) : Staged :=
  (.semantic, Kernel.plainRej "TYPE-8" s [form, position])

/-! ## FN-3 condition 7 beside functions of the bindings' spellings -/

private def cycleIface : DeclView :=
  ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 2 5 }] (cat 1 6) [{ name := "T" }]

private def cyclePick : DeclView :=
  unitFnAt "pick" 10 [{ name := "T" }, { name := "g", kind := "fn", fnSig := some unitSigW }]

/-- A binding of `I<u8>` whose entry selects `pick::<arg>`. -/
private def pickBinding (name arg : String) (a : Nat) : DeclView :=
  let e : BindEntry := { member := "run", fn := here "pick", site := cat (a + 2) (a + 6), targs := [tyN arg] }
  bindingView name "I" [tyP "u8"] [e] (cat a (a + 1))

/-- The bindings with functions of the spellings `fns`, written before
the bindings when `first`, after them otherwise. -/
private def shadowed (first : Bool) (fns : List String) (bindings : List DeclView) : Program :=
  let fs := (Modules.indexed fns).map fun (i, n) => ItemView.decl (unitFnAt n (60 + 10 * i))
  let bs := bindings.map ItemView.decl
  constructed ([.decl cycleIface, .decl cyclePick, .decl (unitFnAt "leaf" 40)] ++
    (if first then fs ++ bs else bs ++ fs))

private def cond7 (p : Program) : List Staged :=
  (Kernel.moduleStaged fixtureParams l3Fixture p Kernel.bundleModule).filter fun (_, r) =>
    r.rule == "FN-3" && r.payload.head? == some "condition 7"

-- A two-binding cycle through entries: each binding is on the cycle and
-- its payload runs from its successor back to it, whichever order the
-- functions A and B take beside the bindings.
#guard [true, false].all fun first =>
  cond7 (shadowed first ["A", "B"] [pickBinding "A" "B" 200, pickBinding "B" "A" 210]) ==
    [(.semantic, Kernel.condRej "FN-3" 7 (cat 200 201) ["B", "A"]),
     (.semantic, Kernel.condRej "FN-3" 7 (cat 210 211) ["A", "B"])]

-- Only A has a function of its spelling. The cycle is the same.
#guard [true, false].all fun first =>
  cond7 (shadowed first ["A"] [pickBinding "A" "B" 200, pickBinding "B" "A" 210]) ==
    [(.semantic, Kernel.condRej "FN-3" 7 (cat 200 201) ["B", "A"]),
     (.semantic, Kernel.condRej "FN-3" 7 (cat 210 211) ["A", "B"])]

-- An entry that names its own binding, beside a function B.
#guard [true, false].all fun first =>
  cond7 (shadowed first ["B"] [pickBinding "B" "B" 210]) ==
    [(.semantic, Kernel.condRej "FN-3" 7 (cat 210 211) ["B"])]

-- With no path back, no binding is on a cycle, functions or not.
#guard [true, false].all fun first =>
  let leaf : BindEntry := { member := "run", fn := here "leaf", site := cat 212 216 }
  let leafB := bindingView "B" "I" [tyP "u8"] [leaf] (cat 210 211)
  (cond7 (shadowed first ["A", "B"] [pickBinding "A" "B" 200, leafB])).isEmpty

/-! ## TYPE-8 at const parameter types -/

/-- `struct S<const n: ty> { f: u8 }`. Its field is header root 0, so
the const parameter type is root 1. -/
private def constS (ty : TyW) (sites : List ((Nat × Nat) × ArgumentSites)) : DeclView :=
  let field : FieldView := { name := "f", ty := tyP "u8", site := cat 20 25 }
  let header : Sig := { generics := [{ name := "n", kind := "const", ty }] }
  { kind := .struct, name := "S", site := cat 2 40, header, fields := [field], argumentSites := sites }

#guard
  let d := constS runU8 [((1, 0), { argument := cat 8 15 })]
  reports8 (constructed [.decl d]) d [at8 (cat 8 15) "Run<u8>" "const parameter"]
#guard
  let d := constS runU8 []
  reports8 (constructed [.decl d]) d [at8 (cat 2 40) "Run<u8>" "const parameter"]
#guard
  let d := constS (tyP "u64") [((1, 0), { argument := cat 8 15 })]
  reports8 (constructed [.decl d]) d []

/-- `interface I<const n: ty> { fn pick(x: u8); }`. The member's parameter
is header root 0, so the const parameter type is root 1. -/
private def constIface (ty : TyW) : DeclView :=
  let member : MemberView :=
    { name := "pick", site := cat 15 24, sig := { params := [{ name := "x", ty := tyP "u8" }] } }
  { ifaceView "I" [member] (cat 2 30) [{ name := "n", kind := "const", ty }] with
    argumentSites := [((1, 0), { argument := cat 5 12 }), ((1, 1), { argument := cat 9 11 })] }

#guard
  let d := constIface (tyN "Run" [runU8])
  reports8 (constructed [.decl d]) d
    [at8 (cat 5 12) "Run<Run<u8>>" "const parameter", at8 (cat 9 11) "Run<u8>" "type argument"]
#guard
  let d := constIface (tyP "u8")
  reports8 (constructed [.decl d]) d []

/-- `struct Tag<fn h, T>` and `helper<A>`, whose raw use takes one item. -/
private def fnTag : DeclView :=
  let header : Sig := { generics := [{ name := "h", kind := "fn", fnSig := some unitSigW }, { name := "T" }] }
  { kind := .struct, name := "Tag", site := cat 2 9, header }

/-- `fn f<const n: Tag<helper<Run<u8>>, u8>>() -> r: Tag<helper<Run<u8>>, u8>`
whose body calls `take::<helper<Run<u8>>>()`. The result, the const type and
the call each write one raw function, ordinals 0, 1 and 2 of rawTokens.
The result and the call are roots 0 and 1, the const type root 2. -/
private def rawThree (precise : Bool) : Program × DeclView :=
  let raw := WTok.fnArg (here "helper") 1 :: runU8
  let ty := tyN "Tag" [raw, tyP "u8"]
  let header : Sig := {
    generics := [{ name := "n", kind := "const", ty }]
    results := [{ name := "r", ty }]
    row := [.lit "pure"] }
  let d := fnView "f" header [unitCallAt "take" [raw] 90] (cat 10 100)
  let d := { d with
    rawArgSites := [(0, cat 15 22), (1, cat 30 40), (2, cat 91 94)]
    argumentSites := if precise then [((2, 2), { argument := cat 33 38 })] else [] }
  (constructed [.decl (unitFnAt "helper" 2 [{ name := "A" }]), .decl fnTag, .decl d], d)

-- Each raw function's own site is the fallback, counted after the result.
#guard
  let (p, d) := rawThree false
  reports8 p d ([cat 15 22, cat 30 40, cat 91 94].map fun s => at8 s "Run<u8>" "type argument")
-- The written type's own site inside the const type takes precedence.
#guard
  let (p, d) := rawThree true
  reports8 p d ([cat 15 22, cat 33 38, cat 91 94].map fun s => at8 s "Run<u8>" "type argument")

/-- `fn f<const n: Tag<leaf, Run<u8>>>()`: the raw function takes no items,
so the form after it is no part of that function's list. The const type is
root 1, after the result. -/
private def zeroRaw (precise : Bool) : Program × DeclView :=
  let ty := tyN "Tag" [[.fnArg (here "leaf") 0], runU8]
  let d := { unitFnAt "f" 20 [{ name := "n", kind := "const", ty }] with
    rawArgSites := [(0, cat 22 26)]
    argumentSites := if precise then [((1, 2), { argument := cat 28 35 })] else [] }
  (constructed [.decl (unitFnAt "leaf" 2), .decl fnTag, .decl d], d)

#guard
  let (p, d) := zeroRaw true
  reports8 p d [at8 (cat 28 35) "Run<u8>" "type argument"]
#guard
  let (p, d) := zeroRaw false
  reports8 p d [at8 (cat 20 24) "Run<u8>" "type argument"]

-- A value parameter and a const parameter that both write Run: each at its
-- own position, once.
#guard
  let header : Sig := {
    generics := [{ name := "n", kind := "const", ty := runU8 }]
    params := [{ name := "x", ty := runU8 }]
    results := [{ name := "r", ty := tyP "unit" }]
    row := [.lit "pure"] }
  let d := fnView "f" header [] (cat 10 40)
  let d := { d with argumentSites := [((2, 0), { argument := cat 14 21 })] }
  reports8 (constructed [.decl d]) d
    [at8 (cat 10 40) "Run<u8>" "value parameter", at8 (cat 14 21) "Run<u8>" "const parameter"]

end Kernel.Modules.Fixtures
