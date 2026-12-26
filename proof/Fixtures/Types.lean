import Whitefoot.TypeProof.Storage

/-!
# Facts of part L3 a case's doc states

The `#guard`s below hold facts of CONST-2's evaluation, the summaries and the
layout ceilings that a case's doc states, over declarations written out as
the inventory holds them. The cases themselves are programs the typing reads
(`Fixtures/Chapter6.lean`); `notProbed` lists the cases of TYPE-9 and CONST-2
whose verdict the draft changes, which `lake exe runs` checks are in the
manifest.
-/

namespace TypeProbe

open Kernel

def u8 : Ty := .int 8 false
def u32 : Ty := .int 32 false
def u64 : Ty := .int 64 false
def f64 : Ty := .float 64

/-- A program's own nominal type. -/
def prog (n : String) (ts : List Ty := []) (cs : List CArg := [])
    (fs : List FnTy := []) : Ty :=
  .named (.program bundleModule n) ts cs fs

/-- A prelude type written with a constant capacity. -/
def sized (n : String) (t : Ty) (k : Nat) : Ty := Ty.prelude n [t] [.lit k]

def box (t : Ty) : Ty := Ty.prelude "Box" [t]

/-- A field of a declaration. -/
def fld (name : String) (ty : Ty) : Field := { name, ty }

/-- Cases of TYPE-9 and CONST-2 that no program of `Fixtures/Chapter6.lean`
writes out, each with the reason. Two rejections of CONST-2 have no case to
probe: an IDENT `cvalue` whose lookup finds no const, and a dependency cycle. -/
def notProbed : List (String × String) :=
  let mapReason := "the draft's map Placement is `any but const item` (#459), so its verdict " ++
    "changes to acceptance; the verdict ledger records it"
  [ ("type9-neg-map-field", mapReason),
    ("type9-neg-map-box-content", mapReason),
    ("type9-neg-map-entry-value", mapReason),
    ("type9-neg-map-type-argument-in-a-result", mapReason),
    ("const2-neg-enum-not-const-eligible", "the draft admits an enum const item (#459), so its " ++
      "verdict changes to acceptance; the verdict ledger records it") ]

/-! ## CONST-2's evaluation -/

/-- `struct Window { width: u64, height: u64 }`. -/
def windowDecls : List (String × Decl) := [("Window", { fields := [fld "width" u64, fld "height" u64] })]

def window (w h : Int) : CValue := .construct (prog "Window") none ["width", "height"] [.num w u64, .num h u64]

-- An IDENT names a const only at a type whose Parts cell is `none`: a struct
-- const takes its construction, so `const b: Window = a;` defines no value.
#guard match judgeConst2 (Inventory.of windowDecls)
    { items := [{ name := "a", ty := prog "Window", value := window 3 2 },
      { name := "b", ty := prog "Window", value := .ident "a" }], resolved := [("b", "a")] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.ident "a") _)) _ => true
  | _ => false
-- An IDENT at an integer type names a const of exactly that type.
#guard (judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u8, value := .num 4 u8 }, { name := "b", ty := u8, value := .ident "a" }],
      resolved := [("b", "a")] }).accepts
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u32, value := .num 4 u32 }, { name := "b", ty := u8, value := .ident "a" }],
      resolved := [("b", "a")] } with
  | .reject "CONST-2" .semantic "cvalue" _ _ => true
  | _ => false
-- A const of another module that the lookup sees has its value, so a const
-- naming it is defined.
#guard (judgeConst2 (Inventory.of [])
    { items := [{ name := "x", ty := u8, value := .ident "limit" }], resolved := [("x", "limit")],
      visible := [("limit", u8, .int 8 false 4)] }).accepts
-- An IDENT no lookup resolves is refused in the resolution stage, its payload
-- naming the origins of the consts of its spelling not visible there, or,
-- where there is none, the classes of the visible declarations of it.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "x", ty := u8, value := .ident "limit" }], hidden := [("limit", "app::limits")] } with
  | .reject "CONST-2" .resolution "IDENT" (.lookup "limit" "value" "const" (.origins ["app::limits"])) (some .given) =>
    true
  | _ => false
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "x", ty := u8, value := .ident "limit" }], declared := [("limit", "function")] } with
  | .reject "CONST-2" .resolution "IDENT" (.lookup "limit" "value" "const" (.classes ["function"])) _ => true
  | _ => false
-- A float const is accepted with its literal's value rounded to its format:
-- `1.5_f64` is 0x3FF8000000000000, and `0.1_f32` rounds to 0x3DCCCCCD; a float
-- literal at an integer type, or of another width, defines no value.
#guard (judgeConst2 (Inventory.of []) { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }] }).accepts
#guard match evalConsts (Inventory.of []) [] [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }] with
  | [(_, _, .float 64 0x3FF8000000000000)] => true
  | _ => false
#guard match evalConsts (Inventory.of []) [] [{ name := "f", ty := .float 32, value := .floatLit "0.1" 32 }] with
  | [(_, _, .float 32 0x3DCCCCCD)] => true
  | _ => false
#guard match evalConsts (Inventory.of []) [] [{ name := "f", ty := f64, value := .floatLit "-0.0" 64 }] with
  | [(_, _, .float 64 0x8000000000000000)] => true
  | _ => false
#guard match evalConsts (Inventory.of []) [] [{ name := "f", ty := f64, value := .floatLit "6.022e23" 64 }] with
  | [(_, _, .float 64 0x44DFE154F457EA13)] => true
  | _ => false
-- `16777217.0_f32`, 2^24 + 1, lies halfway between 2^24 and 2^24 + 2 and takes
-- the even one, 2^24, 0x4B800000; ties away from zero would give 0x4B800001.
#guard match evalConsts (Inventory.of []) [] [{ name := "f", ty := .float 32, value := .floatLit "16777217.0" 32 }] with
  | [(_, _, .float 32 0x4B800000)] => true
  | _ => false
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 32 }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.floatLit "1.5" 32) _)) _ => true
  | _ => false
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "n", ty := u32, value := .floatLit "1.5" 64 }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.floatLit "1.5" 64) _)) _ => true
  | _ => false
-- The first const in item order on a dependency cycle.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u8, value := .ident "b" }, { name := "b", ty := u8, value := .ident "a" }],
      resolved := [("a", "b"), ("b", "a")] } with
  | .reject "CONST-2" .semantic "const item" (.constCondition (.cycle "a")) _ => true
  | _ => false

/-! ## Facts the summaries and the layout ceilings hold -/

/-- `enum List { Cons(next: Box<List>), Nil }`. -/
def listDecls : List (String × Decl) :=
  [("List",
    { kind := .enum,
      variants := [{ name := "Cons", fields := [fld "next" (box (prog "List"))] }, { name := "Nil" }] })]

-- A recursive enum through a cell has drop: its owned parts, `List` and
-- `Box<List>`, each have drop by their own rows. A reading of "by parts" that
-- asks each part to have drop before the type does would find no part to
-- start from and refuse it. It is not copy, as `Box` is `nocopy`.
#guard decideDrop (Inventory.of listDecls) [] (prog "List")
#guard !decideCopy (Inventory.of listDecls) [] (prog "List")
#guard decideEq (Inventory.of listDecls) [] (prog "List") == false

/-- `struct S<T> { b: Box<S<Box<T>>> }`, whose instances' owned parts are
infinitely many types. -/
def nestDecls : List (String × Decl) :=
  [("S", { tparams := [.none], fields := [fld "b" (box (prog "S" [box (.param 0)]))] })]

-- The iteration ends at a fixed point of its round, and decides the
-- instances.
#guard round dropFollow (Inventory.of nestDecls) (summaries dropFollow (Inventory.of nestDecls)) ==
  summaries dropFollow (Inventory.of nestDecls)
#guard round copyFollow (Inventory.of nestDecls) (summaries copyFollow (Inventory.of nestDecls)) ==
  summaries copyFollow (Inventory.of nestDecls)
#guard decideDrop (Inventory.of nestDecls) [] (prog "S" [u8])
#guard !decideCopy (Inventory.of nestDecls) [] (prog "S" [u8])
-- `T` is no owned part of `S<T>`: it is only an argument of the parts' types,
-- `Box<S<Box<T>>>`, `S<Box<T>>` and so on, never a part itself. So the
-- generic form has drop whatever its bound, which only the least fixed point
-- gives; a round that starts from every parameter reached would keep it.
#guard decideDrop (Inventory.of nestDecls) [.none] (prog "S" [.param 0])

/-- `struct R<T> { b: Box<R<Box<T>>>, v: T }`: the same recursion, with the
parameter itself an owned part. -/
def nestValueDecls : List (String × Decl) :=
  [("R", { tparams := [.none], fields := [fld "b" (box (prog "R" [box (.param 0)])), fld "v" (.param 0)] })]

-- The parameter is reached, so the generic form has drop only with a bound
-- that grants it, and each instance as its argument has drop.
#guard round dropFollow (Inventory.of nestValueDecls) (summaries dropFollow (Inventory.of nestValueDecls)) ==
  summaries dropFollow (Inventory.of nestValueDecls)
#guard !decideDrop (Inventory.of nestValueDecls) [.none] (prog "R" [.param 0])
#guard decideDrop (Inventory.of nestValueDecls) [.drop] (prog "R" [.param 0])
#guard decideDrop (Inventory.of nestValueDecls) [] (prog "R" [u8])
#guard !decideDrop (Inventory.of nestValueDecls) [] (prog "R" [.named (.host "std::fs::ReadFile") [] [] []])

/-- `nodrop struct Guard { b: Box<u8> }`, `struct Wrap { g: Guard }`,
`nodrop struct Seal { g: Guard }` and `struct Plain { v: u8 }`. -/
def nodropDecls : List (String × Decl) :=
  [("Guard", { modifier := .nodrop, fields := [fld "b" (box u8)] }),
   ("Wrap", { fields := [fld "g" (prog "Guard")] }),
   ("Seal", { modifier := .nodrop, fields := [fld "g" (prog "Guard")] }),
   ("Plain", { fields := [fld "v" u8] })]

-- The Drop cell chapter 7 reads keeps TYPE-12's declaration test apart from
-- its parts test: `Guard` declares `nodrop`, `Wrap` lacks drop only through
-- its part, `Seal` both declares it and owns a part without drop, where the
-- declaration decides, and `Plain` has drop.
#guard L3.dropStatusOf (Inventory.of nodropDecls) (prog "Guard") == .declaredNodrop
#guard L3.dropStatusOf (Inventory.of nodropDecls) (prog "Wrap") == .unavailable
#guard L3.dropStatusOf (Inventory.of nodropDecls) (prog "Seal") == .declaredNodrop
#guard L3.dropStatusOf (Inventory.of nodropDecls) (prog "Plain") == .allowed

-- op9-neg-inline-run-boundary-plus-one: `Slots<u64, 2>` has stride ceiling
-- twenty-four, two `u64` slots and the length word.
#guard (layoutOf (Inventory.of []) (sized "Slots" u64 2)).map strideCeiling == some 24
#guard layoutOf (Inventory.of []) (sized "Slots" u64 2) == some (24, 8)

-- A zero-capacity array is admitted as a const's type, and its release does
-- no work, as no element exists; one element of a cell type makes it work.
#guard decideConstAdmitted (Inventory.of listDecls) (sized "Array" u64 0)
#guard !decideReleaseWorks (Inventory.of []) [] (sized "Array" (box u8) 0)
#guard decideReleaseWorks (Inventory.of []) [] (sized "Array" (box u8) 1)

-- TYPE-9: a runtime-capacity shape is placed only as a cell's content.
#guard decidePlacement (Inventory.of []) (box (Ty.prelude "Slots" [u8])) .binding
#guard !decidePlacement (Inventory.of []) (Ty.prelude "Slots" [u8]) .binding

-- CONST-2: an integer literal defines a value only of the type its suffix
-- names, so `const a: u16 = 5_u8;` is refused and `5_u16` defines it.
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "a", ty := .int 16 false, value := .num 5 u8 }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.num 5 _) _)) _ => true
  | _ => false
#guard (judgeConst2 (Inventory.of []) { items := [{ name := "a", ty := .int 16 false, value := .num 5 (.int 16 false) }] }).accepts
-- A list for a `u8` after a float const is refused.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }, { name := "n", ty := u8, value := .list [.num 1 u8] }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.list _) _)) _ => true
  | _ => false
-- `const n: u8 = f;` names an `f64` const, which a `u8` const's IDENT may not,
-- whatever its value.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }, { name := "n", ty := u8, value := .ident "f" }],
      resolved := [("n", "f")] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.ident "f") _)) _ => true
  | _ => false
-- An IDENT naming a float const of its own type takes its value.
#guard match evalConsts (Inventory.of [])  []
    [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }, { name := "g", ty := f64, value := .ident "f" }] with
  | [_, (_, _, .float 64 0x3FF8000000000000)] => true
  | _ => false

/-- `struct D1<T> { f: D2<D2<T>> }` to `struct D11<T> { f: D12<D12<T>> }`, and
`struct D12<T> { f: T }`: reaching `T` from `D1<T>` descends 2^12 fields. -/
def deepChainDecls : List (String × Decl) :=
  (List.range 12).map fun i =>
    if i + 1 < 12 then
      (s!"D{i + 1}", ({ tparams := [.none], fields := [fld "f" (prog s!"D{i + 2}" [prog s!"D{i + 2}" [.param 0]])] } : Decl))
    else (s!"D{i + 1}", ({ tparams := [.none], fields := [fld "f" (.param 0)] } : Decl))

-- TYPE-9 names the refused part however deep it lies: `Slots<u8>` at the
-- field of `D12`, whose Placement cell admits only a cell's content.
#guard match judgeType9 (Inventory.of deepChainDecls) [⟨.value (prog "D1" [Ty.prelude "Slots" [u8]]), .binding, .type⟩] with
  | .reject "TYPE-9" .semantic "type" (.placement t .field [.cellContent]) _ => t == Ty.prelude "Slots" [u8]
  | _ => false

/-- `struct Pair<A, B> { first: B; second: A }`, a recursive `Chain` whose
first field returns to it, and `Late`, whose first field is refused at a deeper
level than its second. -/
def misplacedDecls : List (String × Decl) :=
  [("Pair", { tparams := [.none, .none], fields := [fld "first" (.param 1), fld "second" (.param 0)] }),
   ("Chain", { fields := [fld "next" (box (prog "Chain")), fld "own" (Ty.prelude "Ring" [u8])] }),
   ("Deep", { fields := [fld "inner" (prog "Pair" [u8, Ty.prelude "Slots" [u8]])] }),
   ("Late", { fields := [fld "deep" (prog "Deep"), fld "own" (Ty.prelude "Ring" [u8])] }),
   ("Either", { kind := .enum, variants := [⟨"One", [fld "a" u8]⟩, ⟨"Two", [fld "b" (Ty.prelude "Ring" [u8]), fld "c" (Ty.prelude "Slots" [u8])]⟩] })]

/-- The type TYPE-9 reports for a value of `t` at a binding, and its place. -/
def reported (t : Ty) : Option (Ty × ValuePlace) :=
  match judgeType9 (Inventory.of misplacedDecls) [⟨.value t, .binding, .type⟩] with
  | .reject "TYPE-9" .semantic "type" (.placement u s _) _ => some (u, s)
  | _ => none

-- TYPE-9 reports the first refused part in the order of the declaration's
-- fields, not in that of the type arguments: `second` takes `A`, after
-- `first`, which takes `B`.
#guard reported (prog "Pair" [Ty.prelude "Slots" [u8], Ty.prelude "Ring" [u8]]) == some (Ty.prelude "Ring" [u8], .field)
#guard reported (prog "Pair" [Ty.prelude "Ring" [u8], Ty.prelude "Slots" [u8]]) == some (Ty.prelude "Slots" [u8], .field)
#guard reported (prog "Pair" [Ty.prelude "Slots" [u8], u8]) == some (Ty.prelude "Slots" [u8], .field)
-- A part's own parts come before the next part, though the next one is
-- refused at fewer steps.
#guard reported (prog "Late") == some (Ty.prelude "Slots" [u8], .field)
-- A type refused itself is reported, not its element.
#guard reported (Ty.prelude "Ring" [Ty.prelude "Slots" [u8]]) == some (Ty.prelude "Ring" [Ty.prelude "Slots" [u8]], .binding)
-- A recursive type's first part gives nothing new when it returns to it.
#guard reported (prog "Chain") == some (Ty.prelude "Ring" [u8], .field)
-- An enum's payload fields stand in the order of its variants.
#guard reported (prog "Either") == some (Ty.prelude "Ring" [u8], .payloadField)
#guard reported (prog "Pair" [u8, box (Ty.prelude "Ring" [u8])]) == none

end TypeProbe
