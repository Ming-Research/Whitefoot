import Whitefoot

/-!
# Probes of part L3 written as questions

Each probe writes out one conformance case's declarations and the facts the
judgments of TYPE-9 and OP-16 read, and gives the model's verdict.
`lake exe runs` compares each with the case's verdict in
`tests/conformance/manifest.jsonl` (`Runs.lean`): an acceptance with the kinds
`accept` and `run`, a rejection with `reject`, and, for TYPE-9, whose ids the
draft keeps, the rule a rejection names. An `==` the model refuses is
rejected by the operation table's agreement [OP-7, part L5], not by a rule of
this part, so an OP-16 probe compares no rule id; it compares the field its
repair names with the one the case's doc names.

These cases read facts of operation rows [OP-7, OP-11, OP-16, part L5]: the
places an exchange gives its operands and the operands an `==` compares,
which part L3 takes as parameters, so they are written here as the case
states them. The cases of TYPE-9, MSR-1 and CONST-2 that need no operation
row are programs the typing reads (`Fixtures/Chapter6.lean`). The `#guard`s
below hold facts of CONST-2's evaluation, the summaries and the layout
ceilings that a case's doc states.
-/

namespace TypeProbe

open Kernel

def u8 : Ty := .int 8 false
def u32 : Ty := .int 32 false
def u64 : Ty := .int 64 false
def f64 : Ty := .float 64

/-- A program's own nominal type. -/
def prog (n : String) (ts : List Ty := []) (cs : List CArg := []) : Ty := .named (.program bundleModule n) ts cs

/-- A prelude type written with a constant capacity. -/
def sized (n : String) (t : Ty) (k : Nat) : Ty := Ty.prelude n [t] [.lit k]

def box (t : Ty) : Ty := Ty.prelude "Box" [t]
def exitStatus : Ty := .named (.host "std::process::ExitStatus") [] []

/-- A field of a declaration. -/
def fld (name : String) (ty : Ty) : Field := { name, ty }

/-- One probe: a case's id, the model's verdict on what the probe writes out
of it, whether the rule id is compared, and whether the repair agrees with
the case's doc. -/
structure Probe where
  id : String
  verdict : Verdict
  compareRule : Bool := true
  repairAgrees : Bool := true

/-- The places of the prelude functions the cases call, written with their
parameters. -/
def boxSlotsNew : FnPlaces := [(box (Ty.prelude "Slots" [.param 0]), .result)]
def swapPlaces : FnPlaces := [(.param 0, .exchangeOperand), (.unit, .result)]
def placeBack : FnPlaces := [(.param 0, .valueParam), (.unit, .result)]
def exitStatusFn : List PlaceQuestion := [⟨.value u8, .valueParam, .type⟩, ⟨.value exitStatus, .result, .type⟩]

/-! ## TYPE-9 -/

def type9 (id : String) (own : List (String × Decl)) (qs : List PlaceQuestion) : Probe :=
  { id, verdict := judgeType9 (Inventory.of own) (declQuestions own ++ qs ++ exitStatusFn) }

/-- The cases of TYPE-9 whose type argument an exchange's operands supply:
the places an exchange gives its operands are its operation row's [OP-11,
part L5], which this part reads as a parameter, so these probes write them
out. The other cases of TYPE-9 and MSR-1 are programs (`Fixtures/Chapter6.lean`). -/
def type9Probes : List Probe :=
  [-- `swap(first: &small.inner, second: &large.inner)`: the operands supply `T`.
    type9 "type9-neg-runtime-slots-content-swap" []
      (instQuestions boxSlotsNew [u64] [] .targ ++
        [⟨.value (box (Ty.prelude "Slots" [u64])), .binding, .type⟩,
          ⟨.value (box (Ty.prelude "Slots" [u64])), .binding, .type⟩] ++
        instQuestions swapPlaces [Ty.prelude "Slots" [u64]] [] .call ++
        [⟨.value u64, .binding, .type⟩] ++ instQuestions placeBack [u64] [] .call),
    -- `apply::<fn swap::<Slots<u64>>>(...)`: the written argument of `swap`.
    type9 "type9-neg-function-actual-runtime-content-swap" []
      (instQuestions boxSlotsNew [u64] [] .targ ++
        [⟨.value (box (Ty.prelude "Slots" [u64])), .binding, .type⟩,
          ⟨.value (box (Ty.prelude "Slots" [u64])), .binding, .type⟩,
          ⟨.reference (Ty.prelude "Slots" [u64]), .valueParam, .type⟩,
          ⟨.reference (Ty.prelude "Slots" [u64]), .valueParam, .type⟩] ++
        instQuestions swapPlaces [Ty.prelude "Slots" [u64]] [] .targ) ]

/-! ## OP-16 -/

/-- A probe of an `==` whose operands have type `t`, and the repair part the
case's doc names, if it names one. -/
def op16 (id : String) (own : List (String × Decl)) (ctx : List Bound) (t : Ty) (repair : Option Ty := none) :
    Probe :=
  let v := eqVerdict (Inventory.of own) ctx t
  { id, verdict := v, compareRule := false,
    repairAgrees := repair.all fun r =>
      match v with
      | .reject _ _ _ _ (some (.eqPart part)) => part == r
      | _ => false }

def op16Probes : List Probe :=
  [ op16 "op16-neg-float-field" [("EqFloat", { fields := [fld "count" u32, fld "value" f64] })] []
      (prog "EqFloat") (some f64),
    op16 "op16-neg-box" [] [] (box u32),
    op16 "op16-neg-nocopy-struct" [("EqOwned", { modifier := .nocopy, fields := [fld "value" u32] })] []
      (prog "EqOwned"),
    op16 "op16-neg-nocopy-enum"
      [("PayloadEq",
        { kind := .enum, modifier := .nocopy,
          variants := [{ name := "PayloadEmpty" }, { name := "PayloadValue", fields := [fld "value" u32] }] })]
      [] (prog "PayloadEq"),
    op16 "op16-neg-generic-copy-bound" [] [.copy] (.param 0),
    op16 "op16-pos-equality-bool-parameters" [] [] Ty.bool,
    op16 "op16-pos-opaque-struct" [("EqHidden", { isOpaque := true, fields := [fld "value" u32] })] []
      (prog "EqHidden"),
    op16 "op16-pos-fieldless-opaque-struct" [("EqEmpty", { isOpaque := true })] [] (prog "EqEmpty") ]

/-- Every probe. -/
def probes : List Probe := type9Probes ++ op16Probes

/-- Cases of the probed rules that no probe writes out, each with the reason.
Two rejections of CONST-2 have no case to probe: an IDENT `cvalue` whose
lookup finds no const, and a dependency cycle. -/
def notProbed : List (String × String) :=
  let mapReason := "the draft's map Placement is `any but const item` (#459), so its verdict " ++
    "changes to acceptance; the verdict ledger records it"
  [ ("type9-neg-map-field", mapReason),
    ("type9-neg-map-box-content", mapReason),
    ("type9-neg-map-entry-value", mapReason),
    ("type9-neg-map-type-argument-in-a-result", mapReason),
    ("const2-neg-enum-not-const-eligible", "the draft admits an enum const item (#459), so its " ++
      "verdict changes to acceptance; the verdict ledger records it") ]

/-! ## Payloads and repairs -/

/-- The verdict of the probe of a case. -/
def verdictOf (id : String) : Verdict := ((probes.find? (·.id == id)).map (·.verdict)).getD .accept

-- OP-16's repair part travels in the verdict of OP-7's refusal.
#guard match verdictOf "op16-neg-float-field" with
  | .reject "OP-7" .semantic "operator" (.operands _) (some (.eqPart part)) => part == f64
  | _ => false

/-- `struct Window { width: u64, height: u64 }`. -/
def windowDecls : List (String × Decl) := [("Window", { fields := [fld "width" u64, fld "height" u64] })]

def window (w h : Int) : CValue := .construct (prog "Window") none ["width", "height"] [.num w u64, .num h u64]

-- An IDENT names a const only at a type whose Parts cell is `none`: a struct
-- const takes its construction, so `const b: Window = a;` defines no value.
#guard match judgeConst2 (Inventory.of windowDecls)
    { items := [{ name := "a", ty := prog "Window", value := window 3 2 },
      { name := "b", ty := prog "Window", value := .ident "a" }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.ident "a") _)) _ => true
  | _ => false
-- An IDENT at an integer type names a const of exactly that type.
#guard (judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u8, value := .num 4 u8 }, { name := "b", ty := u8, value := .ident "a" }] }).accepts
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u32, value := .num 4 u32 }, { name := "b", ty := u8, value := .ident "a" }] } with
  | .reject "CONST-2" .semantic "cvalue" _ _ => true
  | _ => false
-- A const of another module that the lookup sees has its value, so a const
-- naming it is defined.
#guard (judgeConst2 (Inventory.of [])
    { items := [{ name := "x", ty := u8, value := .ident "limit" }],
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
-- A float const gets no verdict, as the machine holds no float value; a float
-- literal at an integer type defines no value.
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }] } with
  | .outside _ => true
  | _ => false
#guard match judgeConst2 (Inventory.of []) { items := [{ name := "n", ty := u32, value := .floatLit "1.5" 64 }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.floatLit "1.5" 64) _)) _ => true
  | _ => false
-- The first const in item order on a dependency cycle.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "a", ty := u8, value := .ident "b" }, { name := "b", ty := u8, value := .ident "a" }] } with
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
#guard !decideDrop (Inventory.of nestValueDecls) [] (prog "R" [.named (.host "std::fs::ReadFile") [] []])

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
-- A float const the model cannot judge hides no rejection it can: a list for
-- a `u8` after it is refused.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }, { name := "n", ty := u8, value := .list [.num 1 u8] }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.list _) _)) _ => true
  | _ => false
-- Nor does it hide an IDENT that names it at another type: `const n: u8 = f;`
-- names an `f64` const, which a `u8` const's IDENT may not, whatever its value.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }, { name := "n", ty := u8, value := .ident "f" }] } with
  | .reject "CONST-2" .semantic "cvalue" (.constCondition (.noValue (.ident "f") _)) _ => true
  | _ => false
-- An IDENT naming a float const of its own type is the float half: no verdict.
#guard match judgeConst2 (Inventory.of [])
    { items := [{ name := "f", ty := f64, value := .floatLit "1.5" 64 }, { name := "g", ty := f64, value := .ident "f" }] } with
  | .outside _ => true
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

end TypeProbe
