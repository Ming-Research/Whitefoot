import Whitefoot.DeclaredInvariants
import Whitefoot.StateAcceptance
import Fixtures.Modules
import Fixtures.Chapter6
import Fixtures.RelRead
import Fixtures.CarriedLimit

/-!
# Probes of the carried set of a program's own declarations

The table of invariants is read from a source text through part L2's front
end, beside the declaration view the part L13 fixtures write by hand. The
struct is generic: one of its invariants names its const parameter and one
its type parameter, so an instance that kept either name, or read another
instance's argument, fails here. Two instances of it in one struct give two
carried invariants whose terms differ. The next section compares each carried
clause that part L8 reads (`Lifted.clause`) with the walk of `Carried.lean`
on values that hold and break it. The last one gives part L8 the carried set
of the same table (`CarryInputs.stateSetting`) and reads it back at a
function's entry, at a call, at an exit and in an atomic statement's block.
-/

namespace DeclaredProbe

open Kernel Kernel.Modules.Fixtures
open RelReadProbe (n u)

def src : String :=
  "struct Gauge<T: Int, const n: u64> {\n" ++
  "  level: u64;\n" ++
  "  limit: T;\n" ++
  "  invariant under(g): g.level < n;\n" ++
  "  invariant narrow(g): cvt.defined::<T, u8>(g.limit);\n" ++
  "  invariant (g): forall below(k in 0_u64..n): k <= g.level;\n" ++
  "}\n"

def treeOf (s : String) : Option Tree :=
  match judgeRecord .source (bytesOf s) with
  | .derived t _ => some t
  | _ => none

def gaugeView : Modules.DeclView :=
  { kind := .struct, name := "Gauge", site := cat 2 40,
    header := { generics := [{ name := "T", bound := some "Int" },
      { name := "n", kind := "const", ty := tyP "u64" }] },
    fields := [{ name := "level", ty := tyP "u64", site := cat 20 25 },
      { name := "limit", ty := tyN "T", site := cat 26 30 }] }

def program : Modules.Program := constructed [.decl gaugeView]

def table? (s : String) : Option InvariantTable :=
  InvariantTable.ofProgram fixtureParams l3Fixture program fun f =>
    if f == constructedFile then treeOf s
    -- The program's other struct, of the module its `main` names.
    else if f == processFile then treeOf "public struct ExitStatus {\n}\n"
    else none

def table : InvariantTable := (table? src).getD []

def gauge (t : Ty) (k : Nat) : Ty := .named (.program Kernel.bundleModule "Gauge") [t] [.lit k] []

def level : Term := .field (n "g") "level"

/-- The three invariants at an instance, written by hand. -/
def expected (t : String) (k : Int) : List TypeInvariant :=
  [.rel "under" "g" (.cmp .lt level (u k)),
   .rel "narrow" "g" (.bare (.row "cvt.defined" [t, "u8"] (.cons (.field (n "g") "limit") .nil))),
   .range "g"
     { name := "below", binders := [{ var := "k", lo := u 0, hi := u k }], guards := [],
       concl := [.cmp .le (n "k") level] }]

#guard (treeOf src).isSome
#guard (table.lookup (.program Kernel.bundleModule "Gauge")).map
    (fun e => (e.typeParams, e.constParams, e.invariants.length)) == some (["T"], [("n", 64, false)], 3)
#guard table.at (gauge Ty.u8 4) == expected "u8" 4
#guard table.at (gauge (.int 32 true) 9) == expected "i32" 9
-- A type that is no declared struct declares none.
#guard table.at Ty.u64 == [] && table.at (Ty.prelude "Box" [gauge Ty.u8 4]) == []
-- A program with no tree for the declaration has no table: none is left out.
#guard (InvariantTable.ofProgram fixtureParams l3Fixture program fun _ => none).isNone
#guard (table? "struct Other {\n  level: u64;\n}\n").isNone

/-! ## The carried set of a struct that holds two instances -/

def rack : Ty := .named (.program Kernel.bundleModule "Rack") [] [] []

/-- A struct that holds a gauge in a field, one below a payload, some below a
subscript, and some below a payload and then a subscript. -/
def shelf : Ty := .named (.program Kernel.bundleModule "Shelf") [] [] []

/-- `Array<t, 3>`. -/
def row (t : Ty) : Ty := Ty.prelude "Array" [t] [.lit 3]

def inv : Inventory :=
  Inventory.of
    [("Gauge", { tparams := [Bound.none], cparams := 1,
                 fields := [{ name := "level", ty := Ty.u64 }, { name := "limit", ty := .param 0 }] }),
     ("Rack", { fields := [{ name := "small", ty := gauge Ty.u8 4 },
                           { name := "large", ty := gauge (.int 32 true) 9 }] }),
     ("Shelf", { fields := [{ name := "main", ty := gauge Ty.u8 4 },
                            { name := "spare", ty := Ty.option (gauge Ty.u8 4) },
                            { name := "bank", ty := row (gauge (.int 32 true) 9) },
                            { name := "crate", ty := Ty.option (row (gauge Ty.u8 4)) }] })]

def base : RelSetting := CarryLimitProbe.baseOf Ty Ty.u64 fun _ _ => none

def inputs : CarryInputs base :=
  CarryInputs.ofDeclared base id id inv table
    [rack, gauge Ty.u8 4, gauge (.int 32 true) 9, Ty.u8, Ty.int 32 true, Ty.u64] fun _ _ => []

/-- Each carried invariant's path, its place among its type's, and itself. -/
def rows (t : Ty) : List (List Nat × Nat × TypeInvariant) :=
  (carried base inputs t).map fun c => (c.places, c.rank, c.inv)

#guard rows rack ==
  ((expected "u8" 4).zipIdx.map fun (i, k) => ([0], k, i)) ++
    ((expected "i32" 9).zipIdx.map fun (i, k) => ([1], k, i))
#guard (carryLimitRejection inputs [("parameter 0", rack)]).isNone

/-! ## A range reference's elements carry their invariants

Part L7 reads a reference kind as a type with a referent, and part L3 has no
such type, so three names stand for the kinds `&[T]`, `&Run<T>` and `&T`. -/

def refTo (kind : String) (t : Ty) : Ty := .named (.program Kernel.bundleModule kind) [t] [] []

def referentOf : Ty → Option Ty
  | t@(.named _ [e] _ _) =>
    if t == refTo "Range" e then some (Ty.run false e)
    else if t == refTo "Pages" e then some (Ty.run true e)
    else if t == refTo "Ref" e then some e
    else none
  | _ => none

def kinds : RelSetting :=
  { CarryLimitProbe.baseOf Ty Ty.u64 (fun _ _ => none) with referent := referentOf }

def small : Ty := gauge Ty.u8 4

def kindInputs : CarryInputs kinds :=
  CarryInputs.ofDeclared kinds id id inv table
    [small, Ty.prelude "Segments" [small], Ty.run false small, Ty.run true small, Ty.u8, Ty.u64] fun _ _ => []

/-- A function that writes its one parameter `xs: t` and returns a `u64`. -/
def takes (t : Ty) : PlaceCtx kindInputs.setting :=
  { params := [("xs", t)], written := ["xs"], results := [("r", Ty.u64)] }

/-- What a parameter `xs: t` owes and gives: each invariant's path and place
among its type's, as a requirement and then as a postcondition. -/
def owedOf (t : Ty) : List (List Nat × Nat × PlaceKind) :=
  (invariantPositions kindInputs.setting (takes t)).map fun (_, c, k) => (Lifted.places c, Lifted.rank c, k)

def both (l : List (List Nat × Nat)) : List (List Nat × Nat × PlaceKind) :=
  [PlaceKind.requirement, .postcondition].flatMap fun k => l.map fun (p, r) => (p, r, k)

-- The run a range reference names carries each element's three, below one
-- subscript, whichever of the two forms it has.
#guard owedOf (refTo "Range" small) == both [([0], 0), ([0], 1), ([0], 2)]
#guard owedOf (refTo "Pages" small) == both [([0], 0), ([0], 1), ([0], 2)]
-- A plain reference to one element carries the element's own three, and one to
-- a `Segments` the two with no bound variable, through two subscripts.
#guard owedOf (refTo "Ref" small) == both [([], 0), ([], 1), ([], 2)]
#guard owedOf (refTo "Ref" (Ty.prelude "Segments" [small])) == both [([0, 0], 0), ([0, 0], 1)]
-- The limit is judged at the run.
#guard (boundaryTypes kindInputs.setting (takes (refTo "Range" small))).any fun q => (show Ty from q.2) == Ty.run false small
#guard (carried kinds kindInputs (Ty.run false small)).map Lifted.places == [[0], [0], [0]]

/-! ## The clause part L8 reads -/

open CarryProbe (T)

/-- The clause with a bound variable that ranges over every integer cut to
the few values the probes' stores have. -/
def cut : Stated → Stated
  | .rel r => .rel r
  | .range c =>
    .range { c with
      binders := c.binders.map fun b =>
        match b.lo with
        | .sub .. => { b with lo := .lit 64 false 0, hi := .lit 64 false 8 }
        | _ => b }

/-- The carried clauses of a type decided over a root that holds `v`. -/
def clauses (ty : T) (v : Owned) : List Bool :=
  (carried CarryProbe.base CarryProbe.inputs ty).map fun c =>
    decideStated CarryProbe.setting (CarryProbe.frameOf ty v)
      (cut (c.clause.2.substMany [(c.clause.1, .name "x")]))

/-- The walk's answers on the same list. -/
def walks (ty : T) (v : Owned) : List Bool :=
  (carried CarryProbe.base CarryProbe.inputs ty).map fun c =>
    decideWalk CarryProbe.setting CarryProbe.tPresent (CarryProbe.frameOf ty v) (.name "x") c

def agree (ty : T) (v : Owned) (answers : List Bool) : Bool :=
  clauses ty v == answers && walks ty v == answers

open CarryProbe in
#guard agree .window good [true, true] && agree .window bad [false, true]
open CarryProbe in
#guard agree (.arr .window) windows [false, true]
open CarryProbe in
#guard agree (.arr .window) (arrOf [good, good]) [true, true]
open CarryProbe in
#guard agree (.arr (.arr .window)) grid [false, true]
open CarryProbe in
#guard agree (.arr .zeroes) zeroesArr [false] &&
  agree (.arr .zeroes) (arrOf [zeroesV [0], zeroesV [0, 0]]) [true]
-- `None` holds no `Zeroes`: the range end under its payload is not defined,
-- and the invariant holds.
open CarryProbe in
#guard agree (.opt .zeroes) noneV [true] && agree (.opt .zeroes) (someV (zeroesV [0, 0])) [true] &&
  agree (.opt .zeroes) (someV (zeroesV [0, 3])) [false]
open CarryProbe in
#guard agree (.opt .window) noneV [true, true] && agree (.opt .window) (someV bad) [false, true]
open CarryProbe in
#guard agree .twin (.agg false 0 (Parts.ofList [some (someV bad), some good])) [true, true, true, false, true]

/-! ## Part L8 over the carried set of the program -/

def partOf (ts : List Ty) (cs : List CArg) (fs : List FnTy) (l : List Field) (f : String) :
    Option (Nat × Ty) :=
  (l.zipIdx.find? (·.1.name == f)).map fun (x, i) => (i, x.ty.subst ts cs fs)

def fieldOf : Ty → String → Option (Nat × Ty)
  | t@(.named _ ts cs fs), f => (inv.declOf t).bind fun d => partOf ts cs fs d.fields f
  | _, _ => none

def payloadOf : Ty → String → String → Option (Nat × Ty)
  | t@(.named _ ts cs fs), v, f =>
    ((inv.declOf t).bind fun d => d.variants.find? (·.name == v)).bind fun x => partOf ts cs fs x.fields f
  | _, _, _ => none

/-- The declared fields and payload fields of a type, each with its type. -/
def stepsOf : Ty → List (SStep × Ty)
  | t@(.named _ ts cs fs) =>
    match inv.declOf t with
    | some d => (d.fields.map fun x => (SStep.field x.name, x.ty.subst ts cs fs)) ++
        d.variants.flatMap fun v => v.fields.map fun x => (SStep.payload v.name x.name, x.ty.subst ts cs fs)
    | none => []
  | _ => []

def variantsOf (t : Ty) : Option (List String) :=
  match inv.variantNames t with
  | some [] => none
  | r => r

-- The variant of `Bool` at the tag of each truth value.
#guard [true, false].all fun b =>
  ((variantsOf Ty.bool).bind fun vs => (Owned.bool b).tag?.bind fun k => vs[k]?) ==
    some (if b then "True" else "False")

def namedTy (x : String) : Option Ty := [Ty.u8, .int 32 true, Ty.u64].find? (·.text == x)

/-- The one row the program's invariants apply, `cvt.defined::<T, U>`. -/
def queryTy (r : String) (ts args : List Ty) : Option Ty :=
  if r == "cvt.defined" && ts.length == 2 && args == ts.take 1 then some Ty.bool else none

/-- Part L7's setting over the program's own types, whose carried set is not
filled in. No value is read here, so what a value is stays empty. -/
def typesOnly : RelSetting :=
  { CarryLimitProbe.baseOf Ty Ty.u64 fieldOf with
    named := namedTy
    int := Ty.int
    isInteger := Ty.isInteger
    variants := variantsOf
    payloadField := payloadOf
    element := elementType inv
    hasMeasure := fun t m => m == "len" && (elementType inv t).isSome
    rowType := queryTy
    rowTotal := fun r _ => r == "cvt.defined"
    rowQuery := fun r => r == "cvt.defined" }

def bare : StateSetting :=
  { toRelSetting := typesOnly
    truth := Ty.bool
    typed := fun _ _ => false
    range := fun _ => none
    rowCmp := fun _ => none
    rowTruth := fun _ => none
    rowFacts := fun _ _ _ => []
    apply := fun _ _ => none
    measureFacts := fun _ _ _ _ => []
    constBounds := fun _ => none
    rowPaths := fun _ _ => []
    rowWrites := fun _ => []
    component := fun f => [f]
    carriedClause := fun _ => ("g", .rel (.cmp .eq (u 0) (u 0)))
    theoryContra := fun _ => false
    theorySup := fun _ _ => none
    partSteps := stepsOf
    partDepth := 16 }

/-- The setting with the carried set of the table read from the source. -/
def program8 : StateSetting :=
  CarryInputs.stateSetting bare
    (CarryInputs.ofDeclared bare.toRelSetting id id inv table
      [shelf, gauge Ty.u8 4, gauge (.int 32 true) 9, Ty.option (gauge Ty.u8 4),
        row (gauge (.int 32 true) 9), row (gauge Ty.u8 4), Ty.option (row (gauge Ty.u8 4)),
        Ty.u8, .int 32 true, Ty.u64] fun _ _ => [])

def under (p : Term) (k : Int) : Rel := .cmp .lt (.field p "level") (u k)
def narrow (p : Term) (t : String) : Rel :=
  .bare (.row "cvt.defined" [t, "u8"] (.cons (.field p "limit") .nil))
def reaches (p : Term) : Rel := .cmp .le (n "k") (.field p "level")

/-- A bound variable over every value of an integer type. -/
def every (x : String) : Binder :=
  { var := x, lo := .sub (u 0) (u 9223372036854775808), hi := .add (u 18446744073709551615) (u 1) }

/-- `x` is in `[0, hi)`, as the guards of a variable over every value. -/
def within (x : String) (hi : Term) : List Rel := [.cmp .le (u 0) (n x), .cmp .lt (n x) hi]

/-- The twelve clauses a `Shelf` read as `t` carries, written by hand: a
shorter path first, then in field order. -/
def lifted (t : Term) : List Stated :=
  let main := Term.field t "main"
  let spare := Term.field t "spare"
  let one := Term.payload spare "Some" "value"
  let bank := Term.field t "bank"
  let slot := Term.index bank (n "#0")
  let crate := Term.field t "crate"
  let boxed := Term.payload crate "Some" "value"
  let inner := Term.index boxed (n "#0")
  let slots : Binder := { var := "#0", lo := u 0, hi := .measure bank "len" }
  let full (p : Term) : Rel := .isV p false "Some"
  let inside := full crate :: within "#0" (.measure boxed "len")
  [.rel (under main 4), .rel (narrow main "u8"),
   .range ⟨"below", [⟨"k", u 0, u 4⟩], [], [reaches main]⟩,
   .range ⟨"under", [], [full spare], [under one 4]⟩,
   .range ⟨"narrow", [], [full spare], [narrow one "u8"]⟩,
   .range ⟨"below", [every "k"], full spare :: within "k" (u 4), [reaches one]⟩,
   .range ⟨"under", [slots], [], [under slot 9]⟩,
   .range ⟨"narrow", [slots], [], [narrow slot "i32"]⟩,
   .range ⟨"below", [slots, ⟨"k", u 0, u 9⟩], [], [reaches slot]⟩,
   .range ⟨"under", [every "#0"], inside, [under inner 4]⟩,
   .range ⟨"narrow", [every "#0"], inside, [narrow inner "u8"]⟩,
   .range ⟨"below", [every "#0", every "k"], inside ++ within "k" (u 4), [reaches inner]⟩]

-- A guarded payload fact has no index to instantiate. The same shape
-- as a written forall still lacks its required bound variable [REL-5].
#guard match ((lifted (n "s"))[3]? : Option Stated) with
  | some (Stated.range c) =>
    let inv := TypeInvariant.range "s" c
    (typeInvariantFailure program8.toRelSetting { binder := some ("s", shelf) } [inv] inv).any
      (·.condition == 5)
  | _ => false

/-- `fn keep(s: Shelf) -> r: Shelf`, which writes no clause of its own. -/
def keep (σ : StateSetting) (ty : σ.Ty) : EntrySig σ :=
  { fn := "keep", params := [("s", ty, false)],
    contract := { params := ["s"], result := "r", requires := [], ensures := [] },
    ctx := { params := [("s", ty)], results := [("r", ty)] } }

/-- The obligations are these clauses, each owed as the type invariant of its
place in the list. -/
def owe (os : List Obligation) (ss : List Stated) : Bool :=
  os.length == ss.length && (os.zip ss).zipIdx.all fun ((o, s), i) =>
    match o with
    | .holds .typeInvariant j s' none => j == i && s' == s
    | _ => false

-- Entry: every lifted form is formed, and the entry state gains each clause.
#guard (keep program8 shelf).formed
#guard entryInvariants program8 (keep program8 shelf) == lifted (n "s")
#guard ((stateAtEntry program8 (keep program8 shelf)).facts.filter (·.source == .entry)).length == 12
-- A type whose payload has no variant to test, or whose array has no `len`,
-- forms no such clause: formation reads the guards and the ranges.
#guard !(keep { program8 with variants := fun _ => none } shelf).formed
#guard !(keep { program8 with hasMeasure := fun _ _ => false } shelf).formed

/-- A call `keep(move v)` whose result is `w`. -/
def callKeep : CallInfo program8 :=
  { callee := "keep", contract := (keep program8 shelf).contract, values := [("s", "v")],
    result := "w", resultTy := shelf, ctx := (keep program8 shelf).ctx, site := "call" }

def caller : State program8 := ({} : State program8).addValue "v" .own shelf

-- Call and exit: the parameter's invariants and the result's are one list.
#guard callKeep.formedIn caller
#guard owe (invariantsOwedAtCall program8 (keep program8 shelf) [n "v"]) (lifted (n "v"))
#guard owe (invariantsOwedAtExit callKeep) (lifted (n "r"))

/-- A derivation that derives every type invariant but the `j`th. -/
def allBut (j : Nat) (_ : State program8) : Obligation → Bool
  | .holds .typeInvariant i _ _ => i != j
  | _ => true

-- A call is rejected at the carried invariant its caller does not derive,
-- whichever it is, and at none where every one is derived.
#guard (List.range 12).all fun j =>
  match callRejection (allBut j) (some caller) [] callKeep with
  | some { site, obligation := .holds .typeInvariant i s none, .. } =>
    site == "call" && i == j && (lifted (n "call argument s"))[j]? == some s
  | some _ => false
  | none => false
#guard (callRejection (allBut 12) (some caller) [] callKeep).isNone

-- Shared state: each invariant of the state's type has a clause over the
-- value read, and the statement adds each as a fact where it takes hold of
-- the state, before its guard is evaluated.
#guard (program8.carries shelf).map (State.atomicInvariant? program8 shelf "v") == (lifted (n "v")).map some
#guard ((State.atomicEntry ({} : State program8) "state" "state 0" shelf "atomic").facts.filter
    (·.source == .atomic)).length == 12

end DeclaredProbe
