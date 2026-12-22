import Whitefoot.DeclaredInvariants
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
carried invariants whose terms differ. The last section compares each carried
clause that part L8 reads (`Lifted.clause`) with the walk of `Carried.lean`
on values that hold and break it.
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
  { kind := .struct, name := "Gauge", site := cat 2 40, generic := true,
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

def inv : Inventory :=
  Inventory.of
    [("Gauge", { tparams := [Bound.none], cparams := 1,
                 fields := [{ name := "level", ty := Ty.u64 }, { name := "limit", ty := .param 0 }] }),
     ("Rack", { fields := [{ name := "small", ty := gauge Ty.u8 4 },
                           { name := "large", ty := gauge (.int 32 true) 9 }] })]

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

end DeclaredProbe
