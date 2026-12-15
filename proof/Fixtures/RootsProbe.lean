import Fixtures.Chapter6Testing

/-!
# Research probe for #1272: type roots that take no place

Each program below is accepted by the model's check, its entry `main` has no
type argument and asks no nominal demand, and `main`'s typed view holds the
type of a value its body evaluates and binds to nothing. Each guard states a
fact the model gives now: the verdict, that the type is among the view's
types, and that a type one step below it refuses the place it takes there, so
`PlacementHolds` fails at every place and the type is not `Stored`.

The draft rejects the first three programs by TYPE-9's instance clause
(spec/next/kernel-spec.md:883, rejection at the written `targ`, line 888).
The fourth shows that `SuccessfulRootsHold` quantifies over every operation
table. This file is research evidence and is removed after its run.
-/

namespace Kernel.Modules.Fixtures.RootsProbe

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

/-- `Array<u8>`, the form written without its capacity, whose Placement cell
admits only the content of a cell. -/
def arrayU8 : Ty := Ty.prelude "Array" [Ty.u8]

def arrayW : TyW := tyN "Array" [tyP "u8"]

/-- A program's verdict under an operation table `l3`. -/
def runWith (l3 : Kernel.L3Params) (p : Program) : Verdict :=
  check fixtureParams (selectFor p) (Kernel.chapter6Judgments fixtureParams l3)
    (perFunction (Kernel.chapter6InstanceCheck fixtureParams l3)) fixtureSupplied (p.typed fixtureParams l3)

/-- The types the typed view gives the function `fn`. -/
def viewTypes (l3 : Kernel.L3Params) (p : Program) (fn : String) : List TyRef :=
  (p.typed fixtureParams l3).records.flatMap fun (_, r) => r.items.flatMap fun
    | .decl d => if d.name == fn then d.types else []
    | _ => []

/-- `t` holds `child` one step below it at `place`, and `child`'s row refuses
that place: no place admits `t` with all its parts. -/
def refusedBelow (l3 : Kernel.L3Params) (p : Program) (t child : Ty) (place : ValuePlace) : Bool :=
  let inv := Inventory.ofProgram fixtureParams l3 p
  (placeStepTys inv t).any (fun (u, s) => u == child && s == place) &&
    !(rowOf inv child).placement.admits place

/-! ## A construction of a prelude enum that is matched and never bound -/

/-- `match None::<Array<u8>>() { None => {} Some => {} }` in `main`. -/
def noneArray : Program :=
  constructed [mainWith
    [stmt (.matchS (.call { callW (here "None") (cat 802 830) with bare := [arrayW] })
        [{ head := .variant "None" [] false, inner := 0, site := cat 832 840 },
         { head := .variant "Some" [] false, inner := 1, site := cat 841 850 }])
      (cat 800 851)]]

#guard runProbe noneArray == .accept
#guard (viewTypes l3Fixture noneArray "main").contains ((Ty.option arrayU8).toTyRef 0)
#guard refusedBelow l3Fixture noneArray (Ty.option arrayU8) arrayU8 .payloadField

/-! ## A prelude function's result released by an expression statement -/

/-- `slots_new::<Array<u8>, 4>();` in `main`. -/
def slotsOfArrays : Program :=
  constructed [mainWith [callStmt "slots_new" [arrayW, cTerm (.num 4)] 800]]

def slotsTy : Ty := Ty.prelude "Slots" [arrayU8] [.lit 4]

#guard runProbe slotsOfArrays == .accept
#guard (viewTypes l3Fixture slotsOfArrays "main").contains (slotsTy.toTyRef 0)
#guard refusedBelow l3Fixture slotsOfArrays slotsTy arrayU8 .element

/-! ## An operation whose written type argument is its result type -/

/-- `let x = 1_u8; cvt::<Option<Array<u8>>>(x);` in `main`. -/
def convertToOption : Program :=
  constructed [mainWith
    [stmt (.letE "x" (.atom (lit "1" "u8" (cat 808 812)))) (cat 800 813),
     stmt (.call (callW (here "cvt") (cat 814 850) [("", rd "x" (cat 845 846))] [tyN "Option" [arrayW]]))
       (cat 814 851)]]

#guard runProbe convertToOption == .accept
#guard (viewTypes l3Fixture convertToOption "main").contains ((Ty.option arrayU8).toTyRef 0)
#guard refusedBelow l3Fixture convertToOption (Ty.option arrayU8) arrayU8 .payloadField

/-! ## An operation table whose row gives a run -/

/-- The fixture's table with every row's result a run of `u8`, a reference
kind's referent, whose Placement cell is `none`. -/
def runTable : Kernel.L3Params := { l3Fixture with opResult := fun _ _ _ => some (.run false Ty.u8) }

/-- `let a = 1_u8; iadd(a, a);` in `main`. -/
def addOfRun : Program :=
  constructed [mainWith
    [stmt (.letE "a" (.atom (lit "1" "u8" (cat 808 812)))) (cat 800 813),
     stmt (.call (callW (here "iadd") (cat 814 830) [("", rd "a" (cat 819 820)), ("", rd "a" (cat 822 823))]))
       (cat 814 831)]]

#guard runWith runTable addOfRun == .accept
#guard (viewTypes runTable addOfRun "main").contains ((Ty.run false Ty.u8).toTyRef 0)
#guard ValuePlace.all.all fun s =>
  !(rowOf (Inventory.ofProgram fixtureParams runTable addOfRun) (.run false Ty.u8)).placement.admits s

/-! ## What a layout cycle at a closed instance can come from

A closed instance's layout cycle shows on an own instance when every argument
a recursive component's field supplies is the caller's parameter at its
position or a closed term [FN-6 line 1191]. Behind `Box`, whose cell is a
pair, a field's argument is judged by FN-6 alone. -/

def genericStruct (name : String) (gs : List Generic) (fields : List (String × TyW)) (a : Nat) : ItemView :=
  .decl { kind := .struct, name, generic := true, header := { generics := gs }, site := cat a (a + 5),
          fields := (Modules.indexed fields).map fun (i, (n, t)) =>
            { name := n, ty := t, site := cat (a + 6 + 3 * i) (a + 8 + 3 * i) } }

-- `struct R<A, B> { x: Box<R<B, B>>; }`: a parameter at another position.
#guard rejectsBy (withMain [genericStruct "R" [{ name := "A" }, { name := "B" }]
  [("x", tyN "Box" [tyN "R" [tyN "B", tyN "B"]])] 10]) "FN-6"
-- `struct R<const N: u64> { x: Box<R<N + 0>>; }`: a const built from a parameter.
#guard rejectsBy (withMain [genericStruct "R" [{ name := "N", kind := "const", ty := tyP "u64" }]
  [("x", tyN "Box" [tyN "R" [cOp (.name "N") "+" (.num 0)]])] 10]) "FN-6"
-- `struct P<T> { x: T; }` and `struct G<T> { p: P<G<T>>; }`: the cycle through
-- a template outside the component shows on `G`'s own instance [TYPE-2].
#guard rejectsBy (withMain [genericStruct "P" [{ name := "T" }] [("x", tyN "T")] 10,
  genericStruct "G" [{ name := "T" }] [("p", tyN "P" [tyN "G" [tyN "T"]])] 30]) "TYPE-2"

end Kernel.Modules.Fixtures.RootsProbe
