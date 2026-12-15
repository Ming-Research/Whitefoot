import Whitefoot.TypeProof.Interface
import Fixtures.Chapter6Testing

/-!
# Research probe for #1272: type roots that take no place

Each of the first four programs is accepted by the model's check, its entry `main` has no
type argument and asks no nominal demand, and `main`'s typed view holds the
type of a value its body evaluates and binds to nothing. Each guard states a
fact the model gives now: the verdict, that the type is among the view's
types, and that a type one step below it refuses the place it takes there, so
`PlacementHolds` fails at every place and the type is not `Stored`.

The first two applications owe TYPE-9 at the written argument. The last
two test the operation table parameter. The conversion has no OP-17 row.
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

/-- A match on `None<Array<u8>>()` in `main`. -/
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
position or a closed term [FN-6]. Behind `Box`, whose cell is a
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

/-! ## Additional probes of the premises of the three conclusions -/

open Kernel.L3

def mainKey : Inst := ⟨.decl bundleModule "main", [], []⟩

def mainTypes (l3 : L3Params) (p : Program) : List TyRef :=
  typesOf (p.typed fixtureParams l3) mainKey

-- Try the actual places below a value lacking a binding, without assigning
-- a new place to that value. TYPE-8 deals with runs separately.
def partsRefused (p : Program) (t : Ty) : Bool :=
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let qs := (placeStepTys inv t).map fun (x, s) =>
    (⟨.value x, s, .targ⟩ : PlaceQuestion)
  ((judgeType9 inv qs).toRejection (cat 0 1)).any fun r => r.rule == "TYPE-9"

#guard partsRefused noneArray (Ty.option arrayU8)
#guard partsRefused slotsOfArrays slotsTy
#guard partsRefused convertToOption (Ty.option arrayU8)

def slotsOfBoxes : Program :=
  constructed [mainWith [callStmt "slots_new" [tyN "Box" [arrayW], cTerm (.num 4)] 800]]
def boxedSlotsTy := Ty.prelude "Slots" [Ty.prelude "Box" [arrayU8]] [.lit 4]
#guard runProbe slotsOfBoxes == .accept
#guard (mainTypes l3Fixture slotsOfBoxes).contains (boxedSlotsTy.toTyRef 0)
#guard !(partsRefused slotsOfBoxes boxedSlotsTy)

-- A row can also supply a const operation the program never wrote.
def nonliteral := Ty.prelude "Slots" [Ty.u8] [.op "/" (.lit 1) (.lit 0)]
def badConst : L3Params := { l3Fixture with opResult := fun _ _ _ => some nonliteral }
#guard runWith badConst addOfRun == .accept
#guard (mainTypes badConst addOfRun).contains (nonliteral.toTyRef 0)
#guard AtInstance (root mainKey.fn) nonliteral == nonliteral
#guard decidePlacement (Inventory.ofProgram fixtureParams badConst addOfRun) nonliteral .result

-- A legal written operation. Compare the two sides of ViewOf for main.
def closedAdd : Program :=
  constructed [mainWith [callStmt "slots_new" [tyP "u8", cOp (.num 1) "+" (.num 2)] 800]]
def openSum := Ty.prelude "Slots" [Ty.u8] [.op "+" (.lit 1) (.lit 2)]
def folded := Ty.prelude "Slots" [Ty.u8] [.lit 3]
#guard runProbe closedAdd == .accept
#guard (mainTypes l3Fixture closedAdd).contains (openSum.toTyRef 0)
#guard AtInstance (root mainKey.fn) openSum == folded
#guard !((mainTypes l3Fixture closedAdd).contains (folded.toTyRef 0))

-- FN-6 permits a closed argument on the self edge of R<T>. TYPE-2
-- forbids the field at R<u8>. The path has one step to the repeating
-- type from R<T>, followed by one step from R<u8> to itself.
def resetProgram (boxed : Bool) : Program :=
  let self := tyN "R" [tyP "u8"]
  constructed [genericStruct "R" [{name := "T"}]
      [("next", if boxed then tyN "Box" [self] else self)] 10,
    mainWith [callStmt "slots_new" [self, cTerm (.num 1)] 800]]
def closedR := Ty.named (.program bundleModule "R") [Ty.u8] []
def openR := Ty.named (.program bundleModule "R") [.param 0] []
def rInv (boxed : Bool) := Inventory.ofProgram fixtureParams l3Fixture (resetProgram boxed)
def rDemand (boxed : Bool) : List Rejection :=
  let p := resetProgram boxed
  match (p.view constructedFile).decls.find? (·.name == "R") with
  | some d => nominalFaults (rInv boxed)
      ⟨NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d,
       [.int 8 false], cat 800 805⟩
  | none => [rej "missing declaration" default []]

#guard runProbe (resetProgram false) == .accept
#guard (mainTypes l3Fixture (resetProgram false)).contains
  ((Ty.prelude "Slots" [closedR] [.lit 1]).toTyRef 0)
#guard (rDemand false).isEmpty
#guard layoutStepTys (rInv false) openR == [closedR]
#guard layoutStepTys (rInv false) closedR == [closedR]
#guard !(layoutCycles (rInv false) closedR 1 [] closedR).isEmpty
#guard (decideLayoutCycle (rInv false) openR).isNone
#guard runProbe (resetProgram true) == .accept
#guard (rDemand true).isEmpty
#guard (layoutStepTys (rInv true) (Ty.prelude "Box" [closedR])).isEmpty
#guard (decideLayoutCycle (rInv true) closedR).isNone

/-! ## A caller may use the signature of a pending declaration [MOD-8].

The instance's reports and the composition's pending declarations are
separate lists. Does the caller see the instance fault in the first list?
-/

def pendingMaker : DeclView :=
  { kind := .func, name := "make", isPublic := true, doc := true, generic := true,
    site := ⟨dataIface, 141, 216⟩,
    header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }],
                results := [{ name := "result",
                              ty := tyN "Slots" [tyP "u8", cOp (.name "n") "-" (.num 1)] }],
                row := [.lit "pure"] } }

def usesMaker (n : Nat) : Program :=
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems ++ [.decl pendingMaker] }),
     (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [letCall "value" (callW (pkgP ["data", "make"]) (mainAt 146 176) [] [cTerm (.num n)])
             (mainAt 134 177),
           exitWith "0" (mainAt 180 211)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "make"])) 146 161] }),
     (rootIface, rootInterface rootIface)]

def makerRun (n : Nat) := runEntry fixtureParams
  (perFunction (Kernel.chapter6InstanceCheck fixtureParams l3Fixture))
  ((usesMaker n).typed fixtureParams l3Fixture) mainKey.fn

def makerFaults (n : Nat) : List String :=
  let sc := NameScope.of fixtureParams l3Fixture (usesMaker n) dataMod dataIface pendingMaker
  (constQuestions sc [.lit n]).map (·.rule)

def underflowTy := Ty.prelude "Slots" [Ty.u8] [.op "-" (.lit 0) (.lit 1)]

#guard rejectsBy (usesMaker 0) "MOD-8"
#guard (definitionOf (usesMaker 0) (.decl dataMod "make")).isNone
#guard (makerRun 0).functions.any fun x => x.1.fn == .decl dataMod "make" && x.1.tys == [[.const 0]]
#guard (makerRun 0).reports.isEmpty
#guard (mainTypes l3Fixture (usesMaker 0)).contains (underflowTy.toTyRef 0)
#guard AtInstance (root mainKey.fn) underflowTy == underflowTy
#guard makerFaults 0 == ["CONST-1"]
#guard (makerFaults 1).isEmpty
#guard (mainTypes l3Fixture (usesMaker 1)).contains ((Ty.prelude "Slots" [Ty.u8] [.lit 0]).toTyRef 0)

end Kernel.Modules.Fixtures.RootsProbe
