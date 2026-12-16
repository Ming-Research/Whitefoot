import Whitefoot.TypeProof.Interface
import Fixtures.Chapter6Testing

/-! # Inspect the independent TYPE-9 consumers before the repairs (#1272). -/

namespace Kernel.Modules.Fixtures.PlacementInputsProbe

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

/-- `Array<u8>`, the form written without its capacity, whose Placement cell
admits only the content of a cell. -/
def arrayU8 : Ty := Ty.prelude "Array" [Ty.u8]

def arrayW : TyW := tyN "Array" [tyP "u8"]

/-- A match on `None<Array<u8>>()` in `main`. -/
def noneArray : Program :=
  constructed [mainWith
    [stmt (.matchS (.call { callW (here "None") (cat 802 830) with bare := [arrayW] })
        [{ head := .variant "None" [] false, inner := 0, site := cat 832 840 },
         { head := .variant "Some" [] false, inner := 1, site := cat 841 850 }])
      (cat 800 851)]]

/-- `slots_new::<Array<u8>, 4>();` in `main`. -/
def slotsOfArrays : Program :=
  constructed [mainWith [callStmt "slots_new" [arrayW, cTerm (.num 4)] 800]]

def slotsOfBoxes : Program :=
  constructed [mainWith [callStmt "slots_new" [tyN "Box" [arrayW], cTerm (.num 4)] 800]]

def mainInst : Inst := ⟨.decl bundleModule "main", [], []⟩
def checkAt := chapter6InstanceCheck fixtureParams l3Fixture

def separateChecks (p : Program) : Bool :=
  let typed := p.typed fixtureParams l3Fixture
  (moduleStaged fixtureParams l3Fixture typed bundleModule).isEmpty &&
    (checkAt typed mainInst).isEmpty

#guard separateChecks noneArray
#guard separateChecks slotsOfArrays
#guard separateChecks slotsOfBoxes

-- fieldProbe of Fixtures.TypeInterface. The empty main instance currently
-- misses its binding fault. Apply the same question with the skip removed.
def compareField (boxed : Bool) : Bool :=
  let d : DeclView := {
    kind := .struct, name := "Holder", generic := true, site := cat 2 12,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "value", ty := tyN "T", site := cat 20 21 }] }
  let pages := tyN "Paged" [tyP "u64"]
  let t := tyN "Holder" [if boxed then tyN "Box" [pages] else pages]
  let call := callW (here "slots_new") (cat 40 80) [] [t, [.const { left := .num 1 }]]
  let body := [stmt (.letE "xs" (.call call)) (cat 35 81), exitWith "0" (cat 82 99)]
  let p := constructed [.decl d, .decl (mainView body (cat 23 34))]
  let typed := p.typed fixtureParams l3Fixture
  let visit : NominalVisits := fun pr l3 src _ =>
    let sc := NameScope.of pr l3 src bundleModule constructedFile d
    let a := Argument.nominal (.prelude "Paged") [.int 64 false]
    let arg := if boxed then Argument.nominal (.prelude "Box") [a] else a
    #[[⟨sc, [arg], cat 40 80⟩]]
  let checks := entryChecks visit fixtureParams l3Fixture p
  let run := runEntry fixtureParams checks typed mainInst.fn
  let inv := Inventory.ofProgram fixtureParams l3Fixture typed
  match definitionOf typed mainInst.fn, run.checked.head? with
  | some (m, f, md), some (fn, [(task, reports)]) =>
    let sc := NameScope.of fixtureParams l3Fixture typed m f md
    let cx := (typeDecl sc inv).2
    let qs := instQuestions (fnPlaces cx) [] [] .targ
    let retest := ((judgeType9 inv qs).toRejection md.site).toList
    let paged := Ty.prelude "Paged" [Ty.u64]
    let payload := ["targ", reprStr (Kernel.Payload.placement paged .field [.cellContent])]
    let fault : Rejection := { rule := "TYPE-9", site := md.site, payload,
                               repair := some (reprStr Kernel.Repair.given) }
    let nominal := { fault with
      site := cat 20 21,
      payload := payload ++ [bundleModule.text, "Holder", mainInst.fn.text, reprStr (cat 40 80)] }
    fn.isEmpty && task.request == cat 40 80 &&
      retest == (if boxed then [] else [fault]) &&
      reports == (if boxed then [] else [nominal]) && run.reports == reports
  | _, _ => false

#guard compareField false
#guard compareField true

-- A pending function whose only type placement is its result.
def makeDecl : DeclView :=
  { kind := .func, name := "make", isPublic := true, doc := true, generic := true,
    site := ⟨dataIface, 141, 216⟩,
    header := { generics := [{ name := "T" }],
                results := [{ name := "result", ty := tyN "T" }],
                row := [.lit "pure"] } }

def usesResult (boxed : Bool) : Program :=
  let t := if boxed then tyN "Box" [arrayW] else arrayW
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems ++ [.decl makeDecl] }),
     (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [stmt (.call (callW (pkgP ["data", "make"]) (mainAt 146 176) [] [t])) (mainAt 146 177),
           exitWith "0" (mainAt 180 211)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "make"])) 146 161] }),
     (rootIface, rootInterface rootIface)]

def pendingChecksAt (boxed : Bool) : Bool :=
  let p := usesResult boxed
  let typed := p.typed fixtureParams l3Fixture
  let t := if boxed then Ty.prelude "Box" [arrayU8] else arrayU8
  let maker : Inst := ⟨.decl dataMod "make", [t.toTyRef 0], []⟩
  let inv := Inventory.ofProgram fixtureParams l3Fixture typed
  let sc := NameScope.of fixtureParams l3Fixture typed dataMod dataIface makeDecl
  let qs := instQuestions (fnPlaces (typeDecl sc inv).2) [t] [] .targ
  let expected : Rejection := {
    rule := "TYPE-9", site := makeDecl.site,
    payload := ["targ", reprStr (Kernel.Payload.placement arrayU8 .result [.cellContent])],
    repair := some (reprStr Kernel.Repair.given) }
  let run := runEntry fixtureParams (perFunction checkAt) typed mainInst.fn
  (definitionOf typed maker.fn).isNone &&
    (run.functions.any fun x => x.1 == maker) &&
    (typesOf typed mainInst).contains (t.toTyRef 0) &&
    (checkAt typed maker).isEmpty &&
    ((judgeType9 inv qs).toRejection makeDecl.site).toList == (if boxed then [] else [expected]) &&
    rejectsBy p "MOD-8"

#guard pendingChecksAt false
#guard pendingChecksAt true

end Kernel.Modules.Fixtures.PlacementInputsProbe
