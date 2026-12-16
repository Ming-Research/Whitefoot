import Whitefoot.TypeProof.Interface
import Fixtures.Chapter6Testing

/-! # Placement of intermediate values and signatures without bodies -/

namespace Kernel.Modules.Fixtures.Roots

open Kernel.Modules
open Kernel.Modules.Fixtures.Chapter6Testing
open Kernel.L3

private def arrayU8 := Ty.prelude "Array" [Ty.u8]
private def arrayW := tyN "Array" [tyP "u8"]
private def boxedW := tyN "Box" [arrayW]
private def boxed := Ty.prelude "Box" [arrayU8]
private def mainInst : Inst := ⟨.decl bundleModule "main", [], []⟩
private def checkAt := chapter6InstanceCheck fixtureParams l3Fixture

private def refused (s : Site) (place : ValuePlace) : Rejection :=
  { rule := "TYPE-9", site := s,
    payload := ["targ", reprStr (Kernel.Payload.placement arrayU8 place [.cellContent])],
    repair := some (reprStr Kernel.Repair.given) }

-- TYPE-9 applies to a payload even when the constructed variant is empty,
-- and to an element even when the window is empty. Neither value is bound.
private def noneArray : Program :=
  let c := { callW (here "None") (cat 802 830) with bare := [arrayW] }
  let m := stmt (.matchS (.call c)
    [{ head := .variant "None" [] false, inner := 0, site := cat 832 840 },
     { head := .variant "Some" [] false, inner := 1, site := cat 841 850 }]) (cat 800 851)
  constructed [.decl { mainView [m, exitWith "0" (cat 900 930)] (cat 780 790) with
    argumentSites := [((1, 1), { argument := cat 807 816 })] }]

private def slots (t : TyW) : Program :=
  let c := callW (here "slots_new") (cat 800 838) [] [t, cTerm (.num 4)]
  constructed [.decl { mainView [stmt (.call c) (cat 800 839), exitWith "0" (cat 900 930)] (cat 780 790) with
    argumentSites := [((1, 1), { argument := cat 812 827 }), ((1, 1 + t.length), { argument := cat 829 830 })] }]

private def moduleErrors (p : Program) :=
  moduleStaged fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) bundleModule

private def instanceErrors (p : Program) := checkAt (p.typed fixtureParams l3Fixture) mainInst
private def retained (p : Program) (t : Ty) :=
  (typesOf (p.typed fixtureParams l3Fixture) mainInst).contains (t.toTyRef 0)

private def payloadError := refused (cat 807 816) .payloadField
private def elementError := refused (cat 812 827) .element

#guard retained noneArray (Ty.option arrayU8)
#guard moduleErrors noneArray == [(.semantic, payloadError)]
#guard instanceErrors noneArray == [payloadError]
#guard runProbe noneArray == .reject payloadError

#guard retained (slots arrayW) (Ty.prelude "Slots" [arrayU8] [.lit 4])
#guard moduleErrors (slots arrayW) == [(.semantic, elementError)]
#guard instanceErrors (slots arrayW) == [elementError]
#guard runProbe (slots arrayW) == .reject elementError

#guard retained (slots boxedW) (Ty.prelude "Slots" [boxed] [.lit 4])
#guard moduleErrors (slots boxedW) == [] && instanceErrors (slots boxedW) == []
#guard runProbe (slots boxedW) == .accept

-- Substitution alone makes the unbound window's element inadmissible.
-- A type argument with no placement and a referent take no place [TYPE-8, TYPE-9].
private def genericSlots (used : Bool) : Program :=
  let body := if used then [callStmt "slots_new" [tyN "T", cTerm (.num 4)] 102] else []
  constructed [unitGeneric "f" [{ name := "T" }] 100 body, mainWith [callStmt "f" [arrayW] 800]]

private def specialized : Inst := ⟨.decl bundleModule "f", [arrayU8.toTyRef 0], []⟩
#guard moduleErrors (genericSlots true) == []
#guard checkAt ((genericSlots true).typed fixtureParams l3Fixture) specialized ==
  [refused (cat 102 107) .element]
#guard rejectsBy (genericSlots true) "TYPE-9"
#guard checkAt ((genericSlots false).typed fixtureParams l3Fixture) specialized == []
#guard runProbe (genericSlots false) == .accept
#guard runProbe (resultPlace false) == .accept

/-! MOD-8 still requires a definition. Inspect the reached instance
independently, including the caller and call site on the reported error. -/

private def makeDecl (g : Generic) (t : TyW) : DeclView :=
  { kind := .func, name := "make", isPublic := true, doc := true, generic := true,
    site := ⟨dataIface, 141, 216⟩,
    header := { generics := [g], results := [{ name := "result", ty := t }], row := [.lit "pure"] } }

private def caller (d : DeclView) (arg : TyW) : Program :=
  let c := callW (pkgP ["data", "make"]) (mainAt 146 176) [] [arg]
  moduleProgram signFiles.1 signFiles.2 (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := signItems ++ [.decl d] }),
     (dataSign, { items := [.decl signOfDef] }),
     (rootMain, { items := [exitAlias rootMain 0 44, exitFnAlias rootMain 45 91,
        .decl (mainDef rootMain 93 131
          [stmt (.call c) (mainAt 146 177), exitWith "0" (mainAt 180 211)])],
                  uses := [useAt rootMain (.path .callable (pkgP ["data", "make"])) 146 161] }),
     (rootIface, rootInterface rootIface)]

private def pending (p : Program) (d : DeclView) (arg : TyRef) (result : Ty) : Bool :=
  let typed := p.typed fixtureParams l3Fixture
  let maker : Inst := ⟨.decl dataMod "make", [arg], []⟩
  (definitionOf typed maker.fn).isNone &&
    pendingDecls typed fixtureSupplied dataMod == [rej "MOD-8" d.site [dataMod.text]] &&
    (closure fixtureParams probeFuel typed mainInst.fn).any (fun x => x.1 == maker) &&
    retained p result && rejectsBy p "MOD-8"

private def inspect (p : Program) (arg : TyRef) (expected : List Rejection) : Bool :=
  let typed := p.typed fixtureParams l3Fixture
  let maker : Inst := ⟨.decl dataMod "make", [arg], []⟩
  let checks := entryChecks (fun _ _ _ _ _ => (#[], true)) fixtureParams l3Fixture p
  let run := runEntry fixtureParams probeFuel checks typed mainInst.fn
  let reports := expected.map fun r =>
    { r with payload := r.payload ++ [mainInst.fn.text, reprStr (mainAt 146 176)] }
  checkAt typed maker == expected && run.reports == reports &&
    (run.functions.zip run.checked).any fun ((i, _), fn, visits) =>
      i == maker && fn == reports && visits.isEmpty

private def pendingMaker := makeDecl { name := "n", kind := "const", ty := tyP "u64" }
  (tyN "Slots" [tyP "u8", cOp (.name "n") "-" (.num 1)])
private def usesMaker (n : Nat) := caller pendingMaker (cTerm (.num n))

-- CONST-1 evaluates n - 1 at the receiver. Zero underflows, one gives zero.
#guard pending (usesMaker 0) pendingMaker [.const 0] (Ty.prelude "Slots" [Ty.u8] [.op "-" (.lit 0) (.lit 1)])
#guard pending (usesMaker 1) pendingMaker [.const 1] (Ty.prelude "Slots" [Ty.u8] [.lit 0])
#guard inspect (usesMaker 0) [.const 0] [condRej "CONST-1" 4 pendingMaker.site ["n - 1", "-1", "u64"]]
#guard inspect (usesMaker 1) [.const 1] []

private def makeT := makeDecl { name := "T" } (tyN "T")
#guard pending (caller makeT arrayW) makeT (arrayU8.toTyRef 0) arrayU8
#guard pending (caller makeT boxedW) makeT (boxed.toTyRef 0) boxed
#guard inspect (caller makeT arrayW) (arrayU8.toTyRef 0) [refused makeT.site .result]
#guard inspect (caller makeT boxedW) (boxed.toTyRef 0) []

/-! OP-17 and PRE-1 are inputs to typing. Change only the supplier of
the result. The template cannot mention Hidden, even below a fixed head.
The caller can supply it for T. -/

private def hidden : ItemView :=
  .decl { kind := .struct, name := "Hidden", site := cat 10 20,
          fields := [{ name := "x", ty := tyP "u8", site := cat 21 25 }] }

private def hiddenTy := Ty.named (.program bundleModule "Hidden") [] []
private def inputs := externalResults fixtureParams
private def scalar (infixForm : Bool) : Program :=
  let a := lit "1" "u8" (cat 807 811)
  let b := lit "2" "u8" (cat 813 817)
  let s := cat 800 825
  let k := if infixForm then StmtKind.letE "x" (.infix "+" a b s)
           else .call (callW (here "imin") s [("", a), ("", b)])
  constructed [hidden, mainWith [stmt k (cat 800 826)]]

private def opGiving (t : Ty) : L3Params :=
  { l3Fixture with opResult := fun _ _ _ => some t }

#guard inputs l3Fixture (scalar false) && inputs l3Fixture (scalar true)
#guard !(inputs (opGiving Ty.u64) (scalar true))
#guard !(inputs (opGiving (.param 0)) (scalar false))
#guard !(inputs (opGiving hiddenTy) (scalar false))
#guard !(inputs (opGiving (.run false Ty.u8)) (scalar false))
#guard !(inputs (opGiving (Ty.prelude "Slots" [Ty.u8] [.op "/" (.lit 1) (.lit 0)])) (scalar true))

private def slotsProgram (t : TyW) :=
  constructed [hidden, mainWith [callStmt "slots_new" [t, cTerm (.num 4)] 800]]

private def slotsGiving (t : TyW) : L3Params :=
  { l3Fixture with prelSig := fun n => (l3Fixture.prelSig n).map fun sig =>
    if n == "slots_new" then { sig with results := [{ name := "result", ty := t }] } else sig }

#guard inputs l3Fixture (slotsProgram (tyP "u8"))
#guard !(inputs (slotsGiving (tyN "Hidden")) (slotsProgram (tyP "u8")))
#guard !(inputs (slotsGiving (tyN "Option" [tyN "Hidden"])) (slotsProgram (tyP "u8")))
#guard inputs l3Fixture (slotsProgram (tyN "Hidden"))
#guard retained (slotsProgram (tyN "Hidden")) (Ty.prelude "Slots" [hiddenTy] [.lit 4])
#guard runProbe (slotsProgram (tyN "Hidden")) == .accept

example : resultTemplate (Inventory.of []) 1 1 (Ty.prelude "Slots" [.param 0] [.param 0]) = true := by decide
example : resultTemplate (Inventory.of []) 0 1 (Ty.prelude "Slots" [.param 0] [.param 0]) = false := by decide
example : resultTemplate (Inventory.of []) 1 0 (Ty.prelude "Slots" [.param 0] [.param 0]) = false := by decide

end Kernel.Modules.Fixtures.Roots
