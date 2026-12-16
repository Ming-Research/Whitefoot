import Fixtures.Chapter6Testing
import Whitefoot

/-! Concrete checks of the premises of L3's entry inspection statements. -/

namespace Kernel.Modules.Fixtures.EntryChecksProbe

open Kernel.L3 Kernel.Modules.Fixtures.Chapter6Testing

private def cleanModules (p : Program) : Bool :=
  let typed := p.typed fixtureParams l3Fixture
  match boundUnit typed, namedEntries typed with
  | .ok u, [e] =>
    let rootFn := entryFunction typed.ownRoot e
    let js := chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3Fixture
    (u.modules.all fun m => (tagged js typed m).isEmpty) &&
      (p.unitModules.all fun m => (mod15 fixtureParams p m).isEmpty) &&
      (entryFunctionFailure typed e).isNone &&
      (definitionOf p rootFn).any (fun x => emptyEntryHeader x.2.2) &&
      closureEnds fixtureParams probeFuel typed rootFn
  | _, _ => false

private def reached (p : Program) (r : DeclRef) (key : Inst) : Bool :=
  (closure fixtureParams probeFuel (p.typed fixtureParams l3Fixture) r).any (·.1 == key)

private def agrees (p : Program) (i : Kernel.L3.Instance) (k : Inst) : Bool :=
  match definitionOf p i.fn with
  | none => false
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture p m f d
    let inv := Inventory.ofProgram fixtureParams l3Fixture p
    chapter6InstanceCheck fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) k ==
      questionsAt sc inv i

private def intParam (x : String) : Generic :=
  { name := x, kind := "const", ty := tyP "i64" }

-- CONST-1 condition 4. f supplies a failing argument to g. In g the
-- separate argument k makes h::<k - 1> fail at zero.
private def mixed : Program :=
  constructed [constNamed "neg" "i64" [.num (-1) "i64"] 10,
    unitGeneric "h" [intParam "z"] 100,
    unitGeneric "g" [intParam "m", intParam "k"] 200
      [callStmt "h" [cOp (.name "k") "-" (.num 1)] 205],
    unitGeneric "f" [intParam "n"] 300
      [callStmt "g" [cOp (.name "neg") "+" (.name "n"), cTerm (.num 0)] 305],
    mainWith [callStmt "f" [cTerm (.num 1)] 800]]

private def bad : CArg := .op "+" (.named "neg") (.lit 1)
private def g : DeclRef := .decl bundleModule "g"
private def gKey : Inst := ⟨g, [bad.toTyRef 0, [.const 0]], []⟩
private def gActual : Kernel.L3.Instance := ⟨g, [.constant bad, .constant (.lit 0)]⟩

#guard cleanModules mixed
#guard bad.closed && !bad.isValue
#guard reached mixed (.decl bundleModule "main") gKey
#guard agrees mixed (root (.decl bundleModule "main")) ⟨.decl bundleModule "main", [], []⟩
#guard match definitionOf mixed g with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture mixed m f d
    let inv := Inventory.ofProgram fixtureParams l3Fixture mixed
    instanceArgs inv 0 gKey.tys == some ([], [bad, .lit 0]) &&
      questionsAt sc inv gActual == [condRej "CONST-1" 4 (cat 205 210) ["k - 1", "-1", "u64"]]
  | none => false
#guard agrees mixed gActual gKey

-- The alias neg belongs only to the file of f. The term passed to g
-- contains the spelling of that alias. g forwards its parameter to h.
private def separate : Program :=
  let other : FileId := ([], "other.wf")
  let call := callW (here "g") ⟨other, 50, 60⟩ [] [cOp (.name "neg") "+" (.name "n")]
  let f := fnView "f" { generics := [intParam "n"], results := unitSig.results, row := [.lit "pure"] }
    [stmt (.call call) ⟨other, 50, 61⟩,
     retAtom (lit "unit" "" ⟨other, 70, 74⟩) ⟨other, 63, 75⟩] ⟨other, 30, 40⟩
  moduleProgram [[], ["data"]] [rootIface, graphFile, dataIface, constructedFile, other]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [constIn dataIface true "low" (tyP "i64") [.num (-1) "i64"] 0] }),
     (rootIface, rootInterface rootIface),
     (other, { items := [pathAlias "neg" false ["data", "low"] other 0 20, .decl f] }),
     (constructedFile, { items := caseAliases (cat 0 1) (cat 1 2) ++ [
        unitGeneric "h" [intParam "z"] 100,
        unitGeneric "g" [intParam "m"] 200 [callStmt "h" [cTerm (.name "m")] 205],
        mainWith [callStmt "f" [cTerm (.num 1)] 800]] })]

#guard cleanModules separate
#guard reached separate (.decl rootMod "main") ⟨.decl rootMod "g", [bad.toTyRef 0], []⟩
#guard match definitionOf separate (.decl rootMod "f") with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture separate m f d
    constNameInt sc (some 0) ⟨f, 50, 60⟩ "neg" == some (-1) &&
      (constQuestions sc [.lit 1]).map (·.rule) == ["CONST-1"]
  | none => false

-- ConstSuccess needs a value in range for the open slot if there is no report.
private def forwarded (p : Program) : Bool × Bool :=
  match definitionOf p (.decl rootMod "g") with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture p m f d
    match d.constSlots sc with
    | [a] =>
      let site := a.sites.instanceSite.getD a.sites.argument
      let ok := (constQuestions sc [bad]).isEmpty && a.receiver == some (.int 64 true) &&
        a.value.spelling == "m" && (elabConst a.source a.point site a.value).toOption == some (.param 0)
      (ok, (evalConstArg a.receiver (constNameInt a.source a.point site) bad).isSome)
    | _ => (false, false)
  | none => (false, false)

#guard (forwarded separate).1
#guard (forwarded separate).2

-- Same erased parent, two distinct nominal subterms inside the
-- forwarded function argument. Both occur before field substitution too.
private def holder : DeclView :=
  { kind := .struct, name := "Holder", site := cat 110 120,
    header := { generics := [{ name := "work", kind := "fn", fnSig := some unitSig },
      { name := "n", kind := "const", ty := tyP "u64" }] },
    fields := [{ name := "x", ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)],
                 site := cat 122 134 },
               { name := "y", ty := tyN "Inner" [[.fnArg (here "work") 0]], site := cat 140 150 }] }

private def both : Program :=
  let args (leaf : String) := [tyN "Holder" [[.fnArg (here "act") 1] ++ tyN leaf, cTerm (.num 0)]]
  constructed [.decl { kind := .struct, name := "Left", site := cat 4 8 },
    .decl { kind := .struct, name := "Right", site := cat 10 14 },
    .decl { kind := .struct, name := "Inner", site := cat 16 27,
            header := { generics := [{ name := "job", kind := "fn", fnSig := some unitSig }] } },
    .decl holder, unitGeneric "act" [{ name := "T" }] 200,
    unitGeneric "take" [{ name := "U" }] 300,
    mainWith [callStmt "take" (args "Left") 800, callStmt "take" (args "Right") 820]]

private def request (p : Program) (n : String) (a : Nat) : NominalDemand :=
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile holder
  ⟨sc, [.function (.decl bundleModule "act") [.nominal (.program bundleModule n) []],
        .constant (.lit 0)], cat a (a + 5)⟩

#guard cleanModules both
example : (request both "Left" 800).term.erase = (request both "Right" 820).term.erase := rfl
#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture both
  let d := request (withEntries both []) "Left" 800
  let left := nominalFaults inv { d with scope := { d.scope with p := both } }
  let right := nominalFaults inv (request both "Right" 820)
  left == [condRej "CONST-1" 4 (cat 122 134) ["n - 1", "-1", "u64"]] && left == right

private def inner (n : String) : Option Argument :=
  substitute (request both n 800).args (.nominal (.program bundleModule "Inner") [.fnParam 0])

#guard match inner "Left", inner "Right" with
  | some (.nominal _ [.function _ [.nominal (.program _ x) []]]),
    some (.nominal _ [.function _ [.nominal (.program _ y) []]]) => x == "Left" && y == "Right"
  | _, _ => false

example (n : String) :
    Subterm (request both n 800).term (.nominal (.program bundleModule n) []) := by
  exact .nominal _ _ _ _ (List.mem_cons_self ..) (.function _ _ _ _ (List.mem_cons_self ..) (.self _))

end Kernel.Modules.Fixtures.EntryChecksProbe
