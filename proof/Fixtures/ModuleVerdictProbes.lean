import Whitefoot
import Fixtures.Chapter6

/-! Probes of `ModuleVerdictSources` (#1269, research): programs whose module
judgments all pass on the typed program while a conclusion of the statement
fails on the program itself. Research probes, reverted after their run. -/

namespace Kernel.Modules.Fixtures

open Kernel.Modules
open Kernel.Modules.Reader (stdDir)

def mvFile : FileId := ([], "verdicts.wf")

def vsite (a b : Nat) : Site := ⟨mvFile, a, b⟩

/-- Every judgment of part L13's module verdict, chapter 5's and chapter 6's,
gives nothing on any module of the typed program's bound unit: `ModulesPass`
for every choice `SelectsByContent` admits. -/
def judgedClean (p : Program) : Bool :=
  let q := p.typed fixtureParams l3Fixture
  match boundUnit q with
  | .ok u => (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++
      Kernel.chapter6Judgments fixtureParams l3Fixture) q)).isEmpty
  | _ => false

def vectorMod : ModId := ⟨stdDir, ["collections", "vector"]⟩

def vectorFile : FileId := (stdDir ++ ["collections", "vector"], "module.wfm")

/-- `public struct Tally { public count: u8; }` and `public fn touch() ->
result: unit pure doc ...;` in `std::collections::vector`'s interface. -/
def vectorInterface : RecordView :=
  { items := [
      .decl { kind := .struct, name := "Tally", isPublic := true, site := ⟨vectorFile, 0, 0⟩,
              fields := [{ name := "count", isPublic := true, ty := tyP "u8", site := ⟨vectorFile, 0, 0⟩ }] },
      .decl { kind := .func, name := "touch", isPublic := true, doc := true, site := ⟨vectorFile, 0, 0⟩,
              header := { results := [{ name := "result", ty := tyP "unit" }], row := [.lit "pure"] } }] }

def tallyPath : Path := stdP ["collections", "vector", "Tally"]
def touchPath : Path := stdP ["collections", "vector", "touch"]

/-- `struct Holder { kept: Q; }`. -/
def holderType (q : Path) : DeclView :=
  { kind := .struct, name := "Holder", site := vsite 0 40,
    fields := [{ name := "kept", ty := [Modules.WTok.name q 0], site := vsite 16 38 }] }

/-- `fn main() -> status: std::process::ExitStatus pure {
std::collections::vector::touch(); return std::process::exit_status(code: 0_u8); }`. -/
def touchMain : DeclView :=
  mainView [stmt (.call (callW touchPath (vsite 90 125))) (vsite 90 126), stdExitWith "0" (vsite 130 175)]
    (vsite 42 88) stdMainSig

/-- The program with `Holder` and `touchMain`, its record listing each path
it writes as a use when `listed` holds, as MOD-5 reads them. -/
def touching (listed : Bool) : Program :=
  bundleProgram mvFile
    { items := [.decl (holderType tallyPath), .decl touchMain],
      uses := if listed then
        [sigUse mvFile tallyPath 16 38, sigUse mvFile (stdP ["process", "ExitStatus"]) 60 85,
         useAt mvFile (.path .callable touchPath) 90 125,
         useAt mvFile (.path .callable (stdP ["process", "exit_status"])) 130 175]
      else [] }
    [(vectorFile, vectorInterface)]

def holderFieldTy (p : Program) : Option Kernel.Ty :=
  ((p.view mvFile).decls.find? (·.name == "Holder")).bind fun d =>
    ((elaborate (NameScope.of fixtureParams l3Fixture p bundleModule mvFile d) d).fields.head?).map (·.ty)

def tallyId : Kernel.DeclId := .program vectorMod "Tally"

def hasTally (p : Program) : Bool :=
  ((Inventory.ofProgram fixtureParams l3Fixture p).find? tallyId).isSome

-- (a) The typed program selects `std::collections::vector` through the call
-- typing fills in; the program itself, whose view lists no use, does not.
-- Every module judgment passes, yet the program's own inventory lacks
-- `Tally`, which `Holder`'s field names: `Declarations` (`Applied`) fails.
#guard judgedClean (touching false)
#guard (touching false).unitModules == [bundleModule]
#guard ((touching false).typed fixtureParams l3Fixture).unitModules.contains vectorMod
#guard holderFieldTy (touching false) == some (Kernel.Ty.named tallyId [] [])
#guard !hasTally (touching false)
#guard hasTally ((touching false).typed fixtureParams l3Fixture)

-- With each written path listed as a use, both programs select the module
-- and the inventory holds `Tally`.
#guard judgedClean (touching true)
#guard (touching true).unitModules == ((touching true).typed fixtureParams l3Fixture).unitModules
#guard (touching true).unitModules.contains vectorMod
#guard hasTally (touching true)

/-- `Holder` beside a `main` that only returns: `Tally` is written in the
field alone, no use listing it. -/
def fieldOnly : Program :=
  bundleProgram mvFile
    { items := [.decl (holderType tallyPath),
                .decl (mainView [stdExitWith "0" (vsite 130 175)] (vsite 42 88) stdMainSig)] }
    [(vectorFile, vectorInterface)]

-- Written in a field alone, the type's module is selected neither before
-- typing nor after; whether a judgment then reports the field is what the
-- first guard shows.
#guard judgedClean fieldOnly
#guard !fieldOnly.unitModules.contains vectorMod
#guard !((fieldOnly.typed fixtureParams l3Fixture).unitModules.contains vectorMod)
#guard holderFieldTy fieldOnly == some (Kernel.Ty.named tallyId [] [])
#guard !hasTally fieldOnly

-- An accepted conformance probe whose view lists no use selects fewer
-- modules before typing than after.
#guard (eqBound.program.map fun p =>
  decide (p.unitModules.length < (p.typed fixtureParams l3Fixture).unitModules.length)) == some true

def missingPath : Path := pkgP ["nothere", "Gone"]

/-- `struct Holder { kept: pkg::nothere::Gone; }` beside a `main` that
returns, `arity` the written type's argument count, the path a use of the
record when `listed` holds. -/
def missingIn (listed : Bool) (arity : Nat := 0) : Program :=
  bundleProgram mvFile
    { items := caseAliases (vsite 0 1) (vsite 1 2) ++
        [.decl { holderType missingPath with
                 fields := [{ name := "kept", ty := [Modules.WTok.name missingPath arity], site := vsite 16 38 }] },
         .decl (mainView [exitWith "0" (vsite 130 161)] (vsite 42 88))],
      uses := if listed then [sigUse mvFile missingPath 16 38] else [] }

def holderScope (p : Program) : Option NameScope :=
  ((p.view mvFile).decls.find? (·.name == "Holder")).map fun d =>
    NameScope.of fixtureParams l3Fixture p bundleModule mvFile d

/-- `ArgumentNamesResolved`'s second clause at root 0, token 0: the field's
written type is the first header root, it names no group, and its lookup
fails as a qualified path. -/
def qualifiedMiss (p : Program) : Bool :=
  match holderScope p with
  | none => false
  | some sc =>
    sc.d.constHeader.length == 1 &&
    (sc.d.constRoots[0]?.map (·.2.1)).any (fun w => match w.head? with
      | some (Modules.WTok.name q _) => q == missingPath
      | _ => false) &&
    (match groupTarget sc none (vsite 16 38) missingPath with | none => true | some _ => false) &&
    (match lookup sc (typeNameUse missingPath none (vsite 16 38)) with | .error .qualified => true | _ => false)

-- (b) A qualified type name that resolves to nothing, written where no use
-- lists it: no judgment reports it, and `ArgumentNamesResolved` fails.
#guard judgedClean (missingIn false)
#guard qualifiedMiss (missingIn false)
-- Listed as a use, MOD-5 rejects it.
#guard !judgedClean (missingIn true)
#guard ((missingIn true).typed fixtureParams l3Fixture |> fun q => mod5 q bundleModule).any (·.rule == "MOD-5")
-- Written with an argument count the tokens cannot fill, no use listed: no
-- report either, FN-2's check never reaching the lookup.
#guard judgedClean (missingIn false 2)
#guard qualifiedMiss (missingIn false 2)

end Kernel.Modules.Fixtures
