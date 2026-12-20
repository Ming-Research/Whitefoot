import Fixtures.Modules

/-!
# What a module's verdict reads

`ModuleVerdictReadsOnlyInterfaces` (`Whitefoot/Modules/Statements.lean`)
states that a module's verdict is a function of its own records, the graph
records and the interface records of the modules it reaches. These pairs
show that the hypothesis can be met and is no stronger than needed.

- Pair 1 differs only in another module's implementation record: the
  closure scope's views of the calling module are equal, and so are its
  verdicts, while composition, which does read that record, differs.
- Pair 2 differs in a named module's interface: the views differ, and the
  verdict changes from none to MOD-5.
- Pair 3 changes a foreign recursive call in the records quantified over
  by chapter 6, including a call whose recorded site names the wrong file.
-/

namespace Kernel.Modules.Fixtures

open Kernel.Modules

/-- `mod8-pos-pending-declaration-checks` with a definition of `later`, which
returns its parameter, added to `data/sign.wf`. -/
def pendingDefined : Program :=
  { pendingChecks with
    records := pendingChecks.records.map fun fr =>
      if fr.1 == dataSign then
        (fr.1, { items := [.decl signOfDef, .decl (fnDef "later" dataSign 147 190
          [retAtom (rd "value" (signAt 185 190)) (signAt 178 191)] laterSig)] })
      else fr }

/-- A module's verdict with the fixture choice and no other chapter's
judgment. -/
def verdictOf (p : Program) (m : ModId) : Option Rejection :=
  moduleVerdict fixtureParams (selectFor p) [] p m

/-- An entry naming `pkg::caller`, which the pair's graph does not write. -/
def callerEntry : EntryDecl := entryOf "caller" ["caller"] false

/-- An entry's composition, when the program's bound unit forms. -/
def composesOf (p : Program) (e : EntryDecl) : Option Verdict :=
  let typed := p.typed fixtureParams l3Fixture
  match boundUnit typed with
  | .ok u => some (composes fixtureParams probeFuel (selectFor p) [] (perFunction (fun _ _ => []))
      fixtureSupplied typed u e)
  | _ => none

/-! ## Pair 1: another module's implementation record -/

#guard ScopeView.of closureScope pendingChecks rootMod == ScopeView.of closureScope pendingDefined rootMod
#guard verdictOf pendingChecks rootMod == none
#guard verdictOf pendingDefined rootMod == none
-- Composition reads the implementation record: `later` is pending in the
-- first program and defined in the second.
#guard match composesOf pendingChecks callerEntry with
  | some (.reject r) => r.rule == "MOD-8"
  | _ => false
#guard composesOf pendingDefined callerEntry == some .accept

/-! ## Pair 2: a named module's interface -/

#guard !(ScopeView.of namedScope (privateFieldsInsideWith true) rootMod ==
  ScopeView.of namedScope (privateFieldsInsideWith false) rootMod)
#guard !(ScopeView.of closureScope (privateFieldsInsideWith true) rootMod ==
  ScopeView.of closureScope (privateFieldsInsideWith false) rootMod)
#guard verdictOf (privateFieldsInsideWith true) rootMod == none
#guard (verdictOf (privateFieldsInsideWith false) rootMod).map (·.rule) == some "MOD-5"

/-! ## Pair 3: the owner of an FN-6 report

`ReadsOnly` quantifies over every record view. Even a foreign body with
a misplaced call site must leave the caller's judgments alone. -/

private def recursiveData (s : Site) (grows : Bool) : Program :=
  let t := tyN "T"
  let arg := if grows then tyN "Option" [t] else t
  let call := callW (here "grow") s [] [arg]
  let fn := fnDef "grow" dataSign 0 12 [stmt (.ret [.call call]) (signAt 13 41)]
    { generics := [{ name := "T" }], results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl fn] }), (rootIface, {}), (rootMain, {})]

private def cycleSites (p : Program) (m : ModId) : List Site :=
  (tagged (chapter6Judgments fixtureParams l3Fixture) p m).filterMap fun (_, r) =>
    if r.rule == "FN-6" then some r.site else none

#guard cycleSites (recursiveData (signAt 20 40) true) dataMod == [signAt 20 40]
#guard cycleSites (recursiveData (signAt 20 40) true) rootMod == []
#guard ScopeView.of closureScope (recursiveData (mainAt 20 40) false) rootMod ==
  ScopeView.of closureScope (recursiveData (mainAt 20 40) true) rootMod
#guard cycleSites (recursiveData (mainAt 20 40) false) rootMod == []
#guard cycleSites (recursiveData (mainAt 20 40) true) rootMod == []

end Kernel.Modules.Fixtures
