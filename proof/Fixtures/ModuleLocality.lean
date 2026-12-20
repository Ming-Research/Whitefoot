import Fixtures.Modules

/-!
# Two pairs of programs that show what a module's verdict reads

`ModuleVerdictReadsOnlyInterfaces` (`Whitefoot/Modules/Statements.lean`)
states that a module's verdict is a function of its own records, the graph
records and the interface records of the modules it reaches. These pairs
show that the hypothesis can be met and is no stronger than needed.

- Pair 1 differs only in another module's implementation record: the
  closure scope's views of the calling module are equal, and so are its
  verdicts, while composition, which does read that record, differs.
- Pair 2 differs in a named module's interface: the views differ, and the
  verdict changes from none to MOD-5.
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

/- The host lists the interface and the implementation. Their order in
the record store is immaterial, but the first value of each key matters.
An absent dependency interface is distinct from a present empty one. -/
private def lookupPair (swap : Bool) : Program :=
  let body := (rootMain, pendingChecks.view rootMain)
  let iface := (rootIface, ({} : RecordView))
  let first := if swap then [iface, body] else [body, iface]
  { pendingChecks with records := first ++ [(rootMain, {})] }

#guard
  let p := lookupPair false
  let v := ScopeView.of closureScope p rootMod
  v.records == [(rootIface, some {}), (rootMain, some (pendingChecks.view rootMain))] &&
    v.interfaces == [(rootMod, some {}), (dataMod, none)] &&
    v == ScopeView.of closureScope (lookupPair true) rootMod &&
    v != ScopeView.of closureScope { p with records := (rootMain, {}) :: p.records } rootMod &&
    v != ScopeView.of closureScope { p with records := (dataIface, {}) :: p.records } rootMod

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

end Kernel.Modules.Fixtures
