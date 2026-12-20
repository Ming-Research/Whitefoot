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

/-! ## A private field outside the layout path (TYPE-2, MOD-8) -/

private def layoutSites (p : Program) (m : ModId) : List Site :=
  (tagged (chapter6Judgments fixtureParams l3Fixture) p m).filterMap fun (_, r) =>
    if r.rule == "TYPE-2" then some r.site else none

/- `Start` stores `D0<Start>`. Each generic wrapper stores two nested
applications of the next wrapper, and the last stores its parameter.
Following fields returns to Start after 512 steps. The other module's
field has no part in the cycle. -/

private def startField := mainAt 15 31

private def nestedLayout (deep : Bool) : Program :=
  let start : DeclView :=
    { kind := .struct, name := "Start", site := mainAt 0 14,
      fields := [{ name := "next", ty := tyN "D0" [tyN "Start"], site := startField }] }
  let wrappers := (List.range 9).map fun i =>
    let n := s!"D{i + 1}"
    let inner := if i == 8 then tyN "T" else tyN n [tyN n [tyN "T"]]
    let a := 40 + 40 * i
    ItemView.decl
      { kind := .struct, name := s!"D{i}", site := mainAt a (a + 14),
        generic := true, header := { generics := [{ name := "T" }] },
        fields := [{ name := "value", ty := inner, site := mainAt (a + 15) (a + 34) }] }
  let field := (List.range (if deep then 6 else 0)).foldl (fun t _ => tyN "Option" [t]) (tyP "u8")
  let other : DeclView :=
    { kind := .struct, name := "Other", site := signAt 0 14,
      fields := [{ name := "value", ty := field, site := signAt 15 74 }] }
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl other] }), (rootIface, {}),
     (rootMain, { items := .decl start :: wrappers })]

#guard (nestedLayout false).unitModules == [dataMod, rootMod]
#guard (nestedLayout true).unitModules == [dataMod, rootMod]
#guard ScopeView.of closureScope (nestedLayout false) rootMod ==
  ScopeView.of closureScope (nestedLayout true) rootMod
#guard layoutSites (nestedLayout true) rootMod == [startField]
#guard layoutSites (nestedLayout false) rootMod == [startField]

-- Compare the whole report as well as its site. The last destination
-- closes the path, so it adds no owner to the payload.
#guard
  let faults := fun deep =>
    (tagged (chapter6Judgments fixtureParams l3Fixture) (nestedLayout deep) rootMod).filter
      fun (_, r) => r.rule == "TYPE-2"
  match faults false, faults true with
  | [(.semantic, r)], [(.semantic, s)] =>
    r == s && r.site == startField && r.payload.head? == some "condition 4" &&
    r.payload.length == 513
  | _, _ => false

end Kernel.Modules.Fixtures
