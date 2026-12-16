import Fixtures.Chapter6Testing
import Fixtures.TypeInterface

/-! # GRAM-2 and the input to the chapter 6 scope theorem -/

namespace Kernel.Modules.Fixtures.ScopeRecords

open Kernel
open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def clean (p : Program) : Bool :=
  let t := p.typed fixtureParams l3Fixture
  match boundUnit t with
  | .ok u => (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++
      chapter6Judgments fixtureParams l3Fixture) t)).isEmpty
  | _ => false

private def scope (p : Program) (d : DeclView) : NameScope :=
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def values (p : Program) (d : DeclView) : List Ty :=
  valueTypes (typeDecl (scope p d) (Inventory.ofProgram fixtureParams l3Fixture p)).2

-- Declaration membership is proved separately by its index in moduleDecls.
-- This avoids requiring decidable equality of whole declaration records.
private def admitted (p : Program) : Bool :=
  clean p && decide (bundleModule ∈ p.unitModules)

private theorem selector : ∃ sel, SelectsByContent sel := by
  classical
  let pick (P : Rejection → Prop) : Option Rejection :=
    if h : ∃ r, P r then some (Classical.choose h) else none
  refine ⟨fun xs => pick (fun r => ∃ s, (s, r) ∈ xs), ?_, ?_, ?_⟩
  · intro xs ys perm
    apply congrArg pick
    funext r
    exact propext (exists_congr fun _ => perm.mem_iff)
  · intro xs r eq
    dsimp only [pick] at eq
    split at eq <;> try contradiction
    rename_i h
    cases eq
    exact Classical.choose_spec h
  · intro xs
    dsimp only [pick]
    split
    · rename_i h
      obtain ⟨r, s, mem⟩ := h
      constructor
      · intro eq; cases eq
      · intro eq; rw [eq] at mem; contradiction
    · rename_i h
      constructor
      · intro _
        cases xs with
        | nil => rfl
        | cons pair _ => exact False.elim (h ⟨pair.2, pair.1, List.mem_cons_self⟩)
      · intro _; rfl

private theorem passed {p : Program} (h : clean p = true) :
    ∃ sel u, L3.ModulesPass fixtureParams l3Fixture sel p u := by
  obtain ⟨sel, valid⟩ := selector
  simp only [clean] at h
  split at h <;> try contradiction
  rename_i u bound
  refine ⟨sel, u, valid, bound, ?_⟩
  have empty := List.isEmpty_iff.mp h
  have noReport := (valid.2.2 []).mpr rfl
  simp only [unitVerdicts, empty, List.filter_nil, List.nil_append, noReport]
  apply List.findSome?_eq_none_iff.mpr
  intro m hm
  rw [List.flatMap_eq_nil_iff.mp empty m hm]
  exact noReport

private def free (p : Program) (d : DeclView) : Bool :=
  admitted p && (boundsOf (scope p d) d).isEmpty &&
    (values p d).any fun | .param 0 => true | _ => false

private theorem refutes {p : Program} {d : DeclView}
    (hd : (constructedFile, d) ∈ moduleDecls p bundleModule) (h : free p d = true) :
    ¬ ScopeTypeSources := by
  simp only [free, admitted, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨ok, hm⟩, zero⟩, mem⟩ := h
  obtain ⟨sel, u, pass⟩ := passed ok
  obtain ⟨t, ht, eq⟩ := List.any_eq_true.mp mem
  have param : t = .param 0 := by split at eq <;> first | assumption | rfl | contradiction
  subst t
  intro scopes
  have result := scopes fixtureParams l3Fixture sel p u pass fixture_rows bundleModule hm constructedFile d hd
  have typed := result.1 (.param 0) ((L3.valueType_iff _ _).mpr ht)
  have bad : 0 < (boundsOf (scope p d) d).length := typed.2.1 0 List.mem_cons_self
  rw [zero] at bad
  exact Nat.not_lt_zero _ bad

-- A type position has the empty kind in the record view. The name
-- table and expandParams both read an unknown tag as a type, but
-- groupFaults matches a const binder to it.
private def getMember := callW (here "I") (cat 110 115) (member := some "get")

private def consumer (binder : String) : DeclView :=
  unitDecl "take" [{ name := "I", kind := "interface", group := some (here "I"), binders := [binder] }]
    100 [stmt (.letE "x" (.call getMember)) (cat 102 116)]

private def memberProgram (kind binder : String) : Program :=
  withMain [.decl (ifaceView "I"
    [{ name := "get", site := cat 12 19,
       sig := { results := [{ name := "r", ty := tyN "T" }], row := [.lit "pure"] } }]
    (cat 5 9) [{ name := "T", kind }]), .decl (consumer binder)]

private def memberResult (kind binder : String) (count : Nat) : Bool :=
  let p := memberProgram kind binder
  let d := consumer binder
  let sc := scope p d
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let cx := (typeDecl sc inv).2
  admitted p && (boundsOf sc d).length == count &&
    match (Kernel.resolveCallee cx (some 0) getMember |>.run {}).1 with
    | some (.member (.decl m "I") _ "get") =>
      m == bundleModule && (cx.locals.lookup ("x", some 0, .block [])).bind (·.mt.ownedTy?) == some (.param 0)
    | _ => false

example (kind binder : String) :
    (constructedFile, consumer binder) ∈ moduleDecls (memberProgram kind binder) bundleModule :=
  List.mem_iff_getElem?.mpr ⟨1, rfl⟩

#guard memberResult "" "U" 1
#guard !clean (memberProgram "" "n")
#guard memberResult "type" "n" 0
#guard free (memberProgram "type" "n") (consumer "n")

-- GRAM-2 has no generic list on a binding. If a hand-built record
-- supplies one, the second binding reads the first binding's parameter.
private def width : Generic := { name := "n", kind := "const", ty := tyP "u64" }
private def groupDecl := ifaceView "I" [] (cat 10 20) [width]
private def firstBinding (extra : Bool) : DeclView :=
  { bindingView "A" "I" [cTerm (.name "n")] [] (cat 40 45) with
    header := { generics := if extra then [width] else [] } }
private def second : DeclView := bindingView "B" "I" [tyN "A"] [] (cat 60 70)
private def bound (extra : Bool) : Program :=
  withMain [.decl groupDecl, .decl (firstBinding extra), .decl second]

#guard !clean (bound false)
#guard admitted (bound true)
#guard (second.constSlots (scope (bound true) second)).any fun a =>
  a.receiver == some Ty.u64 &&
    (elabConst a.source a.point a.sites.argument a.value).toOption == some (.param 0)

-- The slot is a WrittenConst by the statement's own relation, independently
-- of the collector and of the as-yet unproved ConstArgumentSources.
private def supplied : ConstSlot :=
  { root := 0, head := 0, position := 0, token := 1
    sites := second.sitesAt 0 1 second.site
    source := scope (bound true) (firstBinding true)
    origin := (0, 1), point := none, value := { left := .name "n" }, receiver := some Ty.u64 }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem bindingWritten : L3.WrittenConst (scope (bound true) second) supplied Ty.u64 := by
  let sc := scope (bound true) second
  refine ⟨rfl, none, second.site, .typeName, here "I", [tyN "A"], ?_, ?_, rfl, ?_⟩
  · exact ⟨tyN "I" [tyN "A"], [], tyN "A", [], rfl, rfl, rfl,
      .inr ⟨rfl, rfl, .inl rfl⟩⟩
  · exact .binding sc none second.site 0 1 (here "A") (.decl bundleModule "A")
      (firstBinding true) supplied.source (here "I") [cTerm (.name "n")] [] 0 1
      rfl rfl rfl (.direct supplied.source none (firstBinding true).site 0 1 [] rfl rfl rfl)
  · have resolved : Modules.resolvePath sc.pr sc.p sc.m sc.f .typeName (here "I") =
        some (.decl (.decl bundleModule "I") groupDecl) := rfl
    change L3.ReceivesConst sc .typeName (here "I") 0 Ty.u64
    unfold L3.ReceivesConst
    rw [resolved]
    exact ⟨scope (bound true) groupDecl, "n", rfl, rfl⟩

set_option maxRecDepth 4096 in
example (ok : admitted (bound true) = true) : ¬ ScopeTypeSources := by
  obtain ⟨clear, hm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sel, u, pass⟩ := passed clear
  have hd : (constructedFile, second) ∈ moduleDecls (bound true) bundleModule :=
    List.mem_iff_getElem?.mpr ⟨2, rfl⟩
  intro scopes
  have result := scopes fixtureParams l3Fixture sel (bound true) u pass fixture_rows
    bundleModule (of_decide_eq_true hm) constructedFile second hd
  obtain ⟨a, ha, good⟩ := result.2.2 supplied Ty.u64 bindingWritten
  have read : elabConst supplied.source supplied.point supplied.sites.argument supplied.value =
      .ok (.param 0) := rfl
  rw [read] at ha
  cases ha
  exact Nat.not_lt_zero 0 good

-- A const declaration has no generic list either. An empty cvalue is
-- also outside GRAM-2 and supplies no item to the evaluator.
private def reader : DeclView :=
  unitDecl "read" [] 100 [stmt (.letE "x" (.atom (rd "item" (cat 110 114)))) (cat 102 115)]
private def freeConstant (extra : Bool) : Program :=
  withMain [.decl { kind := .constDecl, name := "item", site := cat 10 20, constTy := tyN "T",
                    header := { generics := if extra then [{ name := "T" }] else [] } }, .decl reader]

example : (constructedFile, reader) ∈ moduleDecls (freeConstant true) bundleModule :=
  List.mem_iff_getElem?.mpr ⟨1, rfl⟩

#guard !clean (freeConstant false)
#guard free (freeConstant true) reader

-- Recheck the direct call of a9af186de with the current interface and
-- the same antecedent as the header probes. The result is a nominal
-- whose declaration the original unit never selected.
open Kernel.Modules.Reader (stdDir)

private def snap : ModId := ⟨stdDir, ["snapshot"]⟩
private def snapFile : FileId := (stdDir ++ ["snapshot"], "module.wfm")
private def callMain : DeclView :=
  mainView [stmt (.letE "x" (.call (callW (stdP ["snapshot", "make"]) (cat 800 820)))) (cat 795 821),
    exitWith "0" (cat 900 930)] (cat 780 790)
private def direct : Program :=
  bundleProgram constructedFile { items := caseAliases (cat 0 1) (cat 1 2) ++ [.decl callMain] }
    [(snapFile, { items := [
      .decl { kind := .struct, name := "Token", isPublic := true, site := ⟨snapFile, 0, 10⟩ },
      .decl { kind := .func, name := "make", doc := true, isPublic := true, site := ⟨snapFile, 12, 40⟩,
              header := { results := [{ name := "result", ty := tyN "Token" }], row := [.lit "pure"] } }] })]

private def missing (p : Program) (d : DeclView) : Bool :=
  admitted p && (values p d).any fun
    | .named id _ _ => ((Inventory.ofProgram fixtureParams l3Fixture p).find? id).isNone
    | _ => false

example (p : Program) (d : DeclView) (hd : (constructedFile, d) ∈ moduleDecls p bundleModule)
    (h : missing p d = true) : ¬ ScopeTypeSources := by
  simp only [missing, admitted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ok, hm⟩, mem⟩ := h
  obtain ⟨sel, u, pass⟩ := passed ok
  obtain ⟨t, ht, absent⟩ := List.any_eq_true.mp mem
  intro scopes
  have result := scopes fixtureParams l3Fixture sel p u pass fixture_rows bundleModule hm constructedFile d hd
  have applied := (result.1 t ((L3.valueType_iff _ _).mpr ht)).1
  cases t <;> try contradiction
  rename_i id ts cs
  change ((Inventory.ofProgram fixtureParams l3Fixture p).find? id).isNone = true at absent
  obtain ⟨_, found, _⟩ := (L3.applied_named.mp applied).1
  rw [found] at absent
  cases absent

example : (constructedFile, callMain) ∈ moduleDecls direct bundleModule :=
  List.mem_iff_getElem?.mpr ⟨0, rfl⟩
#guard !direct.unitModules.contains snap
#guard (direct.typed fixtureParams l3Fixture).unitModules.contains snap
#guard (values direct callMain).contains (.named (.program snap "Token") [] [])
#guard missing direct callMain

end Kernel.Modules.Fixtures.ScopeRecords
