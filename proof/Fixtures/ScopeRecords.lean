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

-- The guard checks the entire antecedent of ScopeTypeSources at 59e1da8f0.
-- The implication below connects the executable checks to the statement.
private def admitted (p : Program) (d : DeclView) : Bool :=
  clean p && decide (bundleModule ∈ p.unitModules) &&
    decide ((constructedFile, d) ∈ moduleDecls p bundleModule)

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
  admitted p d && (boundsOf (scope p d) d).isEmpty &&
    (values p d).any fun | .param 0 => true | _ => false

private theorem refutes {p : Program} {d : DeclView} (h : free p d = true) :
    ¬ ScopeTypeSources := by
  simp only [free, admitted, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨ok, hm⟩, hd⟩, zero⟩, mem⟩ := h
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
  admitted p d && (boundsOf sc d).length == count &&
    match (Kernel.resolveCallee cx (some 0) getMember |>.run {}).1 with
    | some (.member (.decl m "I") _ "get") =>
      m == bundleModule && (cx.locals.lookup ("x", some 0, .block [])).bind (·.mt.ownedTy?) == some (.param 0)
    | _ => false

#guard memberResult "" "U" 1
#guard !clean (memberProgram "" "n")
#guard memberResult "type" "n" 0
#guard free (memberProgram "type" "n") (consumer "n")

-- GRAM-2 has no generic list on a binding. If a hand-built record
-- supplies one, the second binding reads the first binding's parameter.
private def width : Generic := { name := "n", kind := "const", ty := tyP "u64" }
private def second : DeclView := bindingView "B" "I" [tyN "A"] [] (cat 60 70)
private def bound (extra : Bool) : Program :=
  let first := bindingView "A" "I" [cTerm (.name "n")] [] (cat 40 45)
  withMain [.decl (ifaceView "I" [] (cat 10 20) [width]),
    .decl { first with header := { generics := if extra then [width] else [] } }, .decl second]

#guard !clean (bound false)
#guard admitted (bound true) second
#guard (second.constSlots (scope (bound true) second)).any fun a =>
  a.receiver == some Ty.u64 &&
    (elabConst a.source a.point a.sites.argument a.value).toOption == some (.param 0)

-- A const declaration has no generic list either. An empty cvalue is
-- also outside GRAM-2 and supplies no item to the evaluator.
private def reader : DeclView :=
  unitDecl "read" [] 100 [stmt (.letE "x" (.atom (rd "item" (cat 110 114)))) (cat 102 115)]
private def freeConstant (extra : Bool) : Program :=
  withMain [.decl { kind := .constDecl, name := "item", site := cat 10 20, constTy := tyN "T",
                    header := { generics := if extra then [{ name := "T" }] else [] } }, .decl reader]

#guard !clean (freeConstant false)
#guard free (freeConstant true) reader

end Kernel.Modules.Fixtures.ScopeRecords
