import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.SourceFormat
import Whitefoot.TypeProof.Sources

/-! # Const arguments in the type of a constant

A constant's scope has no parameters, so the type written on it is
requested at the empty substitution, as every other source of a request is
requested at the arguments of its use. `CArg.subst` folds an operation over
two literals, so the request for the constant's type carries the value the
operation gives. `Discovery.direct` and `Discovery.inferred` enumerate
exactly `DirectRequest` and `Inferred` (`mem_direct`, `mem_inferred`, with
the reader of `fullArgumentsRead`). -/

namespace Kernel.Modules.Fixtures.RootArguments

open Kernel.Modules
open Kernel.Modules.Fixtures
open Kernel.Modules.Fixtures.Chapter6Testing

private def marker (arg : TyW) : TyW := tyN "Marker" [arg]

/-- `struct Marker<const n: u64> { size: u8 }`,
`const item: Marker<arg> = Marker::<arg>(size: 1_u8);` and a `main` that
reads `item.size`. -/
private def markerProgram (arg : TyW) : Program :=
  constructed
    [.decl { kind := .struct, name := "Marker", generic := true,
             header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
             fields := [{ name := "size", ty := tyP "u8", site := cat 16 20 }], site := cat 10 15 },
     .decl (constItem "item" (marker arg) [.construct (here "Marker") [arg] none ["size"], .num 1 "u8"]
       (cat 30 60)),
     mainWith [stmt (.letE "s" (.atom (rd "item" (cat 802 806) [.field "size"]))) (cat 800 810)]]

private def sum : TyW := cOp (.num 2) "+" (.num 2)
private def four : TyW := cTerm (.num 4)
private def mainRef : DeclRef := .decl bundleModule "main"

private def requests (arg : TyW) : List Kernel.L3.NominalDemand :=
  Kernel.L3.Discovery.direct Kernel.L3.FullArguments.read fixtureParams l3Fixture (markerProgram arg)
    (Kernel.L3.root mainRef)

private def inferred (arg : TyW) : List (Site × Kernel.L3.Argument) :=
  Kernel.L3.Discovery.inferred Kernel.L3.FullArguments.read fixtureParams l3Fixture (markerProgram arg)
    (Kernel.L3.root mainRef)

private def requestArgs (arg : TyW) : List String := (requests arg).map fun d => reprStr d.args

private def opArgs : List Kernel.L3.Argument := [.constant (.op "+" (.lit 2) (.lit 2))]
private def fourArgs : List Kernel.L3.Argument := [.constant (.lit 4)]
private def markerAt (xs : List Kernel.L3.Argument) : Kernel.L3.Argument :=
  .nominal (.program bundleModule "Marker") xs

-- Both programs are accepted, and the supplied results are those of the table.
#guard runProbe (markerProgram sum) == .accept
#guard runProbe (markerProgram four) == .accept
#guard Kernel.L3.externalResults fixtureParams l3Fixture (markerProgram sum)

-- The constant's type is inferred at `main` with the operation evaluated,
-- and the request for `Marker` carries the value 4: none carries `2 + 2`.
#guard (inferred sum).any fun x => reprStr x.2 == reprStr (markerAt fourArgs)
#guard (requestArgs sum).contains (reprStr fourArgs)
#guard !(requestArgs sum).contains (reprStr opArgs)
#guard (requestArgs four).contains (reprStr fourArgs)

-- The request passes the checks `EntrySuccess` and `RootChecks` read, and
-- the term is full at `main`'s boundary scope, as `ViewOf` requires.
#guard (requests sum).all fun d =>
  (Kernel.L3.nominalFaults (Kernel.Inventory.ofProgram fixtureParams l3Fixture (markerProgram sum)) d).isEmpty
#guard (requests sum).all fun d => (Kernel.L3.constQuestions d.scope (Kernel.L3.constants d.args)).isEmpty
#guard match Kernel.L3.boundaryScope fixtureParams l3Fixture (markerProgram sum) mainRef with
  | some sc => (inferred sum).all fun x => Kernel.L3.fullArgument sc [] x.2
  | none => false

/-- The items of the types written on the constants `main` reads, before
substitution. -/
private def writtenItems (arg : TyW) : List Kernel.L3.Argument :=
  match Kernel.L3.Discovery.definition fixtureParams l3Fixture (markerProgram arg) mainRef with
  | some sc => (Kernel.L3.constantSources sc).flatMap fun x =>
      Kernel.L3.Discovery.items Kernel.L3.FullArguments.read x.2 none x.2.d.site x.2.d.constTy
  | none => []

-- The written type elaborates with the operation kept: the empty
-- substitution is what evaluates it.
#guard (writtenItems sum).any fun x => reprStr x == reprStr (markerAt opArgs)

/-! ## A const of a field's written type

`RootArguments.field_use` reads a field's written type as a written item of
its declaration, so `ConstsTraced` traces its consts. Substitution alone
leaves an operation whose value leaves `u64`; only the silent const
questions that `WrittenEvaluation` takes exclude that instance. -/

/-- `struct S<const n: u64> { items: Array<u8, n - 1> }` beside `main`. -/
private def fieldProgram : Program :=
  withMain
    [.decl { kind := .struct, name := "S", generic := true,
             header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
             fields := [{ name := "items", ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)],
                          site := cat 16 20 }],
             site := cat 10 15 }]

private def fieldScope : Option Kernel.NameScope :=
  ((fieldProgram.view constructedFile).decls.find? (·.name == "S")).map fun d =>
    Kernel.NameScope.of fixtureParams l3Fixture fieldProgram bundleModule constructedFile d

/-- The const arguments of the field's elaborated type at `ρ`. -/
private def fieldConsts (ρ : List Kernel.CArg) : Option (List Kernel.CArg) :=
  fieldScope.bind fun sc => sc.d.fields.head?.bind fun w =>
    match (Kernel.elabTy! sc none w.ty).subst [] ρ with
    | .named _ _ cs => some cs
    | _ => none

/-- Whether `S` asks no failed const question at `ρ`. -/
private def fieldQuiet (ρ : List Kernel.CArg) : Option Bool :=
  fieldScope.map fun sc => (Kernel.L3.constQuestions sc ρ).isEmpty

-- The field's written type is an expansion item of `S`.
#guard match fieldScope with
  | some sc => sc.d.fields.any fun w => (Kernel.L3.expansionItems sc.d).contains (none, w.ty, w.site)
  | none => false
-- At 0 the substituted capacity keeps `0 - 1`, and CONST-1 refuses that
-- instance.
#guard fieldConsts [.lit 0] == some [.op "-" (.lit 0) (.lit 1)]
#guard fieldQuiet [.lit 0] == some false
-- At 1 the questions are silent and the capacity is 0.
#guard fieldQuiet [.lit 1] == some true
#guard fieldConsts [.lit 1] == some [.lit 0]

/-! ## MOD-15 and the domain of BoundaryConstsQuiet

The records have the same function signature. Only the interface record
has an extra interface member, which a source function cannot declare. -/

namespace Boundary

open Kernel.L3

private def sig : Sig :=
  { u8Sig with generics := [{ name := "n", kind := "const", ty := tyP "u64" }] }

private def member : MemberView :=
  let ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)]
  { name := "get", sig := { results := [{ name := "items", ty }] },
    site := ⟨rootIface, 12, 24⟩ }

private def declaration (members : List MemberView) : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig, members, site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] sig with
    generic := true }

private def program (members : List MemberView) : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [.decl (declaration members)] }),
                (rootMain, { items := [.decl implementation] })] }

private def ref : DeclRef := .decl rootMod "f"

private def questions (members : List MemberView) (n : Nat) :
    Option (List Rejection × List Rejection) := do
  let p := program members
  let sc ← instanceScope fixtureParams l3Fixture p ref
  let sb ← boundaryScope fixtureParams l3Fixture p ref
  return (constQuestions sc [.lit n], constQuestions sb [.lit n])

#guard questions [] 0 == some ([], [])
#guard questions [member] 1 == some ([], [])
#guard questions [member] 0 == some ([], [condRej "CONST-1" 4 member.site ["n - 1", "-1", "u64"]])

private def p := program [member]

/-- Select by the set of reports. No order matters for an empty set. -/
private theorem selector : ∃ sel, SelectsByContent sel := by
  classical
  let pick (P : Rejection → Prop) := if h : ∃ r, P r then some h.choose else none
  refine ⟨fun xs => pick (fun r => ∃ s, (s, r) ∈ xs), ?_, ?_, ?_⟩
  · intro xs ys perm
    apply congrArg pick
    exact funext fun r => propext (exists_congr fun _ => perm.mem_iff)
  · intro xs r eq
    dsimp only [pick] at eq
    split at eq
    · rename_i h
      cases eq
      exact h.choose_spec
    · contradiction
  · intro xs
    cases xs with
    | nil => simp [pick]
    | cons x xs =>
      have h : ∃ a t, (t, a) ∈ x :: xs := ⟨x.2, x.1, List.mem_cons_self⟩
      simp only [pick, dite_eq_left h, reduceCtorEq]

private theorem recorded (m : ModId) : SourceRecord.interfaceRecorded p m = true := by
  by_cases file : m.interfaceFile = rootIface
  · have dir : m.dir = rootIface.1 := congrArg Prod.fst file
    have present : (p.recordsOf m).contains m.interfaceFile = true := by
      simp only [Program.recordsOf, show p.isBundleModule m = false from rfl,
        Bool.false_eq_true, ↓reduceIte, dir, file]
      rfl
    exact Bool.or_eq_true_iff.mpr (.inr present)
  · have other : m.interfaceFile ≠ rootMain := fun eq =>
      (by decide : "module.wfm" ≠ "main.wf") (congrArg Prod.snd eq)
    have missing : p.view m.interfaceFile = {} := by
      simp [Program.view, p, program, List.lookup_cons, beq_eq_false_iff_ne.mpr other,
        beq_eq_false_iff_ne.mpr file]
    rw [SourceRecord.interfaceRecorded, missing]
    simp [RecordView.decls, itemDecls]

set_option maxRecDepth 4096 in
private theorem formatOK : SourceFormat p := by
  have checks : (p.records.all fun x => x.2.decls.all fun d =>
      SourceRecord.paths x.1 x.2 d && SourceRecord.shape d) = true := by decide +kernel
  apply SourceRecord.program_format recorded
  intro f r mem
  refine ⟨?_, fun d hd => Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checks (f, r) mem) d hd)⟩
  rcases List.mem_cons.mp mem with eq | tail
  · cases eq
    rfl
  · cases List.mem_singleton.mp tail
    rfl

private def typed := p.typed fixtureParams l3Fixture
private def judgments := chapter6Judgments fixtureParams l3Fixture

#guard (moduleStaged fixtureParams l3Fixture typed.untyped rootMod).isEmpty

private def selectedModules :=
  match boundUnit typed with
  | .ok u => u.modules
  | _ => []

/-- Typing's per-declaration reports do not reduce in the kernel, so the
chapter 6 report list of the module is a premise here. The `#guard` above
evaluates it to the empty list. -/
private abbrev SemanticQuiet : Prop :=
  (moduleStaged fixtureParams l3Fixture typed.untyped rootMod).isEmpty = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem passed (sem : SemanticQuiet) : ∃ sel u, ModulesPass fixtureParams l3Fixture sel p u := by
  have unit : selectedModules = [rootMod] := by decide +kernel
  have five : (tagged (chapter5Judgments fixtureParams) typed rootMod).isEmpty = true := by decide +kernel
  have inv : (type6Inventory fixtureParams l3Fixture typed.untyped rootMod).isEmpty = true := by
    decide +kernel
  have six : tagged judgments typed rootMod = [] := by
    simp [tagged, judgments, chapter6Judgments, List.isEmpty_iff.mp inv, List.isEmpty_iff.mp sem]
  unfold selectedModules at unit
  split at unit <;> try contradiction
  rename_i u formed
  obtain ⟨sel, selects⟩ := selector
  refine ⟨sel, u, ⟨selects, formed, ?_⟩, formatOK⟩
  have empty : tagged (chapter5Judgments fixtureParams ++ judgments) typed rootMod = [] := by
    unfold tagged at five six ⊢
    rw [List.flatMap_append, List.isEmpty_iff.mp five, six]
    rfl
  have nil := (selects.2.2 []).mpr rfl
  change unitVerdicts fixtureParams sel judgments typed u.modules [] = none
  simp [unitVerdicts, unit, empty, nil]

/-- Every premise of `BoundaryConstsQuiet` holds of `p` at `[.lit 0]`
but its conclusion: the interface member's slot `n - 1` leaves `u64`,
and MOD-15 compares no member. -/
set_option maxRecDepth 4096 in
private theorem not_boundaryConstsQuiet (sem : SemanticQuiet) : ¬ BoundaryConstsQuiet := by
  intro transfer
  obtain ⟨sel, u, ok⟩ := passed sem
  have onlyModule : p.unitModules = [rootMod] := by decide +kernel
  have clean : ∀ m ∈ p.unitModules, mod15 fixtureParams p m = [] := by
    rw [onlyModule]
    intro m hm
    obtain rfl := List.mem_singleton.mp hm
    decide +kernel
  let sc := NameScope.of fixtureParams l3Fixture p rootMod rootMain implementation
  let sb := NameScope.of fixtureParams l3Fixture p rootMod rootIface (declaration [member])
  have scope : ScopeOf fixtureParams l3Fixture p ref sc := by
    refine ⟨rootMod, by rw [onlyModule]; exact List.mem_singleton_self _, rootMain,
      implementation, ?_, .inl rfl, rfl, rfl⟩
    have files : p.recordsOf rootMod = [rootIface, rootMain] := by decide +kernel
    rw [moduleDecls, files]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have defined : Defined fixtureParams l3Fixture p ref sc := by
    refine ⟨rootMod, rootMain, implementation, ?_, rfl⟩
    have impl : p.implRecords rootMod = [rootMain] := by decide +kernel
    simp only [ref, definitionOf, impl]
    rfl
  have bad : constQuestions sb [.lit 0] ≠ [] := by unfold sb; decide +kernel
  exact bad (transfer _ _ sel p u ok clean ref sc sb scope defined rfl [.lit 0] rfl
    (by simp) (by unfold sc; decide +kernel))

end Boundary

end Kernel.Modules.Fixtures.RootArguments
