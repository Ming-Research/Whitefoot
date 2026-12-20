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

/-! The records pass MOD-15 and every chapter 5 and 6 judgment, and at
`[.lit 0]` only the interface declaration asks a failed const question.
They are outside `SourceFormat`: GRAM-2's `fn_decl` has no members, and
`SourceRecord.kindShape` gives each declaration form only its own parts. -/

#guard mod15 fixtureParams p rootMod == []
#guard (moduleStaged fixtureParams l3Fixture (p.typed fixtureParams l3Fixture).untyped rootMod).isEmpty
-- The per-declaration shape admits the record; the per-kind shape does not.
#guard SourceRecord.shape (declaration [member])
#guard !SourceRecord.kindShape (declaration [member])
#guard SourceRecord.kindShape (declaration []) && SourceRecord.kindShape implementation

-- Other forms carrying another form's parts.
private def at0 : Site := ⟨rootIface, 0, 9⟩
private def u8Field (variant : Option String) : FieldView := { name := "x", ty := tyP "u8", variant, site := at0 }

#guard !SourceRecord.kindShape { implementation with body := false }
#guard !SourceRecord.kindShape { ifaceView "I" [] at0 with fields := [u8Field none] }
#guard !SourceRecord.kindShape { kind := .struct, name := "S", members := [member], site := at0 }
#guard !SourceRecord.kindShape
  { kind := .struct, name := "S", site := at0,
    header := { params := [{ name := "x", ty := tyP "u8" }] } }
#guard !SourceRecord.kindShape
  { kind := .enum, name := "E", variants := ["A"], fields := [u8Field (some "B")], site := at0 }
#guard SourceRecord.kindShape
  { kind := .enum, name := "E", variants := ["A"], modifier := .nocopy, fields := [u8Field (some "A")],
    site := at0 }

set_option maxRecDepth 4096 in
example : ¬ SourceFormat p := fun fmt => by
  have decls : (p.view rootIface).decls = [declaration [member]] := by decide +kernel
  have bad := fmt.kinds rootIface (declaration [member]) (by rw [decls]; exact List.mem_singleton_self _)
  revert bad
  decide +kernel

end Boundary

/-! ## A group introduction that names a binding

FN-3 says an introduction names an interface, and `groupFaults` refuses
one that names a binding under condition 3. Without that check nothing
holds the binders to a header, and MOD-15 compares a binder by its
position alone. The interface record could then write the type binder `T`
where the definition writes the const binder `t`: the const parameter `n`
would be const binder 0 at the interface declaration and const binder 1 at
the definition, and at the literal vector `[0, 1]` only the interface
declaration's `n - 1` would leave `u64`, against `BoundaryConstsQuiet`. -/

namespace BindingGroup

open Kernel.L3

/-- `interface I {}` and `binding B: I {}`. -/
private def iface : DeclView := { ifaceView "I" [] ⟨rootIface, 40, 54⟩ with isPublic := true }
private def bind : DeclView := { bindingView "B" "I" [] [] ⟨rootIface, 56, 72⟩ with isPublic := true }

/-- `fn f<interface B<binder>, const n: u64>(x: Array<u8, n - 1>) -> (result: u8) pure`. -/
private def sig (binder : String) : Sig :=
  { u8Sig with
    params := [{ name := "x", ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)] }],
    generics := [{ name := "B", kind := "interface", group := some (here "B"), binders := [binder] },
                 { name := "n", kind := "const", ty := tyP "u64" }] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig "T", site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "t") with
    generic := true }

private def p : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [.decl declaration, .decl iface, .decl bind] }),
                (rootMain, { items := [.decl implementation] })] }

private def ref : DeclRef := .decl rootMod "f"

private def scopes : Option (NameScope × NameScope) := do
  let sc ← instanceScope fixtureParams l3Fixture p ref
  let sb ← boundaryScope fixtureParams l3Fixture p ref
  return (sc, sb)

-- The definition expands `B<t>` to a const parameter, the interface
-- declaration `B<T>` to a type parameter; MOD-15 sees one signature.
#guard match scopes with
  | some (sc, sb) => header sc == [.const, .const] && header sb == [.ty, .const] &&
      constBinders sc.d.header.generics == ["t", "n"] && constBinders sb.d.header.generics == ["n"]
  | none => false
#guard mod15 fixtureParams p rootMod == []
-- At `[0, 1]` the definition's `n - 1` is `1 - 1`, the interface
-- declaration's `0 - 1`.
#guard match scopes with
  | some (sc, sb) => constQuestions sc [.lit 0, .lit 1] == [] &&
      constQuestions sb [.lit 0, .lit 1] ==
        [condRej "CONST-1" 4 declaration.site ["n - 1", "-1", "u64"]]
  | none => false

private def typed := p.typed fixtureParams l3Fixture

-- FN-3 condition 3 refuses each of the two introductions of the binding
-- `B`, at the declaration that writes it; the interface and the binding
-- have no FN-3 report.
#guard (moduleStaged fixtureParams l3Fixture typed.untyped rootMod).any fun (stage, r) =>
  stage == .semantic && r.rule == "FN-3" && r.payload.take 2 == ["condition 3", "B"] &&
    r.site == declaration.site
#guard ((moduleStaged fixtureParams l3Fixture typed.untyped rootMod).filter (·.2.rule == "FN-3")).map
    (fun x => (x.1 == .semantic, x.2.site, x.2.payload.take 2)) ==
  [(true, declaration.site, ["condition 3", "B"]), (true, implementation.site, ["condition 3", "B"])]

end BindingGroup

/-! ## A function parameter's signature split at its effect row

GRAM-2 ends every `fn_sig` in `effects`, which starts with `pure`, `reads`
or `writes`, but `SourceFormat` leaves a function parameter's row free.
MOD-15 compares that signature as one flat token stream, its row after its
results, and a const argument without an operation is a prefix of one with
an operation. So the interface declaration can write the result type
`Array<u8, n - 1>` and the row `pure` where the definition writes
`Array<u8, n>` and the row `- 1 pure`: one stream, and at the literal vector
`[0]` only the interface declaration's `n - 1` leaves `u64`, against
`BoundaryConstsQuiet`. -/

namespace RowSplit

open Kernel.L3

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

/-- `fn f<const n: u64, fn g() -> r: result row>() -> result: u8 pure`. -/
private def sig (result : TyW) (row : List STok) : Sig :=
  { u8Sig with
    generics := [{ name := "n", kind := "const", ty := tyP "u64" },
                 { name := "g", kind := "fn", fnSig := some { results := [{ name := "r", ty := result }], row } }] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig (tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)]) [.lit "pure"],
    site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)]
      (sig (tyN "Array" [tyP "u8", cTerm (.name "n")]) [.lit "-", .lit "1", .lit "pure"]) with
    generic := true }

private def p : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [.decl declaration] }), (rootMain, { items := [.decl implementation] })] }

private def ref : DeclRef := .decl rootMod "f"

private def scopes : Option (NameScope × NameScope) := do
  let sc ← instanceScope fixtureParams l3Fixture p ref
  let sb ← boundaryScope fixtureParams l3Fixture p ref
  return (sc, sb)

#guard mod15 fixtureParams p rootMod == []
-- At `[0]` the definition's `n` is `0`, the interface declaration's
-- `n - 1` is `-1`.
#guard match scopes with
  | some (sc, sb) => sc.d == implementation && sb.d == declaration && constQuestions sc [.lit 0] == [] &&
      constQuestions sb [.lit 0] == [condRej "CONST-1" 4 declaration.site ["n - 1", "-1", "u64"]]
  | none => false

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
      simp [Program.view, p, List.lookup_cons, beq_eq_false_iff_ne.mpr other,
        beq_eq_false_iff_ne.mpr file]
    rw [SourceRecord.interfaceRecorded, missing]
    simp [RecordView.decls, itemDecls]

set_option maxRecDepth 4096 in
private theorem formatOK : SourceFormat p := by
  have checks : (p.records.all fun x => x.2.decls.all fun d =>
      SourceRecord.paths x.1 x.2 d && SourceRecord.shape d && SourceRecord.kindShape d) = true := by
    decide +kernel
  apply SourceRecord.program_format recorded
  intro f r mem
  have each (d) (hd : d ∈ r.decls) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checks (f, r) mem) d hd)
  refine ⟨?_, fun d hd => Bool.and_eq_true_iff.mp (each d hd).1, fun d hd => (each d hd).2⟩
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
set_option maxHeartbeats 2400000 in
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

set_option maxRecDepth 4096 in
/-- Every premise of `BoundaryConstsQuiet` holds of `p` at `[0]` but its
conclusion. -/
theorem not_boundaryConstsQuiet (sem : SemanticQuiet) : ¬ BoundaryConstsQuiet := by
  intro transfer
  obtain ⟨sel, u, ok⟩ := passed sem
  have onlyModule : p.unitModules = [rootMod] := by decide +kernel
  have clean : ∀ m ∈ p.unitModules, mod15 fixtureParams p m = [] := by
    rw [onlyModule]
    intro m hm
    obtain rfl := List.mem_singleton.mp hm
    decide +kernel
  let sc := NameScope.of fixtureParams l3Fixture p rootMod rootMain implementation
  let sb := NameScope.of fixtureParams l3Fixture p rootMod rootIface declaration
  have scope : ScopeOf fixtureParams l3Fixture p ref sc := by
    refine ⟨rootMod, by rw [onlyModule]; exact List.mem_singleton_self _, rootMain,
      implementation, ?_, .inl rfl, rfl, rfl⟩
    have decls : moduleDecls p rootMod = [(rootIface, declaration), (rootMain, implementation)] := by
      decide +kernel
    rw [decls]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have defined : Defined fixtureParams l3Fixture p ref sc := by
    refine ⟨rootMod, rootMain, implementation, ?_, rfl⟩
    have impl : p.implRecords rootMod = [rootMain] := by decide +kernel
    simp only [ref, definitionOf, impl]
    rfl
  have bad : constQuestions sb [.lit 0] ≠ [] := by unfold sb; decide +kernel
  exact bad (transfer _ _ sel p u ok clean ref sc sb scope defined rfl [.lit 0]
    (by unfold sc; decide +kernel) (by simp) (by unfold sc; decide +kernel))

end RowSplit

end Kernel.Modules.Fixtures.RootArguments
