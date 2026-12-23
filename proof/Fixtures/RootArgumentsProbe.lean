import Whitefoot.TypeProof.BoundaryConsts
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Fixtures.Chapter6Testing
import Fixtures.VerdictInputs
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
    match (Kernel.elabTy! sc none w.ty).subst [] ρ [] with
    | .named _ _ cs _ => some cs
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
#guard (moduleReports fixtureParams l3Fixture (p.typed fixtureParams l3Fixture).untyped rootMod).isEmpty
-- The per-declaration shape admits the record; the per-kind shape does not.
#guard SourceRecord.shape (declaration [member])
#guard !SourceRecord.kindShape (declaration [member])
#guard SourceRecord.kindShape (declaration []) && SourceRecord.kindShape implementation

-- Other forms carrying another form's parts.
private def at0 : Site := ⟨rootIface, 0, 9⟩
private def u8Field (variant : Option String) : FieldView := { name := "x", ty := tyP "u8", variant, site := at0 }

#guard !SourceRecord.kindShape { implementation with body := false }
#guard !SourceRecord.kindShape { implementation with fields := [u8Field none] }
#guard !SourceRecord.kindShape { implementation with variants := ["A"] }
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
-- A function's row and a member's row are each an `effects`.
#guard !SourceRecord.kindShape { implementation with header := { sig with row := [] } }
#guard !SourceRecord.kindShape (ifaceView "I" [member] at0)
#guard SourceRecord.kindShape (ifaceView "I" [{ member with sig := { member.sig with row := [.lit "pure"] } }] at0)

-- GRAM-2 names a struct, enum, interface and binding by a TYPEID and a
-- function and a const by an IDENT.
#guard SourceRecord.kindShape { kind := .struct, name := "S", site := at0 }
#guard SourceRecord.kindShape { kind := .constDecl, name := "k", site := at0 }
#guard !SourceRecord.kindShape { kind := .struct, name := "s", site := at0 }
#guard !SourceRecord.kindShape { implementation with name := "F" }
#guard !SourceRecord.kindShape { ifaceView "I" [] at0 with name := "i" }
#guard !SourceRecord.kindShape { kind := .constDecl, name := "K", site := at0 }

-- A member, a field, a parameter and a result are named by an IDENT and a
-- variant by a TYPEID, in a header, in an interface member and in a function
-- parameter's signature.
private def namedMember (name param result : String) : MemberView :=
  { name, sig := { params := [{ name := param, ty := tyP "u8" }],
                   results := [{ name := result, ty := tyP "u8" }], row := [.lit "pure"] }, site := at0 }
private def namedFormal (param result : String) : DeclView :=
  let s := (namedMember "g" param result).sig
  { implementation with header := { sig with
      generics := [{ name := "g", kind := "fn", fnSig := some { params := s.params, results := s.results, row := s.row } }] } }
private def inSource (d : DeclView) : Bool := SourceRecord.shape d && SourceRecord.kindShape d

#guard inSource (ifaceView "I" [namedMember "get" "x" "r"] at0)
#guard !inSource (ifaceView "I" [namedMember "Get" "x" "r"] at0)
#guard !inSource (ifaceView "I" [namedMember "get" "X" "r"] at0)
#guard !inSource (ifaceView "I" [namedMember "get" "x" "R"] at0)
#guard inSource { implementation with header := { sig with params := [{ name := "x", ty := tyP "u8" }] } }
#guard !inSource { implementation with header := { sig with params := [{ name := "X", ty := tyP "u8" }] } }
#guard !inSource { implementation with header := { sig with results := [{ name := "R", ty := tyP "u8" }] } }
#guard inSource (namedFormal "x" "r")
#guard !inSource (namedFormal "X" "r")
#guard !inSource (namedFormal "x" "R")
#guard inSource { kind := .struct, name := "S", fields := [u8Field none], site := at0 }
#guard !inSource { kind := .struct, name := "S", fields := [{ u8Field none with name := "X" }], site := at0 }
#guard inSource { kind := .enum, name := "E", variants := ["A"], fields := [u8Field (some "A")], site := at0 }
#guard !inSource
  { kind := .enum, name := "E", variants := ["A"], fields := [{ u8Field (some "A") with name := "X" }], site := at0 }
#guard !inSource { kind := .enum, name := "E", variants := ["a"], site := at0 }

-- An alias's `upper` flag agrees with its spelling.
#guard SourceRecord.aliasClass { name := "Pos", upper := true, path := here "Pos", site := at0 }
#guard SourceRecord.aliasClass { name := "pos", upper := false, path := here "pos", site := at0 }
#guard !SourceRecord.aliasClass { name := "pos", upper := true, path := here "Pos", site := at0 }
#guard !SourceRecord.aliasClass { name := "Pos", upper := false, path := here "pos", site := at0 }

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
#guard (moduleReports fixtureParams l3Fixture typed.untyped rootMod).any fun (stage, r) =>
  stage == .semantic && r.rule == "FN-3" && r.payload.take 2 == ["condition 3", "B"] &&
    r.site == declaration.site
#guard ((moduleReports fixtureParams l3Fixture typed.untyped rootMod).filter (·.2.rule == "FN-3")).map
    (fun x => (x.1 == .semantic, x.2.site, x.2.payload.take 2)) ==
  [(true, declaration.site, ["condition 3", "B"]), (true, implementation.site, ["condition 3", "B"])]

end BindingGroup

/-! ## A function parameter's signature split at its effect row

When MOD-15 compared a function parameter's signature as one flat token
stream, its row after its results, a const argument without an operation
was a prefix of one with an operation. So the interface declaration could
write the result type `Array<u8, n - 1>` and the row `pure` where the
definition wrote `Array<u8, n>` and the row `- 1 pure`: one stream, and at the literal
vector `[0]` only the interface declaration's `n - 1` leaves `u64`, against
`BoundaryConstsQuiet`. GRAM-2 ends every `fn_sig` in `effects`, which EFF-1
starts with `pure`, `reads` or `writes`, and `SourceRecord.genericParam`
refuses the definition's function parameter. MOD-15 now compares a function
parameter's signature by its parts and refuses the definition too. -/

namespace RowSplit

open Kernel.L3

/-- `fn g() -> r: result row`. -/
private def formal (result : TyW) (row : List STok) : Generic :=
  { name := "g", kind := "fn", fnSig := some { results := [{ name := "r", ty := result }], row } }

private def declared : Generic := formal (tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)]) [.lit "pure"]
private def defined : Generic :=
  formal (tyN "Array" [tyP "u8", cTerm (.name "n")]) [.lit "-", .lit "1", .lit "pure"]

/-- `fn f<const n: u64, g>() -> result: u8 pure`. -/
private def sig (g : Generic) : Sig :=
  { u8Sig with generics := [{ name := "n", kind := "const", ty := tyP "u64" }, g] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig declared, site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig defined) with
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

#guard (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
  [("MOD-15", implementation.site, ["generic 2"])]
-- At `[0]` the definition's `n` is `0`, the interface declaration's
-- `n - 1` is `-1`.
#guard match scopes with
  | some (sc, sb) => sc.d == implementation && sb.d == declaration && constQuestions sc [.lit 0] == [] &&
      constQuestions sb [.lit 0] == [condRej "CONST-1" 4 declaration.site ["n - 1", "-1", "u64"]]
  | none => false
#guard SourceRecord.genericParam declared && !SourceRecord.genericParam defined

set_option maxRecDepth 4096 in
example : ¬ SourceFormat p := fun fmt => by
  have decls : (p.view rootMain).decls = [implementation] := by decide +kernel
  have bad := fmt.shape rootMain implementation (by rw [decls]; exact List.mem_singleton_self _)
  revert bad
  decide +kernel

end RowSplit

/-! ## A function parameter's signature split between its results and its row

A function parameter's row starts with `pure`, `reads` or `writes`, but when
MOD-15 compared the signature as one flat stream, each result's name and kind
among its tokens, while the model's records leave the names of a signature's
results and the tokens of its row after the first unread, the interface
declaration could give its function parameter the results `r: unit`
and `pure: Array<u8, n - 1>` with the row `pure`, where the definition wrote
the one result `r: unit` and the row `pure` followed by the second result's
kind, the tokens of its type and the row `pure`: one stream. The second
result's type is a const root of the interface declaration alone, and at the
literal vector `[0]` its `n - 1` leaves `u64`, against `BoundaryConstsQuiet`.
GRAM-2 writes a `result_binding` with an IDENT, which excludes the fixed atom
`pure` [FORM-3], and EFF-1 spells the empty row `pure` alone, so the spec
excludes both records; the source format refuses the first for the name
`pure`. MOD-15 now compares a function parameter's signature
by its parts, its results apart from its row, and refuses the definition. -/

namespace ResultRow

open Kernel.L3

/-- `fn g() -> results row`. -/
private def formal (results : List Param) (row : List STok) : Generic :=
  { name := "g", kind := "fn", fnSig := some { results, row } }

private def unitResult : Param := { name := "r", ty := tyP "unit" }

private def declared : Generic :=
  formal [unitResult, { name := "pure", ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)] }]
    [.lit "pure"]

/-- The row `pure`, then the declaration's second result's kind, the tokens
of its type and its row. -/
private def defined : Generic :=
  formal [unitResult]
    [.lit "pure", .lit "", .path (here "Array"), .lit "<2>", .lit "u8", .binder "n", .lit "-", .lit "1",
     .lit "pure"]

/-- `fn f<const n: u64, g>() -> result: u8 pure`. -/
private def sig (g : Generic) : Sig :=
  { u8Sig with generics := [{ name := "n", kind := "const", ty := tyP "u64" }, g] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig declared, site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig defined) with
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

private def typed := p.typed fixtureParams l3Fixture

#guard (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
  [("MOD-15", implementation.site, ["generic 2"])]
-- At `[0]` the definition writes no const argument, the interface
-- declaration's `n - 1` is `-1`.
#guard match scopes with
  | some (sc, sb) => sc.d == implementation && sb.d == declaration && constQuestions sc [.lit 0] == [] &&
      constQuestions sb [.lit 0] == [condRej "CONST-1" 4 declaration.site ["n - 1", "-1", "u64"]]
  | none => false
-- The source format refuses the declaration for its result's name alone.
#guard !SourceRecord.token [.ident] "pure"
#guard !SourceRecord.genericParam declared && SourceRecord.genericParam defined
#guard SourceRecord.genericParam (formal [unitResult, { name := "q", ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.num 1)] }]
  [.lit "pure"])
#guard p.records.all fun (f, r) => r.decls.all fun d =>
  SourceRecord.paths f r d && SourceRecord.shape d == (d == implementation) && SourceRecord.kindShape d
#guard match boundUnit typed with
  | .ok u => u.modules.length == 1
  | _ => false
-- MOD-15 is the one report of the module's chapter 5 judgments.
#guard ((tagged (chapter5Judgments fixtureParams) typed rootMod).map (·.2.rule)) == ["MOD-15"]
#guard (type6Inventory fixtureParams l3Fixture typed.untyped rootMod).isEmpty
#guard (moduleReports fixtureParams l3Fixture typed.untyped rootMod).isEmpty

end ResultRow

/-! ## A contract definition named like a function parameter

TYPE-6 lets a contract definition share a function parameter's spelling,
since the two have different use classes. When MOD-15's `normalize`
replaced every binder token of a signature that a one-atom contract
definition names by that atom, the tokens of the header's types included,
the interface declaration could write the const argument `n - g`, where `g`
is both the function parameter `g` and the definition `define g = m`, and
the definition write `n - m`: one stream. A const argument's lookup admits
no function parameter and sees no contract definition, so the declaration's
`g` would have to resolve at module level, here to the alias
`use pkg::data::k as g`, a named const of value 1; at `[0, 0]` only the
interface declaration's `n - g` would leave `u64`. MOD-4 refuses that
alias, which the function parameter `g` shadows, and every other module
level `g` is a declaration the definition `g` competes with under TYPE-6.
A written type now takes no atom and reads `g` as the alias's identity, so
MOD-15 refuses the definition too. -/

namespace AtomDefine

open Kernel.L3

/-- `public const k: u64 = 1;` in `data`. -/
private def konst : DeclView :=
  { kind := .constDecl, name := "k", isPublic := true, constTy := tyP "u64", cvalue := [.num 1 "u64"],
    site := ⟨dataIface, 0, 25⟩ }

private def formal : Generic :=
  { name := "g", kind := "fn", fnSig := some { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } }

/-- `fn f<const n: u64, const m: u64, fn g() -> r: unit pure>(x: Array<u8, n - right>) -> result: u8 pure`
with `clauses`. -/
private def sig (right : String) (clauses : List Clause) : Sig :=
  { u8Sig with
    params := [{ name := "x", ty := tyN "Array" [tyP "u8", cOp (.name "n") "-" (.name right)] }],
    generics := [{ name := "n", kind := "const", ty := tyP "u64" }, { name := "m", kind := "const", ty := tyP "u64" },
                 formal],
    clauses }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig "g" [.define "g" [.binder "m"]], site := ⟨rootIface, 30, 90⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "m" []) with
    generic := true }

private def p : Program :=
  { host := { dirs := [[], ["data"]], files := [graphFile, rootIface, rootMain, dataIface] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row ["data"] [], row [] [pkgP ["data"]]] })], main := .graph [],
    records := [(rootIface, { items := [pathAlias "g" false ["data", "k"] rootIface 0 22, .decl declaration] }),
                (rootMain, { items := [.decl implementation] }),
                (dataIface, { items := [.decl konst] })] }

private def ref : DeclRef := .decl rootMod "f"

private def scopes : Option (NameScope × NameScope) := do
  let sc ← instanceScope fixtureParams l3Fixture p ref
  let sb ← boundaryScope fixtureParams l3Fixture p ref
  return (sc, sb)

private def typed := p.typed fixtureParams l3Fixture

#guard p.unitModules.length == 2 && p.unitModules.contains rootMod && p.unitModules.contains dataMod
#guard (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
    [("MOD-15", implementation.site, ["parameter 1"])] && (mod15 fixtureParams p dataMod).isEmpty
-- At `[0, 0]` the definition's `n - m` is `0 - 0`, the interface
-- declaration's `n - g` is `0 - 1`.
#guard match scopes with
  | some (sc, sb) => sc.d == implementation && sb.d == declaration && constQuestions sc [.lit 0, .lit 0] == [] &&
      constQuestions sb [.lit 0, .lit 0] == [condRej "CONST-1" 4 declaration.site ["n - g", "-1", "u64"]]
  | none => false
#guard p.records.all fun (f, r) => r.decls.all fun d =>
  SourceRecord.paths f r d && SourceRecord.shape d && SourceRecord.kindShape d
#guard match boundUnit typed with
  | .ok u => u.modules.length == 2
  | _ => false
-- MOD-4 and MOD-15 are the two reports of the modules' chapter 5 judgments.
#guard (tagged (chapter5Judgments fixtureParams) typed rootMod).map (fun x => (x.2.rule, x.2.site, x.2.payload)) ==
  [("MOD-4", ({ file := rootIface, start := 0, stop := 22 } : Site), ["pkg::data::k", "a local declaration would shadow the alias"]),
   ("MOD-15", implementation.site, ["parameter 1"])]
#guard (tagged (chapter5Judgments fixtureParams) typed dataMod).isEmpty
#guard p.unitModules.all fun m => (type6Inventory fixtureParams l3Fixture typed.untyped m).isEmpty
#guard p.unitModules.all fun m => (moduleReports fixtureParams l3Fixture typed.untyped m).isEmpty

end AtomDefine

/-! ## A const argument spelled like a function parameter

A const argument's lookup admits a const generic or a named const and no
function parameter, and TYPE-6 lets a function parameter share a named
const's or a const generic's spelling, since callables and values compete
apart. When MOD-15 read a const argument's name as a binder whenever the
generic list declared its spelling, at the position of the first generic of
that spelling, two headers could normalize alike while their const
arguments named different values, and only the interface declaration
failed CONST-1 at an instance. `normalize` now reads a written type with
a function parameter among its binders only for a function argument, so
MOD-15 refuses both definitions. -/

/-- `fn g() -> r: unit pure`. -/
private def unitFormal (name : String) : Generic :=
  { name, kind := "fn", fnSig := some { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } }

private def u64Generic (name : String) : Generic := { name, kind := "const", ty := tyP "u64" }

/-- `fn f<generics>(x: Array<u8, c>) -> result: u8 pure`. -/
private def arraySig (generics : List Generic) (c : TyW) : Sig :=
  { u8Sig with params := [{ name := "x", ty := tyN "Array" [tyP "u8", c] }], generics }

/-! The interface declaration writes `fn f<const n: u64, fn g() -> r: unit
pure>(x: Array<u8, n - g>)` and the definition the same with `h` for `g`.
The module declares `public const g: u64 = 1;` and `public const h: u64 =
0;`, which the two const arguments' `g` and `h` name, so their identities
differ; at `[0]` only the interface declaration's `n - g` would leave
`u64`. -/

namespace FnParamConst

open Kernel.L3

private def konst (name : String) (value : Nat) (start : Nat) : DeclView :=
  { kind := .constDecl, name, isPublic := true, constTy := tyP "u64", cvalue := [.num value "u64"],
    site := ⟨rootIface, start, start + 25⟩ }

private def sig (fnName : String) : Sig :=
  arraySig [u64Generic "n", unitFormal fnName] (cOp (.name "n") "-" (.name fnName))

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig "g", site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "h") with
    generic := true }

private def p : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [.decl declaration, .decl (konst "g" 1 40), .decl (konst "h" 0 70)] }),
                (rootMain, { items := [.decl implementation] })] }

private def ref : DeclRef := .decl rootMod "f"

private def scopes : Option (NameScope × NameScope) := do
  let sc ← instanceScope fixtureParams l3Fixture p ref
  let sb ← boundaryScope fixtureParams l3Fixture p ref
  return (sc, sb)

private def typed := p.typed fixtureParams l3Fixture

#guard (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
  [("MOD-15", implementation.site, ["parameter 1"])]
-- At `[0]` the definition's `n - h` is `0 - 0`, the interface
-- declaration's `n - g` is `0 - 1`.
#guard match scopes with
  | some (sc, sb) => sc.d == implementation && sb.d == declaration && constQuestions sc [.lit 0] == [] &&
      constQuestions sb [.lit 0] == [condRej "CONST-1" 4 declaration.site ["n - g", "-1", "u64"]]
  | none => false
#guard p.records.all fun (f, r) => r.decls.all fun d =>
  SourceRecord.paths f r d && SourceRecord.shape d && SourceRecord.kindShape d
#guard match boundUnit typed with
  | .ok u => u.modules.length == 1
  | _ => false
-- MOD-15 is the one report of the module's chapter 5 judgments.
#guard ((tagged (chapter5Judgments fixtureParams) typed rootMod).map (·.2.rule)) == ["MOD-15"]
#guard (type6Inventory fixtureParams l3Fixture typed.untyped rootMod).isEmpty
#guard (moduleReports fixtureParams l3Fixture typed.untyped rootMod).isEmpty

end FnParamConst

/-! The interface declaration writes `fn f<fn g() -> r: unit pure, const m:
u64, const g: u64>(x: Array<u8, g - 1>)`, the definition `fn f<fn h() -> r:
unit pure, const h: u64, const m: u64>(x: Array<u8, h - 1>)`. Each const
argument names its header's const generic, the interface declaration's `g`
const binder 1 at generic 2 and the definition's `h` const binder 0 at
generic 1, where the function parameter at generic 0 shares each one's
spelling. At `[1, 0]` only the interface declaration's `g - 1` would leave
`u64`. -/

namespace FnParamBinder

open Kernel.L3

private def sig (fnName first second used : String) : Sig :=
  arraySig [unitFormal fnName, u64Generic first, u64Generic second] (cOp (.name used) "-" (.num 1))

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig "g" "m" "g" "g", site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "h" "h" "m" "h") with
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

private def typed := p.typed fixtureParams l3Fixture

#guard (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
  [("MOD-15", implementation.site, ["parameter 1"])]
#guard match scopes with
  | some (sc, sb) => constBinders sc.d.header.generics == ["h", "m"] && constBinders sb.d.header.generics == ["m", "g"]
  | none => false
-- At `[1, 0]` the definition's `h - 1` is `1 - 1`, the interface
-- declaration's `g - 1` is `0 - 1`.
#guard match scopes with
  | some (sc, sb) => sc.d == implementation && sb.d == declaration && constQuestions sc [.lit 1, .lit 0] == [] &&
      constQuestions sb [.lit 1, .lit 0] == [condRej "CONST-1" 4 declaration.site ["g - 1", "-1", "u64"]]
  | none => false
#guard p.records.all fun (f, r) => r.decls.all fun d =>
  SourceRecord.paths f r d && SourceRecord.shape d && SourceRecord.kindShape d
#guard match boundUnit typed with
  | .ok u => u.modules.length == 1
  | _ => false
-- MOD-15 is the one report of the module's chapter 5 judgments.
#guard ((tagged (chapter5Judgments fixtureParams) typed rootMod).map (·.2.rule)) == ["MOD-15"]
#guard (type6Inventory fixtureParams l3Fixture typed.untyped rootMod).isEmpty
#guard (moduleReports fixtureParams l3Fixture typed.untyped rootMod).isEmpty

end FnParamBinder

/-! A function parameter's signature may name an earlier function parameter
in its contract, and MOD-15 renames it there by its position. The interface
declaration writes `fn f<fn a() -> r: u64 pure, fn c() -> r: u64 pure, fn
b() -> s: u64 pure ensures s == a()>() -> result: u8 pure`, the definition
the same with `a` and `c` swapped, so its `a()` calls the second function
argument where the interface declaration's calls the first. Masking a
function parameter's name in that contract too would read both as the name
`a` and make the two correspond. -/

namespace NestedClause

private def u64Formal (name : String) (clauses : List Clause := []) : Generic :=
  { name, kind := "fn",
    fnSig := some { results := [{ name := if clauses.isEmpty then "r" else "s", ty := tyP "u64" }],
                    row := [.lit "pure"], clauses } }

private def calling : Generic :=
  u64Formal "b" [.ensures [.binder "s", .lit "==", .binder "a", .lit "(", .lit ")"]]

private def sig (first second : String) : Sig :=
  { u8Sig with generics := [u64Formal first, u64Formal second, calling] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig "a" "c", site := ⟨rootIface, 0, 30⟩ }

private def implementation : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "c" "a") with
    generic := true }

private def p : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [.decl declaration] }), (rootMain, { items := [.decl implementation] })] }

#guard (mod15 fixtureParams p rootMod).map (fun r => (r.rule, r.site, r.payload)) ==
  [("MOD-15", implementation.site, ["generic 3"])]

end NestedClause

/-! A function parameter's contract is part of its generic's bound, and
MOD-15 compares "equal requires and ensures clauses in written order"
[MOD-15]. The interface declaration writes `fn f<fn b(x: u64) -> r: u64
pure contract { requires x > 0; }>() -> result: u8 pure`; a definition that
writes the same expression as an `ensures` clause, or as a compound contract
definition, does not repeat the declaration's contract, and MOD-15 refuses
it at its first different generic. A definition that repeats the clause
corresponds.

The function parameter's contract is compared as a signature's own: a
definition whose expression is one atom is erased sharing, and its
contract-local binders are renamed consistently [MOD-15]. `define m = x;
requires m > 0;` corresponds to `requires x > 0;`, and `define m = x + 1;
requires m > 0;` to `define k = x + 1; requires k > 0;`. Two compound
definitions whose names trade places correspond only where their uses trade
with them, so `define m = x + 1; define k = x + 2; requires m > k;` and
`define k = x + 1; define m = x + 2; requires m > k;` do not. -/

namespace ClauseKind

open Kernel.L3

private def positive : List STok := [.binder "x", .lit ">", .lit "0"]

/-- `fn b(x: u64) -> r: u64 pure` with the contract `clauses`. -/
private def formal (clauses : List Clause) : Generic :=
  { name := "b", kind := "fn",
    fnSig := some { params := [{ name := "x", ty := tyP "u64" }], results := [{ name := "r", ty := tyP "u64" }],
                    row := [.lit "pure"], clauses } }

private def sig (clauses : List Clause) : Sig := { u8Sig with generics := [formal clauses] }

private def declaration (clauses : List Clause) : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig clauses, site := ⟨rootIface, 0, 30⟩ }

private def implementation (clauses : List Clause) : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig clauses) with
    generic := true }

private def p (declared defined : List Clause) : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [.decl (declaration declared)] }),
                (rootMain, { items := [.decl (implementation defined)] })] }

/-- MOD-15's reports when the declaration's function parameter has the
contract `declared` and the definition's has `defined`. -/
private def between (declared defined : List Clause) : List (String × Site × List String) :=
  (mod15 fixtureParams (p declared defined) rootMod).map fun r => (r.rule, r.site, r.payload)

private def verdict (clauses : List Clause) : List (String × Site × List String) :=
  between [.requires positive] clauses

#guard SourceRecord.genericParam (formal [.requires positive]) &&
  SourceRecord.genericParam (formal [.ensures positive]) &&
  SourceRecord.genericParam (formal [.define "d" positive])
-- The definition that repeats the clause corresponds.
#guard verdict [.requires positive] == []
-- `requires x > 0` against `ensures x > 0`.
#guard verdict [.ensures positive] == [("MOD-15", (implementation [.ensures positive]).site, ["generic 1"])]
-- `requires x > 0` against `define d = x > 0`.
#guard verdict [.define "d" positive] ==
  [("MOD-15", (implementation [.define "d" positive]).site, ["generic 1"])]

private def xPlus (k : String) : List STok := [.binder "x", .lit "+", .lit k]
private def greater (a b : String) : List STok := [.binder a, .lit ">", .binder b]
private def atomShared : List Clause := [.define "m" [.binder "x"], .requires [.binder "m", .lit ">", .lit "0"]]
private def oneCompound (m : String) : List Clause := [.define m (xPlus "1"), .requires [.binder m, .lit ">", .lit "0"]]
private def twoCompounds (first second : String) : List Clause :=
  [.define first (xPlus "1"), .define second (xPlus "2"), .requires (greater "m" "k")]

#guard [atomShared, oneCompound "m", twoCompounds "m" "k"].all fun cs => SourceRecord.genericParam (formal cs)
-- `define m = x; requires m > 0;` against `requires x > 0;`.
#guard between atomShared [.requires positive] == []
-- `define m = x + 1; requires m > 0;` against `define k = x + 1; requires k > 0;`.
#guard between (oneCompound "m") (oneCompound "k") == []
-- `define m = x + 1; define k = x + 2; requires m > k;` against the same
-- definitions with `m` and `k` traded and `requires m > k;` kept.
#guard between (twoCompounds "m" "k") (twoCompounds "k" "m") ==
  [("MOD-15", (implementation (twoCompounds "k" "m")).site, ["generic 1"])]
-- `requires x > 0; requires x < 9;` against the same clauses in the other
-- order: MOD-15 compares the clauses in written order.
private def bounded : List Clause := [.requires positive, .requires [.binder "x", .lit "<", .lit "9"]]
#guard between bounded bounded == []
#guard between bounded bounded.reverse == [("MOD-15", (implementation bounded.reverse).site, ["generic 1"])]

end ClauseKind

/-! Each declaration form keeps exactly its own GRAM-2 parts: a struct
`opaque`, its modifier and fields; a binding its interface application and
entries; a const its type and value; a function's row any `effects` [EFF-1].
A part of another form, or a row that starts with no effect word, is refused. -/

namespace KindTable

open Kernel.L3

private def at0 : Site := ⟨rootIface, 0, 9⟩
private def u8Field (variant : Option String) : FieldView := { name := "x", ty := tyP "u8", variant, site := at0 }
private def pureMember : MemberView :=
  { name := "get", sig := { results := [{ name := "r", ty := tyP "u8" }], row := [.lit "pure"] }, site := at0 }

/-- `opaque nodrop struct S { x: u8; }`. -/
private def opaqueStruct : DeclView :=
  { kind := .struct, name := "S", isOpaque := true, modifier := .nodrop, fields := [u8Field none], site := at0 }

/-- `binding B: I { get = g; }`. -/
private def binding : DeclView :=
  { kind := .binding, name := "B", bindsTo := some (here "I", []),
    entries := [{ member := "get", fn := here "g", site := at0 }], site := at0 }

/-- `const k: u8 = 1_u8;`. -/
private def constant : DeclView := constItem "k" (tyP "u8") [.num 1 "u8"] at0

/-- `fn g() -> r: u8 row { }`. -/
private def func (row : List STok) : DeclView :=
  { kind := .func, name := "g", body := true,
    header := { results := [{ name := "r", ty := tyP "u8" }], row }, site := at0 }

/-- `fn g() -> r: u8 row` as a function parameter. -/
private def formal (row : List STok) : Generic :=
  { name := "g", kind := "fn", fnSig := some { results := [{ name := "r", ty := tyP "u8" }], row } }

private def effects : List (List STok) :=
  [[.lit "pure"], [.lit "reads", .binder "x"], [.lit "writes", .binder "x"]]
private def notEffects : List (List STok) := [[.lit "waits"], [.lit "u8"], [.path (here "pure")], [.binder "x"]]

-- GRAM-2 admits each form with its own parts.
#guard SourceRecord.kindShape opaqueStruct
#guard SourceRecord.kindShape binding
#guard SourceRecord.kindShape constant
#guard effects.all fun row => SourceRecord.kindShape (func row) && SourceRecord.genericParam (formal row)
#guard effects.all fun row => SourceRecord.kindShape (ifaceView "I" [{ pureMember with sig := { pureMember.sig with row } }] at0)
-- A part of another form.
#guard !SourceRecord.kindShape { opaqueStruct with fields := [u8Field (some "A")] }
#guard !SourceRecord.kindShape { kind := .enum, name := "E", variants := ["A"], isOpaque := true, site := at0 }
#guard !SourceRecord.kindShape { binding with members := [pureMember] }
#guard !SourceRecord.kindShape { binding with fields := [u8Field none] }
#guard !SourceRecord.kindShape { binding with cvalue := [.num 1 "u8"] }
#guard !SourceRecord.kindShape { constant with entries := binding.entries }
#guard !SourceRecord.kindShape { constant with members := [pureMember] }
#guard !SourceRecord.kindShape { constant with header := { row := [.lit "pure"] } }
#guard !SourceRecord.kindShape { ifaceView "I" [pureMember] at0 with bindsTo := binding.bindsTo }
#guard !SourceRecord.kindShape { ifaceView "I" [pureMember] at0 with constTy := tyP "u8" }
#guard !SourceRecord.kindShape { opaqueStruct with header := { results := [{ name := "r", ty := tyP "u8" }] } }
-- A row that starts with no effect word.
#guard notEffects.all fun row => !SourceRecord.kindShape (func row) && !SourceRecord.genericParam (formal row)
#guard notEffects.all fun row =>
  !SourceRecord.kindShape (ifaceView "I" [{ pureMember with sig := { pureMember.sig with row } }] at0)

end KindTable

/-! ## The two scopes of an interface pair

`TypeProof/BoundaryScopes.lean` proves that the scope of an interface
declaration and the scope of its definition read tokens of one normal form
alike. The module here declares `public const base: u64 = 1;`, `public const
other: u64 = 0;`, `public struct Slot<const n: u64> { x: u8; }` and `public
interface I<T, const n: u64> { fn run() -> r: unit pure; }`. Its interface
record writes `alias least = pkg::base; alias Cell = pkg::Slot;` and `fn
f<interface I<T, m>, const n: u64>(x: Cell<n - least>)`, its implementation
record `alias low = pkg::base; alias Slab = pkg::Slot;` and `fn f<interface
I<U, k>, const n: u64>(x: Slab<n - low>)`. -/

namespace TwoScopes

open Kernel.L3

private def at' (a b : Nat) : Site := ⟨rootIface, a, b⟩

private def konst (name : String) (value a : Nat) : DeclView :=
  { kind := .constDecl, name, isPublic := true, constTy := tyP "u64", cvalue := [.num value "u64"],
    site := at' a (a + 9) }

private def slot : DeclView :=
  { kind := .struct, name := "Slot", isPublic := true, generic := true,
    header := { generics := [u64Generic "n"] },
    fields := [{ name := "x", ty := tyP "u8", isPublic := true, site := at' 64 66 }], site := at' 60 69 }

private def iface : DeclView :=
  { ifaceView "I" [{ name := "run", sig := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] },
                     site := at' 74 76 }] (at' 70 79) [{ name := "T" }, u64Generic "n"] with isPublic := true }

/-- `fn f<interface I<ty, co>, const n: u64>(x: cell<n - least>) -> result: u8 pure`. -/
private def sig (ty co cell least : String) : Sig :=
  { u8Sig with
    params := [{ name := "x", ty := tyN cell [cOp (.name "n") "-" (.name least)] }],
    generics := [{ name := "I", kind := "interface", group := some (here "I"), binders := [ty, co] },
                 u64Generic "n"] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true,
    header := sig "T" "m" "Cell" "least", site := at' 80 99 }

private def implementation : DeclView :=
  { fnDef "f" rootMain 20 40 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "U" "k" "Slab" "low") with
    generic := true }

/-- The module, whose definition writes `alias low = pkg::target;`. -/
private def program (target : String) : Program :=
  { host := { dirs := [[]], files := [graphFile, rootIface, rootMain] }, stdRoot := ["lib"],
    graphs := [([], { rows := [row [] []] })], main := .graph [],
    records := [(rootIface, { items := [pathAlias "least" false ["base"] rootIface 0 9,
                    pathAlias "Cell" true ["Slot"] rootIface 10 19, .decl (konst "base" 1 40),
                    .decl (konst "other" 0 50), .decl slot, .decl iface, .decl declaration] }),
                (rootMain, { items := [pathAlias "low" false [target] rootMain 0 9,
                    pathAlias "Slab" true ["Slot"] rootMain 10 19, .decl implementation] })] }

private def pair (p : Program) : NameScope × NameScope :=
  (NameScope.of fixtureParams l3Fixture p rootMod rootIface declaration,
    NameScope.of fixtureParams l3Fixture p rootMod rootMain implementation)

private def reports (p : Program) : List (String × List String) :=
  let t := p.typed fixtureParams l3Fixture
  ((tagged (chapter5Judgments fixtureParams) t rootMod).map fun x => (x.2.rule, x.2.payload)) ++
    (moduleReports fixtureParams l3Fixture t rootMod).map fun x => (x.2.rule, x.2.payload)

/-- The questions each slot of a scope's declaration asks at `ρ`. -/
private def asks (sc : NameScope) (ρ : List CArg) : List Bool :=
  (sc.d.constSlots sc).map fun b => (slotQuestion ρ b).isSome

private def group (sc : NameScope) (n : String) : Option (Bool × DeclRef × String) :=
  (groupTarget sc none sc.d.site (here n)).map fun
    | .binding r d => (false, r, d.name)
    | .iface r d => (true, r, d.name)

private def intro' (sc : NameScope) (items : List TyW) : Option (Nat × Nat) :=
  (introductionOf sc (.decl rootMod "I") items).map fun x => (x.1, (forwardedArgs sc x.1 x.2).length)

#guard VerdictInputs.sourceRecords (program "base") && VerdictInputs.sourceRecords (program "other")
#guard reports (program "base") == []
-- Each name reads alike in the two scopes: the struct through its two
-- aliases, the interface, and the introduction from its own binders, which
-- forwards its two binders and its member.
#guard let (sb, sc) := pair (program "base")
  (group sb "I", group sb "Cell") == (some (true, .decl rootMod "I", "I"), none) &&
    (group sc "I", group sc "Slab") == (some (true, .decl rootMod "I", "I"), none)
#guard let (sb, sc) := pair (program "base")
  (nominalParams sb (here "Cell") none).map XParam.kind == ["const"] &&
    (nominalParams sc (here "Slab") none).map XParam.kind == ["const"]
#guard let (sb, sc) := pair (program "base")
  intro' sb [tyN "T", cTerm (.name "m")] == some (0, 3) && intro' sc [tyN "U", cTerm (.name "k")] == some (0, 3) &&
    intro' sb [tyN "T", cTerm (.name "n")] == none && intro' sc [tyN "U", cTerm (.name "n")] == none
-- At `n = 0` both ask for `0 - 1`, at `n = 1` neither fails.
#guard let (sb, sc) := pair (program "base")
  asks sb [.lit 5, .lit 0] == [true] && asks sc [.lit 5, .lit 0] == [true] &&
    asks sb [.lit 0, .lit 1] == [false] && asks sc [.lit 0, .lit 1] == [false]

-- The control: the definition's `low` names `other`, which is 0. MOD-15
-- refuses it, and at `n = 0` only the interface declaration asks.
#guard reports (program "other") == [("MOD-15", ["parameter 1"])]
#guard let (sb, sc) := pair (program "other")
  asks sb [.lit 5, .lit 0] == [true] && asks sc [.lit 5, .lit 0] == [false]

/-! ## Every kind of const slot in one pair

`InterfaceSlotsCovered` (`TypeProof/BoundarySlots.lean`) walks the const
slots of the two declarations together. Each header here has a slot of
every kind the walk distinguishes. The module adds `struct Keyed<interface
I<A, c>> { x: u8; }`, `struct Tag<fn h() -> result: u8 pure> { x: u8; }`,
`binding B: I<u8, base> { run = idle; }` and the functions `work<const k:
u64>` and `idle`, each with its definition. The interface declaration is
`fn f<interface I<T, m>, const n: u64, const q: Cell<n - least>>(x: Cell<n
- least>, y: Keyed<I<T, m>>, z: Keyed<B>, w: Tag<fn work<n - least>>)` and
the definition the same with `U`, `k`, `Slab` and `low`. Its body returns
`work::<3>()`, whose root stands before the types of `n` and `q`, so the
type of `q` is root 6 of the interface declaration and root 7 of the
definition. No rule of chapters 5 and 6 as modelled asks a const
parameter's type to be an integer type where it is declared, and nothing
instantiates `f`. -/

namespace EveryKind

private def holder (name : String) (g : Generic) (a : Nat) : DeclView :=
  { kind := .struct, name, isPublic := true, generic := true, header := { generics := [g] },
    fields := [{ name := "x", ty := tyP "u8", isPublic := true, site := at' (a + 4) (a + 6) }], site := at' a (a + 9) }

private def introduces (ty co : String) : Generic :=
  { name := "I", kind := "interface", group := some (here "I"), binders := [ty, co] }

private def binding' : DeclView :=
  { bindingView "B" "I" [tyP "u8", cTerm (.name "base")]
      [{ member := "run", fn := here "idle", site := at' 124 128 }] (at' 120 129) with isPublic := true }

private def workSig : Sig := { u8Sig with generics := [u64Generic "k"] }
private def idleSig : Sig := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }

private def declared (name : String) (header : Sig) (a : Nat) : DeclView :=
  { kind := .func, name, isPublic := true, doc := true, generic := !header.generics.isEmpty, header,
    site := at' a (a + 9) }

private def sig (ty co cell least : String) : Sig :=
  let less := cOp (.name "n") "-" (.name least)
  { u8Sig with
    params := [{ name := "x", ty := tyN cell [less] },
               { name := "y", ty := tyN "Keyed" [tyN "I" [tyN ty, cTerm (.name co)]] },
               { name := "z", ty := tyN "Keyed" [tyN "B"] },
               { name := "w", ty := tyN "Tag" [.fnArg (here "work") 1 :: less] }],
    generics := [introduces ty co, u64Generic "n", { name := "q", kind := "const", ty := tyN cell [less] }] }

private def declaration : DeclView := declared "f" (sig "T" "m" "Cell" "least") 80

private def implementation : DeclView :=
  { fnDef "f" rootMain 20 40
      [stmt (.ret [.call (callW (here "work") (mainAt 30 34) [] [cTerm (.num 3)])]) (mainAt 23 35)]
      (sig "U" "k" "Slab" "low") with generic := true }

/-- The module, whose definition of `f` writes `alias low = pkg::target;`. -/
private def program (target : String) : Program :=
  { TwoScopes.program target with
    records := [(rootIface, { items := [pathAlias "least" false ["base"] rootIface 0 9,
                    pathAlias "Cell" true ["Slot"] rootIface 10 19, .decl (konst "base" 1 40),
                    .decl (konst "other" 0 50), .decl slot, .decl iface, .decl declaration,
                    .decl (holder "Keyed" (introduces "A" "c") 100), .decl (holder "Tag" (u8Formal "h") 110),
                    .decl binding', .decl (declared "work" workSig 130), .decl (declared "idle" idleSig 140)] }),
                (rootMain, { items := [pathAlias "low" false [target] rootMain 0 9,
                    pathAlias "Slab" true ["Slot"] rootMain 10 19, .decl implementation,
                    .decl { fnDef "work" rootMain 50 69
                      [retAtom (lit "0" "u8" (mainAt 60 64)) (mainAt 53 65)] workSig with generic := true },
                    .decl (fnDef "idle" rootMain 70 89
                      [retAtom (lit "unit" "" (mainAt 80 84)) (mainAt 73 85)] idleSig)] })] }

private def pair (p : Program) : NameScope × NameScope :=
  (NameScope.of fixtureParams l3Fixture p rootMod rootIface declaration,
    NameScope.of fixtureParams l3Fixture p rootMod rootMain implementation)

/-- Each slot's root, the offset of its application's head in that root, its
position in the head's parameters, and the declaration that wrote it. -/
private def places (sc : NameScope) : List (Nat × Nat × Nat × String) :=
  (sc.d.constSlots sc).map fun s => (s.root, s.head, s.position, s.source.d.name)

/-- `InterfaceSlotsCovered` at one vector: where a slot of the interface
declaration asks a question, one of the definition's does. -/
private def covered (p : Program) (ρ : List CArg) : Bool :=
  let (sb, sc) := pair p
  !(asks sb ρ).any id || (asks sc ρ).any id

#guard VerdictInputs.sourceRecords (program "base") && VerdictInputs.sourceRecords (program "other")
#guard reports (program "base") == []
-- A parameter's own application, an introduction's const, the const a
-- binding supplies, a function argument's item and a const parameter's type.
#guard let (sb, sc) := pair (program "base")
  places sb == [(0, 0, 0, "f"), (1, 0, 1, "f"), (2, 0, 1, "B"), (3, 1, 0, "f"), (6, 0, 0, "f")] &&
    places sc == [(0, 0, 0, "f"), (1, 0, 1, "f"), (2, 0, 1, "B"), (3, 1, 0, "f"), (5, 0, 0, "f"), (7, 0, 0, "f")]
-- At `n = 0` the slots of `n - least` ask, and the definition's of `n - low`.
#guard let (sb, sc) := pair (program "base")
  asks sb [.lit 0, .lit 0, .lit 0] == [true, false, false, true, true] &&
    asks sc [.lit 0, .lit 0, .lit 0] == [true, false, false, true, false, true]
-- At a first binder outside `u64` only the introduction's slot asks.
#guard let (sb, sc) := pair (program "base")
  asks sb [.lit (2 ^ 64), .lit 1, .lit 0] == [false, true, false, false, false] &&
    asks sc [.lit (2 ^ 64), .lit 1, .lit 0] == [false, true, false, false, false, false]
#guard let (sb, sc) := pair (program "base")
  (asks sb [.lit 0, .lit 1, .lit 0] ++ asks sc [.lit 0, .lit 1, .lit 0]).all not
#guard covered (program "base") [.lit 0, .lit 0, .lit 0] && covered (program "base") [.lit (2 ^ 64), .lit 1, .lit 0]

-- The control: the definition's `low` names `other`, which is 0. The
-- definition asks nothing at `n = 0`, so the cover fails, and MOD-15
-- refuses it.
#guard (reports (program "other")).map (·.1) == ["MOD-15"]
#guard !covered (program "other") [.lit 0, .lit 0, .lit 0]

end EveryKind

/-! ## A negative const beside a const generic

The interface record writes `const base: i32 = -1_i32;`, `struct Counter<const
n: i32>` and `fn f<const n: i32, const q: Counter<n + least>>() -> result: u8
pure`, and the definition the same `f` with `low`, where `least` and `low` are
the two records' aliases of `base`. Nothing instantiates `f`, and each
header is refused where it writes the const, which lies outside `u64`
[CONST-1]. `elabCTerm` keeps the written name of such a const, so the two
headers expand to different types of `q`, but only in a module CONST-1
refuses (`written_noName`). -/

namespace NegativeConst

private def konst (value : Int) : DeclView :=
  { kind := .constDecl, name := "base", isPublic := true, constTy := tyP "i32", cvalue := [.num value "i32"],
    site := at' 40 49 }

private def i32Generic (name : String) : Generic := { name, kind := "const", ty := tyP "i32" }

private def counter : DeclView :=
  { kind := .struct, name := "Counter", isPublic := true, generic := true,
    header := { generics := [i32Generic "n"] },
    fields := [{ name := "x", ty := tyP "u8", isPublic := true, site := at' 64 66 }], site := at' 60 69 }

private def sig (least : String) : Sig :=
  { u8Sig with
    generics := [i32Generic "n",
      { name := "q", kind := "const", ty := tyN "Counter" [cOp (.name "n") "+" (.name least)] }] }

private def declaration : DeclView :=
  { kind := .func, name := "f", isPublic := true, doc := true, generic := true, header := sig "least",
    site := at' 80 99 }

private def implementation : DeclView :=
  { fnDef "f" rootMain 20 40 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (sig "low") with
    generic := true }

private def program (value : Int) : Program :=
  { TwoScopes.program "base" with
    records := [(rootIface, { items := [pathAlias "least" false ["base"] rootIface 0 9, .decl (konst value),
                    .decl counter, .decl declaration] }),
                (rootMain, { items := [pathAlias "low" false ["base"] rootMain 0 9, .decl implementation] })] }

/-- The const parameter types of the definition and of the interface
declaration at a position. -/
private def types (p : Program) (j : Nat) : Option (Option Ty × Option Ty) := do
  let sc ← instanceScope fixtureParams l3Fixture p (.decl rootMod "f")
  let sb ← boundaryScope fixtureParams l3Fixture p (.decl rootMod "f")
  guard (sc.d == implementation && sb.d == declaration)
  return (slotReceiver (expandParams sc sc.d.header.generics) j,
    slotReceiver (expandParams sb sb.d.header.generics) j)

private def counterOf (c : CArg) : Option Ty := some (.named (.program rootMod "Counter") [] [c] [])

#guard VerdictInputs.sourceRecords (program (-1)) && VerdictInputs.sourceRecords (program 1)
#guard match boundUnit ((program (-1)).typed fixtureParams l3Fixture) with
  | .ok u => u.modules.length == 1
  | _ => false
/-- CONST-1's condition 4 on a term of a const argument, as `reports` gives it. -/
private def outside (spelling value : String) : String × List String :=
  ("CONST-1", ["condition 4", spelling, value, "u64"])

#guard reports (program (-1)) == [outside "n + least" "-1", outside "n + low" "-1"]
#guard types (program (-1)) 0 == some (some (.int 32 true), some (.int 32 true))
#guard types (program (-1)) 1 ==
  some (counterOf (.op "+" (.param 0) (.named "low")), counterOf (.op "+" (.param 0) (.named "least")))
-- The control: a const with a literal gives one type.
#guard reports (program 1) == []
#guard types (program 1) 1 ==
  some (counterOf (.op "+" (.param 0) (.lit 1)), counterOf (.op "+" (.param 0) (.lit 1)))

/-! A caller and its callee compare the types they each write [TYPE-5]. The
interface record declares `take<const n: i32>(x: Counter<n + base>)`, and the
main record, where `low` and `near` are aliases of two consts, defines it with
`low` and calls it from `pass<const n: i32>(x: Counter<n + near>)`. The type
is one type exactly when `near` names `base`, whatever alias either record
writes. A const below zero is refused at each argument that writes it, and
the call forms no TYPE-5. -/

private def konst2 (name : String) (value : Int) (a : Nat) : DeclView :=
  { kind := .constDecl, name, isPublic := true, constTy := tyP "i32", cvalue := [.num value "i32"],
    site := at' a (a + 4) }

private def taking (least : String) : Sig :=
  { u8Sig with
    generics := [i32Generic "n"],
    params := [{ name := "x", ty := tyN "Counter" [cOp (.name "n") "+" (.name least)] }] }

/-- The main record's `near` is the alias it writes in the caller, and
`target` the const that alias names. -/
private def calling (base other : Int) (near target : String) : Program :=
  { TwoScopes.program "base" with
    records := [
      (rootIface, { items := [pathAlias "least" false ["base"] rootIface 0 9, .decl (konst2 "base" base 40),
        .decl (konst2 "other" other 50), .decl counter,
        .decl { kind := .func, name := "take", isPublic := true, doc := true, generic := true,
                header := taking "least", site := at' 80 99 }] }),
      (rootMain, { items := [pathAlias "low" false ["base"] rootMain 0 9, pathAlias near false [target] rootMain 10 19,
        .decl { fnDef "take" rootMain 20 40 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)] (taking "low") with
                generic := true },
        .decl { fnDef "pass" rootMain 50 70
                  [stmt (.ret [.call (callW (here "take") (mainAt 55 68) [("x", mv "x" (mainAt 60 62))]
                    [cTerm (.name "n")])]) (mainAt 53 69)] (taking near) with
                generic := true }] })] }

private def rules (p : Program) : List String := (reports p).map (·.1)

-- The controls: two consts at or above zero compare by value.
#guard rules (calling 1 2 "near" "base") == []
#guard rules (calling 1 2 "least" "other") == ["TYPE-5"]

-- One const under two aliases, and one alias spelling of two consts.
#guard reports (calling (-1) (-2) "near" "base") ==
  [outside "n + least" "-1", outside "n + low" "-1", outside "n + near" "-1"]
#guard reports (calling (-1) (-2) "least" "other") ==
  [outside "n + least" "-1", outside "n + low" "-1", outside "n + least" "-2"]

/-! The main record's `pass` writes neither const: it passes the result of
`make`, a `Counter<n + least>` of a second record, to `take`, whose parameter
is a `Counter<n + low>` of a third. Its record comes before both, so a TYPE-5
at the call would be the first report. -/

private def makeFile : FileId := ([], "make.wf")
private def takeFile : FileId := ([], "take.wf")

private def between (base other : Int) (target : String) : Program :=
  let base' := calling base other "near" "base"
  { base' with
    host := { dirs := [[]], files := [graphFile, rootIface, rootMain, makeFile, takeFile] },
    records := [
      (rootIface, { items := [.decl (konst2 "base" base 40), .decl (konst2 "other" other 50), .decl counter] }),
      (rootMain, { items := [
        .decl { fnDef "pass" rootMain 50 90
                  [letCall "c" (callW (here "make") (mainAt 55 60) [] [cTerm (.name "n")]) (mainAt 53 61),
                   stmt (.ret [.call (callW (here "take") (mainAt 65 78) [("x", mv "c" (mainAt 70 72))]
                    [cTerm (.name "n")])]) (mainAt 63 79)] { u8Sig with generics := [i32Generic "n"] } with
                generic := true }] }),
      (makeFile, { items := [pathAlias "least" false ["base"] makeFile 0 9,
        .decl { fnDef "make" makeFile 20 40
                  [stmt (.ret [.call (callW (here "make") ⟨makeFile, 30, 34⟩ [] [cTerm (.name "n")])]) ⟨makeFile, 23, 35⟩]
                  { u8Sig with generics := [i32Generic "n"],
                               results := [{ name := "r", ty := tyN "Counter" [cOp (.name "n") "+" (.name "least")] }] } with
                generic := true }] }),
      (takeFile, { items := [pathAlias "low" false [target] takeFile 0 9,
        .decl { fnDef "take" takeFile 20 40
                  [retAtom (lit "0" "u8" ⟨takeFile, 30, 34⟩) ⟨takeFile, 23, 35⟩] (taking "low") with
                generic := true }] })] }

#guard rules (between 1 2 "base") == []
#guard rules (between 1 2 "other") == ["TYPE-5"]
#guard reports (between (-1) (-2) "base") == [outside "n + least" "-1", outside "n + low" "-1"]
#guard reports (between (-1) (-2) "other") == [outside "n + least" "-1", outside "n + low" "-2"]

/-! `fn hold<const n: i32>(x: Counter<arg>) -> result: u8 pure`, which nothing
instantiates, and the same with `interface I<m>` in place of `n`. A term
outside `u64` is refused on either side of the operator and whether the other
term is a const generic or an interface's const binder. A zero divisor, an
operation's value and the range of `i32` are judged only at an instance. -/

private def holding (value : Int) (left : CTerm) (op : String) (right : CTerm) (group := false) : Program :=
  let given : Generic := if group then { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }
    else i32Generic "n"
  { TwoScopes.program "base" with
    records := [
      (rootIface, { items := [.decl (konst value), .decl counter,
        .decl { ifaceView "I" [{ name := "run", site := at' 74 76,
                                 sig := { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] } }]
                  (at' 70 79) [i32Generic "m"] with isPublic := true }] }),
      (rootMain, { items := [pathAlias "low" false ["base"] rootMain 0 9,
        .decl { fnDef "hold" rootMain 20 40 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)]
                  { u8Sig with generics := [given], params := [{ name := "x", ty := tyN "Counter" [cOp left op right] }] } with
                generic := true }] })] }

#guard reports (holding (-1) (.name "n") "+" (.name "low")) == [outside "n + low" "-1"]
#guard reports (holding (-1) (.name "low") "+" (.name "n")) == [outside "low + n" "-1"]
#guard reports (holding (-1) (.name "m") "+" (.name "low") (group := true)) == [outside "m + low" "-1"]
#guard reports (holding 1 (.name "n") "+" (.num (2 ^ 64))) == [outside "n + 18446744073709551616" "18446744073709551616"]
-- The controls: every term lies in `u64`.
#guard reports (holding 1 (.name "n") "+" (.name "low")) == []
#guard reports (holding 1 (.name "m") "+" (.name "low") (group := true)) == []
#guard reports (holding 1 (.name "n") "+" (.num (2 ^ 64 - 1))) == []
#guard reports (holding 0 (.name "n") "/" (.name "low")) == []
#guard reports (holding 1 (.name "low") "-" (.name "n")) == []

/-! ## Each place that writes a const argument

A term outside `u64` is refused wherever a template writes it [CONST-1], so
no such place leaves a type that `MT.agrees` excuses in a passing module.
Each declaration here writes `n + low` once, nothing instantiates it, and
the module is refused for that term alone. At `low` = 1 it passes. -/

private def bad : TyW := cOp (.name "n") "+" (.name "low")
private def counterBad : TyW := tyN "Counter" [bad]

private def i32Sig : Sig := { u8Sig with generics := [i32Generic "n"] }
private def zero : StmtW := retAtom (lit "0" "u8" (mainAt 60 64)) (mainAt 58 65)

/-- `struct Holder<T> { x: u8; }`, `struct Tag<fn h() -> result: u8 pure> { x: u8; }`. -/
private def holders : List ItemView :=
  [.decl (EveryKind.holder "Holder" { name := "T" } 100), .decl (EveryKind.holder "Tag" (u8Formal "h") 110)]

/-- `fn leaf<const k: i32>() -> result: u8 pure`, declared and defined. -/
private def leafSig : Sig := { u8Sig with generics := [i32Generic "k"] }
private def leafDecl : ItemView :=
  .decl { kind := .func, name := "leaf", isPublic := true, doc := true, generic := true, header := leafSig,
          site := at' 120 129 }
private def leafDef : ItemView :=
  .decl { fnDef "leaf" rootMain 200 220 [retAtom (lit "0" "u8" (mainAt 210 214)) (mainAt 208 215)] leafSig with
          generic := true }

/-- `enum Choice<const k: i32> { Left(x: u8), }` and `fn apply<fn h() -> result: u8 pure>() -> result: u8 pure`. -/
private def choice : ItemView :=
  .decl { kind := .enum, name := "Choice", isPublic := true, generic := true, variants := ["Left"],
          header := { generics := [i32Generic "k"] },
          fields := [{ name := "x", ty := tyP "u8", variant := some "Left", site := at' 133 136 }], site := at' 130 139 }
private def applyDef' : ItemView :=
  .decl { fnDef "apply" rootMain 230 250 [retAtom (lit "0" "u8" (mainAt 240 244)) (mainAt 238 245)]
            { u8Sig with generics := [u8Formal "h"] } with generic := true }

private def placing (d : DeclView) (value : Int) : Program :=
  { TwoScopes.program "base" with
    records := [
      (rootIface, { items := [.decl (konst value), .decl counter] ++ holders ++ [leafDecl, choice] }),
      (rootMain, { items := [pathAlias "low" false ["base"] rootMain 0 9, leafDef, applyDef', .decl { d with generic := true }] })] }

private def templ (body : List StmtW) (header : Sig := i32Sig) : DeclView := fnDef "g" rootMain 20 90 body header

private def places : List (String × DeclView) :=
  [("struct field",
      { kind := .struct, name := "Wrap", header := { generics := [i32Generic "n"] },
        fields := [{ name := "c", ty := counterBad, site := mainAt 30 40 }], site := mainAt 20 50 }),
   ("enum payload",
      { kind := .enum, name := "Either", variants := ["Left", "Right"], header := { generics := [i32Generic "n"] },
        fields := [{ name := "c", ty := counterBad, variant := some "Left", site := mainAt 30 40 }], site := mainAt 20 50 }),
   ("interface member",
      ifaceView "J" [{ name := "run", site := mainAt 30 40,
                       sig := { params := [{ name := "x", ty := counterBad }],
                                results := [{ name := "r", ty := tyP "u8" }], row := [.lit "pure"] } }]
        (mainAt 20 50) [i32Generic "n"]),
   ("function parameter's signature",
      templ [zero] { u8Sig with generics := [i32Generic "n",
        { name := "h", kind := "fn", fnSig := some { u8FnSig with params := [{ name := "x", ty := counterBad }] } }] }),
   ("result",
      templ [stmt (.ret [.call (callW (here "g") (mainAt 60 64) [] [cTerm (.name "n")])]) (mainAt 58 65)]
        { i32Sig with results := [{ name := "r", ty := counterBad }] }),
   ("element of a run", templ [zero] { i32Sig with params := [{ name := "x", kind := "&", ty := .run :: counterBad }] }),
   ("nested type argument", templ [zero] { i32Sig with params := [{ name := "x", ty := tyN "Holder" [counterBad] }] }),
   ("function argument in a type",
      templ [zero] { i32Sig with params := [{ name := "x", ty := tyN "Tag" [.fnArg (here "leaf") 1 :: bad] }] }),
   ("call", templ [stmt (.ret [.call (callW (here "leaf") (mainAt 60 64) [] [bad])]) (mainAt 58 65)]),
   ("function argument of a call",
      templ [stmt (.ret [.call (callW (here "apply") (mainAt 60 64) [] [.fnArg (here "leaf") 1 :: bad])]) (mainAt 58 65)]),
   ("type argument of a prelude call",
      templ [letCall "s" (callW (here "slots_new") (mainAt 40 50) [] [counterBad, cTerm (.num 4)]) (mainAt 38 51), zero]),
   ("variant construction",
      templ [letCall "c" { callW (here "Choice") (mainAt 40 50) [("x", lit "1" "u8" (mainAt 44 48))] (member := some "Left")
        with bare := [bad] } (mainAt 38 51), zero]),
   ("construction",
      templ [letCall "c" { callW (here "Counter") (mainAt 40 50) [("x", lit "1" "u8" (mainAt 44 48))] with bare := [bad] }
        (mainAt 38 51), zero]),
   ("destructuring",
      templ [stmt (.letDestr (here "Counter") [bad] [("x", "y")] false (place "c" (mainAt 44 48)) true) (mainAt 38 51), zero]
        { i32Sig with params := [{ name := "c", ty := counterBad }] })]

/-- Fail with every program whose reports differ from the expected ones. -/
private def allRight (xs : List (String × List (String × List String) × List (String × List String))) : IO Unit := do
  let wrong := xs.filter fun (_, got, want) => got != want
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate (wrong.map fun (name, got, _) => s!"{name}: got {reprStr got}")))

/-- Each place once, and the destructured parameter's type besides. -/
private def checkPlaces : IO Unit :=
  allRight <| places.flatMap fun (name, d) =>
    let once := outside "n + low" "-1"
    [(s!"{name} at 1", reports (placing d 1), []),
     (s!"{name} at -1", reports (placing d (-1)), if name == "destructuring" then [once, once] else [once])]

#eval checkPlaces

-- A capacity takes a u64 parameter, so only a literal can lie above it there.
private def capacity (bound : Nat) : DeclView :=
  templ [zero] { u8Sig with
    generics := [{ name := "n", kind := "const", ty := tyP "u64" }],
    params := [{ name := "x", kind := "&", ty := tyN "Slots" [tyP "u8", cOp (.name "n") "+" (.num bound)] }] }
#guard reports (placing (capacity (2 ^ 64 - 1)) 1) == []
#guard reports (placing (capacity (2 ^ 64)) 1) == [outside "n + 18446744073709551616" "18446744073709551616"]

/-! ## Comparison at depth

`calling` with each parameter `x: Counter<...>` written as `x: w` for a type
`w` that holds the const argument deeper, or behind a reference. TYPE-5
still tells two consts at or above zero apart, and a const below zero gives
CONST-1 alone. -/

private def deepen (kind : String) (w : TyW → TyW) (p : Program) : Program :=
  let param (x : Param) : Param := { x with kind, ty := w x.ty }
  let atom : AtomW → AtomW := fun | .move pl => if kind == "&" then .read pl else .move pl | a => a
  let expr : ExprW → ExprW := fun | .call c => .call { c with args := c.args.map fun (n, a) => (n, atom a) } | e => e
  let state (s : StmtW) : StmtW := { s with kind := match s.kind with | .ret es => .ret (es.map expr) | k => k }
  let decl (d : DeclView) : DeclView :=
    { d with header := { d.header with params := d.header.params.map param }, stmts := d.stmts.map state }
  { p with records := p.records.map fun (f, r) =>
      (f, { r with items := (r.items.map fun | .decl d => .decl (decl d) | i => i) ++
              if f == rootIface then holders ++ [leafDecl] else [leafDef] }) }

private def depths : List (String × String × (TyW → TyW)) :=
  [("reference", "&", id), ("run", "&", (.run :: ·)), ("nested", "", fun t => tyN "Holder" [t]),
   ("nested twice", "&", fun t => tyN "Holder" [tyN "Holder" [t]]),
   ("function argument", "", fun t => tyN "Tag" [.fnArg (here "leaf") 1 :: t.drop 1])]

private def checkDepths : IO Unit :=
  allRight <| depths.flatMap fun (name, kind, w) =>
    let at_ (base other : Int) (near target : String) := reports (deepen kind w (calling base other near target))
    let two := at_ 1 2 "least" "other"
    [(s!"{name}, one const", at_ 1 2 "near" "base", []),
     -- TYPE-5's payload spells the types, so only its rule is compared.
     (s!"{name}, two consts", two, if two.map (·.1) == ["TYPE-5"] then two else [("TYPE-5", [])]),
     (s!"{name}, one negative const", at_ (-1) (-2) "near" "base",
       [outside "n + least" "-1", outside "n + low" "-1", outside "n + near" "-1"]),
     (s!"{name}, two negative consts", at_ (-1) (-2) "least" "other",
       [outside "n + least" "-1", outside "n + low" "-1", outside "n + least" "-2"])]

#eval checkDepths

/-! ## Window operations

OP-10 compares a window's element type with an operand's or a second
window's, and a window operation given as a function argument with its own
written list. `put` writes the window with `low` and the other type with
`near`. Two consts at or above zero are told apart, and a const below zero
gives CONST-1 alone. A shape that is no window is refused beside it. -/

private def slotsOf (e : TyW) : TyW := tyN "Slots" [e, cTerm (.num 4)]

private def windowing (put : List DeclView) (base other : Int) (target : String) : Program :=
  let templates : List ItemView := put.map fun d => .decl { d with generic := !d.header.generics.isEmpty }
  { TwoScopes.program "base" with
    records := [
      (rootIface, { items := [.decl (konst2 "base" base 40), .decl (konst2 "other" other 50), .decl counter] }),
      (rootMain, { items := [pathAlias "low" false ["base"] rootMain 0 9,
        pathAlias "near" false [target] rootMain 10 19] ++ templates })] }

private def putting (op : String) (window other : Param) (args : List (String × AtomW)) : List DeclView :=
  [fnDef "put" rootMain 20 90 [stmt (.call (callW (here op) (mainAt 40 50) args)) (mainAt 38 51), zero]
    { i32Sig with params := [window, other] }]

private def windows : List (String × List DeclView) :=
  let low := counterBad
  let near := tyN "Counter" [cOp (.name "n") "+" (.name "near")]
  let w : Param := { name := "w", kind := "&", ty := slotsOf low }
  let v : Param := { name := "v", kind := "&", ty := slotsOf near }
  let x : Param := { name := "x", ty := near }
  let index := ("index", lit "0" "u64" (mainAt 43 44))
  let work : Generic := { name := "work", kind := "fn", fnSig := some {
    params := [w, x], results := [{ name := "r", ty := tyP "unit" }],
    row := [.lit "writes", .binder "w", .lit ".next", .lit "writes", .binder "w", .lit ".len"] } }
  [("place_back", putting "place_back" w x [("window", rd "w" (mainAt 41 42)), ("value", mv "x" (mainAt 45 46))]),
   ("insert_at", putting "insert_at" w x
      [("window", rd "w" (mainAt 41 42)), index, ("value", mv "x" (mainAt 45 46))]),
   ("append", putting "append" w v [("destination", rd "w" (mainAt 41 42)), ("source", rd "v" (mainAt 45 46))]),
   ("split_off", putting "split_off" w v
      [("source", rd "w" (mainAt 41 42)), index, ("destination", rd "v" (mainAt 45 46))]),
   ("function argument",
      [fnDef "apply" rootMain 100 120 [retAtom (lit "0" "u8" (mainAt 110 114)) (mainAt 108 115)]
        { u8Sig with generics := [i32Generic "n", work] },
       fnDef "put" rootMain 20 90
        [stmt (.ret [.call (callW (here "apply") (mainAt 60 64) []
          [cTerm (.name "n"), .fnArg (here "place_back") 2 :: (slotsOf low ++ near)])]) (mainAt 58 65)] i32Sig])]

private def noWindow : List DeclView :=
  let bad : Param := { name := "w", kind := "&", ty := counterBad }
  putting "place_back" bad { name := "x", ty := tyP "u8" }
    [("window", rd "w" (mainAt 41 42)), ("value", mv "x" (mainAt 45 46))]

private def checkWindows : IO Unit := do
  let programs := windows.flatMap fun (name, put) =>
    [(s!"{name}, one const", windowing put 1 2 "base", []),
     (s!"{name}, two consts", windowing put 1 2 "other", ["OP-10"]),
     (s!"{name}, one negative const", windowing put (-1) (-2) "base", ["CONST-1"]),
     (s!"{name}, two negative consts", windowing put (-1) (-2) "other", ["CONST-1"])]
  let shapes := [("no window", windowing noWindow 1 2 "base", ["OP-10"]),
    ("no window, negative const", windowing noWindow (-1) (-2) "base", ["CONST-1", "OP-10"])]
  let wrong := (programs ++ shapes).filterMap fun (name, p, want) =>
    let got := (rules p).eraseDups
    if got.all want.contains && want.all got.contains then none else some s!"{name}: got {reprStr (reports p)}"
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate wrong))

#eval checkWindows

/-! ## Refinement

FN-4 compares an actual's parameter and result types with its formal's.
`act<const k: i32>` writes `low` and the formal `near`, in a function
argument and in an entry of a binding. Two consts at or above zero are told
apart, and a const below zero gives CONST-1 alone. -/

private def refining (result entry : Bool) : List DeclView :=
  let typed (k least : String) : TyW := tyN "Counter" [cOp (.name k) "+" (.name least)]
  let ps (k least : String) : List Param := if result then [] else [{ name := "x", ty := typed k least }]
  let rs (k least : String) : List Param := [{ name := "result", ty := if result then typed k least else tyP "u8" }]
  let act := fnDef "act" rootMain 100 120
    [if result then stmt (.ret [.call (callW (here "act") (mainAt 110 114) [] [cTerm (.name "k")])]) (mainAt 108 115)
     else retAtom (lit "0" "u8" (mainAt 110 114)) (mainAt 108 115)]
    { generics := [i32Generic "k"], params := ps "k" "low", results := rs "k" "low", row := [.lit "pure"] }
  if entry then
    [act, ifaceView "J" [{ name := "run", site := mainAt 132 136,
                           sig := { params := ps "m" "near", results := rs "m" "near", row := [.lit "pure"] } }]
       (mainAt 130 139) [i32Generic "m"],
     bindingView "B" "J" [cTerm (.num 3)] [{ member := "run", fn := here "act", targs := [cTerm (.num 3)], site := mainAt 152 156 }]
       (mainAt 150 159)]
  else
    [act, fnDef "apply" rootMain 130 150 [retAtom (lit "0" "u8" (mainAt 140 144)) (mainAt 138 145)]
       { u8Sig with generics := [i32Generic "n",
           { name := "work", kind := "fn", fnSig := some { params := ps "n" "near", results := rs "n" "near", row := [.lit "pure"] } }] },
     fnDef "put" rootMain 20 90
       [stmt (.ret [.call (callW (here "apply") (mainAt 60 64) []
         [cTerm (.name "n"), .fnArg (here "act") 1 :: cTerm (.name "n")])]) (mainAt 58 65)] i32Sig]

private def checkRefinements : IO Unit := do
  let programs := [("parameter", false, false), ("result", true, false), ("entry parameter", false, true),
      ("entry result", true, true)].flatMap fun (name, result, entry) =>
    let put := refining result entry
    [(s!"{name}, one const", windowing put 1 2 "base", []),
     (s!"{name}, two consts", windowing put 1 2 "other", ["FN-4"]),
     (s!"{name}, one negative const", windowing put (-1) (-2) "base", ["CONST-1"]),
     (s!"{name}, two negative consts", windowing put (-1) (-2) "other", ["CONST-1"])]
  let wrong := programs.filterMap fun (name, p, want) =>
    if (rules p).eraseDups == want then none else some s!"{name}: got {reprStr (reports p)}"
  unless wrong.isEmpty do
    throw (IO.userError ("\n".intercalate wrong))

#eval checkRefinements

/-! A const with no value, here one whose value is its own name, is also held
by its name. CONST-2 refuses it, so excusing its types hides nothing. -/

private def valueless (p : Program) : Program :=
  { p with records := p.records.map fun (f, r) => (f, { r with items := r.items.map fun
      | .decl d => .decl (if d.kind == .constDecl then { d with cvalue := [.ident d.name] } else d)
      | i => i }) }

private def checkValueless : IO Unit := do
  for (near, target) in [("near", "base"), ("least", "other")] do
    let got := rules (valueless (calling 1 2 near target))
    unless !got.isEmpty && got.all (· == "CONST-2") do
      throw (IO.userError s!"{near} = {target}: got {got}")

#eval checkValueless

/-! What is refused where it is written is the term's own value against
`u64`. A term outside `i32` and a literal zero divisor wait for an instance,
and conditions 2 and 3 come before condition 4. -/

#guard reports (holding 1 (.name "n") "+" (.num (2 ^ 31))) == []
#guard reports (holding 1 (.num (2 ^ 64 - 1)) "*" (.name "n")) == []
#guard reports (holding 1 (.name "n") "/" (.num 0)) == []
#guard reports (holding 1 (.num (2 ^ 64)) "*" (.name "n")) ==
  [outside "18446744073709551616 * n" "18446744073709551616"]

private def remake (constTy : String) (mode : String) (p : Program) : Program :=
  let tok : WTok → WTok := fun
    | .const c => .const { c with op := c.op.map fun (o, _, r) => (o, mode, r) }
    | t => t
  { p with records := p.records.map fun (f, r) => (f, { r with items := r.items.map fun
      | .decl d => .decl (if d.kind == .constDecl then
            { d with constTy := tyP constTy, cvalue := [.num (-1) constTy] }
          else { d with header := { d.header with params := d.header.params.map fun x => { x with ty := x.ty.map tok } } })
      | i => i }) }

#guard reports (remake "i32" "wrap" (holding (-1) (.name "n") "+" (.name "low"))) ==
  [("CONST-1", ["condition 2", "+", "wrap"])]
#guard reports (remake "i64" "" (holding (-1) (.name "n") "+" (.name "low"))) ==
  [("CONST-1", ["condition 3", "low", "i64", "i32"])]

end NegativeConst

/-! A type name and a const term have different identities because an alias's
class is its spelling's (`SourceRecord.aliasClass`). An alias `low` flagged
as a TYPEID would name the struct, and the const term `low` would have the
identity of the type `Slot`. -/

private def flagged (upper : Bool) (target : String) : Program :=
  { program "base" with
    records := (program "base").records.map fun (f, r) =>
      if f == rootMain then (f, { items := [pathAlias "low" upper [target] rootMain 0 9, .decl implementation] })
      else (f, r) }

private def same (p : Program) : Bool :=
  identity fixtureParams p rootMod rootMain (here "low") == identity fixtureParams p rootMod rootMain (here "Slot")

private def classed (p : Program) : Bool := p.records.all fun (_, r) => r.aliases.all SourceRecord.aliasClass

#guard same (flagged true "Slot") && !classed (flagged true "Slot")
#guard !same (flagged false "base") && classed (flagged false "base")

/-! `fn f<I>() -> result: u8 pure` beside the interface `I`: TYPE-6 condition
5 refuses the type parameter. Without that report a group use of `I` would
find the interface past the parameter. -/

private def shadowing : DeclView :=
  { fnDef "f" rootMain 0 20 [retAtom (lit "0" "u8" (mainAt 30 34)) (mainAt 23 35)]
      { u8Sig with generics := [{ name := "I" }] } with generic := true }

private def shadowed' : Program :=
  { program "base" with
    records := [(rootIface, { items := [.decl iface] }), (rootMain, { items := [.decl shadowing] })] }

#guard ((moduleReports fixtureParams l3Fixture shadowed' rootMod).filter (·.1 == .inventory)).map
    (fun x => (x.2.rule, x.2.payload.take 2)) ==
  [("TYPE-6", ["condition 5", "I"])]
#guard group (NameScope.of fixtureParams l3Fixture shadowed' rootMod rootMain shadowing) "I" ==
  some (true, .decl rootMod "I", "I")

end TwoScopes

end Kernel.Modules.Fixtures.RootArguments
