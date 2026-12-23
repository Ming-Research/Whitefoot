import Whitefoot.TypeProof.EntryComposition
import Whitefoot.TypeProof.EntryConsts
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.EntryRows
import Whitefoot.TypeProof.EntryVisits
import Whitefoot.TypeProof.FullArguments
import Fixtures.Chapter6Testing

/-! Independent CONST-1 checks, closure rows and nominal instance keys. -/

namespace Kernel.Modules.Fixtures.EntryChecks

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

-- CONST-1 condition 4. f supplies a failing argument to g, whose terms
-- lie in u64 and whose value does not. In g the separate argument k is
-- zero at the call to h.
private def mixedWith (arg : TyW) : Program :=
  constructed [unitGeneric "h" [intParam "z"] 100,
    unitGeneric "g" [intParam "m", intParam "k"] 200
      [callStmt "h" [arg] 205],
    unitGeneric "f" [intParam "n"] 300
      [callStmt "g" [cOp (.name "n") "-" (.num 2), cTerm (.num 0)] 305],
    mainWith [callStmt "f" [cTerm (.num 1)] 800]]

private def mixed := mixedWith (cOp (.name "k") "-" (.num 1))

private def short : CArg := .op "-" (.lit 1) (.lit 2)
-- A failing argument that holds a const below zero by its name.
private def bad : CArg := .op "+" (.named "neg") (.lit 1)
private def g : DeclRef := .decl bundleModule "g"
private def gKey : Inst := ⟨g, [short.toTyRef 0, [.const 0]], []⟩
private def gActual : Kernel.L3.Instance := ⟨g, [.constant short, .constant (.lit 0)]⟩

#guard cleanModules mixed
#guard short.closed && short.isValue && bad.closed && !bad.isValue
#guard reached mixed (.decl bundleModule "main") gKey
#guard agrees mixed (root (.decl bundleModule "main")) ⟨.decl bundleModule "main", [], []⟩
#guard match definitionOf mixed g with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture mixed m f d
    let inv := Inventory.ofProgram fixtureParams l3Fixture mixed
    instanceArgs inv 0 gKey.tys == some ([], [short, .lit 0]) &&
      questionsAt sc inv gActual == [condRej "CONST-1" 4 (cat 205 210) ["k - 1", "-1", "u64"]]
  | none => false
#guard agrees mixed gActual gKey

-- FN-2 keeps type arguments in order even when a const separates them.
-- The callee reads n from the const suffix and reports its own subtraction.
private def ordered : Program :=
  constructed [unitGeneric "h" [intParam "z"] 100,
    unitGeneric "g" [{ name := "T" }, intParam "n", { name := "U" }] 200
      [callStmt "h" [cOp (.name "n") "-" (.num 1)] 205],
    unitGeneric "f" [{ name := "T" }] 300,
    mainWith [callStmt "f" [tyP "u8"] 800,
      callStmt "g" [tyP "u8", cTerm (.num 0), tyP "u64"] 810]]

#guard cleanModules ordered
#guard
  let k : Inst := ⟨.decl bundleModule "f", [[.head "u8" 0]], []⟩
  let inv := Inventory.ofProgram fixtureParams l3Fixture ordered
  reached ordered (.decl bundleModule "main") k &&
    instanceArgs inv 1 k.tys == some ([Ty.u8], []) &&
    agrees ordered ⟨k.fn, [.int 8 false]⟩ k

#guard
  let k : Inst := ⟨g, [[.head "u8" 0], [.head "u64" 0], [.const 0]], []⟩
  let inv := Inventory.ofProgram fixtureParams l3Fixture ordered
  reached ordered (.decl bundleModule "main") k &&
    instanceArgs inv 2 k.tys == some ([Ty.u8, Ty.u64], [.lit 0]) &&
    agrees ordered ⟨g, [.int 8 false, .constant (.lit 0), .int 64 false]⟩ k &&
    chapter6InstanceCheck fixtureParams l3Fixture (ordered.typed fixtureParams l3Fixture) k ==
      [condRej "CONST-1" 4 (cat 205 210) ["n - 1", "-1", "u64"]]

-- TYPE-8, TYPE-9 and FN-2. The references take no place. Only the
-- swap in the body puts the substituted type in an exchange operand.
private def exchangeProgram (withSwap : Bool) (concrete : Option TyW := none) : Program :=
  let t := concrete.getD (tyN "T")
  let gs : List Generic := if concrete.isSome then [] else [{ name := "T", bound := some "drop" }]
  let refs : List Param := ["target", "incoming"].map fun x => { name := x, kind := "&", ty := t }
  let call := callW (here "swap") (cat 102 118)
    [("first", rd "target" (cat 105 109)), ("second", rd "incoming" (cat 112 117))]
  let body := if withSwap then [stmt (.call call) (cat 102 119)] else []
  constructed [unitGeneric "exchange" gs 100 body refs
    [.lit "writes", .binder "target", .lit "writes", .binder "incoming"], mainWith []]

private def exchangeReports (withSwap : Bool) (t : Ty) : Option (List Rejection) := do
  let p := exchangeProgram withSwap
  let k : Inst := ⟨.decl bundleModule "exchange", [t.toTyRef 0], []⟩
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  guard (definitionOf p k.fn).isSome
  guard (instanceArgs inv 1 k.tys == some ([t], []))
  return chapter6InstanceCheck fixtureParams l3Fixture (p.typed fixtureParams l3Fixture) k

private def slotsU64 := Ty.prelude "Slots" [Ty.u64]

private def swapFault : Rejection :=
  { rule := "TYPE-9", site := cat 102 118,
    payload := ["call", reprStr (Kernel.Payload.placement slotsU64 .exchangeOperand [.cellContent])],
    repair := some (reprStr Kernel.Repair.given) }

-- With a concrete signature, typing the very same body identifies the
-- operand and its site independently of either instance reader.
#guard
  let p := exchangeProgram true (some (tyN "Slots" [tyP "u64"]))
  moduleReports fixtureParams l3Fixture p bundleModule == [(.semantic, swapFault)]

#guard cleanModules (exchangeProgram true)
#guard (exchangeReports true slotsU64).isSome
#guard exchangeReports false slotsU64 == some []
#guard exchangeReports true (Ty.prelude "ConcurrentHashMap" [Ty.u8]) == some []

-- Both readers can miss the same operand. Check the instance against
-- the concrete swap diagnostic independently of their agreement.
#guard exchangeReports true slotsU64 != some []
#guard exchangeReports true slotsU64 == some [swapFault]

#guard
  let k : Inst := ⟨.decl bundleModule "exchange", [slotsU64.toTyRef 0], []⟩
  agrees (exchangeProgram true) ⟨k.fn, [.nominal (.prelude "Slots") [.int 64 false]]⟩ k

private def originalFault (typed : Program) : Bool :=
  chapter6InstanceCheck fixtureParams l3Fixture typed ⟨.decl bundleModule "f", [[.const 1]], []⟩ ==
    [condRej "CONST-1" 4 (cat 305 310) ["n - 2", "-1", "u64"]]

#guard originalFault (mixed.typed fixtureParams l3Fixture)

-- Each operand must fit in u64 even when the product is zero. The module
-- already refuses one that does not, where g writes it.
private def productAtZero (n : Nat) (expected : List Rejection) : Bool :=
  let p := mixedWith (cOp (.name "k") "*" (.num n))
  let typed := p.typed fixtureParams l3Fixture
  moduleReports fixtureParams l3Fixture p bundleModule == expected.map (Stage.semantic, ·) &&
    cleanModules p == expected.isEmpty && reached p (.decl bundleModule "main") gKey && originalFault typed &&
    agrees p gActual gKey && chapter6InstanceCheck fixtureParams l3Fixture typed gKey == expected

#guard productAtZero 18446744073709551615 []
#guard productAtZero 18446744073709551616
  [condRej "CONST-1" 4 (cat 205 210) ["k * 18446744073709551616", "18446744073709551616", "u64"]]

#guard (CArg.op "*" (.param 1) (.lit (2 ^ 64 - 1))).subst [bad, .lit 0] == .lit 0
#guard (CArg.op "*" (.param 1) (.lit (2 ^ 64))).subst [bad, .lit 0] == .op "*" (.lit 0) (.lit (2 ^ 64))
#guard (CArg.op "*" (.lit (2 ^ 64)) (.param 1)).subst [bad, .lit 0] == .op "*" (.lit (2 ^ 64)) (.lit 0)

-- MOD-4. Only f's file names low as neg. In g's file either the name
-- is absent or it means a different constant. Neither may supply m. The
-- module is refused where f writes neg, and the instance checks still keep
-- the two files' names apart.
private def separate (shadow : Bool) : Program :=
  let other : FileId := ([], "other.wf")
  let call := callW (here "g") ⟨other, 50, 60⟩ [] [cOp (.name "neg") "+" (.name "n")]
  let f := fnView "f" { generics := [intParam "n"], results := unitSig.results, row := [.lit "pure"] }
    [stmt (.call call) ⟨other, 50, 61⟩,
     retAtom (lit "unit" "" ⟨other, 70, 74⟩) ⟨other, 63, 75⟩] ⟨other, 30, 40⟩
  let aliases := if shadow then [pathAlias "neg" false ["data", "lower"] constructedFile 2 20] else []
  moduleProgram [[], ["data"]] [rootIface, graphFile, dataIface, constructedFile, other]
    (dataGraph [pkgP ["data"], stdP ["process"]])
    [(dataIface, { items := [constIn dataIface true "low" (tyP "i64") [.num (-1) "i64"] 0,
        constIn dataIface true "lower" (tyP "i64") [.num (-2) "i64"] 22] }),
     (rootIface, rootInterface rootIface),
     (other, { items := [pathAlias "neg" false ["data", "low"] other 0 20, .decl f] }),
     (constructedFile, { items := caseAliases (cat 0 1) (cat 1 2) ++ aliases ++ [
        unitGeneric "h" [intParam "z"] 100,
        unitGeneric "g" [intParam "m"] 200 [callStmt "h" [cTerm (.name "m")] 205],
        mainWith [callStmt "f" [cTerm (.num 1)] 800]] })]

private def caller (p : Program) : Bool :=
  match definitionOf p (.decl rootMod "f") with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture p m f d
    let site : Site := ⟨f, 50, 60⟩
    constNameInt sc (some 0) site "neg" == some (-1) &&
      constQuestions sc [.lit 1] == [condRej "CONST-1" 4 site ["neg + n", "-1", "u64"]]
  | none => false

private def forwarded (p : Program) (localValue : Option Int) : Bool :=
  match definitionOf p (.decl rootMod "g") with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture p m f d
    match d.constSlots sc with
    | [a] =>
      let site := a.sites.argument
      let named := constNameInt a.source a.point site
      named "neg" == localValue && a.receiver == some (.int 64 true) &&
        (elabConst a.source a.point site a.value).toOption == some (.param 0) &&
        (evalConstArg a.receiver named bad).isSome == localValue.isSome &&
        (constQuestions sc [bad]).isEmpty
    | _ => false
  | none => false

#guard [false, true].all fun shadow =>
  let p := separate shadow
  moduleReports fixtureParams l3Fixture p rootMod ==
      [(.semantic, condRej "CONST-1" 4 ⟨([], "other.wf"), 50, 60⟩ ["neg + n", "-1", "u64"])] && caller p &&
    reached p (.decl rootMod "main") ⟨.decl rootMod "g", [bad.toTyRef 0], []⟩
#guard forwarded (separate false) none
#guard forwarded (separate true) (some (-2))

-- A field using the unavailable input on either side of an operator
-- cannot resolve it against this declaration's neg. The third field
-- needs only k. Check both the slots and the nominal consumer.
private def fieldsScope : NameScope :=
  let field (name : String) (a : Nat) (l r : CTerm) : FieldView :=
    { name, site := cat a (a + 8), ty := tyN "Array" [tyP "u8", cOp l "-" r] }
  let d : DeclView := {
    kind := .struct, name := "Buffers", site := cat 40 48,
    header := { generics := ["m", "k"].map fun n => { name := n, kind := "const", ty := tyP "u64" } },
    fields := [field "left" 50 (.name "m") (.name "k"), field "right" 60 (.name "k") (.name "m"),
      field "last" 70 (.name "k") (.num 1)] }
  let p := constructed [constNamed "neg" "i64" [.num (-2) "i64"] 10, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def fieldFaults (ρ : List CArg) : List Rejection :=
  let sc := fieldsScope
  let inv := Inventory.ofProgram fixtureParams l3Fixture sc.p
  nominalFaults inv ⟨sc, ρ.map Argument.constant, cat 80 90⟩

private def underflow := condRej "CONST-1" 4 (cat 70 78) ["k - 1", "-1", "u64"]

#guard constQuestions fieldsScope [bad, .lit 0] == [underflow]
#guard fieldFaults [bad, .lit 0] == [underflow]
#guard fieldFaults [bad, .lit 1] == []
#guard fieldFaults [.lit 1, .lit 1] == []
#guard (constQuestions fieldsScope [.lit 0]).isEmpty
#guard constQuestions fieldsScope [.op "/" (.lit 1) (.lit 0), .lit 1] ==
  [condRej "CONST-1" 4 (cat 50 58) ["m - k"], condRej "CONST-1" 4 (cat 60 68) ["k - m"]]

-- Interleaved type binders and the introduction's member functions
-- contribute no const positions, even when the caller has other binders.
private def mixedGroup : Generic :=
  { name := "Pair", kind := "interface", binders := ["T", "m", "U", "k"] }

example (sc : NameScope) (gi : Nat) (ρ : List CArg) :
    (constants (forwards sc gi mixedGroup)).map (CArg.subst ρ) =
      [CArg.subst ρ (.param (constParamIndex sc.d "m")),
       CArg.subst ρ (.param (constParamIndex sc.d "k"))] :=
  congrArg (List.map (CArg.subst ρ)) (Kernel.L3.constants_forwards sc gi mixedGroup rfl)

-- Part 9 can apply the statement proved by #1379 directly.
example (sources : ConstApplicationSources) (verdicts : ModuleVerdictSources)
    (once : InventoryConditionsGiveOnce) (written : WrittenConstsEvaluate) :
    EntryConstChecks :=
  entryConstChecks_of sources verdicts once written

-- A call can reach a signature without a body. Only this entry's
-- program supplies declaration and evaluation evidence for that last call.
example (verdicts : ModuleVerdictSources)
    (once : InventoryConditionsGiveOnce) (e : EntryCase) (written : WrittenEvaluation e.pr e.l3 e.p)
    (applications : ConstApplications e.pr e.l3 e.p)
    (i : Kernel.L3.Instance) (reach : e.reaches i) (sc : NameScope)
    (pending : definitionOf e.p i.fn = none)
    (signature : boundaryScope e.pr e.l3 e.p i.fn = some sc) :
    CheckedConsts sc (constants i.args) :=
  (entryConstChecksAt verdicts once e applications written i reach).1 sc
    (by simpa only [instanceScope, pending] using signature)

-- Two invocations at one site with different callbacks. The callbacks
-- have identical signatures and neither is invoked by g.
private def atOneSite (extra : List ItemView) (body : List StmtW) : Program :=
  constructed (extra ++ [unitGeneric "a" [] 100, unitGeneric "b" [] 150,
    unitGeneric "g" [{ name := "work", kind := "fn", fnSig := some unitSig }] 200 body,
    mainWith [callStmt "g" [[.fnArg (here "a") 0]] 800,
              callStmt "g" [[.fnArg (here "b") 0]] 800]])

private def sameSite := atOneSite [] []

private def callbackKey (name : String) : Inst :=
  ⟨g, [], [⟨.decl bundleModule name, [], []⟩]⟩

private def callback (name : String) : Kernel.L3.Instance :=
  ⟨g, [.function (.decl bundleModule name) []]⟩

-- A callback keeps its own actuals during substitution, and the key
-- holds the function inside its nominal argument [FN-2].
private def wrapped (name : String) : Kernel.L3.Instance :=
  ⟨g, [.function (.decl bundleModule "inner")
    [.nominal (.program bundleModule "Tag") [.function (.decl bundleModule name) []]]]⟩

#guard encoding.pack (wrapped "a") != encoding.pack (wrapped "b")

example (name : String) :
    substitute (wrapped name).args (.fnParam 0) =
      some (.function (.decl bundleModule "inner")
        [.nominal (.program bundleModule "Tag") [.function (.decl bundleModule name) []]]) := rfl

-- Two distinct call sites contribute one child, which is itself the
-- recorded parent of the callback it invokes.
private def repeated : Program :=
  constructed [unitGeneric "a" [] 100,
    unitGeneric "g" [{ name := "work", kind := "fn", fnSig := some unitSig }] 200
      [callStmt "work" [] 205],
    mainWith [callStmt "g" [[.fnArg (here "a") 0]] 800,
              callStmt "g" [[.fnArg (here "a") 0]] 820]]

#guard cleanModules repeated
#guard
  let p := repeated.typed fixtureParams l3Fixture
  let entry : Inst := ⟨.decl bundleModule "main", [], []⟩
  let leaf : Inst := ⟨.decl bundleModule "a", [], []⟩
  let status : Inst := ⟨.decl ⟨Reader.stdDir, ["process"]⟩ "exit_status", [], []⟩
  let calls := (callsOf fixtureParams p entry).filterMap fun
    | .inst key site => some (key, site)
    | .op .. => none
  calls == [(callbackKey "a", cat 800 805), (callbackKey "a", cat 820 825), (status, cat 900 930)] &&
    closure fixtureParams probeFuel p entry.fn ==
      [(entry, none), (callbackKey "a", some 0), (status, some 0), (leaf, some 1)]

private def observed (src : Program) (sameTypes : Bool) : Bool :=
  let p := src.typed fixtureParams l3Fixture
  let entry : Inst := ⟨.decl bundleModule "main", [], []⟩
  let calls := (callsOf fixtureParams p entry).filterMap fun
    | .inst key site => if site == cat 800 805 then some key else none
    | .op .. => none
  calls == [callbackKey "a", callbackKey "b"] &&
    calls.all (fun key => reached src entry.fn key && (callsOf fixtureParams p key).isEmpty) &&
    (typesOf p (callbackKey "a") == typesOf p (callbackKey "b")) == sameTypes

#guard cleanModules sameSite
#guard observed sameSite true

-- The body constructs Holder<fn work>. The two calls still have the
-- same site and their callees the same outgoing calls, but the value has
-- a different type in each callee [FN-2].
private def withHolder : Program :=
  let d : DeclView := {
    kind := .struct, name := "Holder", site := cat 40 50,
    header := { generics := [{ name := "action", kind := "fn", fnSig := some unitSig }] } }
  let c := { callW (here "Holder") (cat 205 215) with bare := [[.fnArg (here "work") 0]] }
  atOneSite [.decl d] [letCall "h" c (cat 202 216)]

#guard cleanModules withHolder
#guard observed withHolder false
#guard
  let r := withHolder.view constructedFile
  r.decls.all fun d => SourceRecord.shape d && SourceRecord.paths constructedFile r d

private def holderId := DeclId.program bundleModule "Holder"

#guard match definitionOf withHolder g with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture withHolder m f d
    let cx := TCtx.of sc (Inventory.ofProgram fixtureParams l3Fixture withHolder)
    match d.writtenCalls with
    | [(i, c)] =>
      match (Id.run ((Kernel.resolveCallee cx (some i) c).run {})).1 with
      | some (.construct id none) =>
        id == holderId && c.site == cat 205 215 && c.bare == [[.fnArg (here "work") 0]] &&
          fnBinders sc == ["work"] &&
          ["a", "b"].all fun n => fullArgument sc [] (.nominal id (callback n).args)
      | _ => false
    | _ => false
  | _ => false

-- Substitution in the single construction distinguishes the requests.
private def holderAt (name : String) :=
  substitute (callback name).args (.nominal holderId [.fnParam 0])

example : holderAt "a" ≠ holderAt "b" := by
  intro h
  let target : Option Argument → String
    | some (.nominal _ [.function (.decl _ n) []]) => n
    | _ => ""
  exact (by decide : "a" ≠ "b") (congrArg target h)

-- Read the two rows with the executable encoding and request enumerator.
-- The request site is the construction in g, distinct from the shared call site.
#guard
  let p := withHolder.typed fixtureParams l3Fixture
  let q := withEntries withHolder []
  let vs := closure fixtureParams probeFuel p (.decl bundleModule "main")
  let ops := entryRequestOps FullArguments.read
  let read := EntryRows.liftRows encoding ops fixtureParams l3Fixture q vs
  let checkRow := fun (k : Nat) (name : String) =>
    (vs[k]?).map Prod.fst == some (callbackKey name) &&
      (read k).any fun i =>
        encoding.pack i == callbackKey name &&
          (ops.direct fixtureParams l3Fixture q i).any fun d =>
            match d.term with
            | .nominal id [.function fn []] =>
              id == holderId && fn == .decl bundleModule name && d.request == cat 205 215
            | _ => false
  checkRow 1 "a" && checkRow 2 "b"

-- Finite inputs for the row reader. The outer function argument is
-- enough to distinguish the keys here. The two Tag arguments share one.
private def rowEncoding : Encoding := ⟨fun i =>
  match i.args with
  | [.function fn _] => ⟨i.fn, [], [⟨fn, [], []⟩]⟩
  | _ => ⟨i.fn, [], []⟩⟩

private def rowCalls (seeds : List (Site × Kernel.L3.Instance)) : RequestOps where
  calls := fun _ _ _ i =>
    if i.fn == .decl bundleModule "main" then seeds
    else match i.args with
      | [.function fn xs] => [(cat 205 210, ⟨fn, xs⟩)]
      | _ => []
  direct := fun _ _ _ _ => []
  fields := fun _ => []

#guard
  let p := repeated.typed fixtureParams l3Fixture
  let r := DeclRef.decl bundleModule "main"
  let ops := rowCalls [(cat 800 805, callback "a"), (cat 820 825, callback "a"),
    (cat 900 930, root (.decl ⟨Reader.stdDir, ["process"]⟩ "exit_status"))]
  let read := EntryRows.liftRows rowEncoding ops fixtureParams l3Fixture (withEntries repeated [])
    (closure fixtureParams probeFuel p r)
  (read 0).any (fun i => i.fn == r && i.args.isEmpty) &&
    (read 3).any (fun i => i.fn == .decl bundleModule "a" && i.args.isEmpty) && (read 4).isNone

-- The first call has the right function but the wrong key. The next
-- two have equal keys. Follow the first match through another call.
#guard
  let ops := rowCalls [(cat 800 805, callback "b"), (cat 800 805, wrapped "a"),
    (cat 820 825, wrapped "b")]
  let inner := DeclRef.decl bundleModule "inner"
  let vs : ClosureRows := [(⟨.decl bundleModule "main", [], []⟩, none),
    (callbackKey "b", some 0), (callbackKey "inner", some 0), (⟨inner, [], []⟩, some 2)]
  let read := EntryRows.liftRows rowEncoding ops fixtureParams l3Fixture sameSite vs
  match read 2, read 3 with
  | some ⟨_, [.function f [.nominal _ [.function x []]]]⟩, some ⟨h, [.nominal _ [.function y []]]⟩ =>
    f == inner && h == inner && x == .decl bundleModule "a" && y == x
  | _, _ => false

-- An absent key and a forward parent both leave holes. The final
-- callback still refers to the fourth row.
#guard
  let ops := rowCalls [(cat 800 805, callback "a")]
  let vs : ClosureRows := [(⟨.decl bundleModule "main", [], []⟩, none),
    (callbackKey "b", some 0), (callbackKey "a", some 3), (callbackKey "a", some 0),
    (⟨.decl bundleModule "a", [], []⟩, some 3)]
  let read := EntryRows.liftRows rowEncoding ops fixtureParams l3Fixture sameSite vs
  (read 1).isNone && (read 2).isNone &&
    (read 4).any (fun i => i.fn == .decl bundleModule "a" && i.args.isEmpty)

private def exchange (key : Inst) : Inst :=
  if key = callbackKey "a" then callbackKey "b"
  else if key = callbackKey "b" then callbackKey "a" else key

private def exchanged (enc : Encoding) : Encoding := ⟨fun i => exchange (enc.pack i)⟩

-- The exchange still preserves all the other laws. It must also keep
-- the actual callback's key in every closed instance, and give the
-- instance's function arguments back.
example (enc : Encoding) (faithful : EncodingFaithful enc) :
    EncodingFaithful (exchanged enc) ↔
      (∀ i : Kernel.L3.Instance, closedArgs i.args = true →
        ((exchanged enc).pack i).fns = (fnActualsOf i.args).map (exchanged enc).pack) ∧
      ∀ inv (i : Kernel.L3.Instance), Declarations inv → closedArgs i.args = true →
        (∀ t ∈ keyTypes i.args, Applied inv t) →
        instanceFns inv ((exchanged enc).pack i).fns = some (fnParts i.args) := by
  constructor
  · exact fun h => ⟨h.2.2.2.2.2.1, fun inv i decl closed applied => (h.2.2.2.2.2.2 inv i decl closed applied).2⟩
  rintro ⟨callbacks, functions⟩
  have twice (k : Inst) : exchange (exchange k) = k := by
    by_cases ha : k = callbackKey "a"
    · subst k
      rfl
    by_cases hb : k = callbackKey "b"
    · subst k
      rfl
    simp only [exchange, ite_eq_right ha, ite_eq_right hb]
  have keep (k : Inst) : (exchange k).fn = k.fn ∧ (exchange k).tys = k.tys := by
    unfold exchange
    split
    · subst k
      exact ⟨rfl, rfl⟩
    split
    · subst k
      exact ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  obtain ⟨roots, names, keys, unique, expand, _, read⟩ := faithful
  unfold exchanged at callbacks functions ⊢
  refine ⟨?_, fun i => (keep (enc.pack i)).1.trans (names i), ?_, unique, expand, callbacks, ?_⟩
  all_goals clear callbacks
  · intro r
    change exchange (enc.pack (root r)) = _
    rw [roots]
    simp [exchange, callbackKey]
  · intro inv i j decl fn kinds ci cj ai aj
    refine Iff.trans ?_ (keys inv i j decl fn kinds ci cj ai aj)
    constructor
    · intro eq
      exact (twice _).symm.trans ((congrArg exchange eq).trans (twice _))
    · exact congrArg exchange
  · intro inv i decl closed applied
    refine ⟨?_, functions inv i decl closed applied⟩
    dsimp only
    rw [(keep (enc.pack i)).2]
    exact (read inv i decl closed applied).1

-- For g::<fn a> the function argument is the root a. The exchange
-- would supply the root b, even though the two calls share one site.
private theorem exchangeFails (enc : Encoding) (a : enc.pack (callback "a") = callbackKey "a") :
    ¬ EncodingFaithful (exchanged enc) := by
  intro faithful
  have h := faithful.2.2.2.2.2.1 (callback "a") rfl
  change (exchange (enc.pack (callback "a"))).fns =
    [(exchanged enc).pack (Kernel.L3.root (.decl bundleModule "a"))] at h
  rw [a, faithful.1] at h
  exact (by decide : (callbackKey "b").fns ≠ (callbackKey "a").fns) h

example : ¬ EncodingFaithful (exchanged encoding) := by
  apply exchangeFails
  simp [encoding, callback, callbackKey, encodeFns, keyTys, typeParts, typePart, constants]

-- Both interpretations have a witness for the first key. No single
-- full instance can witness that key under both interpretations.
example (enc : Encoding) (a : enc.pack (callback "a") = callbackKey "a")
    (b : enc.pack (callback "b") = callbackKey "b") :
    (∃ i, enc.pack i = callbackKey "a") ∧
    (∃ i, (exchanged enc).pack i = callbackKey "a") ∧
    ¬∃ i, enc.pack i = callbackKey "a" ∧ (exchanged enc).pack i = callbackKey "a" := by
  refine ⟨⟨_, a⟩, ⟨callback "b", ?_⟩, ?_⟩
  · change exchange (enc.pack _) = _
    rw [b]
    rfl
  · rintro ⟨i, h, he⟩
    change exchange (enc.pack i) = _ at he
    rw [h] at he
    exact (by decide : callbackKey "b" ≠ callbackKey "a") he

-- A single faithful view suffices to verify all the executable paths.
example (rows : RowReader) (e : EntryCase) (vs : ClosureRows) (enc : Encoding)
    (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (paths : ∀ (k : Nat) key parent, vs[k]? = some (key, parent) →
      ∃ i, recovered rows e vs k = some i ∧ e.reaches i ∧ key = enc.pack i ∧
        (parent = none → i = root e.r) ∧
        ∀ j, parent = some j → ∃ caller s, recovered rows e vs j = some caller ∧
          Requests e.pr e.l3 e.p caller i s) :
    Recovers rows e vs := ⟨enc, faithful, view, paths⟩

-- The callback's argument occurs in the original request, even when
-- another request supplies the representative for the field check.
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

private def demand (leaf : String) (a n : Nat) : NominalDemand :=
  let sc := NameScope.of fixtureParams l3Fixture both bundleModule constructedFile holder
  ⟨sc, [.function (.decl bundleModule "act") [.nominal (.program bundleModule leaf) []],
        .constant (.lit n)], cat a (a + 5)⟩

#guard cleanModules both

-- Two applications of Holder that differ only in the callback's own type
-- argument are two nominals [FN-2], and each is asked for.
#guard
  let terms := [demand "Left" 800 0, demand "Right" 820 0, demand "Left" 800 1].flatMap fun d =>
    GeneratedProof.parts d.term
  let nominals := (terms.filter fun | .nominal .. => true | _ => false).eraseDups
  let leaf := fun n => Argument.nominal (.program bundleModule n) []
  decide (nominals = [(demand "Left" 800 0).term, leaf "Left", (demand "Right" 820 0).term,
    leaf "Right", (demand "Left" 800 1).term])

#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture both
  let fault := condRej "CONST-1" 4 (cat 122 134) ["n - 1", "-1", "u64"]
  nominalFaults inv (demand "Left" 800 0) == [fault] &&
    nominalFaults inv (demand "Right" 820 0) == [fault] &&
    (nominalFaults inv (demand "Left" 800 1)).isEmpty

private def inner (d : NominalDemand) : Option Argument :=
  substitute d.args (.nominal (.program bundleModule "Inner") [.fnParam 0])

#guard match inner (demand "Left" 800 0), inner (demand "Right" 820 0) with
  | some (.nominal _ [.function _ [.nominal (.program _ x) []]]),
    some (.nominal _ [.function _ [.nominal (.program _ y) []]]) => x == "Left" && y == "Right"
  | _, _ => false

private def actualVisits : NominalVisits :=
  let ops := entryRequestOps FullArguments.read
  EntryVisits.schedule ops (EntryRows.liftRows encoding ops)

private def trace (ds : Visits) := ds.map fun (k, d) => (k, d.term, d.request)

-- The two g rows request two nominals, each at its own callback.
#guard
  let p := withHolder.typed fixtureParams l3Fixture
  let r := DeclRef.decl bundleModule "main"
  let vs := closure fixtureParams probeFuel p r
  let s := actualVisits fixtureParams l3Fixture 2 (withEntries withHolder []) vs
  let expected := fun f => Argument.nominal holderId [.function (.decl bundleModule f) []]
  let raw := (indexed s.1.toList).flatMap fun (k, ds) => ds.map (k, ·)
  s.2 && s.1.size == vs.length && decide (trace raw =
    [(1, expected "a", cat 205 215), (2, expected "b", cat 205 215)])

-- The two calls to take ask for two Holders, each with its leaf, and each
-- Inner field inherits its own request's site. Keep inspections with no
-- reports beside the two failing Holder<..., 0>.
#guard
  let p := both.typed fixtureParams l3Fixture
  let run := runEntry fixtureParams probeFuel (entryChecks actualVisits fixtureParams l3Fixture both)
    p (.decl bundleModule "main")
  let left := demand "Left" 800 0
  let right := demand "Right" 820 0
  let leaf := fun n => Argument.nominal (.program bundleModule n) []
  match inner left, inner right, run.checked with
  | some x, some y, (_, [(_, [fault]), (_, []), (_, [other]), (_, []), (_, []), (_, [])]) :: _ =>
    fault.rule == "CONST-1" && fault.site == cat 122 134 &&
    other.rule == "CONST-1" && other.site == cat 122 134 &&
    decide (trace (inspectedNominals run) =
      [(0, left.term, cat 800 805), (0, leaf "Left", cat 800 805),
       (0, right.term, cat 820 825), (0, leaf "Right", cat 820 825),
       (0, x, cat 800 805), (0, y, cat 820 825)])
  | _, _, _ => false

-- Both fields of Parent request Inner at the same inherited site, each
-- with its own callback. Right already has a direct request in take before
-- any fields are expanded.
private def siblings : Program :=
  let child (leaf : String) := tyN "Inner" [[.fnArg (here "act") 1] ++ tyN leaf]
  constructed [.decl { kind := .struct, name := "Left", site := cat 4 8 },
    .decl { kind := .struct, name := "Right", site := cat 10 14 },
    .decl { kind := .struct, name := "Inner", site := cat 16 27,
            header := { generics := [{ name := "job", kind := "fn", fnSig := some unitSig }] } },
    .decl { kind := .struct, name := "Parent", site := cat 40 50,
            fields := [{ name := "x", ty := child "Right", site := cat 52 62 },
                       { name := "y", ty := child "Left", site := cat 64 74 }] },
    unitGeneric "act" [{ name := "T" }] 200,
    unitGeneric "take" [{ name := "U" }] 300 [callStmt "act" [tyN "Right"] 305],
    mainWith [callStmt "take" [tyN "Parent"] 800]]

#guard cleanModules siblings

#guard
  let p := siblings.typed fixtureParams l3Fixture
  let vs := closure fixtureParams probeFuel p (.decl bundleModule "main")
  let checks := entryChecks actualVisits fixtureParams l3Fixture siblings
  let (slots, done) := checks.schedule 5 p vs
  let seen := inspectVisits checks p vs slots
  let leaf := fun n => Argument.nominal (.program bundleModule n) []
  let child := fun n => Argument.nominal (.program bundleModule "Inner")
    [.function (.decl bundleModule "act") [leaf n]]
  done && decide (trace (inspectedNominals seen) =
    [(0, leaf "Parent", cat 800 805), (0, child "Right", cat 800 805),
     (0, child "Left", cat 800 805), (0, leaf "Left", cat 800 805), (1, leaf "Right", cat 305 310)])

-- Controlled rows separate queue fuel from function closure fuel. The
-- second row's two parents compete for one Inner, whose field leads back
-- to the first row's parent. That parent has an Inner of its own.
private def cycleOps : RequestOps where
  calls := fun _ _ _ _ => []
  direct := fun _ _ p i =>
    let ds := if i.fn == g then [demand "Left" 800 0]
      else [demand "Right" 820 0, demand "Right" 840 1]
    ds.map (NominalDemand.inProgram p)
  fields := fun d =>
    if d.scope.d.name == "Inner" then [(demand "Left" 860 0).inProgram d.scope.p]
    else
      let decl : DeclView := { kind := .struct, name := "Inner", site := cat 16 27 }
      [⟨{ d.scope with d := decl }, d.args.take 1, d.request⟩]

private def cycleRows : ClosureRows := [(callbackKey "a", none), (gKey, some 0)]

private def cycleVisits : NominalVisits :=
  EntryVisits.schedule cycleOps fun _ _ _ _ k =>
    some (root (if k == 0 then g else .decl bundleModule "other"))

-- A graph, so that clearing and restoring the entries is observable.
private def graph := moduleProgram [[]] [] (mainGraph "main" false) []

-- On one row, the only cycle is Holder to Inner and back to Holder.
#guard (cycleVisits fixtureParams l3Fixture 2 (withEntries graph []) (cycleRows.take 1)).2

#guard
  let walk := cycleVisits fixtureParams l3Fixture
  let q := withEntries graph []
  let exactRun := walk 5 q cycleRows
  let more := walk 9 q cycleRows
  let expected := demand "Left" 800 0
  let checks := entryChecks cycleVisits fixtureParams l3Fixture graph
  let restored := (checks.schedule 5 graph cycleRows).1
  let seen := inspectVisits checks graph cycleRows restored
  let rows := fun (xs : Array (List NominalDemand)) =>
    (indexed xs.toList).flatMap fun (k, ds) => ds.map (k, ·)
  match inner expected, inner (demand "Right" 820 0) with
  | some child, some other =>
    let wanted := [(0, expected.term, cat 800 805), (0, child, cat 800 805),
                   (1, (demand "Right" 820 0).term, cat 820 825),
                   (1, (demand "Right" 840 1).term, cat 840 845), (1, other, cat 820 825)]
    (walk 0 q []).2 && !(walk 0 q cycleRows).2 && !(walk 4 q cycleRows).2 &&
      exactRun.2 && more.2 && exactRun.1.size == 2 && more.1.size == 2 &&
      decide (trace (rows exactRun.1) = wanted) && decide (trace (rows more.1) = wanted) &&
      (rows exactRun.1).all (fun x => (namedEntries x.2.scope.p).isEmpty) &&
      decide (trace (inspectedNominals seen) = wanted) &&
      (inspectedNominals seen).all fun x => (namedEntries x.2.scope.p).length == 1
  | _, _ => false


/-! ## The whole report list of an entry

A report keeps the template's rule and place. A nominal's report adds
the nominal, the requesting function and the request's place. Below the
root each report then names the first caller and its call [MOD-8]. The
expected lists are written from the programs. -/

private def fnText (name : String) : String := (DeclRef.decl bundleModule name).text

/-- The ordered reports once both walks have ended. -/
private def entryReports (p : Program) : Option (List Rejection) :=
  let typed := p.typed fixtureParams l3Fixture
  let r := DeclRef.decl bundleModule "main"
  let checks := entryChecks actualVisits fixtureParams l3Fixture p
  if cleanModules p && (checks.schedule probeFuel typed (closure fixtureParams probeFuel typed r)).2 then
    some (runEntry fixtureParams probeFuel checks typed r).reports
  else none

private def belowZero (term : String) (site : Site) (requested : List String) : Rejection :=
  condRej "CONST-1" 4 site ([term, "-1", "u64"] ++ requested)

private def calledFrom (name : String) (site : Site) : List String := [fnText name, reprStr site]

private def holderFault (requested : List String) : Rejection :=
  belowZero "n - 1" (cat 122 134) ([bundleModule.text, "Holder"] ++ requested)

-- The root requests both failing nominals. Neither report has a caller.
#guard entryReports both == some
  [holderFault (calledFrom "main" (cat 800 805)), holderFault (calledFrom "main" (cat 820 825))]

-- One function fails below the root.
#guard entryReports ordered == some
  [belowZero "n - 1" (cat 205 210) (calledFrom "main" (cat 810 815))]

-- Two functions on one path fail, each requested by its own caller.
#guard entryReports mixed == some
  [belowZero "n - 2" (cat 305 310) (calledFrom "main" (cat 800 805)),
   belowZero "k - 1" (cat 205 210) (calledFrom "f" (cat 305 310))]

-- g::<0> is called by f and twice by main. The first caller in
-- breadth-first order is main, and its first call of g is reported.
private def shared : Program :=
  constructed [unitGeneric "h" [intParam "z"] 100,
    unitGeneric "g" [intParam "n"] 200 [callStmt "h" [cOp (.name "n") "-" (.num 1)] 205],
    unitGeneric "f" [] 300 [callStmt "g" [cTerm (.num 0)] 305],
    mainWith [callStmt "f" [] 800, callStmt "g" [cTerm (.num 0)] 820,
      callStmt "g" [cTerm (.num 0)] 840]]

#guard entryReports shared == some
  [belowZero "n - 1" (cat 205 210) (calledFrom "main" (cat 820 825))]

-- A nominal requested below the root names its request, then the call
-- of the function that requested it.
private def relayed : Program :=
  constructed [.decl { kind := .struct, name := "Left", site := cat 4 8 },
    .decl { kind := .struct, name := "Inner", site := cat 16 27,
            header := { generics := [{ name := "job", kind := "fn", fnSig := some unitSig }] } },
    .decl holder, unitGeneric "act" [{ name := "T" }] 200,
    unitGeneric "take" [{ name := "U" }] 300,
    unitGeneric "f" [] 400
      [callStmt "take" [tyN "Holder" [[.fnArg (here "act") 1] ++ tyN "Left", cTerm (.num 0)]] 405],
    mainWith [callStmt "f" [] 800]]

#guard entryReports relayed == some
  [holderFault (calledFrom "f" (cat 405 410) ++ calledFrom "main" (cat 800 805))]

-- Entries whose functions and nominals all pass.
#guard entryReports withHolder == some []
#guard entryReports siblings == some []

-- The headers of constructions are the one premise left.
example : ConstructionHeaders → EntryChecksExact := entryChecksExact_of
example : EntryReportsExact := entryReportsExact

#print axioms Kernel.entryReportsExact
#print axioms Kernel.entryChecksExact_of

end Kernel.Modules.Fixtures.EntryChecks
