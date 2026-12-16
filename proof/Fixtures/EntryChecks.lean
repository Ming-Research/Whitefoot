import Fixtures.Chapter6Testing
import Whitefoot

/-! Independent CONST-1 checks and the full instances behind closure rows. -/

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

-- CONST-1 condition 4. f supplies a failing argument to g. In g the
-- separate argument k is zero at the call to h.
private def mixedWith (arg : TyW) : Program :=
  constructed [constNamed "neg" "i64" [.num (-1) "i64"] 10,
    unitGeneric "h" [intParam "z"] 100,
    unitGeneric "g" [intParam "m", intParam "k"] 200
      [callStmt "h" [arg] 205],
    unitGeneric "f" [intParam "n"] 300
      [callStmt "g" [cOp (.name "neg") "+" (.name "n"), cTerm (.num 0)] 305],
    mainWith [callStmt "f" [cTerm (.num 1)] 800]]

private def mixed := mixedWith (cOp (.name "k") "-" (.num 1))

private def bad : CArg := .op "+" (.named "neg") (.lit 1)
private def g : DeclRef := .decl bundleModule "g"
private def gKey : Inst := ⟨g, [bad.toTyRef 0, [.const 0]], []⟩
private def gActual : Kernel.L3.Instance := ⟨g, [.constant bad, .constant (.lit 0)]⟩

#guard cleanModules mixed
#guard bad.closed && !bad.isValue
#guard reached mixed (.decl bundleModule "main") gKey
#guard agrees mixed (root (.decl bundleModule "main")) ⟨.decl bundleModule "main", [], []⟩
#guard match definitionOf mixed g with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture mixed m f d
    let inv := Inventory.ofProgram fixtureParams l3Fixture mixed
    instanceArgs inv 0 gKey.tys == some ([], [bad, .lit 0]) &&
      questionsAt sc inv gActual == [condRej "CONST-1" 4 (cat 205 210) ["k - 1", "-1", "u64"]]
  | none => false
#guard agrees mixed gActual gKey

private def originalFault (typed : Program) : Bool :=
  chapter6InstanceCheck fixtureParams l3Fixture typed ⟨.decl bundleModule "f", [[.const 1]], []⟩ ==
    [condRej "CONST-1" 4 (cat 305 310) ["neg + n", "-1", "u64"]]

#guard originalFault (mixed.typed fixtureParams l3Fixture)

-- Each operand must fit in u64 even when the product is zero.
private def productAtZero (n : Nat) (expected : List Rejection) : Bool :=
  let p := mixedWith (cOp (.name "k") "*" (.num n))
  let typed := p.typed fixtureParams l3Fixture
  cleanModules p && reached p (.decl bundleModule "main") gKey && originalFault typed &&
    agrees p gActual gKey && chapter6InstanceCheck fixtureParams l3Fixture typed gKey == expected

#guard productAtZero 18446744073709551615 []
#guard productAtZero 18446744073709551616
  [condRej "CONST-1" 4 (cat 205 210) ["k * 18446744073709551616", "18446744073709551616", "u64"]]

#guard (CArg.op "*" (.param 1) (.lit (2 ^ 64 - 1))).subst [bad, .lit 0] == .lit 0
#guard (CArg.op "*" (.param 1) (.lit (2 ^ 64))).subst [bad, .lit 0] == .op "*" (.lit 0) (.lit (2 ^ 64))
#guard (CArg.op "*" (.lit (2 ^ 64)) (.param 1)).subst [bad, .lit 0] == .op "*" (.lit (2 ^ 64)) (.lit 0)

-- MOD-4. Only f's file names low as neg. In g's file either the name
-- is absent or it means a different constant. Neither may supply m.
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
  cleanModules p && caller p &&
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

-- Two invocations at one site with different callbacks. The callbacks
-- have identical signatures and neither is invoked by g.
private def atOneSite (extra : List ItemView) (body : List StmtW) : Program :=
  constructed (extra ++ [unitGeneric "a" [] 100, unitGeneric "b" [] 150,
    unitGeneric "g" [{ name := "work", kind := "fn", fnSig := some unitSig }] 200 body,
    mainWith [callStmt "g" [[.fnArg (here "a") 0]] 800,
              callStmt "g" [[.fnArg (here "b") 0]] 800]])

private def sameSite := atOneSite [] []

private def callbackKey (name : String) : Inst :=
  ⟨g, [], [⟨.decl bundleModule name, []⟩]⟩

private def callback (name : String) : Kernel.L3.Instance :=
  ⟨g, [.function (.decl bundleModule name) []]⟩

private def sameObservations (src : Program) : Bool :=
  let p := src.typed fixtureParams l3Fixture
  let entry : Inst := ⟨.decl bundleModule "main", [], []⟩
  let calls := (callsOf fixtureParams p entry).filterMap fun
    | .inst key site => if site == cat 800 805 then some key else none
    | .op .. => none
  calls == [callbackKey "a", callbackKey "b"] &&
    calls.all (fun key => reached src entry.fn key && (callsOf fixtureParams p key).isEmpty) &&
    typesOf p (callbackKey "a") == typesOf p (callbackKey "b")

#guard cleanModules sameSite
#guard sameObservations sameSite

-- The body constructs Holder<fn work>. The two calls still have the
-- same site and their callees have the same outgoing calls and types.
private def withHolder : Program :=
  let d : DeclView := {
    kind := .struct, name := "Holder", generic := true, site := cat 40 50,
    header := { generics := [{ name := "action", kind := "fn", fnSig := some unitSig }] } }
  let c := { callW (here "Holder") (cat 205 215) with bare := [[.fnArg (here "work") 0]] }
  atOneSite [.decl d] [letCall "h" c (cat 202 216)]

#guard cleanModules withHolder
#guard sameObservations withHolder
#guard
  let r := withHolder.view constructedFile
  r.decls.all fun d => SourceRecord.shape d && SourceRecord.paths constructedFile r d

private def holder := DeclId.program bundleModule "Holder"

#guard match definitionOf withHolder g with
  | some (m, f, d) =>
    let sc := NameScope.of fixtureParams l3Fixture withHolder m f d
    let cx := TCtx.of sc (Inventory.ofProgram fixtureParams l3Fixture withHolder)
    match d.writtenCalls with
    | [(i, c)] =>
      match (Id.run ((Kernel.resolveCallee cx (some i) c).run {})).1 with
      | some (.construct id none) =>
        id == holder && c.site == cat 205 215 && c.bare == [[.fnArg (here "work") 0]] &&
          fnBinders sc == ["work"] &&
          ["a", "b"].all fun n => fullArgument sc [] (.nominal id (callback n).args)
      | _ => false
    | _ => false
  | _ => false

-- Substitution in the single construction distinguishes the full
-- requests, even though the inspection key cannot distinguish them.
private def holderAt (name : String) :=
  substitute (callback name).args (.nominal holder [.fnParam 0])

example : (holderAt "a").map Argument.erase = (holderAt "b").map Argument.erase := rfl

example : holderAt "a" ≠ holderAt "b" := by
  intro h
  let target : Option Argument → String
    | some (.nominal _ [.function (.decl _ n) []]) => n
    | _ => ""
  exact (by decide : "a" ≠ "b") (congrArg target h)

private def exchange (key : Inst) : Inst :=
  if key = callbackKey "a" then callbackKey "b"
  else if key = callbackKey "b" then callbackKey "a" else key

private def exchanged (enc : Encoding) : Encoding := ⟨fun i => exchange (enc.pack i)⟩

-- Swapping these keys preserves every law of the encoder.
private theorem exchanged_faithful (enc : Encoding) (faithful : EncodingFaithful enc) :
    EncodingFaithful (exchanged enc) := by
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
  obtain ⟨roots, names, keys, unique, expand, read⟩ := faithful
  unfold exchanged
  refine ⟨?_, fun i => (keep (enc.pack i)).1.trans (names i), ?_, unique, expand, ?_⟩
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
    dsimp only
    rw [(keep (enc.pack i)).2]
    exact read inv i decl closed applied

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

-- A single view suffices to verify the executable paths, even when
-- another view would assign different witnesses to the same rows.
example (rows : RowReader) (e : EntryCase) (vs : ClosureRows) (enc : Encoding)
    (faithful : EncodingFaithful enc) (view : ViewOf enc e.pr e.l3 e.p)
    (paths : ∀ (k : Nat) key parent, vs[k]? = some (key, parent) →
      ∃ i, recovered rows e vs k = some i ∧ e.reaches i ∧ key = enc.pack i ∧
        (parent = none → i = root e.r) ∧
        ∀ j, parent = some j → ∃ caller s, recovered rows e vs j = some caller ∧
          Requests e.pr e.l3 e.p caller i s) :
    Recovers rows e vs := ⟨enc, faithful, view, paths⟩

namespace Provenance

private def mainFn : DeclRef := .decl bundleModule "main"
private def typed := withHolder.typed fixtureParams l3Fixture
private def rows := closure fixtureParams probeFuel typed mainFn

-- The verdict is empty for every content-based selector. Supply one
-- by choosing from the predicate of recorded rejections.
private theorem selector : ∃ sel, SelectsByContent sel := by
  classical
  let pick (P : Rejection → Prop) := if h : ∃ r, P r then some h.choose else none
  refine ⟨fun l => pick (fun r => ∃ s, (s, r) ∈ l), ?_, ?_, ?_⟩
  · intro l l' perm
    exact congrArg pick (funext fun r => propext (exists_congr fun s => perm.mem_iff))
  · intro l r h
    dsimp only [pick] at h
    split at h
    · rename_i witness
      cases h
      exact witness.choose_spec
    · cases h
  · intro l
    dsimp only [pick]
    split
    · rename_i witness
      obtain ⟨r, s, mem⟩ := witness
      cases l with
      | nil => cases mem
      | cons => simp
    · rename_i empty
      cases l with
      | nil => simp
      | cons p l => exact (empty ⟨p.2, p.1, List.mem_cons_self⟩).elim

private theorem passes {p : Program} {u : BoundUnit} (source : SourceFormat p)
    (bound : boundUnit (p.typed fixtureParams l3Fixture) = .ok u)
    (clean : u.modules.all (fun m => (tagged (chapter5Judgments fixtureParams ++
      chapter6Judgments fixtureParams l3Fixture) (p.typed fixtureParams l3Fixture) m).isEmpty) = true) :
    ∃ sel u, ModulesPass fixtureParams l3Fixture sel p u := by
  obtain ⟨sel, selects⟩ := selector
  refine ⟨sel, u, ⟨selects, bound, ?_⟩, source⟩
  have empty := fun m hm => List.isEmpty_iff.mp (List.all_eq_true.mp clean m hm)
  have none := (selects.2.2 []).mpr rfl
  simp only [unitVerdicts]
  rw [List.flatMap_eq_nil_iff.mpr empty, List.filter_nil, List.nil_append, none]
  apply List.findSome?_eq_none_iff.mpr
  intro m hm
  rw [empty m hm, List.filter_nil]
  exact none

private theorem source : SourceFormat withHolder := by
  have format (f : FileId) (r : RecordView) (unfilled : r.untyped = r)
      (good : r.decls.all (fun x => SourceRecord.paths f r x && SourceRecord.shape x) = true) :
      SourceRecord.RecordFormat f r :=
    ⟨unfilled, fun d hd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp good d hd)⟩
  apply SourceRecord.program_format
  intro f r mem
  change (f, r) ∈ [(constructedFile, withHolder.view constructedFile),
    (processFile, processInterface)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact format _ _ rfl (by decide +kernel)

private theorem premises (clean : cleanModules withHolder = true) :
    (∃ sel u, ModulesPass fixtureParams l3Fixture sel withHolder u) ∧
    Entry fixtureParams l3Fixture withHolder mainFn ∧
    closureEnds fixtureParams probeFuel typed mainFn = true := by
  have names : namedEntries (withHolder.typed fixtureParams l3Fixture) = [someEntry] := rfl
  simp only [cleanModules, names] at clean
  cases hb : boundUnit (withHolder.typed fixtureParams l3Fixture) with
  | reject _ | input _ => simp only [hb, Bool.false_eq_true] at clean
  | ok u =>
    simp only [hb, Bool.and_eq_true] at clean
    obtain ⟨⟨⟨⟨verdict, mod15s⟩, _⟩, _⟩, ended⟩ := clean
    refine ⟨passes source hb verdict, ⟨someEntry, ⟨List.mem_cons_self, rfl, ?_⟩, rfl, ?_⟩, ended⟩
    · exact ⟨constructedFile, mainView [callStmt "g" [[.fnArg (here "a") 0]] 800,
        callStmt "g" [[.fnArg (here "b") 0]] 800, exitWith "0" (cat 900 930)] (cat 780 790), rfl, rfl⟩
    · exact fun m hm => List.isEmpty_iff.mp (List.all_eq_true.mp mod15s m hm)

-- Compare the complete observations on each reachable key, including
-- the site of every call, the exit function and every type.
private def edges (i : Inst) : List (Inst × Site) :=
  (callsOf fixtureParams typed i).filterMap fun
    | .inst j s => some (j, s)
    | .op .. => none

private theorem edge {i j : Inst} {s : Site} :
    (j, s) ∈ edges i ↔ CallStep.inst j s ∈ callsOf fixtureParams typed i := by
  rw [edges, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, eq⟩
    cases c with
    | inst k t => cases eq; exact hc
    | op .. => cases eq
  · exact fun h => ⟨_, h, rfl⟩

private def observations : Bool := (rows.map Prod.fst).all fun i =>
  let a := edges i
  let b := edges (exchange i)
  (a.all fun x => decide ((exchange x.1, x.2) ∈ b)) &&
  (b.all fun y => a.any fun x => decide (y = (exchange x.1, x.2))) &&
  decide (typesOf typed (exchange i) = typesOf typed i)

#guard observations

private theorem swapped (ended : closureEnds fixtureParams probeFuel typed mainFn = true)
    (checked : observations = true) (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc fixtureParams l3Fixture withHolder) :
    ViewOf (exchanged enc) fixtureParams l3Fixture withHolder := by
  intro r entry i reach
  have rootEq : r = mainFn := by
    obtain ⟨e, ⟨mem, _⟩, eq, _⟩ := entry
    change e ∈ [someEntry] at mem
    rw [List.mem_singleton.mp mem] at eq
    exact eq
  subst r
  have walked := (closureWalkExact _ _ _ _ entry ⟨enc, faithful, view⟩).2.2 probeFuel ended
  have mem : enc.pack i ∈ rows.map Prod.fst :=
    (walked.keys enc faithful view _).mpr ⟨i, reach, rfl⟩
  unfold observations at checked
  have ok := List.all_eq_true.mp checked _ mem
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨forward, backward⟩, types⟩ := ok
  obtain ⟨closed, args, inferred, requested, roots, applied, calls, refs⟩ := view _ entry _ reach
  refine ⟨closed, args, inferred, requested, roots, applied, ?_, ?_⟩
  · intro j s
    constructor
    · intro h
      obtain ⟨⟨k, t⟩, hk, eq⟩ := List.any_eq_true.mp
        (List.all_eq_true.mp backward (j, s) (edge.mpr h))
      have pair : (j, s) = (exchange k, t) := of_decide_eq_true eq
      cases pair
      obtain ⟨dst, req, rfl⟩ := (calls k _).mp (edge.mp hk)
      exact ⟨dst, req, rfl⟩
    · rintro ⟨dst, req, rfl⟩
      have old := edge.mpr ((calls _ _).mpr ⟨dst, req, rfl⟩)
      exact edge.mp (of_decide_eq_true (List.all_eq_true.mp forward _ old))
  · intro ref
    change ref ∈ typesOf typed (exchange (enc.pack i)) ↔ _
    rw [of_decide_eq_true types]
    exact refs ref

-- The original view is the one supplied to the entry composition.
example (views : ViewSources) (clean : cleanModules withHolder = true)
    (checked : observations = true) :
    ∃ enc, EncodingFaithful enc ∧ ViewOf enc fixtureParams l3Fixture withHolder ∧
      EncodingFaithful (exchanged enc) ∧ ViewOf (exchanged enc) fixtureParams l3Fixture withHolder := by
  obtain ⟨⟨sel, u, passed⟩, _, ended⟩ := premises clean
  obtain ⟨enc, faithful, give⟩ := views
  have view := give _ _ _ _ _ passed
  exact ⟨enc, faithful, view, exchanged_faithful enc faithful, swapped ended checked enc faithful view⟩

private def statusFn : DeclRef := .decl ⟨Reader.stdDir, ["process"]⟩ "exit_status"

private def expected : ClosureRows :=
  [(⟨mainFn, [], []⟩, none), (callbackKey "a", some 0), (callbackKey "b", some 0),
    (⟨statusFn, [], []⟩, some 0)]

#guard decide (rows = expected)

-- Every source of a demand in this program must identify its caller.
-- In particular an argument or field below an unrelated function would
-- invalidate this step.
private def Origins : Prop :=
  ∀ i, Reachable fixtureParams l3Fixture withHolder mainFn i →
    (i.fn = g → ∃ d, DirectRequest fixtureParams l3Fixture withHolder i d) ∧
    ∀ d, Requested fixtureParams l3Fixture withHolder i d →
      i.fn = g ∧ d.term = .nominal holder i.args ∧
      (i = callback "a" ∨ i = callback "b")

private theorem noCommon (origins : Origins) (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc fixtureParams l3Fixture withHolder)
    (other : ViewOf (exchanged enc) fixtureParams l3Fixture withHolder)
    (k : Nat) (d : NominalDemand) :
    ¬ RequestAt fixtureParams l3Fixture withHolder mainFn expected k d := by
  intro src
  obtain ⟨i, row, hi, di⟩ := src enc faithful view
  obtain ⟨j, row', hj, dj⟩ := src _ (exchanged_faithful enc faithful) other
  obtain ⟨fi, ti, _⟩ := (origins i hi).2 d di
  obtain ⟨fj, tj, _⟩ := (origins j hj).2 d dj
  have same : i = j := by
    have args := (Argument.nominal.inj (ti.symm.trans tj)).2
    have fn := fi.trans fj.symm
    exact (congrArg (fun r => Kernel.L3.Instance.mk r i.args) fn).trans
      (congrArg (Kernel.L3.Instance.mk j.fn) args)
  subst j
  have fixed : enc.pack i = exchange (enc.pack i) := Option.some.inj (row.symm.trans row')
  have mem : enc.pack i ∈ expected.map Prod.fst := by
    rw [← List.getElem?_map] at row
    exact List.mem_of_getElem? row
  have changed : ∀ key ∈ expected.map Prod.fst, key.fn = g → key ≠ exchange key := by decide
  exact changed _ mem ((faithful.2.1 i).trans fi) fixed

private def fixtureCase (pass : ∃ sel u, ModulesPass fixtureParams l3Fixture sel withHolder u)
    (entry : Entry fixtureParams l3Fixture withHolder mainFn)
    (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc fixtureParams l3Fixture withHolder) : EntryCase :=
  ⟨fixtureParams, l3Fixture, withHolder, mainFn, pass, entry, enc, faithful, view⟩

-- This obstruction applies to every list of inspections, with any row
-- reader satisfying recovery. It does not assume a choice of representative.
private theorem incompatible (origins : Origins)
    (pass : ∃ sel u, ModulesPass fixtureParams l3Fixture sel withHolder u)
    (entry : Entry fixtureParams l3Fixture withHolder mainFn)
    (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc fixtureParams l3Fixture withHolder)
    (other : ViewOf (exchanged enc) fixtureParams l3Fixture withHolder)
    (reader : RowReader) (ds : Visits) :
    let e := fixtureCase pass entry enc faithful view
    Recovers reader e expected → VisitClosure reader e expected ds → ¬ VisitSources e expected ds := by
  intro e recovers coverage sources
  obtain ⟨pack, ok, _, paths⟩ := recovers
  obtain ⟨i, read, reach, key, _⟩ := paths 1 (callbackKey "a") (some 0) rfl
  have name : i.fn = g := (ok.2.1 i).symm.trans (congrArg Inst.fn key.symm)
  obtain ⟨d, direct⟩ := (origins i reach).1 name
  have needed := coverage.seeds 1 (callbackKey "a", some 0) rfl i read d direct
  obtain ⟨_, mem, _⟩ := List.mem_map.mp needed
  obtain ⟨⟨k, visit⟩, hv, _⟩ := List.mem_map.mp mem
  exact noCommon origins enc faithful view other k visit (sources k visit hv)

private theorem finite (origins : Origins) :
    FiniteSet (Needed fixtureParams l3Fixture withHolder mainFn) := by
  apply GeneratedProof.finite_of_cover
    [.nominal holder (callback "a").args, .nominal holder (callback "b").args]
  rintro _ ⟨i, d, reach, req, rfl⟩
  obtain ⟨_, term, id⟩ := (origins i reach).2 d req
  rcases id with rfl | rfl <;> simp [term]

end Provenance

end Kernel.Modules.Fixtures.EntryChecks
