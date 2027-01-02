import Whitefoot.CoverCheck
import Whitefoot.Safety
import Whitefoot.SuppliedConditions
import Whitefoot.SafetyProof.HostWriteReading
import Whitefoot.SafetyMachine
import Whitefoot.StateReadingProof
import Whitefoot.SecondCaseBodies
import Whitefoot.FirstCaseSafety
import Whitefoot.FirstCaseProof.FactsClosure
import Whitefoot.FirstCaseProof.Segments
import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.FirstCaseDivisionStuck

/-!
# Controls of the safety statement

The three theorems of `Safety.lean` and what they ask are read at points where
the answer is known.

- `firstCase_meets`: for the first concurrent case, whose safety and facts
  the kernel proves, the conclusions of the three theorems hold under every
  environment, exhaustion included.
- `zeroDivision_refused`: a division by a binding that holds 0 is refused, by
  OP-17's judgment of the division alone.
- `misreading_not_neverStuck`: a reader that reads the division as a row
  whose Domain is always accepts that program, and makes `NeverStuck` false.
- `lending_trusted`: the trusted base holds of a program whose entry writes
  through a reference parameter, under chapter 7's history, so the theorems
  speak of such an entry.
- `frozen_not_trusted` and `constant_refused`: a reference to a frozen object
  or a constant that the entry writes meets every condition of the trusted
  base on the entry but the one on what it writes.
- `shared_startFormed`: a start whose shared object's state meets its type's
  invariant is typed, and one whose state breaks it is refused for that alone.
- `rightTypes_match`, `rightBindings_match`: the premises on the map from the
  setting's types to chapter 7's hold of a right map. A map that gives a type
  with an invariant and one without it one type is refused
  (`mergedTypes_refused`), as is one that gives the state of a handle's object
  no type (`missingType_refused`) or a parameter a type its body does not
  (`missingBinding_refused`, `otherBinding_refused`).
- `bodyLocal_not_accepted`: a program that writes through a reference to a
  binding whose scope has ended has a step its states do not follow, and no
  judgment accepts it.
- `wrongOutcome_not_hostMeets`: a host that answers a call with a value of
  another type than its declaration's fails the trusted base's condition.
- `filling_hostMeets` and `wrongLast_not_hostMeets`: a host that writes through
  an argument that selects a range meets the condition with no element, a
  shorter answer, a full one and one too long, and fails it with a value of
  another type at the last element.
-/

namespace Kernel.SafetyControls

open ReadyArrivalsProof

/-! ## A reader with the first case's parameters -/

/-- Chapter 9 reads no type here, since no function is given to it. -/
local instance : TypeSys String where
  rangeReferent _ := false
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

local instance : ContractReads Unit := ⟨fun _ => []⟩

/-- The lines of a program that divides by a binding that holds 0. -/
def zeroDivisionLines : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let zero = 0_u64;",
  "  let ratio = 2_u64 / zero;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- Its bytes, as a literal. -/
def zeroDivisionBytes : Bytes := nats% linesBytes zeroDivisionLines

/-- The items of its derivation tree, as a literal. -/
def zeroDivisionItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes zeroDivisionLines))

/-- Its derivation tree. -/
def zeroDivisionTree : Tree := .node "program" (CTree.toTreeList zeroDivisionItems)

/-- Its code: the construct table's rows over its source. -/
def zeroDivisionCode : SourceCodeK := { source := readSource zeroDivisionTree, params := firstCaseParams }

/-- What the kernel checks of its bytes as a literal record: one chunk, whose
one line that begins with `fn` is its first. -/
theorem zeroDivisionFacts : LitFacts zeroDivisionBytes zeroDivisionItems fnWords [0, zeroDivisionBytes.length]
    [(0, 1)] (fun _ => [0, 1]) where
  nonempty := rfl
  wordsOwn := fnWords_own
  linesKnown := by decide +kernel
  tokensGood := by decide +kernel
  itemsDerive := by decide +kernel
  rangesForm := by decide +kernel
  cutsHold := by decide +kernel

/-- Its bytes derive its tree [GRAM-1, GRAM-2]. -/
theorem zeroDivisionParses : ∃ toks, judgeRecord .source zeroDivisionBytes = .derived zeroDivisionTree toks :=
  ⟨_, literal_derives recognitionExact grammarUnambiguous zeroDivisionFacts⟩

/-- The program both readers are asked about: its record is the zero
division's source. -/
def program : SourceProgram where
  stdRoot := ["std"]
  main := .graph []
  records := [(([], "main.wf"), .source, zeroDivisionBytes)]

/-- The reader that reads every program as the code `c`, over the first
case's parameters and part L8's symbolic code of it, in the setting `σ`. It
gives chapters 5, 7 and 9 no function, so their judgments accept whatever the
code does. What the states refuse of the code's operations is judged under
`sp`. -/
def readerOver (σ : StateSetting) (sp : SourceStateParams σ)
    (derives : State σ → Obligation → Bool) (history : Array Event → σ.History) (c : SourceCodeK) : Reader where
  source _ := c.source
  params _ := c.params
  sites _ := []
  modules _ := { host := {}, stdRoot := ["std"], graphs := [([], {})], records := [], main := .graph [] }
  moduleParams := { ownStorageOnHeap := fun _ => false, partStep := fun _ => [] }
  fuel _ := 1
  select := fun _ => none
  judgments := []
  Request := Unit
  instances := { schedule := fun _ _ _ => (#[], true), inspect := fun _ _ _ _ _ => [] }
  suppliedDecl _ := false
  typing _ := firstCaseTyping
  OverlapPlace := SitePlace
  judges _ := SiteCode.judges ⟨c, []⟩
  views _ _ := .run []
  certified _ := []
  setting _ := σ
  stateParams _ := sp
  derives _ := derives
  history _ := history
  bindings _ := []
  BodyTy := String
  bodyTyEq := inferInstance
  cells _ := secondCaseCells
  bodies _ := []
  ownType _ _ := none
  answers _ _ _ _ := false
  bodyTypes _ := inferInstance
  Clause := Unit
  clauseReads := inferInstance
  functions _ := []
  nodeStates _ _ _ := { tc := secondCaseCells, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  layout _ := { site := fun _ => none, entry := fun _ => none }
  declaration _ _ := none
  hostArguments _ _ _ _ := []
  inputTy _ _ := none

/-- That reader in the first case's setting. -/
def reader (c : SourceCodeK)
    (sp : SourceStateParams firstCaseStateSetting := stateParamsOf c.params c.source) : Reader :=
  readerOver firstCaseStateSetting sp firstCaseDerives ValidityDigest.ofTrace c

/-! ## A code with no site and its source's code -/

section Bridge

variable {c : SourceCodeK} {env : Env}

theorem stepAt_nil (m : Machine SourcePt) (src : StepSource) :
    stepAt (⟨c, []⟩ : SiteCode) env m src = stepAt c env m src := by
  cases src with
  | strand s => exact SiteCode.stepBy_nil (c := ⟨c, []⟩) rfl env m s
  | host s => rfl
  | terminate => rfl

theorem stepStrand_nil (m : Machine SourcePt) (s : StrandId) :
    stepStrand (⟨c, []⟩ : SiteCode) env m s = stepStrand c env m s :=
  stepStrand_of_rows (fun _ act => SiteCode.rowAt_base (c := ⟨c, []⟩) rfl _ act) rfl env m s

theorem reaches_nil {m n : Machine SourcePt} (h : Reaches (⟨c, []⟩ : SiteCode) env m n) : Reaches c env m n := by
  induction h with
  | refl m => exact .refl m
  | step m m' n src hs _ ih => exact .step m m' n src ((stepAt_nil m src).symm.trans hs) ih

theorem reaches_of_base {m n : Machine SourcePt} (h : Reaches c env m n) : Reaches (⟨c, []⟩ : SiteCode) env m n := by
  induction h with
  | refl m => exact .refl m
  | step m m' n src hs _ ih => exact .step m m' n src ((stepAt_nil m src).trans hs) ih

/-- An execution under an environment is one with every order open. -/
theorem execution_unordered : ∀ ms : List (Machine SourcePt),
    Execution (⟨c, []⟩ : SiteCode) env ms → Execution c env.unordered ms
  | [], h => h
  | [_], h => h
  | m' :: m :: rest, ⟨⟨src, hs⟩, h⟩ =>
    ⟨⟨src, openOrdersAllowEveryStep _ _ c env m m' src ((stepAt_nil m src).symm.trans hs)⟩,
      execution_unordered (m :: rest) h⟩

end Bridge

/-! ## The first case meets the conclusions -/

/-- The conclusions of the three theorems hold of the first case, from an
entry that takes nothing. -/
theorem firstCase_meets (env : Env) :
    (reader firstCaseCode).NeverStuckAt program env {} ∧ (reader firstCaseCode).FactsHoldAt program env {} ∧
      (reader firstCaseCode).RaceFreeAt program env {} := by
  have safe := safeRunsUnderEnv SourceCodeK SourcePt firstCaseCode env (firstCaseSafe env)
  refine ⟨?_, ?_, ?_⟩
  · intro m reach s why stuck
    exact (safe m (reaches_nil reach)).1 s why ((stepStrand_nil m s).symm.trans stuck)
  · intro ms ex _ x hx _
    have plain : Machine.asStatements ((reader firstCaseCode).code program) = id := rfl
    rw [plain, List.map_id] at hx
    exact firstCaseArrivalsCovered env ms (execution_unordered ms ((executionFrom_start ms).mp ex)) x hx
  · intro m reach
    exact (safe m (reaches_nil reach)).2

/-! ## The trusted base -/

/-- Whether an entry whose signature has no requirement and no type invariant
receives `args` and meets its conditions at the arrival `a`, decided: the
conjuncts of `Receives` and `EntryMeets`. -/
def meetsChecked {σ : StateSetting} (sig : EntrySig σ) (args : List (String × Held)) (a : ArrivalAt σ) : Bool :=
  decide ((args.take sig.params.length).map (·.1) = sig.params.map (·.1)) &&
  decide (args.drop sig.params.length =
    (sig.params.zip args).filterMap fun x => if x.1.2.2 then some (entryName x.1.1, x.2.2) else none) &&
  sig.params.all (fun (x, ty, isRef) =>
    (a.place x).any fun p => (a.store.get? p).any fun h =>
      typedHeld σ h ty &&
      (isRef || match h with
        | .owned _ => true
        | _ => false) &&
      (!isRef || σ.refValid a.history p.root &&
        (a.place (referentName x)).any fun q => (σ.referent ty).any fun rty =>
          captureTyped σ rty (sig.ranges.lookup x) a.entry q h)) &&
  comparedApart σ sig a.entry (entryFrame σ sig a).roots &&
  sig.contract.requires.isEmpty && (invariantPositions σ.toRelSetting sig.ctx).isEmpty

/-- Whether the entry's row writes no constant and no frozen object at the
arrival `a`: `WritesNoFrozen`, decided. -/
def writesChecked {σ : StateSetting} (sig : EntrySig σ) (a : ArrivalAt σ) : Bool :=
  (comparisonParts σ sig a.entry (entryFrame σ sig a).roots).all fun parts =>
    parts.all fun p => !p.writes || match p.place.root with
      | .constant _ | .frozen _ => false
      | _ => true

theorem meets_of_checked {σ : StateSetting} {sig : EntrySig σ} {args : List (String × Held)} {a : ArrivalAt σ}
    (checked : meetsChecked sig args a = true) : Receives sig.params args ∧ EntryMeets σ sig a := by
  unfold meetsChecked at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨names, copies⟩, params⟩, apart⟩, requires⟩, invariants⟩ := checked
  refine ⟨⟨of_decide_eq_true names, of_decide_eq_true copies⟩, ⟨?_, apart, ?_, ?_⟩⟩
  · intro x ty isRef mem
    obtain ⟨p, place, held⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp params _ mem)
    obtain ⟨h, get, held⟩ := (Option.any_eq_true _ _).mp held
    simp only [Bool.and_eq_true] at held
    obtain ⟨⟨typed, owned⟩, ref⟩ := held
    refine ⟨p, h, place, get, typed, ?_, ?_⟩
    · intro value
      subst value
      cases h with
      | owned w => exact ⟨w, rfl⟩
      | ref => cases owned
      | range => cases owned
    · intro isTrue
      subst isTrue
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at ref
      obtain ⟨valid, ref⟩ := ref
      obtain ⟨q, at_, ref⟩ := (Option.any_eq_true _ _).mp ref
      obtain ⟨rty, referent, capture⟩ := (Option.any_eq_true _ _).mp ref
      exact ⟨valid, q, rty, at_, referent, capture⟩
  · intro s mem
    rw [List.isEmpty_iff.mp requires] at mem
    cases mem
  · intro x c mem
    rw [List.isEmpty_iff.mp invariants] at mem
    cases mem

theorem writesChecked_iff {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} :
    writesChecked sig a = true ↔ WritesNoFrozen σ sig a := by
  unfold writesChecked
  constructor
  · intro writes parts eq p mem written
    rw [eq] at writes
    have here := List.all_eq_true.mp writes p mem
    simp only [written, Bool.not_true, Bool.false_or] at here
    constructor
    · intro x root
      rw [root] at here
      cases here
    · intro o root
      rw [root] at here
      cases here
  · intro free
    cases eq : comparisonParts σ sig a.entry (entryFrame σ sig a).roots with
    | none => rfl
    | some parts =>
      simp only [Option.all_some]
      refine List.all_eq_true.mpr fun p mem => ?_
      cases written : p.writes with
      | false => rfl
      | true =>
        obtain ⟨noConstant, noFrozen⟩ := free parts eq p mem written
        cases root : p.place.root with
        | constant x => exact absurd root (noConstant x)
        | frozen o => exact absurd root (noFrozen o)
        | _ => rfl

/-- What the trusted base reads of an entry's call at the start. -/
def arrivalOf (R : Reader) (src : SourceProgram) (start : EntryStart) : ArrivalAt (R.setting src) :=
  arrivalRead (R.setting src) (R.history src) referentBinding none [] (R.entryFrame src start) (R.startOf src start)

/-- Whether an entry whose signature has no requirement and no type invariant
meets the trusted base's condition on what it receives, but for the types of
its start. -/
def entryChecked (R : Reader) (src : SourceProgram) (start : EntryStart) : Bool :=
  match R.entrySig src with
  | none => false
  | some sig => meetsChecked sig start.args (arrivalOf R src start) && writesChecked sig (arrivalOf R src start)

theorem entry_of_checked {R : Reader} {src : SourceProgram} {start : EntryStart}
    (checked : entryChecked R src start = true) :
    ∃ sig, R.entrySig src = some sig ∧ Receives sig.params start.args ∧
      EntryMeets (R.setting src) sig (arrivalOf R src start) ∧
      WritesNoFrozen (R.setting src) sig (arrivalOf R src start) := by
  unfold entryChecked at checked
  split at checked
  · cases checked
  · rename_i sig found
    obtain ⟨meets, writes⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨receives, meets⟩ := meets_of_checked meets
    exact ⟨sig, found, receives, meets, writesChecked_iff.mp writes⟩

/-- Whether an entry of the given signature meets every condition on what it
receives but `WritesNoFrozen`, which it fails. -/
def refusedForWrites {σ : StateSetting} (sig : Option (EntrySig σ)) (args : List (String × Held)) (a : ArrivalAt σ) :
    Bool :=
  sig.any fun sig => meetsChecked sig args a && !writesChecked sig a

theorem writes_refused {σ : StateSetting} {sig : Option (EntrySig σ)} {args : List (String × Held)} {a : ArrivalAt σ}
    (h : refusedForWrites sig args a = true) :
    ∃ s, sig = some s ∧ Receives s.params args ∧ EntryMeets σ s a ∧ ¬ WritesNoFrozen σ s a := by
  obtain ⟨s, found, here⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨meets, writes⟩ := Bool.and_eq_true_iff.mp here
  obtain ⟨receives, meets⟩ := meets_of_checked meets
  refine ⟨s, found, receives, meets, fun free => ?_⟩
  rw [writesChecked_iff.mpr free] at writes
  cases writes

/-- A reference parameter that is passed a value does not meet the entry's
condition. -/
theorem value_refused {σ : StateSetting} {sig : EntrySig σ} {a : ArrivalAt σ} {x : String} {ty : σ.Ty} {v : Owned}
    (mem : (x, ty, true) ∈ sig.params) (held : ((a.place x).bind fun p => a.store.get? p) = some (.owned v)) :
    ¬ EntryMeets σ sig a := by
  intro meets
  obtain ⟨p, h, place, get, _, _, ref⟩ := meets.1 x ty true mem
  obtain ⟨_, q, rty, _, _, capture⟩ := ref rfl
  rw [place] at held
  have held : a.store.get? p = some (.owned v) := held
  rw [get] at held
  cases held
  simp [captureTyped] at capture

/-- An entry that receives nothing is typed. -/
theorem empty_startFormed : StartFormed secondCaseCells none {} where
  formed := EntryStart.formed_empty
  kept := fun _ h => by cases h
  typed := ⟨fun _ => "u64", fun _ => "u64",
    { objects := fun _ _ h => by simp at h
      caller := fun _ _ h => by cases h
      args := fun _ h => by cases h
      refs := fun _ h => by cases h }, trivial⟩

theorem noFrozenObjects {start : EntryStart} (empty : start.objects = []) :
    HandleOrigin.FrozenContents start := by
  intro i x get
  simp [empty] at get

/-- The default environment is one the trusted base allows a program that
calls no host function and links no definition, from a start that passes the
check and is typed. The reader gives no body, so no parameter of one, and maps
no type of its setting to one of the cells, so no object owes an invariant. -/
theorem trusted {σ : StateSetting} {sp : SourceStateParams σ}
    {derives : State σ → Obligation → Bool} {history : Array Event → σ.History} {c : SourceCodeK}
    {src : SourceProgram} {start : EntryStart}
    (checked : entryChecked (readerOver σ sp derives history c) src start = true)
    (formed : StartFormed secondCaseCells none start)
    (safe : HandleOrigin.FrozenContents start) :
    (readerOver σ sp derives history c).TrustedBase (fun _ => True) src firstCaseEnv start where
  frozen := safe
  entry := ⟨entry_of_checked checked, formed.formed, formed.kept, by
    obtain ⟨callerTy, objectTy, typed, _⟩ := formed.typed
    refine ⟨callerTy, objectTy, typed, fun i x _ _ ty same => ?_⟩
    have same : (none : Option String) = some (objectTy i) := same
    cases same⟩
  host := {
    histories := fun _ _ => True.intro
    outcomes := by
      intro m s st f store evs fn args waits dest writes next sig ty written _ _ declared
      cases declared
    inputs := by
      intro m s st f store evs dest next ty _ _ typed
      cases typed
    status := by
      intro n h ends
      cases ends }
  supplied := by
    refine ⟨fun pt given => absurd rfl given, fun fn f found => ?_⟩
    have none_ : (none : Option (Fn String Unit)) = some f := found
    cases none_
  definitions := by
    intro m₀ m s₀ s st₀ st f₀ f fn sig ty written _ entry
    cases entry
  choice := by
    intro _ _ _ _ _ _ _ _ taken
    cases taken

/-! ## A reader that accepts too much -/

/-- The rejections of a symbolic code's loop headers, decided over its
table. -/
def headersPass {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : Bool :=
  c.table.all fun x =>
    match x.2 with
    | .header e eacts h =>
      match stateAt c derives e with
      | some est => (headerRejection derives h (est.applyAll eacts)
          ((SymCode.nextInputs c x.1).filterMap fun (p, acts) =>
            (stateAt c derives p).map (·.applyAll acts))).isNone
      | none => true
    | _ => true

theorem headersAccepted {σ : StateSetting} {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (h : headersPass c derives = true) : HeadersAccepted σ c derives := by
  intro q e eacts hd est into state
  have into : ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q []) = .header e eacts hd := into
  cases found : c.table.find? (·.1 == q) with
  | none =>
    rw [found] at into
    cases into
  | some x =>
    rw [found] at into
    have kind : x.2 = .header e eacts hd := into
    have point : x.1 = q := by simpa using List.find?_some found
    have pass := List.all_eq_true.mp h x (List.mem_of_find?_eq_some found)
    simp only [kind, state, point, Option.isNone_iff_eq_none] at pass
    exact pass

/-- Whether the modules' check accepts, as a truth value. -/
def isAccept : Modules.Verdict → Bool
  | .accept => true
  | _ => false

theorem eq_accept {v : Modules.Verdict} (h : isAccept v = true) : v = .accept := by
  cases v <;> first | rfl | cases h

theorem zeroDivision_modules : isAccept (Modules.check (reader zeroDivisionCode).moduleParams 1
    (fun _ => none) [] (reader zeroDivisionCode).instances (fun _ => false)
    ((reader zeroDivisionCode).modules program)) = true := by
  decide +kernel

theorem zeroDivision_record : (canonical zeroDivisionTree zeroDivisionBytes &&
    (giveFailures zeroDivisionTree).isEmpty) = true := by
  decide +kernel

/-- What a reader takes from an operation table whose `/` has a Domain of
always, everything else as `stateParamsOf` reads it. -/
def undomained : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf firstCaseParams zeroDivisionCode.source
  { sp with rowReading := fun st r args => if (rowKeyParts r).1 == "/" then some .always else sp.rowReading st r args }

/-- The zero division's symbolic code under that reading. -/
def undomainedSym : SrcCode firstCaseStateSetting :=
  srcCode firstCaseParams undomained zeroDivisionCode.source

/-- A reader that takes the zero division's `/` for a row that owes nothing. -/
def misreader : Reader := reader zeroDivisionCode undomained

/-- Whether a list of refusals is one of OP-17's judgment, of an obligation
refuted. -/
def onlyRefutedOperation : List SiteRejection → Bool
  | [⟨p, .operation (.reject "OP-17" _ _ (.obligation _ .refuted) _)⟩] => p == { fn := "main", pos := [1] }
  | _ => false

/-- The states refuse the zero division, and nothing else of its program. -/
theorem zeroDivision_judged : onlyRefutedOperation (stateRejections
    (stateParamsOf firstCaseParams zeroDivisionCode.source) zeroDivisionCode.source (codeSym zeroDivisionCode)
    firstCaseDerives) = true := by
  decide +kernel

/-- The program that divides by 0 is refused. -/
theorem zeroDivision_refused : ¬ (reader zeroDivisionCode).Accepts program := by
  intro accepts
  have judged := zeroDivision_judged
  have none_ : stateRejections (stateParamsOf firstCaseParams zeroDivisionCode.source) zeroDivisionCode.source
      (codeSym zeroDivisionCode) firstCaseDerives = [] := accepts.states
  rw [none_] at judged
  cases judged

/-- The checks of the zero division's symbolic code pass once its `/` is
read as a row that owes nothing. -/
theorem zeroDivision_states :
    ((incompleteFlow firstCaseParams zeroDivisionCode.source undomainedSym
        (statesOf undomainedSym firstCaseDerives)).isEmpty &&
      (missingCalls firstCaseParams undomained zeroDivisionCode.source undomainedSym).isEmpty &&
      (unformedCalls undomainedSym (statesOf undomainedSym firstCaseDerives)).isEmpty &&
      (unformedSteps undomainedSym firstCaseDerives (statesOf undomainedSym firstCaseDerives)).isEmpty &&
      headersPass undomainedSym firstCaseDerives &&
      (callRejections undomainedSym firstCaseDerives).isEmpty &&
      (stateRejections undomained zeroDivisionCode.source undomainedSym firstCaseDerives).isEmpty &&
      (sourceRejections firstCaseParams zeroDivisionCode.source firstCaseTyping).isEmpty) = true := by
  decide +kernel

theorem zeroDivision_accepted : misreader.Accepts program := by
  have states := zeroDivision_states
  simp only [Bool.and_eq_true, List.isEmpty_iff] at states
  obtain ⟨⟨⟨⟨⟨⟨⟨flow, missing⟩, unformed⟩, steps⟩, headers⟩, requirements⟩, refusals⟩, contexts⟩ := states
  have record := zeroDivision_record
  simp only [Bool.and_eq_true, List.isEmpty_iff] at record
  exact {
    read := rfl
    invariants := rfl
    binds := rfl
    records := by
      intro r mem
      have eq : r = (([], "main.wf"), RecordKind.source, zeroDivisionBytes) := List.mem_singleton.mp mem
      subst eq
      obtain ⟨toks, derived⟩ := zeroDivisionParses
      exact ⟨zeroDivisionTree, toks, derived, record.1, record.2⟩
    modules := eq_accept zeroDivision_modules
    ownership := rfl
    calls := by
      intro f mem
      exact absurd mem List.not_mem_nil
    complete := ⟨flow, missing, unformed, steps⟩
    headers := headersAccepted headers
    requirements := requirements
    states := refusals
    contexts := contexts
    certificates := by
      intro l mem
      exact absurd mem List.not_mem_nil
    bindings := rfl }

theorem zeroDivision_checked : entryChecked misreader program {} = true := by
  decide +kernel

/-- Whether the root context's step after `n` of its steps is stuck at the
division. -/
def zeroDivisionStuckAfter (n : Nat) : Bool :=
  match divisionAfter zeroDivisionCode (List.replicate n []) with
  | some m => stuckFor zeroDivisionCode m [] divisionDomainFails
  | none => false

theorem zeroDivision_stuck : (List.range 8).any zeroDivisionStuckAfter = true := by
  decide +kernel

/-- `NeverStuck` is false of a reader that accepts the zero division: an
execution of it stops at the division. -/
theorem misreading_not_neverStuck : ¬ misreader.NeverStuck := by
  intro safe
  obtain ⟨n, _, stuck⟩ := List.any_eq_true.mp zeroDivision_stuck
  unfold zeroDivisionStuckAfter at stuck
  split at stuck
  · rename_i m reached
    exact safe program zeroDivision_accepted ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => True) firstCaseEnv {}
      (trusted zeroDivision_checked empty_startFormed (noFrozenObjects rfl)) m
      (reaches_of_base (divisionAfter_reaches reached)) [] divisionDomainFails
      ((stepStrand_nil m []).trans (stuckFor_stop stuck))
  · cases stuck

/-! ## An entry that writes through a reference parameter -/

/-- The lines of a program whose entry writes storage of its caller. -/
def lendingLines : List String := [
  "fn main(r: &u8) -> status: std::process::ExitStatus writes(r) {",
  "  set r^ = 9_u8;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- Its bytes, as a literal. -/
def lendingBytes : Bytes := nats% linesBytes lendingLines

/-- The items of its derivation tree, as a literal. -/
def lendingItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes lendingLines))

/-- Its code: the construct table's rows over its source. -/
def lendingCode : SourceCodeK :=
  { source := readSource (.node "program" (CTree.toTreeList lendingItems)), params := firstCaseParams }

/-- The program: its one record. -/
def lendingProgram : SourceProgram where
  stdRoot := ["std"]
  main := .graph []
  records := [(([], "main.wf"), .source, lendingBytes)]

/-- The first case's setting with chapter 7's history: the recorded trace,
from which a reference's validity is read [REF-2]. The entry's row writes the
whole of what `r` selects. -/
def lendingSetting : StateSetting :=
  { firstCaseStateSetting with
    toRelSetting := firstCaseRelSetting.withOwnership
    rangeBinding := fun _ _ => none
    rowPaths := fun _ _ => []
    rowWrites := fun fn => if fn == "main" then [("r", { path := [] })] else [] }

/-- A free name in an abstract invariant can be captured when the state
binder is renamed or when the result is bound. The stored constant stays
four throughout. A resolved constant name avoids both bindings. -/
private def closeConstant (x binder : String) (v : Owned) : Option Int :=
  let σ := { firstCaseRelSetting.withOwnership with
    constant := fun y => if y == x then some (.owned (.int 8 false), some 4) else none }
  let store : Store := { roots := [(.constant x, .owned (.int 8 false 4))] }
  evalInt σ { entry := store, now := store, history := #[],
              roots := [⟨binder, .binding ([], 0) binder, .owned v, MT.owned (.int 8 false)⟩] } (.name x)

#guard closeConstant "closed state" "m" (.int 8 false 6) == some 4
#guard closeConstant "closed state" "closed state" (.int 8 false 6) == some 6
#guard closeConstant "result" "closed state" (.int 8 false 6) == some 4
#guard closeConstant "result" "result" (.agg false 0 .nil) == none
#guard closeConstant "@result" "result" (.agg false 0 .nil) == some 4

/-- What its entry's condition reads of the source. -/
def lendingStates (src : Source) : SourceStateParams lendingSetting where
  entry f := some { fn := f.name, params := firstCaseParamTys src f.name,
                    contract := { params := f.params, result := "status", requires := [], ensures := [] },
                    ctx := {} }
  declared _ := none
  litTy := firstCaseLitTy
  exprTy _ _ _ := none
  refOf := firstCaseRefOf
  stateOf := firstCaseStateOf
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading _ _ _ := none

def lendingReader : Reader :=
  readerOver lendingSetting (lendingStates lendingCode.source) (fun _ _ => false) (fun t => t) lendingCode

/-- The entry's caller lends its binding `k`. -/
def lendingStart (held : Held) : EntryStart :=
  { args := [("r", held), (entryName "r", held)], caller := [("k", .int 8 false 4)] }

/-- The place of the caller's binding. -/
def lentPlace : Place := ⟨.binding ([], 0) "k", []⟩

/-- A control for the three signature conditions alone. The supplied selector
is deliberately invalid for this u8. No claim about StartTyped is made. -/
def writesSelector := lendingStart (.ref lentPlace [lentPlace])

example : ∃ sig, lendingReader.entrySig lendingProgram = some sig ∧
    Receives sig.params writesSelector.args ∧
    EntryMeets lendingSetting sig (arrivalOf lendingReader lendingProgram writesSelector) ∧
    WritesNoFrozen lendingSetting sig (arrivalOf lendingReader lendingProgram writesSelector) :=
  entry_of_checked (R := lendingReader) (by decide +kernel)

example : ¬ entryKeysApart { roots := writesSelector.roots }
    ({ params := [("r", "u8", .ref)], row := [⟨.writes, ⟨"r", []⟩⟩] } : Body String) writesSelector.act := by
  intro clear
  have miss := (clear lentPlace ⟨("r", "u8", .ref), by simp, .ref lentPlace [lentPlace], rfl,
    List.mem_singleton_self _⟩).2 ⟨.writes, ⟨"r", []⟩⟩ (by simp) rfl lentPlace (by decide +kernel)
  exact Bool.false_ne_true miss.symm

/-- A reference to a place it may reach. -/
theorem lendingStart_formed {q : Place} (reached : (lendingStart (.ref q)).admits q.root) :
    (lendingStart (.ref q)).Formed where
  args := by
    show ["r", entryName "r"].Nodup
    decide +kernel
  caller := by
    show ["k"].Nodup
    decide +kernel
  refs := by
    intro a mem p hp
    have held : a.2 = .ref q := by
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · rw [List.mem_singleton.mp mem]
    rw [held] at hp
    have eq : p = q := by
      simpa [Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] using hp
    subst eq
    exact reached
  known := by
    intro o mem
    simp [lendingStart, EntryStart.handles, Held.handleList, Owned.handles] at mem
  counted := by
    intro i x get
    simp [lendingStart] at get

/-- The caller's binding is a `u8`. -/
theorem lending_startFormed {q : Place} (reached : (lendingStart (.ref q)).admits q.root) :
    StartFormed secondCaseCells none (lendingStart (.ref q)) where
  formed := lendingStart_formed reached
  kept := fun _ h => by cases h
  typed := ⟨fun _ => "u8", fun _ => "u8",
    { objects := fun _ _ h => by simp [lendingStart] at h
      caller := fun x v mem => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        refine ⟨?_, by decide +kernel⟩
        show startValue secondCaseCells [] (fun _ => "u8") "u8" (.int 8 false 4) = true
        decide +kernel
      args := fun _ h => by cases h
      refs := fun _ h => by cases h }, trivial⟩

/-- The trusted base holds of a program with a reference parameter. -/
theorem lending_trusted :
    lendingReader.TrustedBase (fun _ => True) lendingProgram firstCaseEnv (lendingStart (.ref lentPlace)) :=
  trusted (by decide +kernel) (lending_startFormed ⟨rfl, by decide⟩)
    (noFrozenObjects rfl)

/-- The access bound in SuppliedMeets compares writes by place. At one
and the same permitted place, taking and then replacing a byte ends the
reference, even though its binding and the final value can be identical. -/
private def lentAccess (kind : AccessKind) : Option Bool := do
  let start := lendingStart (.ref lentPlace)
  let raw ← lendingReader.entrySig lendingProgram
  let post : Ensures := { route := none, body := .rel (.cmp .eq (.deref (.name "r")) (.lit 8 false 4)) }
  let sig := { raw with contract := { raw.contract with ensures := [post] } }
  let a := arrivalOf lendingReader lendingProgram start
  let params := (entryFrame lendingSetting sig a).roots
  let parts ← comparisonParts lendingSetting sig a.entry params
  let access : Access := { kind, place := lentPlace }
  guard (comparedApart lendingSetting sig a.entry params && access.writes &&
    parts.any fun p => p.writes && p.place.covers access.place)
  let r := Root.binding start.act (entryName "r")
  let history := (lendingReader.startOf lendingProgram start).trace
  let after := (history.push ⟨[], .access access, [], false⟩).push
    ⟨[], .access { kind := .write, place := lentPlace }, [], false⟩
  guard (refValid history r && decide (lastBind after r = lastBind history r))
  return refValid after r

#guard lentAccess .write == some true
#guard lentAccess .consume == some false

/-- The trusted base refuses a value in the place of the reference. -/
theorem value_not_trusted (permits : HostPermits) (env : Env) :
    ¬ lendingReader.TrustedBase permits lendingProgram env (lendingStart (.owned (.int 8 false 4))) := by
  intro base
  obtain ⟨⟨sig, found, _, meets, _⟩, _⟩ := base.entry
  have named : (lendingReader.entrySig lendingProgram).all
      (fun s => s.params.any fun x => x.1 == "r" && x.2.2) = true := by decide +kernel
  rw [found] at named
  simp only [Option.all_some] at named
  obtain ⟨⟨x, ty, isRef⟩, mem, here⟩ := List.any_eq_true.mp named
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  obtain ⟨rfl, rfl⟩ := here
  exact value_refused (v := .int 8 false 4) mem (by decide +kernel) meets

/-- The type cells with a handle of a frozen `u8`. -/
def frozenCells : TypeCells String :=
  { secondCaseCells with
    handle := fun t => t == "Frozen"
    object := fun t => if t == "Frozen" then some (.frozen, "u8") else none }

/-- The reader of the same program over those cells. -/
def frozenReader : Reader := { lendingReader with cells := fun _ => frozenCells }

/-- The entry's caller holds the handle of a frozen object and passes a
reference to the object's value. -/
def frozenStart : EntryStart :=
  { args := [("r", .ref ⟨.frozen ([], 0), []⟩), (entryName "r", .ref ⟨.frozen ([], 0), []⟩)],
    caller := [("k", .handle ([], 0))],
    objects := [⟨.frozen, 1, .int 8 false 4, releaseWalk frozenCells "u8"⟩] }

theorem frozenStart_formed : frozenStart.Formed where
  args := by decide +kernel
  caller := by decide +kernel
  refs := by
    intro a mem p hp
    have held : a.2 = .ref ⟨.frozen ([], 0), []⟩ := by
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · rw [List.mem_singleton.mp mem]
    rw [held] at hp
    have eq : p = ⟨.frozen ([], 0), []⟩ := by
      simpa [Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors] using hp
    subst eq
    exact ⟨0, _, rfl, rfl, rfl⟩
  known := by
    intro o mem
    have mem : o ∈ [(([], 0) : ObjId)] := mem
    exact ⟨0, List.mem_singleton.mp mem, Nat.zero_lt_one⟩
  counted := by
    intro i x get
    match i, get with
    | 0, get =>
      obtain rfl := Option.some.inj get
      decide +kernel
    | i + 1, get => simp [frozenStart] at get

theorem frozen_startFormed : StartFormed frozenCells none frozenStart where
  formed := frozenStart_formed
  kept := fun _ h => by cases h
  typed := ⟨fun _ => "Frozen", fun _ => "u8",
    { objects := by
        intro i x get
        match i, get with
        | 0, get =>
          obtain rfl := Option.some.inj get
          exact ⟨by decide +kernel, rfl⟩
        | i + 1, get => simp [frozenStart] at get
      caller := fun x v mem => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact ⟨by decide +kernel, by decide +kernel⟩
      args := fun _ h => by cases h
      refs := fun _ h => by cases h }, trivial⟩

/-- A reference to a frozen object the entry writes meets every condition on
what the entry receives but `WritesNoFrozen`. -/
theorem frozen_refused : ∃ sig, frozenReader.entrySig lendingProgram = some sig ∧
    Receives sig.params frozenStart.args ∧
    EntryMeets (frozenReader.setting lendingProgram) sig (arrivalOf frozenReader lendingProgram frozenStart) ∧
    ¬ WritesNoFrozen (frozenReader.setting lendingProgram) sig
      (arrivalOf frozenReader lendingProgram frozenStart) :=
  writes_refused (by decide +kernel)

/-- So the trusted base, whose condition on types it meets
(`frozen_startFormed`), refuses it for that write. -/
theorem frozen_not_trusted (permits : HostPermits) (env : Env) :
    ¬ frozenReader.TrustedBase permits lendingProgram env frozenStart := by
  intro base
  obtain ⟨⟨sig, found, _, _, free⟩, _⟩ := base.entry
  obtain ⟨sig', found', _, _, written⟩ := frozen_refused
  obtain rfl := Option.some.inj (found.symm.trans found')
  exact written free

/-- The program's code with a named constant `k`. A reader's code names none,
so the constant's case is stated of the store this code starts with. -/
structure ConstantCode where
  base : SiteCode

instance : Code ConstantCode SourcePt where
  entry c := Code.entry c.base
  rowAt c := Code.rowAt c.base
  consts _ := [("k", .int 8 false 4)]
  consts_static := fun _ => by decide +kernel
  consts_names := fun _ => by decide +kernel

/-- The place of the constant. -/
def constantPlace : Place := ⟨.constant "k", []⟩

/-- What the trusted base reads where the entry is passed a reference to the
constant. -/
def constantArrival : ArrivalAt lendingSetting :=
  let c : ConstantCode := ⟨lendingReader.code lendingProgram⟩
  let start := lendingStart (.ref constantPlace)
  arrivalRead lendingSetting (fun t => t) referentBinding none []
    { point := Code.entry c, act := start.act, origin := [] } (startWith c start)

/-- A reference to a constant the entry writes meets every condition on what
the entry receives but `WritesNoFrozen`, its types included. -/
theorem constant_refused : StartFormed secondCaseCells none (lendingStart (.ref constantPlace)) ∧
    ∃ sig : EntrySig lendingSetting, lendingReader.entrySig lendingProgram = some sig ∧
      Receives sig.params (lendingStart (.ref constantPlace)).args ∧
      EntryMeets lendingSetting sig constantArrival ∧ ¬ WritesNoFrozen lendingSetting sig constantArrival :=
  ⟨lending_startFormed True.intro, writes_refused (by decide +kernel)⟩

-- The second binding of the reference is named as every call names it.
example : Receives [("r", "u8", true)] [("r", .ref lentPlace), (entryName "r", .ref lentPlace)] := by
  unfold Receives
  decide +kernel
example : ¬ Receives [("r", "u8", true)] [("r", .ref lentPlace), ("q", .ref lentPlace)] := by
  unfold Receives
  decide +kernel

/-! ## A shared object whose state breaks its type's invariant -/

/-- Whether a type is `u8`. -/
def carriesByte : MT → Bool
  | .owned (.int w signed) => w == 8 && !signed
  | _ => false

/-- The lending setting where a `u8` carries an invariant: it is 4. -/
def carryingSetting : StateSetting :=
  { lendingSetting with
    toRelSetting := { firstCaseRelSetting.withOwnership with
      carries := fun t => if carriesByte t then [()] else [] }
    carriedClause := fun _ => ("w", .rel (.cmp .eq (.name "w") (.lit 8 false 4))) }

/-- The cells' type for the setting's `u8`. -/
def carriedType : MT → Option String
  | .owned (.int w signed) => if w == 8 && !signed then some "u8" else none
  | _ => none

theorem carriedType_byte {ty : MT} {s : String} (h : carriedType ty = some s) : ty = .owned (.int 8 false) := by
  cases ty with
  | ref => cases h
  | unread => cases h
  | owned t =>
    cases t with
    | int w signed =>
      have h : (if w == 8 && !signed then some "u8" else none) = some s := h
      by_cases byte : (w == 8 && !signed) = true
      · simp at byte
        obtain ⟨rfl, rfl⟩ := byte
        rfl
      · rw [ite_eq_right byte] at h
        cases h
    | _ => cases h

/-- The type cells with a handle of a shared `u8`. -/
def sharedCells : TypeCells String :=
  { secondCaseCells with
    handle := fun t => t == "Shared"
    object := fun t => if t == "Shared" then some (.shared, "u8") else none }

/-- The entry's caller holds the handle of an object whose state is `n`. -/
def sharedStart (n : Int) : EntryStart :=
  { caller := [("k", .handle ([], 0))], objects := [⟨.shared, 1, .int 8 false n, releaseWalk sharedCells "u8"⟩] }

/-- What the invariants ask of that start's objects. -/
def sharedMeets (n : Int) : (Nat → String) → Prop :=
  StatesMeet (σ := carryingSetting) carriedType #[] {} (sharedStart n)

theorem sharedStart_formed (n : Int) : (sharedStart n).Formed where
  args := List.nodup_nil
  caller := by
    show ["k"].Nodup
    decide +kernel
  refs := by
    intro a mem
    have mem : a ∈ ([] : List (String × Held)) := mem
    cases mem
  known := by
    intro o mem
    have mem : o ∈ [(([], 0) : ObjId)] := mem
    exact ⟨0, List.mem_singleton.mp mem, Nat.zero_lt_one⟩
  counted := by
    intro i x get
    match i, get with
    | 0, get =>
      obtain rfl := Option.some.inj get
      show 1 = List.count (([], 0) : ObjId) [([], 0)] ∧ 0 < 1
      decide +kernel
    | i + 1, get => simp [sharedStart] at get

/-- The invariant holds of the state 4, so the start is one the trusted base
admits. -/
theorem shared_startFormed : StartFormed sharedCells none (sharedStart 4) (sharedMeets 4) where
  formed := sharedStart_formed 4
  kept := fun _ h => by cases h
  typed := by
    refine ⟨fun _ => "Shared", fun _ => "u8", ⟨?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩, ?_⟩
    · intro i x get
      match i, get with
      | 0, get =>
        obtain rfl := Option.some.inj get
        exact ⟨by decide +kernel, rfl⟩
      | i + 1, get => simp [sharedStart] at get
    · intro x v mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨by decide +kernel, by decide +kernel⟩
    · intro i x get _ ty same
      match i, get with
      | 0, get =>
        obtain rfl := Option.some.inj get
        obtain rfl := carriedType_byte same
        exact ⟨by decide +kernel, fun c _ => decideStated_holds (by cases c; decide +kernel)⟩
      | i + 1, get => simp [sharedStart] at get

/-- A comparison that holds is decided true. -/
theorem holds_rel {σ : RelSetting} {f : RelFrame σ} {r : Rel} (h : Holds σ f (.rel r)) :
    (evalRel σ f r == some true) = true := beq_iff_eq.mpr h

/-- The state 5 breaks it, whatever types the start is given: the caller's
handle names a shared `u8`. -/
example : ¬ StartFormed sharedCells none (sharedStart 5) (sharedMeets 5) := by
  intro ⟨_, _, callerTy, objectTy, typed, meets⟩
  have names := startValue_shared (typed.caller "k" _ List.mem_cons_self).1
    (x := ⟨.shared, 1, .int 8 false 5, releaseWalk sharedCells "u8"⟩) rfl rfl
  have type : objectTy 0 = "u8" := by
    by_cases shared : callerTy "k" = "Shared"
    · simpa [TypeCells.state, sharedCells, shared] using names.symm
    · simp [TypeCells.state, sharedCells, shared] at names
  have meets : StatesMeet (σ := carryingSetting) carriedType #[] {} (sharedStart 5) objectTy := meets
  have same : carriedType (MT.owned (.int 8 false)) = some (objectTy 0) := congrArg some type.symm
  exact absurd (holds_rel ((meets 0 _ rfl rfl (MT.owned (.int 8 false)) same).2 () List.mem_cons_self))
    (by decide +kernel)

/-- Every other condition admits it. -/
example : StartFormed sharedCells none (sharedStart 5) where
  formed := sharedStart_formed 5
  kept := fun _ h => by cases h
  typed := by
    refine ⟨fun _ => "Shared", fun _ => "u8", ⟨?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩, trivial⟩
    · intro i x get
      match i, get with
      | 0, get =>
        obtain rfl := Option.some.inj get
        exact ⟨by decide +kernel, rfl⟩
      | i + 1, get => simp [sharedStart] at get
    · intro x v mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨by decide +kernel, by decide +kernel⟩

/-- Cells that take any scalar at any type, so the state of a shared `u8` may
be a wider integer. The condition on the states still refuses it, for it is no
value of the type an atomic statement reads it at (`GuardedStates`). -/
def looseCells : TypeCells String := { sharedCells with scalar := fun _ _ => true }

#guard startValue looseCells [] (fun _ => "u8") "u8" (.int 16 false 4)

example : ¬ StatesMeet (σ := carryingSetting) carriedType #[] {}
    { objects := [⟨.shared, 1, .int 16 false 4, releaseWalk looseCells "u8"⟩] } (fun _ => "u8") := by
  intro meets
  have typed := (meets 0 _ rfl rfl (MT.owned (.int 8 false)) rfl).1
  exact absurd typed (by decide +kernel)

/-! ## The map between the two views' types -/

theorem carrying_byte {u : MT} {c : Unit} (h : c ∈ carryingSetting.carries u) : u = .owned (.int 8 false) := by
  have h : c ∈ (if carriesByte u then [()] else []) := h
  split at h
  · rename_i byte
    cases u with
    | ref => cases byte
    | unread => cases byte
    | owned t =>
      cases t with
      | int w signed =>
        have byte : (w == 8 && !signed) = true := byte
        simp at byte
        obtain ⟨rfl, rfl⟩ := byte
        rfl
      | _ => cases byte
  · cases h

/-- The type `Shared<u8>` of the setting. -/
def sharedByte : MT := .owned (.named (.prelude "Shared") [.int 8 false] [] [])

theorem sharedByte_state : firstCaseStateOf sharedByte = some (.owned (.int 8 false)) := by
  simp [firstCaseStateOf, sharedByte]

/-- What the carrying setting's code reads of a source: the entry of each
function takes a handle `h` of a shared `u8`. -/
def carryingStates : SourceStateParams carryingSetting where
  entry f := some { fn := f.name, params := [("h", sharedByte, false)],
                    contract := { params := ["h"], result := "status", requires := [], ensures := [] },
                    ctx := {} }
  declared _ := none
  litTy := firstCaseLitTy
  exprTy _ _ _ := none
  refOf := firstCaseRefOf
  stateOf := firstCaseStateOf
  headerInvariants _ _ := []
  localInvariant _ _ := none
  separation _ _ := none
  rowReading _ _ _ := none

/-- The map that gives `Shared<u8>` the cells' type for it and any type that
is no handle's what `value` does. -/
def sharedType (value : MT → Option String) (ty : MT) : Option String :=
  match firstCaseStateOf ty with
  | some u => if carriesByte u then some "Shared" else none
  | none => value ty

theorem sharedType_handle (value : MT → Option String) : sharedType value sharedByte = some "Shared" := by
  unfold sharedType
  rw [sharedByte_state]
  rfl

theorem sharedType_byte {ty : MT} (h : sharedType carriedType ty = some "u8") : ty = .owned (.int 8 false) := by
  unfold sharedType at h
  split at h
  · split at h
    · exact absurd (Option.some.inj h) (by decide +kernel)
    · cases h
  · exact carriedType_byte h

/-- A type that map gives `Shared<u8>`'s type is a handle's: a value of it is a
handle, and every handle is one. -/
theorem sharedType_shared {ty : MT} (h : sharedType carriedType ty = some "Shared") (w : Owned) :
    typedHeld carryingSetting (.owned w) ty = mtTyped w sharedByte := by
  unfold sharedType at h
  split at h
  · rename_i u state
    unfold firstCaseStateOf at state
    split at state
    · cases w
      case agg heap tag parts =>
        have none_ : ∀ t c f, mtTyped (.agg heap tag parts) (.owned (.named (.prelude "Shared") t c f)) = false :=
          fun t c f => Bool.eq_false_iff.mpr fun h => by
            obtain ⟨o, handle⟩ := mtTyped_shared h
            cases handle
        show (_ && mtTyped (.agg heap tag parts) (.owned (.named (.prelude "Shared") _ _ _))) = _
        rw [none_, Bool.and_false]
        exact (none_ _ _ _).symm
      all_goals rfl
    · cases state
  · rename_i none_
    have byte := carriedType_byte h
    subst byte
    exact absurd (Option.some.inj h) (by decide +kernel)

/-- The map gives a type `u8`'s or `Shared<u8>`'s. -/
theorem sharedType_two {ty : MT} {s : String} (h : sharedType carriedType ty = some s) : s = "u8" ∨ s = "Shared" := by
  unfold sharedType at h
  split at h
  · split at h
    · exact .inr (Option.some.inj h).symm
    · cases h
  · have byte := carriedType_byte h
    subst byte
    exact .inl (Option.some.inj h).symm

/-- The premise holds of the right map. -/
theorem rightTypes_match : TypesMatch carryingStates sharedCells (sharedType carriedType) where
  state_injective := by
    intro h s t u state ht hu
    have eq : "u8" = s := by
      by_cases handle : h = "Shared" <;> simp [TypeCells.state, sharedCells, handle] at state <;> exact state
    subst s
    exact (sharedType_byte ht).trans (sharedType_byte hu).symm
  invariants := by
    intro t u s ht hu history store root w met c mem
    have byte : u = .owned (.int 8 false) := carrying_byte mem
    subst byte
    have hu : some "u8" = some s := hu
    obtain rfl := Option.some.inj hu
    have byte : t = .owned (.int 8 false) := sharedType_byte ht
    subst byte
    exact met c mem
  typed := by
    intro t u s ht hu w has
    rcases sharedType_two ht with rfl | rfl
    · rw [sharedType_byte hu]
      rw [sharedType_byte ht] at has
      exact has
    · rw [sharedType_shared hu]
      rw [sharedType_shared ht] at has
      exact has
  states := by
    intro t u h ht state
    have state : firstCaseStateOf t = some u := state
    unfold sharedType at ht
    rw [state] at ht
    have ht : (if carriesByte u then some "Shared" else none) = some h := ht
    split at ht
    · rename_i byte
      obtain rfl := Option.some.inj ht
      have mem : () ∈ carryingSetting.carries u := by
        show () ∈ (if carriesByte u then [()] else [])
        rw [ite_eq_left byte]
        exact List.mem_cons_self
      have byte : u = .owned (.int 8 false) := carrying_byte mem
      subst byte
      exact ⟨"u8", rfl, by decide +kernel⟩
    · cases ht
  fields := fun _ _ _ _ _ _ h => by cases h
  payloads := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
  elements := fun _ _ _ _ h => by cases h
  ranges := by
    intro t s e ht run
    unfold sharedType at ht
    split at ht
    · split at ht
      · obtain rfl := Option.some.inj ht
        have none_ : sharedCells.rangeElem? "Shared" = none := by decide +kernel
        rw [none_] at run
        cases run
      · cases ht
    · obtain rfl := carriedType_byte ht
      have ht : some "u8" = some s := ht
      obtain rfl := Option.some.inj ht
      have none_ : sharedCells.rangeElem? "u8" = none := by decide +kernel
      rw [none_] at run
      cases run

/-- A map that gives `i8`, which carries no invariant, the type it gives `u8`
is refused: the value 5 satisfies the invariants of the one alone. -/
theorem mergedTypes_refused :
    ¬ TypesMatch carryingStates sharedCells
      (sharedType fun | .owned (.int w _) => if w == 8 then some "u8" else none | _ => none) := by
  intro right
  have met := right.invariants (MT.owned (.int 8 true)) (MT.owned (.int 8 false)) "u8" rfl rfl
    #[] {} (.state ([], 0)) (.int 8 false 5) (fun c mem => by
      have same : MT.owned (.int 8 true) = MT.owned (.int 8 false) := carrying_byte mem
      simp at same)
  exact absurd (holds_rel (met () List.mem_cons_self)) (by decide +kernel)

/-- The shared state type alone also rules out merging the two bytes. -/
theorem mergedStates_refused {map : MT → Option String} (signed : map (.owned (.int 8 true)) = some "u8")
    (unsigned : map (.owned (.int 8 false)) = some "u8") : ¬ TypesMatch carryingStates sharedCells map := by
  intro right
  have eq := right.state_injective "Shared" "u8" _ _ rfl signed unsigned
  cases eq

/-- With no invariants on either type, the same map still fails the
condition on values alone. The unsigned byte 200 is no signed byte. -/
theorem mergedTypes_values :
    ¬ TypedValuesMatch lendingSetting
      (sharedType fun | .owned (.int w _) => if w == 8 then some "u8" else none | _ => none) := by
  intro same
  exact absurd (same (MT.owned (.int 8 false)) (MT.owned (.int 8 true)) "u8" rfl rfl (.int 8 false 200)
    (by decide +kernel)) (by decide +kernel)

/-- A map that gives the state of a handle's object no type is refused, though
that state's type carries an invariant the trusted base then does not ask. -/
theorem missingType_refused : ¬ TypesMatch carryingStates sharedCells (sharedType fun _ => none) := by
  intro right
  obtain ⟨s, found, _⟩ := right.states sharedByte (MT.owned (.int 8 false)) "Shared" (sharedType_handle _)
    sharedByte_state
  cases found

/-- A function that takes `h` and does nothing. -/
def takesHandle : SourceFn := { name := "main", params := ["h"], results := [], body := [] }

/-- Its body in chapter 7's view, where `h` has the type `t`. -/
def handleBody (t : String) : Body String := { params := [("h", t, .own)] }

theorem handleBody_decl (t : String) : (handleBody t).decl? "h" = some (t, .own) := by
  simp [Body.decl?, handleBody]

/-- The premise on the bindings holds of the body with the parameter's type. -/
theorem rightBindings_match :
    BindingsMatch firstCaseParams carryingStates lendingCode.source (sharedType carriedType) takesHandle
      (handleBody "Shared") := by
  refine ⟨fun x => if x = "h" then some sharedByte else none, fun _ => none, PageTypes.none, ?_, ?_⟩
  · intro y mem
    have mem : y ∈ [((some sharedByte : Option MT), if "h" = "h" then some sharedByte else none)] := mem
    obtain rfl := List.mem_singleton.mp mem
    have given : (if "h" = "h" then some sharedByte else none) = some sharedByte := by simp
    exact ⟨sharedByte, rfl, given⟩
  · intro x t s mode typed declared
    have typed : (if x = "h" then some sharedByte else none) = some t := typed
    split at typed
    · rename_i named
      subst named
      obtain rfl := Option.some.inj typed
      have declared := (handleBody_decl "Shared").symm.trans declared
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj declared)
      exact sharedType_handle carriedType
    · cases typed

/-- What the premise says of the parameter `h`: the map gives its type the one
the body has. -/
theorem parameterMatches {prm : RowParams} {src : Source} {f : SourceFn} {ownType : MT → Option String} {t : String}
    (right : BindingsMatch prm carryingStates src ownType f (handleBody t)) : ownType sharedByte = some t := by
  obtain ⟨rootTy, _, _, given, agree⟩ := right
  have typed : rootTy "h" = some sharedByte := given.parameter rfl List.mem_cons_self
  exact agree "h" sharedByte t .own typed (handleBody_decl t)

/-- A map that gives a parameter's type none is refused, whatever the function
and its body's type. -/
theorem missingBinding_refused (prm : RowParams) (src : Source) (f : SourceFn) (t : String) :
    ¬ BindingsMatch prm carryingStates src (fun _ => none) f (handleBody t) := by
  intro right
  cases parameterMatches right

/-- So is a body that gives the parameter another type. -/
theorem otherBinding_refused (prm : RowParams) (src : Source) (f : SourceFn) :
    ¬ BindingsMatch prm carryingStates src (sharedType carriedType) f (handleBody "u8") := by
  intro right
  have same := (sharedType_handle carriedType).symm.trans (parameterMatches right)
  exact absurd (Option.some.inj same) (by decide +kernel)

/-! ## A program with a step its states do not follow -/

/-- The lines of a program that binds a reference again on one branch, to
`target`, and writes through it after the branch. -/
def reboundLines (target : String) : List String := [
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let first = 1_u64;",
  "  let slot = &first;",
  "  if first <= 2_u64 {",
  "    let inner = 2_u64;",
  "    set slot = &" ++ target ++ ";",
  "  }",
  "  set slot^ = 5_u64;",
  "  return std::process::exit_status(code: 0_u8);",
  "}"
]

/-- The branch's own binding, which is gone where the write is [REF-1]. -/
def bodyLocalItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes (reboundLines "inner")))

def bodyLocalCode : SourceCodeK :=
  { source := readSource (.node "program" (CTree.toTreeList bodyLocalItems)), params := firstCaseParams }

/-- The points of a code's program whose step is not formed. -/
def stepsUnformed (c : SourceCodeK) : List SPt :=
  unformedSteps (codeSym c) firstCaseDerives (statesOf (codeSym c) firstCaseDerives)

theorem bodyLocal_unformed : (stepsUnformed bodyLocalCode).isEmpty = false := by
  decide +kernel

/-- The write has no place, so its step is not formed and the program is not
accepted. -/
theorem bodyLocal_not_accepted : ¬ (reader bodyLocalCode).Accepts program := by
  intro accepts
  have none_ : stepsUnformed bodyLocalCode = [] := accepts.complete.2.2.2
  have some_ := bodyLocal_unformed
  rw [none_] at some_
  cases some_

-- Bound to the place it already has, every step is formed.
#guard (stepsUnformed ({ source := readSource (.node "program" (judgedItems (linesBytes (reboundLines "first"))))
                         params := firstCaseParams } : SourceCodeK)).isEmpty

/-! ## A host that answers with a value of another type -/

/-- A code whose one row calls a host function and binds its outcome. -/
structure OneCall where

instance : Code OneCall Nat where
  entry _ := 0
  rowAt _ _ act := .finish (.host "read" [] true (Place.binding act "x") [] 1)

/-- The call's declaration: it takes nothing and gives a `u64`. -/
def readDeclaration (_ : String) : Option (EntrySig firstCaseStateSetting × MT × List MT) :=
  some ({ fn := "read", params := [], ctx := {},
          contract := { params := [], result := "result", requires := [], ensures := [] } },
    .owned (.int 64 false), [])

/-- The environment whose host answers every call with `h`. -/
def answering (h : Held) : Env := { inputs := { hostOutcome := fun _ _ => h } }

/-- `unit` for a `u64` fails the host's condition, whatever histories the
host is permitted. -/
theorem wrongOutcome_not_hostMeets (permits : HostPermits)
    (arguments : Nat → ActId → Store → List (RootEntry firstCaseStateSetting.toRelSetting))
    (inputTy : Nat → Option MT) :
    ¬ HostMeets permits firstCaseStateSetting ValidityDigest.ofTrace readDeclaration arguments inputTy OneCall.mk
      (answering (.owned .unit)) (Machine.start OneCall.mk) := by
  intro h
  have met := (h.outcomes (Machine.start OneCall.mk) [] _ _ _ _ "read" [] true _ [] 1 _ _ _
    ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩ rfl rfl).2.2.1
  exact absurd met (by decide)

-- The type test takes the answer the declaration states and refuses the
-- other.
#guard typedHeld firstCaseStateSetting (.owned (.int 64 false 3)) (MT.owned (.int 64 false))
#guard !typedHeld firstCaseStateSetting (.owned .unit) (MT.owned (.int 64 false))

/-! ## A host that writes through a range -/

/-- The first case's setting with references to runs of bytes, and a row that
writes through the parameter `dest`. -/
def rangeSetting : StateSetting :=
  { firstCaseStateSetting with
    referent := fun
      | .ref (.one t) => some (MT.owned t)
      | .ref (.run paged t) => some (MT.owned (.run paged t))
      | _ => none
    listedLayout := fun _ => none
    element := fun
      | .owned (.run _ t) => some (MT.owned t)
      | _ => none
    rowWrites := fun _ => [("dest", { path := [] })] }

/-- The `n` bytes the call's argument selects. -/
def filled (n : Nat) : List Place := (List.range n).map fun i => (Place.binding ([], 0) "bytes").below [i]

/-- A code whose one row calls a host function that writes the `n` bytes. -/
structure FillCall where
  n : Nat

instance : Code FillCall Nat where
  entry _ := 0
  rowAt c _ act := .finish (.host "fill" [] true (Place.binding act "x") (filled c.n) 1)

def fillSignature : EntrySig rangeSetting :=
  let ty := MT.ref (.run false (.int 8 false))
  { fn := "fill", params := [("dest", ty, true)], ranges := [("dest", .contiguous)]
    ctx := { params := [("dest", ty)], written := ["dest"], supplied := true }
    contract := { params := ["dest"], result := "result", requires := [], ensures := [] } }

/-- No fixed list of types can give the type of each written byte. -/
def fillDeclaration (_ : String) : Option (EntrySig rangeSetting × MT × List MT) :=
  some (fillSignature, MT.owned .unit, [])

/-- What the call's argument holds. -/
def fillParams (n : Nat) : List (RootEntry rangeSetting.toRelSetting) :=
  [{ name := "dest", root := .binding ([], 0) "bytes"
     held := .range (Place.binding ([], 0) "bytes").run (filled n) [], ty := MT.ref (.run false (.int 8 false)) }]

/-- The actual control and the reader agree on every selected byte.
The reader names the formal, while the actual names the array. -/
theorem fill_targets (n : Nat) :
    ∃ targets, HostPassed rangeSetting fillSignature [] (filled n) (fillParams n) targets ∧
      hostTargets? rangeSetting ((fillParams n).map fun e => { e with root := .binding ([], 0) "dest" })
        ["dest"] = some targets := by
  refine ⟨(filled n).map (·, MT.owned (.int 8 false)), ⟨rfl, ?_, rfl, ?_, ?_⟩, ?_⟩
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · change some (((filled n).map (·, MT.owned (.int 8 false))) ++ []) = _
    rw [List.append_nil]
    rfl
  · simp [List.map_map, Function.comp_def]
  · change some (((filled n).map (·, MT.owned (.int 8 false))) ++ []) = _
    rw [List.append_nil]
    rfl

private def withValue : EntrySig rangeSetting :=
  { fillSignature with
    params := ("source", MT.owned .unit, false) :: fillSignature.params
    ctx := { fillSignature.ctx with params := ("source", MT.owned .unit) :: fillSignature.ctx.params }
    contract := { fillSignature.contract with params := ["source", "dest"] } }

/-- The control retains the value even when only the destination is readable. -/
example (n : Nat) :
    let consumed : RootEntry rangeSetting.toRelSetting :=
      ⟨"source", .binding ([], 0) "source", .owned .unit, MT.owned .unit⟩
    ∃ ts, HostPassed rangeSetting withValue [.unit] (filled n) (consumed :: fillParams n) ts ∧
      hostTargets? rangeSetting (fillParams n) ["dest"] = some ts := by
  intro consumed
  obtain ⟨ts, passed, _⟩ := fill_targets n
  have full : HostPassed rangeSetting withValue [.unit] (filled n) (consumed :: fillParams n) ts := by
    refine ⟨rfl, ?_, rfl, passed.2.2.2.1, passed.2.2.2.2⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rfl
    · exact passed.2.1 e tail
  refine ⟨ts, full, MemberEntry.recoveredTargets (read := fillParams n) full ?_ ?_ ?_ ?_⟩
  · intro x hx e found
    change x ∈ ["dest"] at hx
    obtain rfl := List.mem_singleton.mp hx
    have mem : e ∈ fillParams n := List.mem_of_find?_eq_some found
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨(fillParams n).head (by simp [fillParams]), MT.owned (.run false (.int 8 false)),
      rfl, rfl, .inr ⟨⟨(Place.binding ([], 0) "bytes").run, filled n, [], rfl⟩, rfl⟩⟩
  · change filled n ++ [] = filled n
    exact List.append_nil _
  · exact List.pairwise_singleton _ _

/-- Exercise the control itself, including the range with no elements.
Only the second argument can still be read from the caller. -/
example (n : Nat) (store : Store) (reach : StrandReach) {params targets}
    (passed : HostPassed rangeSetting withValue [.unit] (filled n) params targets) :
    hostTargets? rangeSetting (fillParams n) ["dest"] = some targets := by
  let t : CallTarget :=
    { name := "fill", params := [("source", .owned), ("dest", .rangeRef)]
      copy := true, kind := .host "fill" ["dest"] false }
  let hs : List Held := [.owned .unit, .range (Place.binding ([], 0) "bytes").run (filled n) []]
  refine MemberEntry.targetsAtHost (read := fillParams n) (mk := fun _ _ => 0)
    (t := t) (hs := hs) (dst := Place.binding ([], 0) "out") (resume := 1)
    (reach := reach) (store := store) (after := store) (before := []) (events := [])
    (fn := "fill") (waits := false) (dest := Place.binding ([], 0) "out") (next := 1)
    rfl ?_ passed ?_ ?_ (List.pairwise_singleton _ _)
  · rw [← List.append_nil (filled n)]
    rfl
  · intro x hx e found
    change x ∈ ["dest"] at hx
    obtain rfl := List.mem_singleton.mp hx
    have mem : e ∈ fillParams n := List.mem_of_find?_eq_some found
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩
  · intro actual pass x hx
    change x ∈ ["dest"] at hx
    obtain rfl := List.mem_singleton.mp hx
    cases pass
    exact ⟨(fillParams n).head (by simp [fillParams]), rfl, rfl, rfl⟩

-- Even an empty write needs the destination binding and the right range flag.
example : hostTargets? rangeSetting [] ["dest"] = none := rfl

example : ¬ MemberEntry.WriteLookups { fillSignature with ranges := [] } (fillParams 0) ["dest"] := by
  intro h
  have mismatch := (h "dest" List.mem_cons_self ((fillParams 0).head (by simp [fillParams])) rfl).2
  cases mismatch

example : ¬ MemberEntry.WriteLookups
    { fillSignature with params := [("dest", MT.ref (.run false (.int 64 false)), true)] }
    (fillParams 0) ["dest"] := by
  intro h
  have mismatch := (h "dest" List.mem_cons_self ((fillParams 0).head (by simp [fillParams])) rfl).1
  change some ("dest", MT.ref (.run false (.int 64 false)), true) =
    some ("dest", MT.ref (.run false (.int 8 false)), true) at mismatch
  cases mismatch

/-- The environment whose host writes `values` at every call. -/
def filling (values : List Held) : Env :=
  { inputs := { hostOutcome := fun _ _ => .owned .unit, hostWrites := fun _ _ => values } }

/-- Whether the values fit the bytes they go to. -/
def fillFits (n : Nat) (values : List Held) : Bool :=
  (hostTargets? rangeSetting (fillParams n) ["dest"]).all fun targets => hostWritesFit rangeSetting targets values

theorem filling_hostMeets {n : Nat} {values : List Held} (fits : fillFits n values = true) :
    HostMeets (fun _ => True) rangeSetting ValidityDigest.ofTrace fillDeclaration (fun _ _ _ => fillParams n)
      (fun _ => none) (FillCall.mk n) (filling values) (Machine.start (FillCall.mk n)) := by
  refine { histories := fun _ _ => trivial, outcomes := ?_, inputs := ?_, status := ?_ }
  · intro m s st f store evs fn args waits dest writes next sig ty written _ _ declared
    cases declared
    refine ⟨fun targets selected => ?_, ⟨_, rfl⟩, rfl, fun e he => by cases he⟩
    have selected : hostTargets? rangeSetting (fillParams n) ["dest"] = some targets := selected
    unfold fillFits at fits
    rw [selected] at fits
    exact fits
  · intro m s st f store evs dest next ty _ row
    exact absurd row (by simp [Code.rowAt, execRow])
  · intro n h e
    cases e

theorem fits_of_hostMeets {permits : HostPermits} {n : Nat} {values : List Held} {inputTy : Nat → Option MT}
    (h : HostMeets permits rangeSetting ValidityDigest.ofTrace fillDeclaration (fun _ _ _ => fillParams n) inputTy
      (FillCall.mk n) (filling values) (Machine.start (FillCall.mk n))) : fillFits n values = true := by
  have met := (h.outcomes (Machine.start (FillCall.mk n)) [] _ _ _ _ "fill" [] true _ (filled n) 1 _ _ _
    ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩ rfl rfl).1
  unfold fillFits
  cases selected : hostTargets? rangeSetting (fillParams n) ["dest"] with
  | none => rfl
  | some targets => exact met targets selected

private def byte (z : Int) : Held := .owned (.int 8 false z)

-- The argument selects each of its bytes, and none where the range is empty.
#guard (hostTargets? rangeSetting (fillParams 3) ["dest"]).map (·.map Prod.fst) == some (filled 3)
#guard (hostTargets? rangeSetting (fillParams 0) ["dest"]).map (·.map Prod.fst) == some []

-- An empty range, no answer, a shorter one, a full one and one too long.
#guard [(0, []), (3, []), (3, [byte 1]), (3, [byte 1, byte 2, byte 3]), (3, [byte 1, byte 2, byte 3, .owned .unit])].all
  fun (n, values) => fillFits n values

/-- A value of another type at the last of three bytes, after two of the right
one, fails the host's condition, whatever histories the host is permitted. -/
theorem wrongLast_not_hostMeets (permits : HostPermits) (inputTy : Nat → Option MT) :
    ¬ HostMeets permits rangeSetting ValidityDigest.ofTrace fillDeclaration (fun _ _ _ => fillParams 3) inputTy
      (FillCall.mk 3) (filling [.owned (.int 8 false 1), .owned (.int 8 false 2), .owned .unit])
      (Machine.start (FillCall.mk 3)) := fun h =>
  absurd (fits_of_hostMeets h) (by decide +kernel)

end Kernel.SafetyControls
