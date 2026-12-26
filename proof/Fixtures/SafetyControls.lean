import Whitefoot.Safety
import Whitefoot.SafetyMachine
import Whitefoot.SecondCaseBodies
import Whitefoot.FirstCaseSafety
import Whitefoot.FirstCaseProof.FactsClosure
import Whitefoot.FirstCaseProof.Segments
import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.FirstCaseDivisionStuck

/-!
# Controls of the safety statement

The three theorems of `Safety.lean` and what they ask are read at four points where the
answer is known.

- `firstCase_meets`: for the first concurrent case, whose safety and facts
  the kernel proves, the conclusions of the three theorems hold under every
  environment, exhaustion included.
- `zeroDivision_refused`: a division by a binding that holds 0 is refused, by
  OP-17's judgment of the division alone.
- `misreading_not_neverStuck`: a reader that reads the division as a row
  whose Domain is always accepts that program, and makes `NeverStuck` false.
- `bodyLocal_not_accepted`: a program that writes through a reference to a
  binding whose scope has ended has a step its states do not follow, and no
  judgment accepts it.
- `wrongOutcome_not_hostMeets`: a host that answers a call with a value of
  another type than its declaration's fails the trusted base's condition.
-/

namespace Kernel.SafetyControls

open ReadyArrivalsProof

/-! ## A reader with the first case's parameters -/

/-- Chapter 9 reads no type here, since no function is given to it. -/
local instance : TypeSys String where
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
case's parameters and part L8's symbolic code of it. It gives chapters 5, 7
and 9 no function, so their judgments accept whatever the code does. What
the states refuse of the code's operations is judged under `sp`. -/
def reader (c : SourceCodeK)
    (sp : SourceStateParams firstCaseStateSetting := stateParamsOf c.params c.source) : Reader where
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
  setting _ := firstCaseStateSetting
  stateParams _ := sp
  derives _ := firstCaseDerives
  history _ := ValidityDigest.ofTrace
  BodyTy := String
  bodyTyEq := inferInstance
  cells _ := secondCaseCells
  bodies _ := []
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
  stepStrand_of_rows (fun _ act => SiteCode.rowAt_base (c := ⟨c, []⟩) rfl _ act) env m s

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
  · intro ms ex _ x hx
    have plain : Machine.asStatements ((reader firstCaseCode).code program) = id := rfl
    rw [plain, List.map_id] at hx
    exact firstCaseArrivalsCovered env ms (execution_unordered ms ((executionFrom_start ms).mp ex)) x hx
  · intro m reach
    exact (safe m (reaches_nil reach)).2

/-! ## The trusted base of a program that takes nothing -/

/-- What the entry's condition asks of a signature with no parameter, no
requirement and no compared place, decided. -/
def entryTakesNothing (c : SourceCodeK)
    (sp : SourceStateParams firstCaseStateSetting := stateParamsOf c.params c.source) : Bool :=
  match (reader c sp).entrySig program with
  | some sig => sig.params.isEmpty && sig.contract.requires.isEmpty &&
      (let a := arrivalRead firstCaseStateSetting ValidityDigest.ofTrace referentBinding none []
        ((reader c sp).entryFrame program) ((reader c sp).startOf program {})
       comparedApart firstCaseStateSetting sig a.entry (entryFrame firstCaseStateSetting sig a).roots)
  | none => false

/-- The default environment is one the trusted base allows a program whose
entry takes nothing, that calls no host function and links no definition. -/
theorem trusted {c : SourceCodeK} {sp : SourceStateParams firstCaseStateSetting} (takes : entryTakesNothing c sp = true) :
    (reader c sp).TrustedBase (fun _ => True) program firstCaseEnv {} where
  entry := by
    refine ⟨?_, ?_⟩
    · unfold entryTakesNothing at takes
      split at takes
      · rename_i sig found
        simp only [Bool.and_eq_true, List.isEmpty_iff] at takes
        obtain ⟨⟨params, requires⟩, apart⟩ := takes
        refine ⟨sig, found, by rw [params]; rfl, ?_, apart, ?_, ?_⟩
        · intro x ty isRef mem
          rw [params] at mem
          cases mem
        · intro s mem
          rw [requires] at mem
          cases mem
        · intro x cl _ ty isRef mem
          rw [params] at mem
          cases mem
      · cases takes
    · refine ⟨List.nodup_nil, ⟨?_, ?_⟩, ⟨List.nodup_nil, ?_⟩, ?_, ?_, ⟨fun _ => 0, ?_⟩⟩
      · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
      · intro a mem
        have eq : a = (([], 0) : ActId) := List.mem_singleton.mp mem
        subst eq
        exact Nat.zero_lt_one
      · intro x mem
        exact absurd mem List.not_mem_nil
      · intro x mem
        exact absurd mem List.not_mem_nil
      · intro o ob found
        have none_ : (none : Option Obj) = some ob := found
        cases none_
      · intro o h v found
        have none_ : (none : Option Held) = some (.owned v) := found
        cases none_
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
      exact absurd mem List.not_mem_nil }

theorem zeroDivision_takesNothing : entryTakesNothing zeroDivisionCode undomained = true := by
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
    exact safe program zeroDivision_accepted (fun _ => True) firstCaseEnv {} (trusted zeroDivision_takesNothing) m
      (reaches_of_base (divisionAfter_reaches reached)) [] divisionDomainFails
      ((stepStrand_nil m []).trans (stuckFor_stop stuck))
  · cases stuck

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

end Kernel.SafetyControls
