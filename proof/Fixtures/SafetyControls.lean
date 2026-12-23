import Whitefoot.Safety
import Whitefoot.SafetyMachine
import Whitefoot.SecondCaseBodies
import Whitefoot.FirstCaseSafety
import Whitefoot.FirstCaseProof.FactsClosure
import Whitefoot.FirstCaseProof.Division
import Whitefoot.FirstCaseDivisionStuck

/-!
# Controls of the safety statement

The three theorems of `Safety.lean` are read at three points where the
answer is known.

- `firstCase_meets`: for the first concurrent case, whose safety and facts
  the kernel proves, the conclusions of the three theorems hold under every
  environment, exhaustion included.
- `misreading_not_neverStuck`: a reader whose views leave the bodies out, so
  that it accepts a division by an unguarded shared state, makes `NeverStuck`
  false. `UnguardedDivisionRefused` proves that OP-17's judgment refuses that
  division.
- `wrongOutcome_not_hostMeets`: a host that answers a call with a value of
  another type than its declaration's fails the trusted base's condition.
-/

namespace Kernel.SafetyControls

open ReadyArrivalsProof

/-! ## A reader with the first case's parameters -/

/-- Chapter 9 reads no type here, since no function is given to it. -/
local instance : TypeSys String where
  values _ _ := True
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none

local instance : ContractReads Unit := ⟨fun _ => []⟩

/-- The program both readers are asked about: its records are the unguarded
division's source. -/
def program : SourceProgram where
  stdRoot := ["std"]
  main := .graph []
  records := [(([], "main.wf"), .source, unguardedDivisionBytes)]

/-- The reader that reads every program as the code `c`, over the first
case's parameters and part L8's symbolic code of it. It gives chapters 5, 7
and 9 no function, and no rejection of an operation's domain, so their
judgments accept whatever the code does. -/
def reader (c : SourceCodeK) : Reader where
  source _ := c.source
  params _ := c.params
  sites _ := []
  modules _ := { host := {}, stdRoot := ["std"], graphs := [], records := [], main := .graph [] }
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
  views _ := SiteCode.views ⟨c, []⟩
  certified _ := []
  setting _ := firstCaseStateSetting
  stateParams _ := stateParamsOf c.params c.source
  derives _ := firstCaseDerives
  history _ := fun _ => ()
  stateRejections _ _ := []
  OwnTy := String
  ownTyEq := inferInstance
  cells _ := secondCaseCells
  bodies _ := []
  answers _ _ _ _ := false
  CallTy := String
  callTyEq := inferInstance
  callTypes := inferInstance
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
  stepStrand_of_rows (fun _ act => SiteCode.rowAt_base (c := ⟨c, []⟩) (by simp [SiteCode.siteAt]) act) env m s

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
  · intro ms ex x hx
    exact firstCaseArrivalsCovered env ms (execution_unordered ms ((executionFrom_start ms).mp ex)) x hx
  · intro m reach
    exact (safe m (reaches_nil reach)).2

/-! ## The trusted base of a program that takes nothing -/

/-- What the entry's condition asks of a signature with no parameter, no
requirement and no compared place, decided. -/
def entryTakesNothing (c : SourceCodeK) : Bool :=
  match (reader c).entrySig program with
  | some sig => sig.params.isEmpty && sig.contract.requires.isEmpty &&
      (let a := arrivalRead firstCaseStateSetting (fun _ => ()) referentBinding none []
        ((reader c).entryFrame program) ((reader c).startOf program {})
       comparedApart firstCaseStateSetting sig a.entry (entryFrame firstCaseStateSetting sig a).roots)
  | none => false

/-- The default environment is one the trusted base allows a program whose
entry takes nothing, that calls no host function and links no definition. -/
theorem trusted {c : SourceCodeK} (takes : entryTakesNothing c = true) :
    (reader c).TrustedBase (fun _ => True) program firstCaseEnv {} where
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
    intro r _ _ same
    refine ⟨fun pt given => absurd (congrFun same pt) given, fun fn f found => ?_⟩
    have none_ : (none : Option (Fn String Unit)) = some f := found
    cases none_
  definitions := by
    intro m₀ m s₀ s st₀ st f₀ f fn sig ty written _ entry
    cases entry
  choice := by
    intro o n taken
    cases taken

/-! ## A reader that accepts too much -/

/-- The rejections of a symbolic code's loop headers, decided over its
table. -/
def headersPass {σ : StateSetting} (c : SrcCode σ) (derives : State σ → Obligation → Bool) : Bool :=
  c.table.all fun x =>
    match x.2 with
    | .header e eacts h =>
      match stateAt c derives e with
      | some est => (headerRejection derives h (SymCode.formed c x.1) (est.applyAll eacts)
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

theorem unguarded_modules : isAccept (Modules.check (reader unguardedDivisionCode).moduleParams 1
    (fun _ => none) [] (reader unguardedDivisionCode).instances (fun _ => false)
    ((reader unguardedDivisionCode).modules program)) = true := by
  decide +kernel

theorem unguarded_record : (canonical unguardedDivisionTree unguardedDivisionBytes &&
    (giveFailures unguardedDivisionTree).isEmpty) = true := by
  decide +kernel

/-- Chapter 8's own checks of the unguarded division's symbolic code, whose
one missing requirement is the division's domain. -/
theorem unguarded_states :
    ((incompleteFlow firstCaseParams unguardedDivisionCode.source (codeSym unguardedDivisionCode)
        (statesOf (codeSym unguardedDivisionCode) firstCaseDerives)).isEmpty &&
      (missingCalls firstCaseParams (stateParamsOf firstCaseParams unguardedDivisionCode.source)
        unguardedDivisionCode.source (codeSym unguardedDivisionCode)).isEmpty &&
      (unformedCalls (codeSym unguardedDivisionCode)
        (statesOf (codeSym unguardedDivisionCode) firstCaseDerives)).isEmpty &&
      headersPass (codeSym unguardedDivisionCode) firstCaseDerives &&
      (callRejections (codeSym unguardedDivisionCode) firstCaseDerives).isEmpty &&
      (sourceRejections firstCaseParams unguardedDivisionCode.source firstCaseTyping).isEmpty) = true := by
  decide +kernel

theorem unguarded_accepted : (reader unguardedDivisionCode).Accepts program := by
  have states := unguarded_states
  simp only [Bool.and_eq_true, List.isEmpty_iff] at states
  obtain ⟨⟨⟨⟨⟨flow, missing⟩, unformed⟩, headers⟩, requirements⟩, contexts⟩ := states
  have record := unguarded_record
  simp only [Bool.and_eq_true, List.isEmpty_iff] at record
  exact {
    binds := rfl
    records := by
      intro r mem
      have eq : r = (([], "main.wf"), RecordKind.source, unguardedDivisionBytes) := List.mem_singleton.mp mem
      subst eq
      obtain ⟨toks, derived⟩ := unguardedDivisionParses
      exact ⟨unguardedDivisionTree, toks, derived, record.1, record.2⟩
    modules := eq_accept unguarded_modules
    ownership := rfl
    calls := by
      intro f mem
      exact absurd mem List.not_mem_nil
    complete := ⟨flow, missing, unformed⟩
    headers := headersAccepted headers
    requirements := requirements
    states := rfl
    contexts := contexts
    certificates := by
      intro l mem
      exact absurd mem List.not_mem_nil }

theorem unguarded_takesNothing : entryTakesNothing unguardedDivisionCode = true := by
  decide +kernel

/-- `NeverStuck` is false of a reader that accepts the unguarded division:
an execution of it divides by zero. -/
theorem misreading_not_neverStuck : ¬ (reader unguardedDivisionCode).NeverStuck := by
  intro safe
  obtain ⟨m, _, _, reach, _, _, _, _, stuck⟩ := unguardedDivisionStuck
  exact safe program unguarded_accepted (fun _ => True) firstCaseEnv {} (trusted unguarded_takesNothing) m
    (reaches_of_base reach) [0] divisionDomainFails ((stepStrand_nil m [0]).trans stuck)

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
    ¬ HostMeets permits firstCaseStateSetting (fun _ => ()) readDeclaration arguments inputTy OneCall.mk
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
