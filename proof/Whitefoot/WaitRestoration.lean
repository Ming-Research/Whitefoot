import Whitefoot.FirstCase

/-! Candidate waiting judgment for the draft. The source view supplies named
conditions, signatures and facts about places and atomic exits. These are
proof inputs, independent of the absence of an all-wait machine. -/

namespace Kernel.WaitRestoration

structure ConditionName where
  stateType : String
  name : String
  deriving DecidableEq

abbrev Condition := List Owned → Owned → Bool
abbrev Conditions := ConditionName → Option Condition
abbrev StateChange := Owned → Owned → Prop

structure Duty where
  place : Place
  condition : ConditionName
  deriving DecidableEq

inductive Guard where
  | none
  | condition (name : ConditionName) (test : Condition)
  | helper
  | word

def GuardAdmitted (decls : Conditions) (stateType : String) : Guard → Prop
  | .none => True
  | .condition n test => n.stateType = stateType ∧ decls n = some test
  | .helper | .word => False

def GuardEntry (decls : Conditions) (stateType : String) (guard : Guard)
    (owing : List Duty) : Prop :=
  GuardAdmitted decls stateType guard ∧ (match guard with | .none => True | _ => owing = [])

def Keeps (test : Condition) (change : StateChange) : Prop :=
  ∀ args a b, change a b → test args a = true → test args b = true

def Establishes (test : Condition) (change : StateChange) : Prop :=
  ∀ args a b, change a b → test args b = true

def Carries (stable : Place → Prop) (before after : List Duty) : Prop :=
  ∀ d ∈ before, d ∈ after ∧ stable d.place

def Creation (decls : Conditions) (stateType : String) (p : Place) (value : Owned)
    (after : List Duty) : Prop :=
  ∀ n test, n.stateType = stateType → decls n = some test →
    (∀ args, test args value = true) ∨ ⟨p, n⟩ ∈ after

/-- One outgoing edge of an atomic block, with its permitted change of state. -/
def AtomicExit (decls : Conditions) (stable : Place → Prop) (stateType : String)
    (p : Place) (change : StateChange) (before after : List Duty) : Prop :=
  (∀ n test, n.stateType = stateType → decls n = some test →
    Keeps test change ∨ ⟨p, n⟩ ∈ after) ∧
  ∀ d ∈ before, stable d.place ∧ (d ∈ after ∨
    (d.place = p ∧ d.condition.stateType = stateType ∧
      ∃ test, decls d.condition = some test ∧ Establishes test change))

def Join (owing : List Duty) : Prop := owing = []

/-- Actual places and corresponding parameter places of a starting call. -/
abbrev ValueArguments := List (Place × Place)

def Transfer (sameObject : Place → Place → Prop) (args : ValueArguments) (sent received : Duty) : Prop :=
  sent.condition = received.condition ∧ ∃ q, (q, received.place) ∈ args ∧ sameObject sent.place q

/-- The list of transfers accounts for the child's entry duties and removes
exactly those duties from the starter. Remaining places stay stable. -/
def Start (sameObject : Place → Place → Prop) (stable : Place → Prop)
    (args : ValueArguments) (transfers : List (Duty × Duty))
    (before after childEntry : List Duty) : Prop :=
  before.Perm (after ++ transfers.map Prod.fst) ∧
  childEntry.Perm (transfers.map Prod.snd) ∧
  (∀ d ∈ after, stable d.place) ∧
  ∀ pair ∈ transfers, Transfer sameObject args pair.1 pair.2

/-- An ordinary call uses the callee's signature in the caller's places.
`retained` are duties the callee did not take responsibility for. -/
def Call (stable : Place → Prop) (mayWaitInternally : Bool)
    (retained required returned before after : List Duty) : Prop :=
  before.Perm (retained ++ required) ∧ after.Perm (retained ++ returned) ∧
  (mayWaitInternally = true → retained = []) ∧ ∀ d ∈ retained, stable d.place

inductive Action where
  | flow
  | create (stateType : String) (p : Place) (value : Owned)
  | guard (stateType : String) (guard : Guard)
  | atomicExit (stateType : String) (p : Place) (change : StateChange)
  | join
  | start (args : ValueArguments) (transfers : List (Duty × Duty)) (childEntry : List Duty)
  | call (mayWaitInternally : Bool) (retained required returned : List Duty)
  | leave (exported : List Duty)

def Action.Passes (decls : Conditions) (stable : Place → Prop)
    (sameObject : Place → Place → Prop) (before after : List Duty) : Action → Prop
  | .flow => Carries stable before after
  | .create ty p value => Carries stable before after ∧ Creation decls ty p value after
  | .guard ty guard => Carries stable before after ∧ GuardEntry decls ty guard before
  | .atomicExit ty p change => AtomicExit decls stable ty p change before after
  | .join => Join before
  | .start args transfers childEntry => Start sameObject stable args transfers before after childEntry
  | .call wait retained required returned => Call stable wait retained required returned before after
  | .leave exported => before.Perm exported ∧ after = []

/-- The proposed source view. A flow edge carries all incoming duties, which
also requires a merged point to account for the duties from each incoming edge. -/
structure Judgment (P : Type) where
  conditions : Conditions
  owing : P → List Duty
  edges : List (P × P × Action)
  stable : P → P → Place → Prop
  sameObject : P → Place → Place → Prop

def Judgment.Passes {P : Type} (view : Judgment P) (entry : P) : Prop :=
  view.owing entry = [] ∧ ∀ a b action, (a, b, action) ∈ view.edges →
    action.Passes view.conditions (view.stable a b) (view.sameObject a) (view.owing a) (view.owing b)

/-- Which action a row needs in the proposed source view. `leave` covers
activation replacement as well as return, with export settled by its signature. -/
def Action.Matches {P : Type} (action : Action) : Control P → Prop
  | .create .shared _ v p _ => ∃ ty, action = .create ty p v
  | .atomicBegin _ header _ => ∃ ty g, action = .guard ty g ∧ header.words = [] ∧
    (g = .none → header.test [] = .result true)
  | .atomicEnd _ => ∃ ty p change, action = .atomicExit ty p change
  | .join _ | .joinOne _ _ => action = .join
  | .start _ _ _ _ => ∃ args transfers childEntry, action = .start args transfers childEntry
  | .call _ _ _ _ => ∃ wait retained needs gives, action = .call wait retained needs gives
  | .ret _ | .tail _ _ _ => ∃ exported, action = .leave exported
  | _ => action = .flow

/-- A coverage obligation on the adapter. Rows executed in running frames
have a corresponding edge. The source view must also justify the edge's
successor, guard, state change, handle facts and signature substitution. -/
def RowsCovered {C P : Type} [Code C P] (c : C) (view : Judgment P) : Prop :=
  ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, st.completed = false → st.pending = [] → st.mode = .run →
    ∀ f ∈ st.frames.head?, ∀ store events ctl,
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl →
      ∃ b action, (f.point, b, action) ∈ view.edges ∧ action.Matches ctl

/-- Candidate SAFE-4. `viewSound` comprises the source adapter's remaining
correspondence obligations: actual outgoing edges, declared condition tests,
state changes (including supplied definitions), stable places, same-object
facts and call boundaries. It must be established separately. -/
def Safe4 {C P : Type} [Code C P] (c : C) (view : Judgment P) (viewSound : Prop) : Prop :=
  view.Passes (Code.entry c) → RowsCovered c view → viewSound → (∀ env, SafeRuns c env) →
  ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m → ¬ AllWait c env.unordered m

end Kernel.WaitRestoration
