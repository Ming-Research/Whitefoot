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
  | .guard ty g => Carries stable before after ∧ GuardEntry decls ty g before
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
  callDuties : P → P → List Duty × List Duty
  returnDuties : P → List Duty
  mayWaitInternally : P → Bool

def Judgment.Passes {P : Type} (view : Judgment P) (entry : P) : Prop :=
  view.owing entry = [] ∧ ∀ a b action, (a, b, action) ∈ view.edges →
    action.Passes view.conditions (view.stable a b) (view.sameObject a) (view.owing a) (view.owing b)

/-- Which action a row needs in the proposed source view. `leave` covers
activation replacement as well as return, with export settled by its signature. -/
def Action.Matches {P : Type} (view : Judgment P) (a b : P) (action : Action) (ctl : Control P) : Prop :=
  let continues (next : P) := b = next ∧ view.returnDuties b = view.returnDuties a ∧
    view.mayWaitInternally b = view.mayWaitInternally a
  match ctl with
  | .create .shared _ v p next => continues next ∧ ∃ ty, action = .create ty p v
  | .atomicBegin _ header next => continues next ∧ ∃ ty g, action = .guard ty g ∧ header.words = [] ∧
      (g = .none → header.test [] = .result true) ∧ (g ≠ .none → view.mayWaitInternally a = true)
  | .atomicEnd next => continues next ∧ ∃ ty p change, action = .atomicExit ty p change
  | .join next | .joinOne _ next => continues next ∧ action = .join ∧ view.mayWaitInternally a = true
  | .start entry _ _ next => continues next ∧ ∃ args transfers, action = .start args transfers (view.owing entry)
  | .call entry _ _ resume => continues resume ∧ (view.mayWaitInternally entry = true → view.mayWaitInternally a = true) ∧
      ∃ retained, action = .call (view.mayWaitInternally entry) retained
        (view.callDuties a entry).1 (view.callDuties a entry).2
  | .ret _ => action = .leave (view.returnDuties a)
  | .tail _ _ _ => action = .leave []
  | .goto next | .create _ _ _ _ next | .share _ _ next | .close _ _ next | .scopeExit _ _ next
  | .overlap _ _ next | .host _ _ _ _ _ next | .input _ next => continues next ∧ action = .flow
  | .endExecution _ _ _ => action = .flow

/-- A coverage obligation on the adapter. Rows executed in running frames
have a corresponding edge. The source view must also justify the edge's
successor, guard, state change, handle facts and signature substitution. -/
def RowsCovered {C P : Type} [Code C P] (c : C) (view : Judgment P) : Prop :=
  ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, st.completed = false → st.pending = [] → st.mode = .run →
    ∀ f ∈ st.frames.head?, ∀ store events ctl,
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl →
      ∃ b action, (f.point, b, action) ∈ view.edges ∧ action.Matches view f.point b ctl

def stateValue {P : Type} (m : Machine P) (o : ObjId) : Option Owned :=
  match m.store.get? ⟨.state o, []⟩ with
  | some (.owned v) => some v
  | _ => none

/-- The source facts that require a model of typed places and guard operands. -/
structure Interpretation (P : Type) where
  place : Store → ActId → Place → Place
  stateType : ObjId → Option String
  guardArguments : P → ActId → Store → List Owned

private def activeRow {C P : Type} [Code C P] (c : C) (m : Machine P)
    (s : StrandId) (f : Frame P) (ctl : Control P) : Prop :=
  ∃ st store events, m.strand? s = some st ∧ st.frames.head? = some f ∧
    st.pending = [] ∧ st.mode = .run ∧
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl

private def heldBy {P : Type} (m : Machine P) (s : StrandId) (o : ObjId) : Prop :=
  ∃ st, m.strand? s = some st ∧ o ∈ st.holding

private def handleAt {P : Type} (meaning : Interpretation P) (s : Store) (act : ActId)
    (p : Place) (o : ObjId) : Prop :=
  s.get? (meaning.place s act p) = some (.owned (.handle o))

/-- The substituted signature lists the same duties in parameter order.
Each entry resolves to the same object on either side of the call. -/
private def dutiesAgree {P : Type} (meaning : Interpretation P)
    (caller callee : Store) (parentAct childAct : ActId) (actual formal : List Duty) : Prop :=
  actual.length = formal.length ∧ ∀ pair ∈ actual.zip formal, pair.1.condition = pair.2.condition ∧
    ∃ o, handleAt meaning caller parentAct pair.1.place o ∧ handleAt meaning callee childAct pair.2.place o

/-- The proposed view must establish each of these local obligations over
L12. No field is a progress assumption. -/
structure ModelAgreement {C P : Type} [Code C P] (c : C) (view : Judgment P)
    (meaning : Interpretation P) : Prop where
  rows : RowsCovered c view
  aliases : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, ∀ f ∈ st.frames.head?, ∀ p q, view.sameObject f.point p q →
      ∃ o, handleAt meaning m.store f.act p o ∧ handleAt meaning m.store f.act q o
  stable : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ st f, m.strand? s = some st → f ∈ st.frames.head? →
    ∀ b action, (f.point, b, action) ∈ view.edges →
    ∀ st' f', m'.strand? s = some st' → f' ∈ st'.frames → f'.act = f.act → f'.point = b →
    ∀ p, view.stable f.point b p →
      m.store.get? (meaning.place m.store f.act p) = m'.store.get? (meaning.place m'.store f.act p)
  guards : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, ∀ f ∈ st.frames.head?, ∀ o h next,
    st.mode = .atomic o h [] next →
    ∀ ty n test, (f.point, next, .guard ty (.condition n test)) ∈ view.edges →
      meaning.stateType o = some ty ∧
      ∃ v reads, stateValue m o = some v ∧
        evalTest [o] (h.test []) m.store [] = .ok (test (meaning.guardArguments f.point f.act m.store) v, reads)
  transfers : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ f entry args dest next, activeRow c m s f (.start entry args dest next) →
    ∀ actuals owed, (f.point, next, .start actuals owed (view.owing entry)) ∈ view.edges →
    ∀ pair ∈ actuals, ∃ o name,
      handleAt meaning m.store f.act pair.1 o ∧
      (name, .owned (.handle o)) ∈ args ∧
      meaning.place m'.store (f.origin ++ [(m.counts f.origin).started], 0) pair.2 =
        Place.binding (f.origin ++ [(m.counts f.origin).started], 0) name
  calls : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ f entry args dest resume, activeRow c m s f (.call entry args dest resume) →
      dutiesAgree meaning m.store m'.store f.act (f.origin, (m.counts f.origin).acts)
        (view.callDuties f.point entry).1 (view.owing entry) ∧
      dutiesAgree meaning m.store m'.store f.act (f.origin, (m.counts f.origin).acts)
        (view.callDuties f.point entry).2 (view.returnDuties entry)
  creations : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ f walk v dest next, activeRow c m s f (.create .shared walk v dest next) →
    ∀ ty, (f.point, next, .create ty dest v) ∈ view.edges →
      meaning.stateType (f.origin, (m.counts f.origin).creations) = some ty
  atomicExits : ∀ (env : Env) before acquired held after s o,
    Reaches c env.unordered (Machine.start c) before → stepBy c env.unordered before s = some acquired →
    ¬ heldBy before s o → heldBy acquired s o →
    Reaches c env.unordered acquired held → heldBy held s o →
    (∀ e ∈ stepEvents acquired held, e.strand = s → e.kind ≠ .atomicEnd o) →
    stepBy c env.unordered held s = some after →
    ∀ f next, activeRow c held s f (.atomicEnd next) →
    ∀ ty p change, (f.point, next, .atomicExit ty p change) ∈ view.edges →
      meaning.stateType o = some ty ∧
      handleAt meaning held.store f.act p o ∧
      ∃ old new, stateValue before o = some old ∧ stateValue after o = some new ∧ change old new
  unheldWritesKeep : ∀ (env : Env) m m' src o old new,
    Reaches c env.unordered (Machine.start c) m → stepAt c env.unordered m src = some m' →
    (∀ s, ¬ heldBy m s o ∧ ¬ heldBy m' s o) →
    stateValue m o = some old → stateValue m' o = some new →
    ∀ n test, meaning.stateType o = some n.stateType → view.conditions n = some test →
      ∀ args, test args old = true → test args new = true
  finalReturns : ∀ (env : Env) m s f vs,
    Reaches c env.unordered (Machine.start c) m → activeRow c m s f (.ret vs) →
    (∀ st, m.strand? s = some st → st.frames = [f]) → view.returnDuties f.point = []

/-- Candidate SAFE-4. The agreement accounts for shared effects through
checked atomic exits or preservation by unheld writes. It also links the
guard tests, started arguments and source edges to the machine. -/
def Safe4 {C P : Type} [Code C P] (c : C) (view : Judgment P) (meaning : Interpretation P) : Prop :=
  view.Passes (Code.entry c) → ModelAgreement c view meaning → (∀ env, SafeRuns c env) →
  ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m → ¬ AllWait c env.unordered m

end Kernel.WaitRestoration
