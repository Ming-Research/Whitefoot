import Whitefoot.FirstCase
import Whitefoot.CallStatements

/-! Candidate waiting judgment for the specification. The source view supplies named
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

/-- Source waiting operations [WAIT-1, WAIT-3, SHARE-2]. The optional
overlap scheduler can also join members, including inside an atomic block. -/
def ControlMayWait {P : Type} (waits : P → Bool) : Control P → Prop
  | .atomicBegin .. | .join .. | .joinOne .. | .start .. | .endExecution .. => True
  | .call entry .. | .tail entry .. => waits entry = true
  | .host _ _ wait _ _ _ => wait = true
  | _ => False

/-- Which action a row needs in the proposed source view. `leave` covers
activation replacement as well as return, with export settled by its signature. -/
def Action.Matches {P : Type} (view : Judgment P) (hasWhen : P → Bool)
    (a b : P) (action : Action) (ctl : Control P) : Prop :=
  let continues (next : P) := b = next ∧ view.returnDuties b = view.returnDuties a ∧
    view.mayWaitInternally b = view.mayWaitInternally a
  (ControlMayWait view.mayWaitInternally ctl → view.mayWaitInternally a = true) ∧
  match ctl with
  | .create .shared _ v p next => continues next ∧ ∃ ty, action = .create ty p v
  | .atomicBegin _ header next => continues next ∧ ∃ ty g, action = .guard ty g ∧ header.words = [] ∧
      (g = .none → hasWhen a = false ∧ header.test [] = .result true) ∧
      (hasWhen a = false → g = .none)
  | .atomicEnd next => continues next ∧ ∃ ty p change, action = .atomicExit ty p change
  | .join next | .joinOne _ next => continues next ∧ action = .join
  | .start entry _ _ next _ => continues next ∧ ∃ args transfers, action = .start args transfers (view.owing entry)
  | .call entry _ _ resume => continues resume ∧
      ∃ retained, action = .call (view.mayWaitInternally entry) retained
        (view.callDuties a entry).1 (view.callDuties a entry).2
  | .ret _ => action = .leave (view.returnDuties a)
  | .tail entry _ _ => action = .leave [] ∧ view.mayWaitInternally entry = view.mayWaitInternally a ∧
      view.returnDuties entry = view.returnDuties a
  | .overlap members _ next => continues next ∧ action = .flow ∧
      ∀ member ∈ members, view.mayWaitInternally member.1 = false
  | .goto next | .create _ _ _ _ next | .share _ _ next | .close _ _ next | .scopeExit _ _ next
  | .host _ _ _ _ _ next | .input _ next => continues next ∧ action = .flow
  | .endExecution _ _ _ _ => action = .flow

/-- The presence of a guard is read from the statement before its test is
evaluated into a header. -/
def sourceHasWhen (src : Source) (pt : SourcePt) : Bool :=
  ((src.fn? pt.fn).bind fun f => posInfo f pt.pos).any fun info => (atomicGuard? info.stmt).isSome

/-- A coverage obligation on the adapter. Rows executed in running frames
have a corresponding edge. The source view must also justify the edge's
successor, guard, state change, handle facts and signature substitution. -/
def RowsCovered {C P : Type} [Code C P] (c : C) (view : Judgment P) (hasWhen : P → Bool) : Prop :=
  ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, st.completed = false → st.pending = [] → st.mode = .run →
    ∀ f ∈ st.frames.head?, ∀ store events ctl,
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl →
      ∃ b action, (f.point, b, action) ∈ view.edges ∧ action.Matches view hasWhen f.point b ctl

def stateValue {P : Type} (m : Machine P) (o : ObjId) : Option Owned :=
  match m.store.get? ⟨.state o, []⟩ with
  | some (.owned v) => some v
  | _ => none

/-- Facts about typed places and guards for the execution rows.
`SourceModelAgreement` sets `hasWhen` from the source. -/
structure Interpretation (P : Type) where
  place : Store → ActId → Place → Place
  stateType : ObjId → Option String
  guardArguments : P → ActId → Store → List Owned
  hasWhen : P → Bool

private def activeRow {C P : Type} [Code C P] (c : C) (m : Machine P)
    (s : StrandId) (f : Frame P) (ctl : Control P) : Prop :=
  ∃ st store events, m.strand? s = some st ∧ st.frames.head? = some f ∧
    st.pending = [] ∧ st.mode = .run ∧
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store events ctl

private def heldBy {P : Type} (m : Machine P) (s : StrandId) (o : ObjId) : Prop :=
  ∃ st, m.strand? s = some st ∧ o ∈ st.holding

private def placeValue {P : Type} (meaning : Interpretation P) (store : Store) (act : ActId)
    (p : Place) : Option Held :=
  store.get? (meaning.place store act p)

private def handleAt {P : Type} (meaning : Interpretation P) (store : Store) (act : ActId)
    (p : Place) (o : ObjId) : Prop :=
  placeValue meaning store act p = some (.owned (.handle o))

private def keepsPlace {P : Type} (meaning : Interpretation P) (before after : Store)
    (act : ActId) (p : Place) : Prop :=
  meaning.place before act p = meaning.place after act p ∧
    placeValue meaning before act p = placeValue meaning after act p

private def keepsDutyPlaces {P : Type} (meaning : Interpretation P) (before after : Store)
    (act : ActId) (duties : List Duty) : Prop :=
  ∀ d ∈ duties, keepsPlace meaning before after act d.place

/-- The corresponding child's parameter actually contains the argument's
handle after the start has bound all its arguments. -/
def StartedArgument {P : Type} (meaning : Interpretation P) (before after : Store)
    (parentAct childAct : ActId) (args : List (String × Held)) (pair : Place × Place) : Prop :=
  ∃ o name, handleAt meaning before parentAct pair.1 o ∧
    (name, .owned (.handle o)) ∈ args ∧
    meaning.place after childAct pair.2 = Place.binding childAct name ∧
    handleAt meaning after childAct pair.2 o

/-- The substituted signature lists the same duties in parameter order.
Each entry resolves to the same object on either side of the call. -/
private def dutiesAgree {P : Type} (meaning : Interpretation P)
    (caller callee : Store) (parentAct childAct : ActId) (actual formal : List Duty) : Prop :=
  actual.length = formal.length ∧ ∀ pair ∈ actual.zip formal, pair.1.condition = pair.2.condition ∧
    ∃ o, handleAt meaning caller parentAct pair.1.place o ∧ handleAt meaning callee childAct pair.2.place o

/-- A returned duty reaches either an actual result destination or a
caller place whose handle remains in place through the return step. -/
private def returnedDutiesAgree {P : Type} (meaning : Interpretation P)
    (before after : Store) (caller callee : Frame P) (dests : List Place)
    (actual formal : List Duty) : Prop :=
  dutiesAgree meaning after before caller.act callee.act actual formal ∧
  ∀ d ∈ actual, (∃ dest ∈ dests, dest.covers (meaning.place after caller.act d.place) = true) ∨
    keepsPlace meaning before after caller.act d.place

private def callerSuspended {P : Type} (m : Machine P) (s : StrandId) (caller : Frame P) : Prop :=
  ∃ st, m.strand? s = some st ∧ caller ∈ st.frames.tail

/-- An overlap site executed in order keeps its continuation below the
member frames on the same strand. -/
def inOrderMemberAbove {P : Type} (m : Machine P) (st : Strand P) (caller : Frame P) : Prop :=
  ∃ above member rest key, st.frames = above ++ member :: caller :: rest ∧
    m.members.lookup member.origin = some key ∧ key.origin = caller.origin ∧ key.taken = false

private def excludesSourceWaits {P : Type} (st : Strand P) : Prop :=
  st.holding ≠ [] ∨ st.member = true

/-- The proposed view must establish each of these local obligations over
L12. No field is a progress assumption. -/
structure ModelAgreement {C P : Type} [Code C P] (c : C) (view : Judgment P)
    (meaning : Interpretation P) : Prop where
  rows : RowsCovered c view meaning.hasWhen
  aliases : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, ∀ f ∈ st.frames.head?, ∀ p q, view.sameObject f.point p q →
      ∃ o, handleAt meaning m.store f.act p o ∧ handleAt meaning m.store f.act q o
  stable : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ st f, m.strand? s = some st → f ∈ st.frames.head? →
    ∀ b action, (f.point, b, action) ∈ view.edges →
    ∀ st' f', m'.strand? s = some st' → f' ∈ st'.frames → f'.act = f.act → f'.point = b →
    ∀ p, view.stable f.point b p →
      keepsPlace meaning m.store m'.store f.act p
  /-- Starting a guard can perform row accesses while the active frame
  remains at the same point, and the end of a host wait writes the outcome
  while its frame, which the call moved to the point it resumes at, remains
  there. The duties at that point stay with it through these steps and any
  steps before it advances. -/
  pausedStable : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ st f st' f', m.strand? s = some st → st.frames.head? = some f →
    m'.strand? s = some st' → st'.frames.head? = some f' →
    f'.act = f.act → f'.point = f.point →
      keepsDutyPlaces meaning m.store m'.store f.act (view.owing f.point)
  /-- In-order members keep the continuation's duties through their steps,
  including the return that resumes it. The entry step is an ordinary
  carried edge checked by `stable`. -/
  inOrderStable : ∀ (env : Env) m m' src, Reaches c env.unordered (Machine.start c) m →
    stepAt c env.unordered m src = some m' →
    ∀ st ∈ m.strands, ∀ caller, inOrderMemberAbove m st caller →
      keepsDutyPlaces meaning m.store m'.store caller.act (view.owing caller.point)
  /-- A live strand's top frame keeps its duty places through another
  strand's step or a host step, including production for its own call. -/
  interleavedStable : ∀ (env : Env) m m' src, Reaches c env.unordered (Machine.start c) m →
    stepAt c env.unordered m src = some m' →
    ∀ st ∈ m.strands, st.completed = false → src ≠ .strand st.id → ∀ f ∈ st.frames.head?,
      keepsDutyPlaces meaning m.store m'.store f.act (view.owing f.point)
  /-- A successor's duties survive every step while its releases are pending,
  including any further work those releases queue [STOR-3, EXEC-6]. -/
  pendingStable : ∀ (env : Env) m m' src, Reaches c env.unordered (Machine.start c) m →
    stepAt c env.unordered m src = some m' →
    ∀ st ∈ m.strands, st.pending ≠ [] → ∀ f ∈ st.frames.head?,
      keepsDutyPlaces meaning m.store m'.store f.act (view.owing f.point)
  /-- An atomic block or a scheduled member has no source waiting operation
  [SHARE-2, PAR-1, PAR-2]. Calls read the callee's waiting signature. -/
  restrictedRows : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ s st f ctl, m.strand? s = some st → excludesSourceWaits st → activeRow c m s f ctl →
      ¬ ControlMayWait view.mayWaitInternally ctl
  /-- An exit from a held block completes it before the holding strand can
  complete. Neither a holder nor a member enters an atomic or host wait. -/
  restrictedModes : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, (st.holding ≠ [] → st.completed = false) ∧
      (excludesSourceWaits st → match st.mode with | .run | .joining .. => True | _ => False)
  /-- All joins lead down the finite strand tree. A holder or member can join
  only members that it started for an optional overlap site [WAIT-2, WAIT-3]. -/
  joinTargets : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, ∀ ids cells next, st.mode = .joining ids cells next → ∀ i ∈ ids,
      st.id.length < i.length ∧
        (excludesSourceWaits st → ∃ member, m.strand? i = some member ∧
          member.member = true ∧ member.starter = st.id)
  guards : ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m →
    ∀ st ∈ m.strands, ∀ f ∈ st.frames.head?, ∀ o h next,
    st.mode = .atomic o h [] next →
    ∀ ty n test, (f.point, next, .guard ty (.condition n test)) ∈ view.edges →
      meaning.stateType o = some ty ∧
      ∃ v reads, stateValue m o = some v ∧
        evalTest (h.held o) (h.test []) m.store [] = .ok (test (meaning.guardArguments f.point f.act m.store) v, reads)
  transfers : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ f entry args dest next walk, activeRow c m s f (.start entry args dest next walk) →
    ∀ actuals owed, (f.point, next, .start actuals owed (view.owing entry)) ∈ view.edges →
    ∀ pair ∈ actuals,
      StartedArgument meaning m.store m'.store f.act (f.origin ++ [(m.counts f.origin).started], 0) args pair
  /-- Input duties agree at entry. A prefix keeps the same caller suspended
  even if the callee replaces its activation. Output duties agree when the
  return pops that callee and writes the results [FN-1, FN-10]. -/
  calls : ∀ (env : Env) m entered s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some entered →
    ∀ f entry args dest resume, activeRow c m s f (.call entry args dest resume) →
      let caller := { f with point := resume }
      let signature := view.callDuties f.point entry
      let retains (after : Store) := ∀ retained,
        (f.point, resume, .call (view.mayWaitInternally entry) retained signature.1 signature.2) ∈ view.edges →
          keepsDutyPlaces meaning m.store after f.act retained
      dutiesAgree meaning m.store entered.store f.act (f.origin, (m.counts f.origin).acts)
        signature.1 (view.owing entry) ∧
      ∀ sources current, Confluence.Path (stepAt c env.unordered) entered sources current →
        OnReturnPath c env.unordered entered sources current (fun u _ _ => callerSuspended u s caller) →
        callerSuspended current s caller → retains current.store ∧
        ∀ st callee rest results after, current.strand? s = some st → st.frames = callee :: caller :: rest →
          activeRow c current s callee (.ret results) → stepBy c env.unordered current s = some after →
          view.returnDuties callee.point = view.returnDuties entry ∧ retains after.store ∧
          returnedDutiesAgree meaning current.store after.store caller callee (callee.dests.map st.reached)
            signature.2 (view.returnDuties callee.point)
  creations : ∀ (env : Env) m m' s, Reaches c env.unordered (Machine.start c) m →
    stepBy c env.unordered m s = some m' →
    ∀ f walk v dest next, activeRow c m s f (.create .shared walk v dest next) →
    ∀ ty, (f.point, next, .create ty dest v) ∈ view.edges →
      let o := (f.origin, (m.counts f.origin).creations)
      ∃ st, m.strand? s = some st ∧ meaning.place m'.store f.act dest = st.reached dest ∧
        handleAt meaning m'.store f.act dest o ∧ meaning.stateType o = some ty ∧ stateValue m' o = some v
  /-- Every annotated exit of an executed atomic row ends a continuous
  hold of the object named by the responsible place. The change relates
  that object's state at acquisition to its state after the exit. -/
  atomicExits : ∀ (env : Env) held after s, Reaches c env.unordered (Machine.start c) held →
    stepBy c env.unordered held s = some after →
    ∀ f next, activeRow c held s f (.atomicEnd next) →
    ∀ ty p change, (f.point, next, .atomicExit ty p change) ∈ view.edges →
    ∃ o before acquired sources,
      Reaches c env.unordered (Machine.start c) before ∧ stepBy c env.unordered before s = some acquired ∧
      ¬ heldBy before s o ∧ heldBy acquired s o ∧
      Confluence.Path (stepAt c env.unordered) acquired sources held ∧
      OnReturnPath c env.unordered acquired sources held (fun u _ u' => heldBy u s o ∧ heldBy u' s o) ∧
      heldBy held s o ∧
      (∃ e ∈ stepEvents held after, e.strand = s ∧ e.kind = .atomicEnd o) ∧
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

/-- The construct rows and their guard presence both read this program's
source tree. -/
def SourceModelAgreement (c : SourceCodeK) (view : Judgment SourcePt)
    (meaning : Interpretation SourcePt) : Prop :=
  ModelAgreement c view { meaning with hasWhen := sourceHasWhen c.source }

/-- Candidate SAFE-4. The agreement accounts for shared effects through
checked atomic exits or preservation by unheld writes. It also links the
guard tests, started arguments and source edges to the machine. -/
def Safe4 (c : SourceCodeK) (view : Judgment SourcePt) (meaning : Interpretation SourcePt) : Prop :=
  view.Passes (Code.entry c) → SourceModelAgreement c view meaning → (∀ env, SafeRuns c env) →
  ∀ (env : Env) m, Reaches c env.unordered (Machine.start c) m → ¬ AllWait c env.unordered m

end Kernel.WaitRestoration
