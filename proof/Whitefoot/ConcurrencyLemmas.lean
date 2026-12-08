import Whitefoot.Concurrency
import Whitefoot.Determinism

/-!
# The statements part L12's proofs share

The lemmas the blocks of part L12's proofs exchange
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7), each
a closed `Prop` listed in `theorems.txt` with part L12, and the theorems that
join them:

- the class of a source's step (`sourceClass`), and three frame statements,
  each with a part for each class and a theorem that gives the whole from its
  three parts, which splits the class and not the step function;
- this part's invariants;
- the exchange of two steps that do not depend on each other under the
  environment with every order open, that steps respect the equivalence it
  reaches, and the inputs read back from an execution; `exchanges_of` gives
  from them the hypotheses of `Confluence.Exchanges` (`Rearrange.lean`);
- the three pieces of the simulation (`SerialMatchesInOrder`,
  `TakenReordersToSerial`, `LateStepsLeave`), from which
  `ConcurrencyProof/Observables.lean` proves the three simulation
  statements;
- `TakenMemberStepsDefined`, which no block proves: its premise is what the
  amendment of PAR-1, #839, is to give.

A step is a source's (`StepSource`): a strand's, or one of the host's two,
the production of a host call's outcome and the termination [HOST-2], which
are of the class of rows. A constructor added to `Control`, `Pending` or
`Mode` does not compile here until it has a class.
-/

namespace Kernel

variable {C P : Type}

/-! ## The class of a step -/

/-- The three classes of a step: a row that goes on, calls, makes a tail
transfer, returns, makes or completes a host call, takes an input or ends the
execution, and the host's production of an outcome or termination (`rows`);
a step on an object, a scope's exit, or a release, an end of life or the
drop of a replaced activation that a strand owes (`objects`); and an overlap
site, a start or a join (`sites`). Each frame statement has a part for each
class, which one block proves. -/
inductive StepClass where
  | rows
  | objects
  | sites
  deriving DecidableEq, Repr

/-- The class of the step a row's control gives. -/
def Control.stepClass {P : Type} : Control P → StepClass
  | .goto _ => .rows
  | .call _ _ _ _ => .rows
  | .ret _ => .rows
  | .tail _ _ _ => .rows
  | .start _ _ _ _ => .sites
  | .join _ => .sites
  | .joinOne _ _ => .sites
  | .overlap _ _ _ => .sites
  | .create _ _ _ _ _ => .objects
  | .share _ _ _ => .objects
  | .close _ _ _ => .objects
  | .scopeExit _ _ _ => .objects
  | .atomicBegin _ _ _ => .objects
  | .atomicEnd _ => .objects
  | .host _ _ _ _ _ _ => .rows
  | .input _ _ => .rows
  | .endExecution _ _ _ => .rows

/-- The class of a step a strand owes. -/
def Pending.stepClass : Pending → StepClass
  | .release _ _ => .objects
  | .endOfLife _ _ => .objects
  | .drop _ => .objects

/-- The class of strand `s`'s next step at `m`, read as `stepStrand` reads
it: a step it owes; else by its mode, a row's by the control the row gives. A
strand that takes no step is given the class of rows, whose part has nothing
to prove of it. -/
def stepClass [Code C P] (c : C) (m : Machine P) (s : StrandId) : StepClass :=
  match m.strand? s with
  | none => .rows
  | some st =>
    match st.pending with
    | p :: _ => p.stepClass
    | [] =>
      match st.mode with
      | .run =>
        match st.frames with
        | [] => .rows
        | f :: _ =>
          match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | .ok _ _ ctl => ctl.stepClass
          | .stuck _ => .rows
      | .joining _ _ _ => .sites
      | .host _ _ _ _ _ => .rows
      | .atomic _ _ _ _ => .objects

/-- The strand a source's step concerns: a strand's own, the strand whose
outstanding call the host produces for, and for the host's termination the
root context, which its event names (`terminateStep`). -/
def StepSource.concerns : StepSource → StrandId
  | .strand s => s
  | .host s => s
  | .terminate => []

/-- The class of a source's next step at `m`: a strand's as `stepClass`
reads it; each of the host's two steps is of the class of rows. -/
def sourceClass [Code C P] (c : C) (m : Machine P) : StepSource → StepClass
  | .strand s => stepClass c m s
  | .host _ => .rows
  | .terminate => .rows

/-! ## The frame statements -/

/-- What an event does to an object it names: `true` where it only adds a
handle (a share, or the beginning of an atomic statement, which counts as
one), `false` otherwise. -/
def EvKind.objectUse : EvKind → Option (ObjId × Bool)
  | .access _ => none
  | .create o => some (o, false)
  | .share o => some (o, true)
  | .start _ => none
  | .join _ => none
  | .atomicBegin o => some (o, true)
  | .atomicEffect o => some (o, false)
  | .atomicEnd o => some (o, false)
  | .close o => some (o, false)
  | .handleEnd o => some (o, false)
  | .endOfLife o _ => some (o, false)
  | .hostCall _ _ _ => none
  | .hostProduce _ _ _ => none
  | .hostResume _ => none
  | .hostNow _ _ _ _ _ _ => none
  | .free _ => none
  | .refBind _ _ _ => none
  | .scopeEnd _ => none
  | .ended => none
  | .hostTermination _ => none

/-- The objects whose record an event reads or changes: the object it names,
and the one-word cell whose word it accesses, whose count of claims a claim
changes and a guard reads [SHARE-3]. -/
def Event.objects (e : Event) : List ObjId :=
  (match e.kind.objectUse with
   | some (o, _) => [o]
   | none => []) ++
  (match e.kind with
   | .access a =>
     match a.place.root with
     | .word w => [w]
     | _ => []
   | _ => [])

/-- Place `q` is under what the step from `m` to `m'` may change: it
overlaps a place one of the step's writes or consumptions names, or it is a
binding of an activation the step begins or ends. -/
def InFootprint {P : Type} (m m' : Machine P) (q : Place) : Prop :=
  (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.overlaps q = true) ∨
    ∃ (act : ActId) (name : String), q.root = .binding act name ∧
      ¬ (act ∈ m.store.acts ↔ act ∈ m'.store.acts)

/-- The frame of writes, at the steps whose class `cls` admits: from a
machine an execution reaches, a source's step changes what a place holds only
where the place is under its footprint (`InFootprint`). -/
def FrameWritesFor (cls : StepClass → Prop) : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource) (q : Place),
    Reaches c env (Machine.start c) m → cls (sourceClass c m s) → stepAt c env m s = some m' →
    m'.store.get? q ≠ m.store.get? q → InFootprint m m' q

/-- What a step changes of the records it does not own, at the steps whose
class `cls` admits: it changes no record of a strand other than the one it
concerns (`StepSource.concerns`) but those it starts, which did not exist; no
object's record but those its events name (`Event.objects`); no origin's
counts but that strand's origin's; and it removes no member of an overlap
site. -/
def FrameRecordsFor (cls : StepClass → Prop) : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource),
    Reaches c env (Machine.start c) m → cls (sourceClass c m s) → stepAt c env m s = some m' →
    (∀ t, t ≠ s.concerns → m'.strand? t ≠ m.strand? t →
      m.strand? t = none ∧ ∃ e ∈ stepEvents m m', e.kind = .start t) ∧
    (∀ o, m'.obj? o ≠ m.obj? o → ∃ e ∈ stepEvents m m', o ∈ e.objects) ∧
    (∀ x, x ≠ m.originOf s.concerns → m'.counts x = m.counts x) ∧
    ∀ y ∈ m.members, y ∈ m'.members

/-- An event with the roots a scope's end names left out. -/
def Event.key (e : Event) : Event :=
  match e.kind with
  | .scopeEnd _ => { e with kind := .scopeEnd [] }
  | _ => e

/-- The roots a scope's end names; none for another event. -/
def Event.scopeRoots (e : Event) : List Root :=
  match e.kind with
  | .scopeEnd rs => rs
  | _ => []

/-- Two lists of events are alike: the same events in the same order, the
roots a scope's end names in any order. The order a store lists an
activation's roots in follows the order the roots were written, which two
executions of independent steps in either order do not share; nothing reads
it but the roots a scope's end lists. -/
def EventsAlike (l l' : List Event) : Prop :=
  l.map Event.key = l'.map Event.key ∧
    ∀ (i : Nat) (r : Root), (((l.map Event.scopeRoots)[i]?).getD []).count r =
      (((l'.map Event.scopeRoots)[i]?).getD []).count r

theorem EventsAlike.refl (l : List Event) : EventsAlike l l := ⟨rfl, fun _ _ => rfl⟩

theorem EventsAlike.symm {l l' : List Event} (h : EventsAlike l l') : EventsAlike l' l :=
  ⟨h.1.symm, fun i r => (h.2 i r).symm⟩

theorem EventsAlike.trans {l l' l'' : List Event} (h₁ : EventsAlike l l') (h₂ : EventsAlike l' l'') :
    EventsAlike l l'' :=
  ⟨h₁.1.trans h₂.1, fun i r => (h₁.2 i r).trans (h₂.2 i r)⟩

/-- Machine `n` agrees with `m` on what the step from `m` to `m'` reads, of a
source that concerns strand `s` (`StepSource.concerns`), under `env`: the
end; whether the trace is kept; the record of `s` and the counts of its
origin; the strands its record names, those its frames started and those it
joins; every place under one its accesses name, and whether that place
exists; the bindings of its running activation, whose values a return reads;
the bindings of every activation the step begins or ends, and whether it
exists; the objects its events name; which strands other than `s` hold an
object its events name; and, at each place of the order of host effects that
the step's host effects take, one for each of its host events, whether the
host's termination has come [HOST-2] (`terminatesBy`), which a host effect
reads and the termination takes. -/
structure ReadsAgree {P : Type} (env : Env) (m n m' : Machine P) (s : StrandId) : Prop where
  ended : n.ended = m.ended
  record : n.record = m.record
  strand : n.strand? s = m.strand? s
  counts : n.counts (m.originOf s) = m.counts (m.originOf s)
  named : ∀ st, m.strand? s = some st → ∀ t, (st.mode.joins t = true ∨ ∃ f ∈ st.frames, t ∈ f.children) →
    n.strand? t = m.strand? t
  places : ∀ e ∈ stepEvents m m', ∀ a, e.kind = .access a →
    n.store.placeExists a.place = m.store.placeExists a.place ∧
      ∀ q, a.place.covers q = true → n.store.get? q = m.store.get? q
  running : ∀ st (f : Frame P) (callers : List (Frame P)), m.strand? s = some st →
    st.frames = f :: callers → ∀ name, n.store.root? (.binding f.act name) = m.store.root? (.binding f.act name)
  activations : ∀ act, ¬ (act ∈ m.store.acts ↔ act ∈ m'.store.acts) →
    (act ∈ n.store.acts ↔ act ∈ m.store.acts) ∧
      ∀ name, n.store.root? (.binding act name) = m.store.root? (.binding act name)
  objects : ∀ e ∈ stepEvents m m', ∀ o ∈ e.objects, n.obj? o = m.obj? o ∧ n.walk? o = m.walk? o
  holders : ∀ e ∈ stepEvents m m', ∀ o ∈ e.objects,
    ((∃ x ∈ n.strands, x.id ≠ s ∧ o ∈ x.holding) ↔ (∃ x ∈ m.strands, x.id ≠ s ∧ o ∈ x.holding))
  terminates : ∀ i, i < ((stepEvents m m').filter Event.host).length →
    terminatesBy env (n.hostDone + i) = terminatesBy env (m.hostDone + i)

/-- The frame of reads, at the steps whose class `cls` admits, under every
order open: a source's step is taken, with alike events, from every machine
an execution reaches that agrees with this one on what the step reads
(`ReadsAgree`), and gives there what it gave here to the record of the strand
it concerns, that strand's origin's counts, the end, every place under one it
writes, every object its events name, and every strand it starts. -/
def FrameRepeatsFor (cls : StepClass → Prop) : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' n : Machine P) (s : StepSource),
    Reaches c env.unordered (Machine.start c) m → Reaches c env.unordered (Machine.start c) n →
    cls (sourceClass c m s) → stepAt c env.unordered m s = some m' →
    ReadsAgree env.unordered m n m' s.concerns →
    ∃ n', stepAt c env.unordered n s = some n' ∧ EventsAlike (stepEvents n n') (stepEvents m m') ∧
      n'.strand? s.concerns = m'.strand? s.concerns ∧
      n'.counts (m.originOf s.concerns) = m'.counts (m.originOf s.concerns) ∧
      n'.ended = m'.ended ∧
      (∀ q, (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.covers q = true) →
        n'.store.get? q = m'.store.get? q) ∧
      (∀ e ∈ stepEvents m m', ∀ o ∈ e.objects, n'.obj? o = m'.obj? o) ∧
      ∀ e ∈ stepEvents m m', ∀ t, e.kind = .start t → n'.strand? t = m'.strand? t

/-- A step changes what a place holds only under its footprint. -/
def FrameWrites : Prop := FrameWritesFor fun _ => True
/-- `FrameWrites` at the steps of the class of rows; block F1's. -/
def FrameWritesRows : Prop := FrameWritesFor (· = .rows)
/-- `FrameWrites` at the steps of the class of objects; block F2's. -/
def FrameWritesObjects : Prop := FrameWritesFor (· = .objects)
/-- `FrameWrites` at the steps of the class of sites; block F3's. -/
def FrameWritesSites : Prop := FrameWritesFor (· = .sites)

/-- A step changes only its own records and those it starts or names. -/
def FrameRecords : Prop := FrameRecordsFor fun _ => True
/-- `FrameRecords` at the steps of the class of rows; block F1's. -/
def FrameRecordsRows : Prop := FrameRecordsFor (· = .rows)
/-- `FrameRecords` at the steps of the class of objects; block F2's. -/
def FrameRecordsObjects : Prop := FrameRecordsFor (· = .objects)
/-- `FrameRecords` at the steps of the class of sites; block F3's. -/
def FrameRecordsSites : Prop := FrameRecordsFor (· = .sites)

/-- A step is taken alike from a machine that agrees on what it reads. -/
def FrameRepeats : Prop := FrameRepeatsFor fun _ => True
/-- `FrameRepeats` at the steps of the class of rows; block F1's. -/
def FrameRepeatsRows : Prop := FrameRepeatsFor (· = .rows)
/-- `FrameRepeats` at the steps of the class of objects; block F2's. -/
def FrameRepeatsObjects : Prop := FrameRepeatsFor (· = .objects)
/-- `FrameRepeats` at the steps of the class of sites; block F3's. -/
def FrameRepeatsSites : Prop := FrameRepeatsFor (· = .sites)

theorem frameWrites_of (h₁ : FrameWritesRows) (h₂ : FrameWritesObjects) (h₃ : FrameWritesSites) :
    FrameWrites := by
  intro C P _ c env m m' s q r _ h hq
  cases hk : sourceClass c m s with
  | rows => exact h₁ C P c env m m' s q r hk h hq
  | objects => exact h₂ C P c env m m' s q r hk h hq
  | sites => exact h₃ C P c env m m' s q r hk h hq

theorem frameRecords_of (h₁ : FrameRecordsRows) (h₂ : FrameRecordsObjects) (h₃ : FrameRecordsSites) :
    FrameRecords := by
  intro C P _ c env m m' s r _ h
  cases hk : sourceClass c m s with
  | rows => exact h₁ C P c env m m' s r hk h
  | objects => exact h₂ C P c env m m' s r hk h
  | sites => exact h₃ C P c env m m' s r hk h

theorem frameRepeats_of (h₁ : FrameRepeatsRows) (h₂ : FrameRepeatsObjects) (h₃ : FrameRepeatsSites) :
    FrameRepeats := by
  intro C P _ c env m m' n s rm rn _ h ha
  cases hk : sourceClass c m s with
  | rows => exact h₁ C P c env m m' n s rm rn hk h ha
  | objects => exact h₂ C P c env m m' n s rm rn hk h ha
  | sites => exact h₃ C P c env m m' n s rm rn hk h ha

/-! ## The invariants of chapter 12 -/

/-- Every member of a taken site that has not completed has a starter that
is joining it and whose reach it copied when the site started it: the
object the starter's statement holds, whether that statement's handle is
read-only, and the copies through which the starter reaches cells [WAIT-2,
SHARE-3]. -/
def MembersJoinedByStarter : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P), Reaches c env (Machine.start c) m →
    ∀ st ∈ m.strands, st.member = true → st.completed = false →
      ∃ x, m.strand? st.starter = some x ∧ x.mode.joins st.id = true ∧ st.within = x.reach.holding ∧
        st.withinReadOnly = x.reach.readOnly ∧ x.reach.redirect <:+ st.redirect

/-- An object that the reach of a strand that has not completed holds is
held by a strand whose id prefixes that strand's: the strand whose atomic
statement holds it, of whose sites' members the strand descends
[SHARE-3]. -/
def HolderPrefixesMembers : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P), Reaches c env (Machine.start c) m →
    ∀ st ∈ m.strands, st.completed = false → ∀ o ∈ st.reach.holding,
      ∃ z ∈ m.strands, o ∈ z.holding ∧ z.id <+: st.id

/-- Where every start passes only values and the steps of the execution named
only their frames' places, references stay within the started context that
formed them: of every reference a binding holds, and of every destination a
frame holds, the activation that holds it descends from a started context
exactly when the activation of each binding it selects does [WAIT-3]. -/
def ReferencesStayInContext : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    StartArgsAreValues c → Reaches c env (Machine.start c) m → RowsStayLocalIn c env m →
    ∀ x, x ≠ [] → IsContext m x →
      (∀ (a : ActId) (name : String) (h : Held), m.store.root? (.binding a name) = some h →
        ∀ t ∈ h.places, ∀ (a' : ActId) (name' : String), t.root = .binding a' name' →
          (x <+: a.1 ↔ x <+: a'.1)) ∧
      ∀ st ∈ m.strands, ∀ f ∈ st.frames, ∀ d ∈ f.dests,
        ∀ (a' : ActId) (name' : String), d.root = .binding a' name' → (x <+: f.origin ↔ x <+: a'.1)

/-- Where the execution counted every handle at every machine it passed
through (`HandlesCountedIn`), an object a strand's atomic statement holds or
has begun on lives: the statement counts as one of its handles until it
completes [EXEC-2]. -/
def HeldObjectsLive : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P), Reaches c env (Machine.start c) m →
    (∀ m₀, PassesThrough c env m m₀ → HandlesCountedIn m₀) →
    ∀ st ∈ m.strands, ∀ (o : ObjId), (o ∈ st.holding ∨ st.mode.begun o = true) →
      ∃ ob, m.obj? o = some ob ∧ ob.live = true

/-! ## The exchange of two steps -/

/-- Two machines hold the same state apart from how their lists are ordered
and how their histories interleave the strands: the same value at each root,
the same activations, objects, walks, strands, counts and members, the same
end and counts of ordered effects, and each strand's events alike
(`EventsAlike`). -/
structure Machine.Alike {P : Type} (m n : Machine P) : Prop where
  store : SameStore m.store n.store
  acts : ∀ a, a ∈ m.store.acts ↔ a ∈ n.store.acts
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  strands : ∀ s, m.strand? s = n.strand? s
  counts : ∀ o, m.counts o = n.counts o
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  record : m.record = n.record
  ended : m.ended = n.ended
  shared : m.shared = n.shared
  hostDone : m.hostDone = n.hostDone
  ends : m.ends = n.ends
  events : ∀ s, EventsAlike (strandEvents m.trace s) (strandEvents n.trace s)

theorem Machine.Alike.refl (m : Machine P) : Machine.Alike m m :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun _ => EventsAlike.refl _⟩

theorem Machine.Alike.trans {m n k : Machine P} (h₁ : Machine.Alike m n) (h₂ : Machine.Alike n k) :
    Machine.Alike m k :=
  ⟨fun r => (h₁.store r).trans (h₂.store r), fun a => (h₁.acts a).trans (h₂.acts a),
    fun o => (h₁.objects o).trans (h₂.objects o), fun o => (h₁.walks o).trans (h₂.walks o),
    fun s => (h₁.strands s).trans (h₂.strands s), fun o => (h₁.counts o).trans (h₂.counts o),
    fun x => (h₁.members x).trans (h₂.members x), h₁.record.trans h₂.record, h₁.ended.trans h₂.ended,
    h₁.shared.trans h₂.shared, h₁.hostDone.trans h₂.hostDone, h₁.ends.trans h₂.ends,
    fun s => (h₁.events s).trans (h₂.events s)⟩

/-- Whether strand `s`'s next step at `m` evaluates its atomic statement's
guard: a step that reads the counts of claims of the words the guard read,
and makes no event when it reads them again [SHARE-3]. -/
def Machine.testsGuard {P : Type} (m : Machine P) (s : StrandId) : Bool :=
  match m.strand? s with
  | some st =>
    st.pending.isEmpty &&
      (match st.mode with
       | .atomic _ h seen _ => seen.length == h.words.length
       | _ => false)
  | none => false

/-- What a step shows of itself: its source, the events it made, and
whether it evaluated a guard. -/
structure StepLabel where
  source : StepSource
  events : List Event
  testsGuard : Bool

/-- The label of source `s`'s step from `m` to `m'`; a step of the host
evaluates no guard. -/
def stepLabelOf {P : Type} (m m' : Machine P) (s : StepSource) : StepLabel :=
  { source := s, events := stepEvents m m',
    testsGuard := match s with
      | .strand x => m.testsGuard x
      | _ => false }

/-- Two labels alike: one source, alike events and the same guard. -/
def StepLabel.Alike (x y : StepLabel) : Prop :=
  x.source = y.source ∧ EventsAlike x.events y.events ∧ x.testsGuard = y.testsGuard

theorem StepLabel.Alike.symm {x y : StepLabel} (h : x.Alike y) : y.Alike x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem StepLabel.Alike.trans {x y z : StepLabel} (h₁ : x.Alike y) (h₂ : y.Alike z) : x.Alike z :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Two steps that do not depend on each other, as their labels show: of
sources that concern different strands (`StepSource.concerns`), so a host
call's production and its strand's steps depend on each other; no two of
their accesses overlap with a write or a consumption; neither starts or joins
the other's strand or ends the execution (`Event.ending`); they name no
object both, unless each only adds a handle to it; and where one evaluates a
guard, the other claims no word. -/
def StepLabel.Independent (x y : StepLabel) : Prop :=
  x.source.concerns ≠ y.source.concerns ∧
  (∀ e ∈ x.events.map Event.key, ∀ e' ∈ y.events.map Event.key, ∀ (a b : Access),
    e.kind = .access a → e'.kind = .access b → a.overlaps b = true → a.writes = false ∧ b.writes = false) ∧
  (∀ e ∈ x.events.map Event.key,
    e.kind ≠ .start y.source.concerns ∧ e.kind ≠ .join y.source.concerns ∧ e.ending = false) ∧
  (∀ e ∈ y.events.map Event.key,
    e.kind ≠ .start x.source.concerns ∧ e.kind ≠ .join x.source.concerns ∧ e.ending = false) ∧
  (∀ e ∈ x.events.map Event.key, ∀ e' ∈ y.events.map Event.key, ∀ (o : ObjId) (b b' : Bool),
    e.kind.objectUse = some (o, b) → e'.kind.objectUse = some (o, b') → b = true ∧ b' = true) ∧
  (x.testsGuard = true → ∀ e ∈ y.events.map Event.key, ∀ a, e.kind = .access a → a.claim = false) ∧
  (y.testsGuard = true → ∀ e ∈ x.events.map Event.key, ∀ a, e.kind = .access a → a.claim = false)

theorem StepLabel.Independent.congr {x x' y y' : StepLabel} (hx : x.Alike x') (hy : y.Alike y')
    (h : x.Independent y) : x'.Independent y' := by
  obtain ⟨hs, ⟨hk, _⟩, hg⟩ := hx
  obtain ⟨hs', ⟨hk', _⟩, hg'⟩ := hy
  unfold StepLabel.Independent at h ⊢
  rw [← hs, ← hs', ← hk, ← hk', ← hg, ← hg']
  exact h

/-- Under the environment with every order open: the second of two steps
that do not depend on each other, taken one after the other, is taken first,
the first then follows, each with alike events, to a machine alike the one
the two reached. -/
def StepsExchange : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m₁ m₂ : Machine P) (a b : StepSource),
    Good c env m → stepAt c env.unordered m a = some m₁ → stepAt c env.unordered m₁ b = some m₂ →
    (stepLabelOf m m₁ a).Independent (stepLabelOf m₁ m₂ b) →
    ∃ m₁' m₂', stepAt c env.unordered m b = some m₁' ∧ stepAt c env.unordered m₁' a = some m₂' ∧
      (stepLabelOf m m₁' b).Alike (stepLabelOf m₁ m₂ b) ∧ (stepLabelOf m₁' m₂' a).Alike (stepLabelOf m m₁ a) ∧
      Machine.Alike m₂ m₂'

/-- Under the environment with every order open: two steps of one machine
that do not depend on each other are taken in either order, each with alike
events, to alike machines. -/
def StepsExchangeDiamond : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m ma mb : Machine P) (a b : StepSource),
    Good c env m → stepAt c env.unordered m a = some ma → stepAt c env.unordered m b = some mb →
    (stepLabelOf m ma a).Independent (stepLabelOf m mb b) →
    ∃ mab mba, stepAt c env.unordered ma b = some mab ∧ stepAt c env.unordered mb a = some mba ∧
      (stepLabelOf ma mab b).Alike (stepLabelOf m mb b) ∧ (stepLabelOf mb mba a).Alike (stepLabelOf m ma a) ∧
      Machine.Alike mab mba

/-- Steps respect `Machine.Alike`: a step from a good machine is taken from
every alike good machine, with alike events, to an alike machine. -/
def AlikeRespectsSteps : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' n : Machine P) (s : StepSource),
    Good c env m → Good c env m' → Machine.Alike m m' → stepAt c env.unordered m s = some n →
    ∃ n', stepAt c env.unordered m' s = some n' ∧ (stepLabelOf m' n' s).Alike (stepLabelOf m n s) ∧
      Machine.Alike n n'

/-- The inputs of `env` whose orders begin with the origins of the effects
of their kind among the events `t`, as `t` lists them, followed by `tail`'s
entries: host effects, shared effects, each object's ends of handles and the
ends of the execution [EXEC-7]. -/
def Env.readBack (env : Env) (t : List Event) (tail : Inputs) : Env :=
  { env with inputs := { env.inputs with
      hostOrder := (t.filter Event.host).map (·.origin) ++ tail.hostOrder,
      sharedOrder := (t.filter Event.shared).map (·.origin) ++ tail.sharedOrder,
      handleEndOrder := fun o => (t.filter fun e => e.kind == .handleEnd o).map (·.origin) ++
        tail.handleEndOrder o,
      firstEnd := (t.filter fun e => e.kind == .ended).map (·.origin) ++ tail.firstEnd } }

/-- The converse of `OpenOrdersAllowEveryStep`: an execution with every order
open, of a trusted base that reports no exhaustion, is one under the inputs
whose orders begin with its ordered effects as it made them, whatever entries
follow. -/
def OrdersReadBack : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (tail : Inputs),
    NoExhaustion env → Reaches c env.unordered (Machine.start c) m →
    Reaches c (env.readBack m.trace.toList tail) (Machine.start c) m

open Classical in
/-- A step under the environment with every order open, of the label's
source, whose label is alike the one given. -/
noncomputable def labeledStep [Code C P] (c : C) (env : Env) (m : Machine P) (l : StepLabel) :
    Option (Machine P) :=
  match stepAt c env.unordered m l.source with
  | some m' => if (stepLabelOf m m' l.source).Alike l then some m' else none
  | none => none

theorem labeledStep_some [Code C P] {c : C} {env : Env} {m n : Machine P} {l : StepLabel} :
    labeledStep c env m l = some n ↔
      stepAt c env.unordered m l.source = some n ∧ (stepLabelOf m n l.source).Alike l := by
  cases h : stepAt c env.unordered m l.source with
  | none => simp [labeledStep, h]
  | some n' =>
    simp only [labeledStep, h]
    split
    · rename_i q
      constructor
      · intro e
        cases e
        exact ⟨rfl, q⟩
      · rintro ⟨e, _⟩
        cases e
        rfl
    · rename_i q
      constructor
      · intro e
        cases e
      · rintro ⟨e, q'⟩
        cases e
        exact absurd q' q

/-- The exchange statements give the hypotheses of the rearrangement
(`Confluence.Exchanges`): a state is a machine an execution with every order
open reaches from the start of safe code (`Good`), a label a step's label, two
labels independent as `StepLabel.Independent` says, and two states
equivalent when they are alike. -/
theorem exchanges_of (hEx : StepsExchange) (hResp : AlikeRespectsSteps) [Code C P] (c : C) (env : Env) :
    Confluence.Exchanges (labeledStep c env) Machine.Alike (Good c env) StepLabel.Independent := {
  refl := Machine.Alike.refl
  trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  bisim := fun m m' n l g g' e h => by
    obtain ⟨hs, hl⟩ := labeledStep_some.mp h
    obtain ⟨n', hs', hl', e'⟩ := hResp C P c env m m' n l.source g g' e hs
    exact ⟨n', labeledStep_some.mpr ⟨hs', hl'.trans hl⟩, e'⟩
  goodStep := fun _ _ _ g h => ⟨g.safe, g.reached.tail (labeledStep_some.mp h).1⟩
  exchange := fun m m₁ m₂ la lb g hind h₁ h₂ => by
    obtain ⟨hs₁, hl₁⟩ := labeledStep_some.mp h₁
    obtain ⟨hs₂, hl₂⟩ := labeledStep_some.mp h₂
    obtain ⟨m₁', m₂', hb, ha, hlb, hla, e⟩ :=
      hEx C P c env m m₁ m₂ la.source lb.source g hs₁ hs₂ (hind.congr hl₁.symm hl₂.symm)
    exact ⟨m₁', m₂', labeledStep_some.mpr ⟨hb, hlb.trans hl₂⟩,
      labeledStep_some.mpr ⟨ha, hla.trans hl₁⟩, e⟩ }

/-! ## The three pieces of the simulation -/

/-- An execution under `env` from `m₀` to `m₁` in which no step is taken of
a source that concerns a strand (`StepSource.concerns`) while it executes for
a member of a taken site an earlier member of which has not completed
(`AfterIncomplete`, read at the machine the step is taken from): a serial
execution, in which each member of a taken site takes its steps after the
members before it completed. -/
inductive SerialReaches [Code C P] (c : C) (env : Env) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : SerialReaches c env m m
  | step (m m' m'' : Machine P) (s : StepSource) :
      ¬ AfterIncomplete m (m.originOf s.concerns) → stepAt c env m s = some m' →
      SerialReaches c env m' m'' → SerialReaches c env m m''

/-- An execution under `env` from `m₁` to `m₂` each step of which is of a
source that concerns a strand that executes, at `last`, for a member of a
taken site an earlier member of which has not completed: steps that an
execution that overlaps nothing never reaches. -/
inductive LateReaches [Code C P] (c : C) (env : Env) (last : Machine P) : Machine P → Machine P → Prop where
  | refl (m : Machine P) : LateReaches c env last m m
  | step (m m' m'' : Machine P) (s : StepSource) :
      AfterIncomplete last (m.originOf s.concerns) → stepAt c env m s = some m' →
      LateReaches c env last m' m'' → LateReaches c env last m m''

/-- At `m₁`, no source that concerns a strand that is not late at `last`
takes a step under `env`. -/
def NoSerialStep [Code C P] (c : C) (env : Env) (last m₁ : Machine P) : Prop :=
  ∀ s : StepSource, ¬ AfterIncomplete last (m₁.originOf s.concerns) → stepAt c env m₁ s = none

/-- What the three simulation statements compare of two machines: the end,
the store, the members of overlap sites, which strands have completed, and
which objects a statement holds. -/
structure Machine.Matches {P : Type} (m n : Machine P) : Prop where
  ended : m.ended = n.ended
  store : SameStore m.store n.store
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  completed : ∀ s, (m.strand? s).map (·.completed) = (n.strand? s).map (·.completed)
  holding : ∀ o, (∃ st ∈ m.strands, o ∈ st.holding) ↔ (∃ st ∈ n.strands, o ∈ st.holding)

/-- `m₁` and `m₂` rearrange the execution under `env` that reached `m`:
under `env'`, which keeps `env`'s choice at each site and reorders only taken
members' places in the orders, a serial execution reaches `m₁` from the
start, late steps then reach `m₂`, which holds what `m` holds, and `m`'s
history comes to `m₂`'s by exchanges [HOST-1] allows. -/
structure Rearranged [Code C P] (c : C) (env env' : Env) (m m₁ m₂ : Machine P) : Prop where
  choice : env'.overlap = env.overlap
  reordering : MemberReordering m env env'
  serial : SerialReaches c env' (Machine.start c) m₁
  late : LateReaches c env' m m₁ m₂
  matched : Machine.Matches m₂ m
  hostOrder : HostOrderAdmits m (history m₂.trace) (history m.trace)

/-- What an execution of a permitted choice under `env` that reached `m`
gives the three pieces: the premises the three simulation statements take,
the host's termination absent among them (`HostTerminated`), and no race in
its trace, which `ChapterTwelveRaceFree` gives of them. -/
structure TakenFaithful {C P Q : Type} [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q)
    (den : Denotes Q) (T : Place → Owned → Prop) (m : Machine P) : Prop where
  sound : SeparationSound J V den
  permitted : PermittedChoice J V env
  startValues : StartArgsAreValues c
  accumulate : CellsAccumulate c T
  noExhaustion : NoExhaustion env
  reached : Reaches c env (Machine.start c) m
  faithful : StepsFaithful c env J V den m
  lawful : CellsLawfulIn c T env m
  covered : OrdersCover env m
  notTerminated : ¬ HostTerminated m
  raceFree : ¬ Race m.trace

/-- Piece 1 (block M1). (a) A final execution that overlaps nothing, whose
members all returned, is matched by a serial final execution of the
permitted choice with the same store, end and history. (b) A serial
execution under `env'` that, with late steps after it, rearranges a faithful
execution of the permitted choice is matched step by step by an execution
that overlaps nothing under `env'`, with the same end and history as the
history shows it; where no strand that is not late has a step left, that one
is final, holds the same state of every object no strand holds, and the same
store where every member completed. -/
def SerialMatchesInOrder : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c → CellsAccumulate c T →
    NoExhaustion env →
    (∀ m : Machine P, Reaches c env.inOrder (Machine.start c) m → StepsFaithful c env.inOrder J V den m →
      CellsLawfulIn c T env.inOrder m → Final c env.inOrder m → MembersReturned m →
      ∃ m', SerialReaches c env (Machine.start c) m' ∧ Final c env m' ∧ SameStore m.store m'.store ∧
        m'.ended = m.ended ∧ (history m.trace).map Event.proj = (history m'.trace).map Event.proj) ∧
    (∀ (m : Machine P) (env' : Env) (m₁ m₂ : Machine P),
      TakenFaithful c env J V den T m → Rearranged c env env' m m₁ m₂ →
      ∃ m', Reaches c env'.inOrder (Machine.start c) m' ∧ m'.ended = m₁.ended ∧
        (history m₁.trace).map Event.proj = (history m'.trace).map Event.proj ∧
        (NoSerialStep c env' m m₁ → Final c env'.inOrder m' ∧
          (∀ o, (∀ st ∈ m₁.strands, o ∉ st.holding) →
            m'.store.root? (.state o) = m₁.store.root? (.state o)) ∧
          (MembersComplete m₁ → SameStore m₁.store m'.store)))

/-- Piece 2 (block M2). A faithful execution of the permitted choice is
rearranged, by exchanging steps that do not depend on each other, into a
serial execution followed by late steps; where the execution is final, no
strand that is not late has a step left after the serial part. -/
def TakenReordersToSerial : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop) (m : Machine P),
    TakenFaithful c env J V den T m →
    ∃ (env' : Env) (m₁ m₂ : Machine P), Rearranged c env env' m m₁ m₂ ∧
      (Final c env m → NoSerialStep c env' m m₁)

/-- Piece 3 (block M2). The late steps of a rearrangement change nothing the
three statements compare: not the end; not the state of an object that no
strand holds, that no late origin created and none of whose handles a late
origin ended (`UntouchedLate`); not which objects a statement holds; and they
add to the history only host events of late origins. -/
def LateStepsLeave : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : Place → Owned → Prop) (m : Machine P) (env' : Env) (m₁ m₂ : Machine P),
    TakenFaithful c env J V den T m → Rearranged c env env' m m₁ m₂ →
    m₂.ended = m₁.ended ∧
    (∀ o, UntouchedLate m o → m₂.store.root? (.state o) = m₁.store.root? (.state o)) ∧
    (∀ o, (∃ st ∈ m₁.strands, o ∈ st.holding) ↔ (∃ st ∈ m₂.strands, o ∈ st.holding)) ∧
    ∃ late : List Event, (∀ e ∈ late, AfterIncomplete m e.origin) ∧
      Merge (history m₁.trace) late (history m₂.trace)

/-! ## Facts of the definitions the composition uses -/

theorem SerialReaches.reaches [Code C P] {c : C} {env : Env} {m₀ m₁ : Machine P}
    (h : SerialReaches c env m₀ m₁) : Reaches c env m₀ m₁ := by
  induction h with
  | refl m => exact Reaches.refl m
  | step m m' m'' s _ hs _ ih => exact Reaches.step m m' m'' s hs ih

/-- Where every member of a taken site has completed, no origin is late. -/
theorem not_afterIncomplete_of_complete {m : Machine P} (h : MembersComplete m) (x : StrandId) :
    ¬ AfterIncomplete m x := by
  rintro ⟨_, _, _, y, k', st, hm, ht, _, _, _, hs, hc⟩
  obtain ⟨st', hs', hc'⟩ := h y k' hm ht
  have e : st = st' := Option.some.inj (hs.symm.trans hs')
  rw [e, hc'] at hc
  cases hc

/-- Where no origin is late, there is no late step. -/
theorem LateReaches.eq_of_none [Code C P] {c : C} {env : Env} {last m₁ m₂ : Machine P}
    (hno : ∀ x, ¬ AfterIncomplete last x) (h : LateReaches c env last m₁ m₂) : m₂ = m₁ := by
  cases h with
  | refl => rfl
  | step _ _ _ s ha _ _ => exact absurd ha (hno _)

theorem Machine.Matches.membersComplete {m n : Machine P} (h : Machine.Matches m n)
    (hc : MembersComplete n) : MembersComplete m := by
  intro y k hm ht
  obtain ⟨st, hs, hcst⟩ := hc y k ((h.members (y, k)).mp hm) ht
  have e := h.completed y
  cases hm' : m.strand? y with
  | none =>
    rw [hm', hs] at e
    simp at e
  | some st' =>
    rw [hm', hs] at e
    simp at e
    exact ⟨st', rfl, e.trans hcst⟩

/-- A list that interleaves `l` and `r` interleaves, as `f` shows each entry,
any list that `f` shows as it shows `l`. -/
theorem Merge.along {α β : Type} (f : α → β) {l r out : List α} (h : Merge l r out) :
    ∀ {l' : List α}, l.map f = l'.map f → ∃ out', Merge l' r out' ∧ out'.map f = out.map f := by
  induction h with
  | nil =>
    intro l' e
    cases l' with
    | nil => exact ⟨[], Merge.nil, rfl⟩
    | cons _ _ => simp at e
  | left a _ ih =>
    intro l' e
    cases l' with
    | nil => simp at e
    | cons a' l'' =>
      simp only [List.map_cons, List.cons.injEq] at e
      obtain ⟨out'', hm, hf⟩ := ih e.2
      exact ⟨a' :: out'', Merge.left a' hm, by simp only [List.map_cons, hf, e.1]⟩
  | right b _ ih =>
    intro l' e
    obtain ⟨out'', hm, hf⟩ := ih e
    exact ⟨b :: out'', Merge.right b hm, by simp only [List.map_cons, hf]⟩

/-! ## A member's steps that no premise of chapter 12 makes defined -/

/-- What the amendment of PAR-1 is to give, and no sentence of PAR-1 gives
today: each member of a taken site that the execution reaching `m` passed,
run alone from the machine the site started it in, takes no step that is not
defined, and makes only accesses its view covers. PAR-1 judges only the pairs
of accesses, and a later member's domain obligations are proved in the state
after the members before it, so they may rest on a fact that holds only
because an earlier member returned (`LEAN-L12-PROOF.md`, section 4). -/
def MembersRunAlone {C P Q : Type} [Code C P] (c : C) (V : Views Q) (den : Denotes Q) (env : Env)
    (m : Machine P) : Prop :=
  ∀ (m₀ m₀' : Machine P) (s y : StrandId) (k : MemberKey),
    Reaches c env (Machine.start c) m₀ → stepBy c env m₀ s = some m₀' → Reaches c env m₀' m →
    (y, k) ∉ m₀.members → (y, k) ∈ m₀'.members → k.taken = true →
    ∀ m₁, StepsAlone c env y (fun _ => True) m₀' m₁ →
      (∀ why, stepStrand c env m₁ y ≠ .stop (.stuck why)) ∧
      ∀ e ∈ m₁.trace.toList, ∀ a, y <+: e.origin → e.kind = .access a → AccessCovered V den m₁ y k a

/-- No member of a taken site is stuck where each member, run alone from the
machine at its site, takes no step that is not defined (`MembersRunAlone`):
what SAFE-1 needs of an overlapped execution. No block of the division
proves it, and it stays open until the amendment of PAR-1 (#839), whose
rule fixes its premise's final form. -/
def TakenMemberStepsDefined : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c → NoExhaustion env →
    Reaches c env (Machine.start c) m → StepsFaithful c env J V den m → MembersRunAlone c V den env m →
    ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
      ∀ why, stepStrand c env m y ≠ .stop (.stuck why)

end Kernel
