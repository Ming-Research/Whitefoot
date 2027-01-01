module

public import Whitefoot.Concurrency
public import Whitefoot.Determinism

/-!
# The statements part L12's proofs share

The lemmas the blocks of part L12's proofs exchange
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7), each
a closed `Prop` of part L12, and the theorems that join them:

- four frame statements: what a step writes (`FrameWrites`), what it
  changes of the records it does not own (`FrameRecords`) and what its events
  decide of objects and binding scopes (`FrameFromEvents`), each proved whole
  by a walk over every kind of step (`ConcurrencyProof/FrameStep.lean`,
  `ConcurrencyProof/FrameReads.lean`), and that a step is taken alike where
  what it reads agrees (`FrameRepeats`), proved for each class of a source's
  step (`sourceClass`) in a file of its own, of machines that need not be
  reached, and joined in `ConcurrencyProof/FrameRepeated.lean`;
- this part's invariants;
- the orders of [EXEC-4] that keep an execution free of races, one statement
  for each class of place, from which `ConcurrencyProof/RaceFree.lean` proves
  `ChapterTwelveRaceFree`;
- the exchange of two steps that do not depend on each other under the
  environment with every order open, that steps respect the equivalence it
  reaches, and the inputs read back from an execution; `exchanges_of` gives
  from them the hypotheses of `Confluence.Exchanges` (`Rearrange.lean`);
- the three pieces of the simulation (`SerialMatchesInOrder`,
  `TakenReordersToSerial`, `LateStepsLeave`), from which
  `ConcurrencyProof/Observables.lean` proves the three simulation
  statements;
- the four components of the member simulation, from which
  `ConcurrencyProof/MemberDefined.lean` derives `TakenMemberStepsDefined`.
  `ConcurrencyProof/MemberPlaces.lean` composes five statements for place
  protection, `ConcurrencyProof/MemberTransfer.lean` two for ordinary steps
  and `ConcurrencyProof/MemberJoin.lean` five for joins, one of which,
  the replay of one child, `ConcurrencyProof/JoinReplay.lean` composes from
  five more, `FrozenRootKept` and `SoloHeldObjectsLive`.
  `ConcurrencyProof/MemberPrefixes.lean` uses the machine facts and
  family of positions for the prefix comparison.

Each step has a `StepSource`. A strand takes its own steps. Both host
steps, production of an outcome and termination [HOST-2], belong to the
class of rows. Each constructor of `Control`, `Pending` or `Mode` needs a class.
-/

@[expose] public section


namespace Kernel

theorem localTo_of_localB {stores : List Store} {act : ActId} {redirect : List (CellPlaces × Place)} {p : Place}
    (h : localB stores act redirect p = true) : LocalTo stores act redirect p := by
  intro a n hroot
  unfold localB at h
  rw [hroot] at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (ha | ⟨x, hx, hcov⟩) | ⟨s, hs, ⟨r, hv⟩, hr, hrb⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl ⟨x, hx, hcov⟩)
  · cases r with
    | binding a' name =>
      cases hh : s.root? (.binding a' name) with
      | none => simp [hh] at hrb
      | some h' =>
        simp only [hh, Option.any, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hrb
        obtain ⟨ha', t, ht, hcov⟩ := hrb
        exact Or.inr (Or.inr ⟨s, hs, name, h', by rw [← ha']; exact hh, t, ht, hcov⟩)
    | state _ => simp at hrb
    | constant _ => simp at hrb
    | frozen _ => simp at hrb
    | word _ => simp at hrb

/-- A reference a row binds goes to its own activation, or to one that could
name every place of it. -/
theorem RowEvent.validOrigin_bind {s : Store} {act a : ActId} {n : String} {ts : List Place} {b : RefSupport}
    (h : RowEvent.validOrigin s act (.refBind (.binding a n) ts b) = true) :
    a = act ∨ ∀ p ∈ ts ++ b.places, LocalTo [s] a [] p := by
  simp only [RowEvent.validOrigin, Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp id fun all p hp => localTo_of_localB (List.all_eq_true.mp all p hp)

variable {C P : Type}

/-! ## The class of a step -/

/-- The three classes of a step: a row that goes on, calls, makes a tail
transfer, returns, makes or completes a host call, takes an input or ends the
execution, and the host's production of an outcome or termination (`rows`);
a step on an object, a scope's exit, or a release, an end of life or the
drop of a replaced activation that a strand owes (`objects`); and an overlap
site, a start or a join (`sites`). `FrameRepeats` is proved one class at a
time. -/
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
  | .start _ _ _ _ _ => .sites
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
  | .endExecution _ _ _ _ => .rows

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
  | .atomicEffect o _ => some (o, false)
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
  | .window _ => none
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

/-- Whether an event writes or consumes a place that overlaps `q`. -/
def Event.writesOver (q : Place) (e : Event) : Bool :=
  match e.kind with
  | .access a => a.writes && a.place.overlaps q
  | _ => false

/-- Whether place `q` is under the step's footprint, decided
(`inFootprintB_iff`). -/
def inFootprintB {P : Type} (m m' : Machine P) (q : Place) : Bool :=
  (stepEvents m m').any (Event.writesOver q) ||
    match q.root with
    | .binding act _ => m.store.acts.contains act != m'.store.acts.contains act
    | _ => false

theorem Event.writesOver_iff {q : Place} {e : Event} :
    e.writesOver q = true ↔ ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.overlaps q = true := by
  unfold Event.writesOver
  cases e.kind <;> simp

theorem contains_bne_iff {l l' : List ActId} {x : ActId} :
    (l.contains x != l'.contains x) = true ↔ ¬ (x ∈ l ↔ x ∈ l') := by
  have e : ∀ k : List ActId, x ∈ k ↔ k.contains x = true := fun _ => List.contains_iff_mem.symm
  rw [e l, e l']
  cases l.contains x <;> cases l'.contains x <;> decide

theorem inFootprintB_iff {P : Type} (m m' : Machine P) (q : Place) :
    inFootprintB m m' q = true ↔ InFootprint m m' q := by
  unfold inFootprintB InFootprint
  rw [Bool.or_eq_true, List.any_eq_true]
  apply or_congr
  · constructor
    · rintro ⟨e, he, hw⟩
      exact ⟨e, he, Event.writesOver_iff.mp hw⟩
    · rintro ⟨e, he, hw⟩
      exact ⟨e, he, Event.writesOver_iff.mpr hw⟩
  · cases hr : q.root with
    | binding act name =>
      show (m.store.acts.contains act != m'.store.acts.contains act) = true ↔ _
      rw [contains_bne_iff]
      constructor
      · intro h
        exact ⟨act, name, rfl, h⟩
      · rintro ⟨act', name', he, h⟩
        cases he
        exact h
    | _ =>
      constructor
      · intro h
        cases h
      · rintro ⟨_, _, he, _⟩
        cases he

/-- The frame of writes: from a machine an execution reaches, a source's
step changes what a place holds only where the place is under its footprint
(`InFootprint`). -/
def FrameWrites : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource) (q : Place),
    Reaches c env (Machine.start c) m → stepAt c env m s = some m' →
    m'.store.get? q ≠ m.store.get? q → InFootprint m m' q

/-- The frame law on records in the history of a step, including all
members of the current attempt through their last cleanup. -/
def RecordChanges {P : Type} (m m' : Machine P) (s : StrandId) : Prop :=
    (∀ t, t ≠ s → m'.strand? t ≠ m.strand? t →
      m.strand? t = none ∧ ∃ e ∈ stepEvents m m', e.kind = .start t) ∧
    (∀ o, m'.obj? o ≠ m.obj? o → ∃ e ∈ stepEvents m m', o ∈ e.objects) ∧
    (∀ x, x ≠ m.originOf s → m'.counts x = m.counts x) ∧
    ∀ y ∈ m.members, y ∈ m'.members

/-- A step keeps the ordinary record law through its last event.
The only further operation is removal of the exact private subtree of
the stepping strand's reservation. Keep the machine before that removal
so the entire historical record remains available. -/
def StepRecords {P : Type} (m n : Machine P) (s : StrandId) : Prop :=
  RecordChanges m n s ∨
    ∃ (u : Machine P) (x st : Strand P) (g : GuardAttempt P),
      RecordChanges m u s ∧ m.strand? s = some x ∧ x.attempt = some g ∧
      g.canRetire u s = true ∧ st.id = s ∧ st.frames = g.frames ∧ st.attempt = none ∧
      st.mode = .atomic g.target g.header [] g.entry ∧ st.holding = [] ∧
      n = (g.retire u).setStrand st

theorem StepRecords.noAttempt {P : Type} {m n : Machine P} {s : StrandId}
    (h : StepRecords m n s) (absent : ∀ x, m.strand? s = some x → x.attempt = none) :
    RecordChanges m n s := by
  rcases h with ok | ⟨_, x, _, _, _, found, attempt, _⟩
  · exact ok
  · rw [absent x found] at attempt
    contradiction

def FrameRecords : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource),
    Reaches c env (Machine.start c) m → stepAt c env m s = some m' → StepRecords m m' s.concerns

/-- At every machine an execution reaches, the activation of each frame of
each strand exists. -/
def FrameActivationsExist : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P),
    Reaches c env (Machine.start c) m → m.strand? s = some st → ∀ f ∈ st.frames, f.act ∈ m.store.acts

/-- A step advances the machine's counts of ordered effects by its events:
from a machine an execution reaches, a source's step adds to the count of
shared effects the number of shared events it makes (`Event.shared`), to the
count of host effects the number of its host events (`Event.host`), and to
the count of ends the number of its events that end the execution
(`Event.ending`). -/
def StepCountsFromEvents : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource),
    Reaches c env (Machine.start c) m → stepAt c env m s = some m' →
    m'.shared = m.shared + (stepEvents m m').countP Event.shared ∧
      m'.hostDone = m.hostDone + (stepEvents m m').countP Event.host ∧
      m'.ends = m.ends + (stepEvents m m').countP Event.ending

/-- What the test of a begun atomic statement's guard reads: the objects the
statement names, none of which another strand may hold; the one-word cells
whose words the guard has read, whose counts of claims say whether it reads
them again; and the places the test reads [SHARE-3]. -/
structure GuardReads where
  objects : List ObjId
  words : List Place
  reads : List Access
  deriving DecidableEq

/-- What strand `s`'s next step at `m` reads as it tests its atomic
statement's guard, and `none` where that step tests no guard: the strand owes
a step, has no begun statement, or has a word of its guard left to read. The
step that finds the test false and reads the words again makes no event, so
its events do not show these reads [SHARE-3]. -/
def Machine.guardReads {P : Type} (m : Machine P) (s : StrandId) : Option GuardReads :=
  match m.strand? s with
  | none => none
  | some st =>
    match st.pending, st.mode with
    | [], .atomic o h seen _ =>
      if h.words.length ≤ seen.length then
        some { objects := h.held o, words := h.words,
               reads := match evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] with
                 | .ok (_, reads) => reads
                 | .error _ => [] }
      else none
    | _, _ => none

/-- The activations the step from `m` to `m'` of a source that concerns strand
`s` begins or ends, or reads as a whole: those that exist at one of the two
machines only; the running activation, where the step ends the execution or
leaves the strand's frames without it, since a return reads every binding of
the activation it leaves; the one a drop the strand owes ends; and the first
activation of each strand the step joins, which may have ended before. Each
reading takes which of the activation's bindings have left scope. -/
def Machine.stepActs {P : Type} (m m' : Machine P) (s : StrandId) : List ActId :=
  ((m.store.acts ++ m'.store.acts).filter fun act =>
    m.store.acts.contains act != m'.store.acts.contains act) ++
  match m.strand? s with
  | none => []
  | some st =>
    match st.pending, st.mode, st.frames with
    | .drop act :: _, _, _ => [act]
    | [], .joining ids _ _, _ => ids.map fun t => (t, 0)
    | [], .run, f :: _ =>
      let stays := m'.ended.isNone && m'.store.acts.contains f.act &&
        match m'.strand? s with
        | some st' => st'.frames.any (·.act == f.act)
        | none => false
      if stays then [] else [f.act]
    | _, _, _ => []

/-- Machine `n` agrees with `m` on what the step from `m` to `m'` reads, of a
source that concerns strand `s` (`StepSource.concerns`), under `env`: the
end; whether the trace is kept; the record of `s`, but for the window changes
it carries (`SameStrand`), and the counts of its origin; the records of the
strands it joins in the same way, and of the strands its frames
started only where each one's result goes, which a join of one binding reads
to find its strand; every place under one its accesses name, whether that
place exists and whether it is an entry of a map, which takes an `Option`
value alone [PRE-1]; of every activation it begins, ends, leaves, drops or joins
(`Machine.stepActs`), whether it exists, its bindings and which of them have
left scope [REF-2]; of each object its events name, what the event reads of
its record: the count of claims at an access of its word, whether it has a
handle left where the event only adds one, and its kind, life, handles and
release walk at every other use; what the test of a guard reads
(`Machine.guardReads`): whether another strand holds each of the statement's
objects, the counts of claims of the guard's words and the places the test
reads; and, at each place of the order of host effects that the step's host effects take,
one for each of its host events, whether the host's termination has come
[HOST-2] (`terminatesBy`), which a host effect reads and the termination
takes. -/
structure ReadsAgree {P : Type} (env : Env) (m n m' : Machine P) (s : StrandId) : Prop where
  ended : n.ended = m.ended
  record : n.record = m.record
  strand : SameStrand (n.strand? s) (m.strand? s)
  counts : n.counts (m.originOf s) = m.counts (m.originOf s)
  joined : ∀ st, m.strand? s = some st → ∀ t, st.mode.joins t = true → SameStrand (n.strand? t) (m.strand? t)
  children : ∀ st, m.strand? s = some st → ∀ f ∈ st.frames, ∀ t ∈ f.children,
    (n.strand? t).map (·.resultTo) = (m.strand? t).map (·.resultTo)
  places : ∀ e ∈ stepEvents m m', ∀ a, e.kind = .access a →
    n.store.placeExists a.place = m.store.placeExists a.place ∧
      n.store.selectsEntry a.place = m.store.selectsEntry a.place ∧
      ∀ q, a.place.covers q = true → n.store.get? q = m.store.get? q
  activations : ∀ act ∈ m.stepActs m' s, (act ∈ n.store.acts ↔ act ∈ m.store.acts) ∧
    ∀ name, n.store.root? (.binding act name) = m.store.root? (.binding act name) ∧
      (Root.binding act name ∈ n.endedBindings ↔ Root.binding act name ∈ m.endedBindings)
  claims : ∀ e ∈ stepEvents m m', ∀ a w, e.kind = .access a → a.place.root = .word w →
    (n.obj? w).map (·.claims) = (m.obj? w).map (·.claims)
  added : ∀ e ∈ stepEvents m m', ∀ o, e.kind.objectUse = some (o, true) →
    (n.obj? o).map (·.handles == 0) = (m.obj? o).map (·.handles == 0)
  used : ∀ e ∈ stepEvents m m', ∀ o, e.kind.objectUse = some (o, false) →
    (n.obj? o).map (fun x => (x.kind, x.live, x.handles)) =
      (m.obj? o).map (fun x => (x.kind, x.live, x.handles)) ∧ n.walk? o = m.walk? o
  guard : ∀ g, m.guardReads s = some g →
    (∀ i ∈ g.objects, (∃ x ∈ n.strands, x.id ≠ s ∧ i ∈ x.holding) ↔
      (∃ x ∈ m.strands, x.id ≠ s ∧ i ∈ x.holding)) ∧
    (∀ p ∈ g.words, ∀ w, p.root = .word w →
      (n.obj? w).map (·.claims) = (m.obj? w).map (·.claims)) ∧
    ∀ a ∈ g.reads, n.store.placeExists a.place = m.store.placeExists a.place ∧
      ∀ q, a.place.covers q = true → n.store.get? q = m.store.get? q
  terminates : ∀ i, i < ((stepEvents m m').filter Event.host).length →
    terminatesBy env (n.hostDone + i) = terminatesBy env (m.hostDone + i)

/-- The record of object `o` after an event: a share or the beginning of an
atomic statement adds a handle; the end of a handle takes one and counts it
among the ended; an end of life ends the object's life; and a claim of its
word counts one claim [EXEC-2, SHARE-3]. No other event changes it. -/
def Obj.after (o : ObjId) (ob : Obj) (e : Event) : Obj :=
  match e.kind with
  | .share x => if x = o then { ob with handles := ob.handles + 1 } else ob
  | .atomicBegin x => if x = o then { ob with handles := ob.handles + 1 } else ob
  | .handleEnd x => if x = o then { ob with handles := ob.handles - 1, ended := ob.ended + 1 } else ob
  | .endOfLife x _ => if x = o then { ob with live := false } else ob
  | .access a => if a.claim = true ∧ a.place.root = .word o then { ob with claims := ob.claims + 1 } else ob
  | _ => ob

/-- What a step's events decide of the machine after it, whatever the step
reads: from a machine an execution reaches, an object that existed has the
record its events give it, one after the other (`Obj.after`), and the release
walk it had; and the bindings out of scope are those the events leave
(`Machine.noteBindingEvent`), but for the bindings of the activations the step
begins, ends, leaves, drops or joins (`Machine.stepActs`), which
`FrameRepeats` compares. -/
def FrameFromEvents : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (s : StepSource),
    Reaches c env (Machine.start c) m → stepAt c env m s = some m' →
    (∀ o ob, m.obj? o = some ob →
      m'.obj? o = some ((stepEvents m m').foldl (Obj.after o) ob) ∧ m'.walk? o = m.walk? o) ∧
    ∀ r, (∀ act name, r = .binding act name → act ∉ m.stepActs m' s.concerns) →
      (r ∈ m'.endedBindings ↔
        r ∈ ((stepEvents m m').map (·.kind)).foldl Machine.noteBindingEvent m.endedBindings)

/-- The frame of reads, at the steps whose class `cls` admits, under every
order open: a source's step is taken, with alike events, from every machine
an execution reaches that agrees with this one on what the step reads
(`ReadsAgree`), and gives there what it gave here to the record of the strand
it concerns, that strand's origin's counts, the end, every place under one it
writes, every activation it begins, ends, leaves, drops or joins with that
activation's bindings and which of them have left scope, every object it
creates with its release walk, every member it adds, and every strand it
starts. What it does to an object that existed and to every other binding's
scope its events decide (`FrameFromEvents`). -/
def FrameRepeatsFor (cls : StepClass → Prop) : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' n : Machine P) (s : StepSource),
    Reaches c env.unordered (Machine.start c) m → Reaches c env.unordered (Machine.start c) n →
    cls (sourceClass c m s) → stepAt c env.unordered m s = some m' →
    ReadsAgree env.unordered m n m' s.concerns →
    ∃ n', stepAt c env.unordered n s = some n' ∧ EventsAlike (stepEvents n n') (stepEvents m m') ∧
      SameStrand (n'.strand? s.concerns) (m'.strand? s.concerns) ∧
      n'.counts (m.originOf s.concerns) = m'.counts (m.originOf s.concerns) ∧
      n'.ended = m'.ended ∧
      (∀ q, (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.covers q = true) →
        n'.store.get? q = m'.store.get? q) ∧
      (∀ act ∈ m.stepActs m' s.concerns, (act ∈ n'.store.acts ↔ act ∈ m'.store.acts) ∧
        ∀ name, n'.store.root? (.binding act name) = m'.store.root? (.binding act name) ∧
          (Root.binding act name ∈ n'.endedBindings ↔ Root.binding act name ∈ m'.endedBindings)) ∧
      (∀ e ∈ stepEvents m m', ∀ o, e.kind = .create o → n'.obj? o = m'.obj? o ∧ n'.walk? o = m'.walk? o) ∧
      (∀ y, (y ∈ m'.members → y ∈ m.members ∨ y ∈ n'.members) ∧
        (y ∈ n'.members → y ∈ n.members ∨ y ∈ m'.members)) ∧
      ∀ e ∈ stepEvents m m', ∀ t, e.kind = .start t → SameStrand (n'.strand? t) (m'.strand? t)

/-- A step is taken alike from a machine that agrees on what it reads. -/
def FrameRepeats : Prop := FrameRepeatsFor fun _ => True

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

/-- #1629. Run alone from its actual launch, a member that has not completed
reaches only live objects through a statement: those its own atomic statement
holds, or those its starter's statement holds, which counts as one handle of
each until it completes [SHARE-2, SHARE-3, EXEC-2]. -/
def SoloHeldObjectsLive : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m → m.ended = none →
    ∀ y k start, MemberStart c env m y k start →
    ∀ n, StepsAlone c env.solo y (fun _ => True) start n →
    ∀ st, n.strand? y = some st → st.completed = false →
    ∀ o ∈ st.reach.holding, ∃ ob, n.obj? o = some ob ∧ ob.live = true

-- spec WAIT-2 37c1d559b090ed8b
/-- No member of an overlapped run takes a waiting step: where the choice
overlaps only what the judgment permits, and the execution is faithful to the
sites' views, a member whose next step waits has a view that may wait
(`SitesFaithfulIn`), which has no permission (`Member.barred`) [PAR-1, PAR-2].
Of the faithful execution it takes the sites, and that the steps stayed
within their frames' places, by which each member traces to the site that
started it. -/
def MembersNeverWait : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P), PermittedChoice J V env → Reaches c env (Machine.start c) m →
    SitesFaithfulIn c J V den env m → RowsStayLocalIn c env m → ∀ s, ¬ MemberWaits c m s

/-! ## The orders race freedom rests on (#1929)

`ConcurrencyProof/RaceFree.lean` proves `ChapterTwelveRaceFree` from the
statements below. A use is an access or an event that names an object
(`EvKind.isUse`). No statement orders the other events: one step starts
several members and records other events between the starts, so the start of
the second is not ordered before the first one's events, and the host's
termination is ordered with nothing [HOST-2]. -/

/-- Whether an event accesses storage or names an object. -/
def EvKind.isUse : EvKind → Bool
  | .access _ => true
  | k => k.objectUse.isSome

/-- Whether an event uses object `o`: it names `o`, or accesses the frozen
value or the word of `o`. An access to a shared object's state is not one;
`StatesOrdered` orders those. -/
def EvKind.usesObject (o : ObjId) : EvKind → Bool
  | .access a =>
    match a.place.root with
    | .frozen o' | .word o' => o' == o
    | _ => false
  | k => k.objectUse.any fun u => u.1 == o

/-- The creation of an object happens before each later use of it, and each
use happens before a later end of the object's life [EXEC-2, EXEC-4]. -/
def HandlesInOrder {P : Type} (m : Machine P) : Prop :=
  ∀ (o : ObjId) (i j : Nat) (e e' : Event), i < j → m.trace[i]? = some e → m.trace[j]? = some e' →
    (e.kind = .create o → e'.kind.usesObject o = true → HappensBefore m.trace i j) ∧
    (e.kind.usesObject o = true → (∃ r, e'.kind = .endOfLife o r) → HappensBefore m.trace i j)

/-- Of two uses, the earlier happens before the later, or a started context
contains the strand of one and not the other's, or the two execute for
different members of a site whose permission was taken [EXEC-4]. -/
def StrandsOrdered : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P), Reaches c env (Machine.start c) m →
    ∀ (i j : Nat) (e e' : Event), i < j → m.trace[i]? = some e → m.trace[j]? = some e' →
      e.kind.isUse = true → e'.kind.isUse = true →
      HappensBefore m.trace i j ∨
      (∃ x, x ≠ [] ∧ IsContext m x ∧ ¬ (x <+: e.strand ↔ x <+: e'.strand)) ∨
      Apart m e.origin e'.origin

/-- Where a step begins an activation, what the strand it concerns used up to
then happens before every access to a binding of the activation, whichever
strand makes it. The step puts the arguments of a call or a start in those
bindings without an event, so this is the order that a handle passed as an
argument takes with it. -/
def ActivationsOrdered : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m m' n : Machine P) (src : StepSource) (act : ActId),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c →
    Reaches c env (Machine.start c) m → stepAt c env m src = some m' → Reaches c env m' n →
    StepsFaithful c env J V den n → act ∉ m.store.acts → act ∈ m'.store.acts →
    ∀ (i j : Nat) (e e' : Event) (a : Access) (name : String),
      i < j → i < m'.trace.size → n.trace[i]? = some e → n.trace[j]? = some e' →
      e.strand = src.concerns → e.kind.isUse = true →
      e'.kind = .access a → a.place.root = .binding act name → HappensBefore n.trace i j

/-- A step from `m` to `m'` establishes `X m m'` in an execution that meets the
premises of `ChapterTwelveRaceFree`, where the trace before the step has no
race and orders each object's uses with its creation and its end. -/
def StepEstablishes (X : ∀ {P : Type}, Machine P → Machine P → Prop) : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m m' : Machine P) (src : StepSource),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c →
    Reaches c env (Machine.start c) m → stepAt c env m src = some m' →
    StepsFaithful c env J V den m' → ¬ Race m.trace → HandlesInOrder m → X m m'

/-- Of two conflicting accesses under a root of the class `R`, the later of
which the step from `m` to `m'` made, the earlier happens before the later. -/
def ConflictsOrdered (R : Root → Prop) {P : Type} (m m' : Machine P) : Prop :=
  ∀ (i j : Nat) (e : Event) (a : Access), i < j → m.trace.size ≤ j → m'.trace[i]? = some e →
    e.kind = .access a → R a.place.root → conflict m'.trace i j = true → HappensBefore m'.trace i j

/-- A root that is no object's: a binding's, or a named constant's, which no
access writes. -/
def Root.ofNoObject : Root → Prop
  | .binding _ _ | .constant _ => True
  | _ => False

/-- The root of a shared object's state. -/
def Root.ofState : Root → Prop
  | .state _ => True
  | _ => False

/-- The root of a frozen object's value or of a one-word cell. -/
def Root.ofFrozenOrWord : Root → Prop
  | .frozen _ | .word _ => True
  | _ => False

/-- A step leaves no race on a binding or a named constant. -/
def BindingsOrdered : Prop :=
  StepEstablishes fun m m' => ConflictsOrdered Root.ofNoObject m m'

/-- A step leaves no race on a shared object's state. -/
def StatesOrdered : Prop :=
  StepEstablishes fun m m' => ConflictsOrdered Root.ofState m m'

/-- A step keeps each object's uses between its creation and its end. -/
def HandlesOrdered : Prop :=
  StepEstablishes fun _ m' => HandlesInOrder m'

/-- A step leaves no race on a frozen object's value or a one-word cell. -/
def FrozenWordsOrdered : Prop :=
  StepEstablishes fun m m' => ConflictsOrdered Root.ofFrozenOrWord m m'

/-! ## The orders a handle carries (#1931)

`ConcurrencyProof/HandlesOrdered.lean` proves `HandlesOrdered` and
`FrozenWordsOrdered` from the statements below. An object is reached through
its handles, and a handle moves between bindings, states, frozen values,
results and atomic statements. `HandlesMove` says how one step moves them, and
`HoldersKeepOrder` that whoever holds a handle comes after the object's
creation, and that each use of the object comes before whoever takes the
handle last. `StatementUsesOrdered` gives the order that a handle left in a
shared object's state carries from one statement to the next. -/

/-- The step from `m₀` to `m₁` of source `src` is one of an execution that
reaches `m`. -/
structure StepOn {C P : Type} [Code C P] (c : C) (env : Env) (m m₀ m₁ : Machine P) (src : StepSource) :
    Prop where
  before : Reaches c env (Machine.start c) m₀
  step : stepAt c env m₀ src = some m₁
  after : Reaches c env m₁ m

/-- Event `k` is a leading use of the step from `m₀` to `m₁`: a use that ends
no handle and that neither a creation nor a completion on an object of the step
comes before. What another strand
does after the step is ordered after these uses. The others are not: the
completion of an atomic statement is ordered before the next statement on the
object, but the end of the statement's handle, which follows it in the step, is
not, nor is the completion on the next object the statement names; and what
follows a creation is ordered after the creation, which is the
use another strand's order starts from. -/
def LeadingUse {P : Type} (m₀ m₁ : Machine P) (k : Nat) : Prop :=
  m₀.trace.size ≤ k ∧ ∃ e, m₁.trace[k]? = some e ∧ e.kind.isUse = true ∧ (∀ o, e.kind ≠ .handleEnd o) ∧
    ∀ (l : Nat) (d : Event), m₀.trace.size ≤ l → l < k → m₁.trace[l]? = some d →
      ∀ o, d.kind ≠ .create o ∧ d.kind ≠ .atomicEnd o

/-- Of two conflicting accesses under a root of the class `R`, the later of
which the step from `m` to `m'` made, the earlier happens before the later
(`ConflictsOrdered`), and so does each leading use of the step that made the
earlier. A step reads a handle in a state and then uses the object it names;
the second use has its order from here. -/
def StepConflictsOrdered {C P : Type} [Code C P] (c : C) (env : Env) (R : Root → Prop) (m m' : Machine P) :
    Prop :=
  ConflictsOrdered R m m' ∧
  ∀ (m₀ m₁ : Machine P) (src : StepSource) (i j k : Nat) (e : Event) (a : Access),
    StepOn c env m' m₀ m₁ src → m₀.trace.size ≤ i → m₁.trace[i]? = some e → e.kind = .access a →
    R a.place.root → i < j → m.trace.size ≤ j → conflict m'.trace i j = true → LeadingUse m₀ m₁ k →
    HappensBefore m'.trace k j

/-- Where two steps access a shared object's state and conflict, each leading
use of the earlier step happens before the later access: the two are in one
atomic statement, or the earlier statement completes before the later takes
effect [SHARE-3], or one is the creation or the cleanup of the object. The
premises are those of `StepEstablishes`. -/
def StatementUsesOrdered : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m m' : Machine P) (src : StepSource),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c →
    Reaches c env (Machine.start c) m → stepAt c env m src = some m' →
    StepsFaithful c env J V den m' → ¬ Race m.trace → HandlesInOrder m →
    StepConflictsOrdered c env Root.ofState m m'

theorem statesOrdered_of_statementUses (uses : StatementUsesOrdered) : StatesOrdered := by
  intro C P Q _ c env J V den m m' src sound permitted values reach step faith free order
  exact (uses C P Q c env J V den m m' src sound permitted values reach step faith free order).1

/-- What holds a handle of an object: a place, the result of a strand that is
still to be joined, a strand's unfinished atomic statement on the object, or
the status the execution ended with. `handlesHeld` counts these. -/
inductive HandleHolder where
  | place (p : Place)
  | result (s : StrandId)
  | statement (s : StrandId)
  | status
  deriving DecidableEq

/-- Whether a holder holds a handle of object `o`. -/
def Machine.heldAt {P : Type} (m : Machine P) (o : ObjId) : HandleHolder → Bool
  | .place p => decide (m.store.get? p = some (.owned (.handle o)))
  | .result s => m.joinsLater s &&
      (m.strand? s).any fun st => st.result.any fun h => h.handleList.contains o
  | .statement s => (m.strand? s).any fun st => st.holding.contains o || st.mode.begun o
  | .status => !m.endedByHost && m.ended.any fun hs => (hs.flatMap Held.handleList).contains o

/-- Whether the step from `m` to `m'` of source `src` puts a handle of `o`
where `h` holds one: it writes the place or begins the activation whose
binding it is; it gives the strand its result; it begins the statement; or it
ends the execution. -/
def Machine.puts {P : Type} (m m' : Machine P) (src : StepSource) (o : ObjId) : HandleHolder → Bool
  | .place p =>
    ((stepEvents m m').any fun e => match e.kind with
      | .access a => a.kind == .write && a.place.covers p
      | _ => false) ||
    (match p.root with
      | .binding act _ => !m.store.acts.contains act && m'.store.acts.contains act
      | _ => false)
  | .result s => s == src.concerns && !m.heldAt o (.result s)
  | .statement s => s == src.concerns && (stepEvents m m').any (·.kind == .atomicBegin o)
  | .status => true

/-- Whether the step from `m` to `m'` of source `src` takes a handle of `o`
from the holder: it writes or consumes the place; it joins the strand whose
result it is, or whose first activation's binding, which ends at the join; or
it completes the statement. -/
def Machine.takes {P : Type} (m m' : Machine P) (src : StepSource) (o : ObjId) : HandleHolder → Bool
  | .place p =>
    ((stepEvents m m').any fun e => match e.kind with
      | .access a => a.writes && a.place.covers p
      | _ => false) ||
    (match p.root with
      | .binding (s, n) _ => n == 0 && (stepEvents m m').any (·.kind == .join s)
      | _ => false)
  | .result s => (stepEvents m m').any (·.kind == .join s)
  | .statement s => s == src.concerns && (stepEvents m m').any (·.kind == .atomicEnd o)
  | .status => false

/-- How a step moves the handles of a live object `o`, where every handle is
counted before and after it. Each holder after the step was one before, or the
step put the handle there; each holder before it is one after, or the step took
the handle. A step that puts a handle and takes none creates or shares the
object or begins a statement on it, and one that takes a handle and puts none
ends a handle [EXEC-2]. A step ends or closes a handle of an object that
existed before it only while the object lives, and the handle was held: by the
strand's statement, or at a place the step wrote or consumed before. -/
def HandlesMove : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' : Machine P) (src : StepSource),
    Reaches c env (Machine.start c) m → stepAt c env m src = some m' →
    HandlesCountedIn m → HandlesCountedIn m' → ∀ o,
    (m'.liveAt o = true → ∀ h, m'.heldAt o h = true → m.heldAt o h = true ∨ m.puts m' src o h = true) ∧
    (m.liveAt o = true → ∀ h, m.heldAt o h = true → m'.heldAt o h = true ∨ m.takes m' src o h = true) ∧
    (m'.liveAt o = true → ∀ h, m'.heldAt o h = true → m.puts m' src o h = true →
      (∀ h', m.heldAt o h' = true → m.takes m' src o h' = false) →
      ∃ e ∈ stepEvents m m', e.kind = .create o ∨ e.kind = .share o ∨ e.kind = .atomicBegin o) ∧
    (m.liveAt o = true → m'.liveAt o = true → ∀ h, m.heldAt o h = true → m.takes m' src o h = true →
      (∀ h', m'.heldAt o h' = true → m.puts m' src o h' = false) →
      ∃ e ∈ stepEvents m m', e.kind = .handleEnd o) ∧
    (m.obj? o ≠ none → ∀ (j : Nat) (e : Event), m.trace.size ≤ j → m'.trace[j]? = some e →
      e.kind = .handleEnd o ∨ e.kind = .close o →
      m.liveAt o = true ∧ (m.heldAt o (.statement src.concerns) = true ∨
      ∃ (p : Place) (l : Nat) (d : Event) (a : Access), m.heldAt o (.place p) = true ∧ m.trace.size ≤ l ∧
        l < j ∧ m'.trace[l]? = some d ∧ d.kind = .access a ∧ a.writes = true ∧ a.place.covers p = true))

/-- Event `i` is event `k` or happens before it. -/
def AtOrBefore (t : Array Event) (i k : Nat) : Prop :=
  i = k ∨ HappensBefore t i k

/-- Event `i` is, or happens before, a use strand `s` made. -/
def BeforeUseOf {P : Type} (m : Machine P) (s : StrandId) (i : Nat) : Prop :=
  ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.strand = s ∧ e.kind.isUse = true ∧ AtOrBefore m.trace i k

/-- Event `i` is, or happens before, a leading use of a step that made an
access of the class `by'` over the place `p`. -/
def BeforeAccessOf {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (by' : Access → Prop)
    (p : Place) (i : Nat) : Prop :=
  ∃ (m₀ m₁ : Machine P) (src : StepSource) (l k : Nat) (e : Event) (a : Access),
    StepOn c env m m₀ m₁ src ∧ m₀.trace.size ≤ l ∧ m₁.trace[l]? = some e ∧ e.kind = .access a ∧ by' a ∧
    a.place.covers p = true ∧ LeadingUse m₀ m₁ k ∧ AtOrBefore m.trace i k

/-- Event `i` is, or happens before, a use that the strand which began the
activation `act` made by the end of the step that began it. The arguments of a
call or a start come into the activation's bindings without an event, and
`ActivationsOrdered` gives them this order. -/
def BeforeActivation {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (act : ActId) (i : Nat) :
    Prop :=
  ∃ (m₀ m₁ : Machine P) (src : StepSource) (k : Nat) (e : Event),
    StepOn c env m m₀ m₁ src ∧ act ∉ m₀.store.acts ∧ act ∈ m₁.store.acts ∧ m₁.trace[k]? = some e ∧
    e.strand = src.concerns ∧ e.kind.isUse = true ∧ AtOrBefore m.trace i k

/-- Whether a frame of activation `act` selects the place `p`: a binding of
its own, or a place under one that a reference in such a binding targets
[REF-1]. -/
def Machine.selects {P : Type} (m : Machine P) (act : ActId) (p : Place) : Prop :=
  (∃ name, p.root = .binding act name) ∨
  ∃ (name : String) (h : Held) (t : Place), m.store.root? (.binding act name) = some h ∧
    t ∈ h.targets.getD [] ∧ t.covers p = true

/-- Event `i` is, or happens before, a read of the word of `o` that the guard
of a begun statement made, where the statement's frame then selected `p` and
`p` held a handle of `o`. The guard reads the word again after each claim, in
steps that do not read the handle again (`Machine.guardWordSource`)
[SHARE-3]. -/
def BeforeGuardRead {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (o : ObjId) (p : Place)
    (i : Nat) : Prop :=
  ∃ (m₀ m₁ : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (target : ObjId) (h : Atomic) (seen : List (Held × Nat)) (next : P) (q : Place) (k : Nat) (e : Event),
    StepOn c env m m₀ m₁ (.strand s) ∧ m₀.strand? s = some st ∧ st.mode = .atomic target h seen next ∧
    st.pending = [] ∧ st.frames = f :: callers ∧ h.words[seen.length]? = some q ∧ q.root = .word o ∧
    m₀.heldAt o (.place p) = true ∧ m₀.selects f.act p ∧ m₀.trace.size ≤ k ∧ m₁.trace[k]? = some e ∧
    e.kind.isUse = true ∧ AtOrBefore m.trace i k

/-- Event `i`, the creation of an object, is settled for a holder of its
handle: whoever reads the holder comes after `i`. A place that can change has
this from the step that wrote it, since two reads do not conflict; a place of
a frozen value or a word from that object's creation; a result and a statement
from their strand. The execution's status needs none, since no step follows
it. -/
def SettledFor {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (i : Nat) : HandleHolder → Prop
  | .place p =>
    match p.root with
    | .binding act _ => BeforeAccessOf c env m (·.writes = true) p i ∨ BeforeActivation c env m act i
    | .state _ => BeforeAccessOf c env m (·.writes = true) p i
    | .frozen t | .word t =>
      ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.kind = .create t ∧ AtOrBefore m.trace i k
    | .constant _ => False
  | .result s | .statement s => BeforeUseOf m s i
  | .status => False

/-- Event `i`, a use of object `o`, is seen at a holder of a handle of `o`:
whoever takes the handle from it comes after `i`. Taking conflicts with every
access, so a step that read the place serves here too. -/
def SeenAt {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (o : ObjId) (i : Nat) : HandleHolder → Prop
  | .place p =>
    match p.root with
    | .binding act _ => BeforeAccessOf c env m (fun _ => True) p i ∨ BeforeActivation c env m act i ∨
        BeforeGuardRead c env m o p i
    | .state _ => BeforeAccessOf c env m (fun _ => True) p i
    | .frozen t | .word t =>
      ∃ (m₀ m₁ : Machine P) (src : StepSource) (k : Nat), StepOn c env m m₀ m₁ src ∧
        (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject t = true) ∧ LeadingUse m₀ m₁ k ∧ AtOrBefore m.trace i k
    | .constant _ => False
  | .result s | .statement s => BeforeUseOf m s i
  | .status => False

/-- At a machine that has not ended, of an execution that meets the premises
of `ChapterTwelveRaceFree`, whose trace has no race and orders each object's
uses: for each live object, its creation, where a step made it, is settled for
every holder of its handles, and each leading use of a step that used it has a
holder left after it or comes before the end of one of its handles. A borrowed
use reads no holder, so none is said to have seen the use. An object the start brings was
created before every later event, and no step put its handles where the start
holds them. -/
def HoldersKeepOrder : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P),
    SeparationSound J V den → PermittedChoice J V env → StartArgsAreValues c →
    Reaches c env (Machine.start c) m → StepsFaithful c env J V den m → ¬ Race m.trace → HandlesInOrder m →
    m.ended = none → ∀ o, m.liveAt o = true →
    (∀ (i : Nat) (e : Event), (Machine.start c : Machine P).trace.size ≤ i → m.trace[i]? = some e →
      e.kind = .create o → ∀ h, m.heldAt o h = true → SettledFor c env m i h) ∧
    ∀ (m₀ m₁ : Machine P) (src : StepSource) (i : Nat), StepOn c env m m₀ m₁ src →
      (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) → LeadingUse m₀ m₁ i →
      (∃ h, m.heldAt o h = true) ∨
        ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.kind = .handleEnd o ∧ AtOrBefore m.trace i k

/-! ## The exchange of two steps -/

/-- What a step shows of itself: its source, the events it made, what the
test of a guard read, where it tested one (`Machine.guardReads`), and the
activations it began, ended, left, dropped or joined (`Machine.stepActs`). -/
structure StepLabel where
  source : StepSource
  events : List Event
  guard : Option GuardReads
  acts : List ActId

/-- The label of source `s`'s step from `m` to `m'`; a step of the host
tests no guard. -/
def stepLabelOf {P : Type} (m m' : Machine P) (s : StepSource) : StepLabel :=
  { source := s, events := stepEvents m m',
    guard := match s with
      | .strand x => m.guardReads x
      | _ => none,
    acts := m.stepActs m' s.concerns }

/-- Two labels alike: one source, alike events, the same guard and the same
activations. -/
def StepLabel.Alike (x y : StepLabel) : Prop :=
  x.source = y.source ∧ EventsAlike x.events y.events ∧ x.guard = y.guard ∧ ∀ act, act ∈ x.acts ↔ act ∈ y.acts

theorem StepLabel.Alike.symm {x y : StepLabel} (h : x.Alike y) : y.Alike x :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun act => (h.2.2.2 act).symm⟩

theorem StepLabel.Alike.trans {x y z : StepLabel} (h₁ : x.Alike y) (h₂ : y.Alike z) : x.Alike z :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    fun act => (h₁.2.2.2 act).trans (h₂.2.2.2 act)⟩

/-- Whether an event leaves what a guard's test read as it was: it claims none
of the guard's words, is neither the point nor the completion of a statement
on any of the guard's objects, and writes or consumes no place that overlaps
one the test read. A handle of such an object may be added or end: the test
reads neither count. -/
def GuardReads.Keeps (g : GuardReads) (e : Event) : Prop :=
  (∀ i ∈ g.objects, (∀ point, e.kind ≠ .atomicEffect i point) ∧ e.kind ≠ .atomicEnd i) ∧
    ∀ a, e.kind = .access a →
      (a.claim = true → ∀ p ∈ g.words, p.root ≠ a.place.root) ∧
      (a.writes = true → ∀ b ∈ g.reads, a.overlaps b = false)

/-- The root an event names as a binding: an access's place's, a reference
binding's, or, for a scope's end, each root it lists. -/
def Event.names (e : Event) (r : Root) : Prop :=
  match e.kind with
  | .access a => a.place.root = r
  | .refBind x _ _ => x = r
  | .scopeEnd rs => r ∈ rs
  | _ => False

/-- Whether an event begins a new lifetime of a binding: a write of its whole
root, or a reference put into it (`Machine.noteBindingEvent`). -/
def Event.rebinds (e : Event) (r : Root) : Prop :=
  match e.kind with
  | .access a => a.kind = .write ∧ a.place = ⟨r, []⟩
  | .refBind x _ _ => x = r
  | _ => False

/-- What the independence of two steps asks of each beside the other: step `y`
neither starts nor joins the strand `x` concerns and does not end the execution
(`Event.ending`); where `x` tested a guard, `y` leaves what the test read as
it was; `y` names no binding of an activation `x` began, ended, left, dropped
or joined; and `y` begins no new lifetime of a binding whose scope `x`
ends. Nor did `y` begin, end, leave, drop or join an activation one of whose
bindings `x`'s test read. That asks nothing of an event, since either step may
make none: the step that reads a guard's words again shows its reads in its
guard alone, and an activation all of whose bindings have left scope ends with
no event. -/
def StepLabel.Spares (y x : StepLabel) : Prop :=
  (∀ g, x.guard = some g → ∀ b ∈ g.reads, ∀ act ∈ y.acts, ∀ name, b.place.root ≠ .binding act name) ∧
  ∀ e ∈ y.events,
    e.kind ≠ .start x.source.concerns ∧ e.kind ≠ .join x.source.concerns ∧ e.ending = false ∧
    (∀ g, x.guard = some g → g.Keeps e) ∧
    (∀ act ∈ x.acts, ∀ name, ¬ e.names (.binding act name)) ∧
    ∀ e' ∈ x.events, ∀ rs, e'.kind = .scopeEnd rs → ∀ r ∈ rs, ¬ e.rebinds r

/-- Two steps that do not depend on each other, as their labels show: of
sources that concern different strands (`StepSource.concerns`), so a host
call's production and its strand's steps depend on each other; no two of
their accesses overlap with a write or a consumption; they name no object
both, unless each only adds a handle to it; each spares what the other
read or changed that its events alone do not show (`StepLabel.Spares`); and
where one claims a word, the other accesses no part of that word. The last
compares the cell and not the places: a claim raises the count of claims of
the whole cell, which the model's step rule records at a guard's read of any
part of its word, as `GuardReads.Keeps` takes it; a source's guard reads none
[SHARE-2]. Code whose accesses are of whole words has it from the overlap. -/
def StepLabel.Independent (x y : StepLabel) : Prop :=
  x.source.concerns ≠ y.source.concerns ∧
  (∀ e ∈ x.events, ∀ e' ∈ y.events, ∀ (a b : Access),
    e.kind = .access a → e'.kind = .access b → a.overlaps b = true → a.writes = false ∧ b.writes = false) ∧
  (∀ e ∈ x.events, ∀ e' ∈ y.events, ∀ (o : ObjId) (b b' : Bool),
    e.kind.objectUse = some (o, b) → e'.kind.objectUse = some (o, b') → b = true ∧ b' = true) ∧
  y.Spares x ∧ x.Spares y ∧
  ∀ e ∈ x.events, ∀ e' ∈ y.events, ∀ (a b : Access) (w : ObjId),
    e.kind = .access a → e'.kind = .access b → a.place.root = .word w → b.place.root = .word w →
      a.claim = false ∧ b.claim = false

/-- What a kind that is no access is, from it without what a window record
gives. -/
theorem EvKind.of_clear {k k' : EvKind} (h : k.clear = k') (no : ∀ a, k' ≠ .access a) : k = k' := by
  cases k with
  | access a => exact absurd h.symm (no _)
  | _ => exact h

/-- An access is another but for the holders it defers the loss of a slot
for, where they are the same without what a window record gives. -/
theorem EvKind.access_of_clear {k : EvKind} {a : Access} (h : k.clear = (EvKind.access a).clear) :
    ∃ d, k = .access { a with deferred := d } := by
  cases k with
  | access b =>
    refine ⟨b.deferred, congrArg EvKind.access ?_⟩
    have h : ({ b with deferred := [] } : Access) = { a with deferred := [] } := EvKind.access.inj h
    have same := congrArg (fun x : Access => ({ x with deferred := b.deferred } : Access)) h
    exact same
  | _ => cases h

theorem EvKind.clear_of_other {k : EvKind} (no : ∀ a, k ≠ .access a) : k.clear = k := by
  cases k with
  | access a => exact absurd rfl (no a)
  | _ => rfl

/-- An event that is no access is among a list's where it is among those left
once the window records are left out. -/
theorem kind_of_unrecorded {l : List Event} {x : Event} (h : x ∈ unrecorded l) {k : EvKind} (hk : x.kind = k)
    (no : ∀ a, k ≠ .access a) : ∃ e ∈ l, e.kind = k := by
  obtain ⟨e, he, rfl⟩ := mem_unrecorded h
  exact ⟨e, he, EvKind.of_clear hk no⟩

/-- An event that names an object is no window record. -/
theorem EvKind.records_of_use {k : EvKind} {u : ObjId × Bool} (h : k.objectUse = some u) : k.records = false := by
  cases k <;> first | rfl | cases h

theorem EvKind.objectUse_clear (k : EvKind) : k.clear.objectUse = k.objectUse := by cases k <;> rfl

/-- An event and one alike it are one event but for what a window record gives
an access, or two scope ends of the same bindings. -/
def Event.Alike (e e' : Event) : Prop :=
  e'.clear = e.clear ∨ ∃ rs rs', e.kind = .scopeEnd rs ∧ e'.kind = .scopeEnd rs' ∧ ∀ r, r ∈ rs ↔ r ∈ rs'

theorem Event.Alike.refl (e : Event) : e.Alike e := .inl rfl

theorem Event.Alike.symm {e e' : Event} (h : e.Alike e') : e'.Alike e := by
  rcases h with same | ⟨rs, rs', h, h', same⟩
  · exact .inl same.symm
  · exact .inr ⟨rs', rs, h', h, fun r => (same r).symm⟩

/-- Events with one key are one event, or two scope ends. -/
theorem Event.key_cases {e e' : Event} (h : e.key = e'.key) :
    e' = e ∨ ∃ rs rs', e.kind = .scopeEnd rs ∧ e'.kind = .scopeEnd rs' := by
  have plain : ∀ {x : Event}, (∀ rs, x.kind ≠ .scopeEnd rs) → x.key = x := by
    intro x no
    unfold Event.key
    split
    · rename_i k
      exact absurd k (no _)
    · rfl
  have scope : ∀ {x : Event} {rs : List Root}, x.kind = .scopeEnd rs → x.key.kind = .scopeEnd [] := by
    intro x rs k
    simp [Event.key, k]
  by_cases he : ∃ rs, e.kind = .scopeEnd rs
  · obtain ⟨rs, k⟩ := he
    by_cases he' : ∃ rs, e'.kind = .scopeEnd rs
    · obtain ⟨rs', k'⟩ := he'
      exact .inr ⟨rs, rs', k, k'⟩
    · have no : ∀ rs, e'.kind ≠ .scopeEnd rs := fun rs k' => he' ⟨rs, k'⟩
      have k' := scope k
      rw [h, plain no] at k'
      exact absurd k' (no _)
  · have no : ∀ rs, e.kind ≠ .scopeEnd rs := fun rs k => he ⟨rs, k⟩
    by_cases he' : ∃ rs, e'.kind = .scopeEnd rs
    · obtain ⟨rs', k'⟩ := he'
      have k := scope k'
      rw [← h, plain no] at k
      exact absurd k (no _)
    · rw [plain no, plain fun rs k' => he' ⟨rs, k'⟩] at h
      exact .inl h.symm

/-- Events of one shape once what a window record gives is left out are
alike. -/
theorem Event.alike_of_shape {e e' : Event} (h : e.clear.shape = e'.clear.shape) : e.Alike e' := by
  rcases Event.key_cases (congrArg Prod.fst h) with same | ⟨rs, rs', k, k'⟩
  · exact .inl same
  · refine .inr ⟨rs, rs', EvKind.of_clear k (by simp), EvKind.of_clear k' (by simp), fun r => ?_⟩
    have count := congrFun (congrArg Prod.snd h) r
    simp only [Event.shape, Event.scopeRoots, k, k'] at count
    rw [← List.count_pos_iff, ← List.count_pos_iff, count]

/-- Each event of a list alike another's that is no window record is alike one
of the other's. -/
theorem EventsAlike.mem {l l' : List Event} (h : EventsAlike l l') {e' : Event} (he : e' ∈ l')
    (some_ : e'.kind.records = false) : ∃ e ∈ l, e.Alike e' := by
  have there : e'.clear.shape ∈ shapes l' :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨he, by rw [some_]; rfl⟩))
  rw [← eventsAlike_iff.mp h] at there
  obtain ⟨x, hx, shape⟩ := List.mem_map.mp there
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact ⟨e, (List.mem_filter.mp he).1, Event.alike_of_shape shape⟩

theorem Event.Alike.kind {e e' : Event} (h : e.Alike e') {k : EvKind} (hk : e'.kind = k)
    (no : (∀ rs, k ≠ .scopeEnd rs) ∧ ∀ a, k ≠ .access a) : e.kind = k := by
  rcases h with same | ⟨_, rs', _, h', _⟩
  · subst hk
    have same : e'.kind.clear = e.kind.clear := congrArg Event.kind same
    exact EvKind.of_clear (same.symm.trans (EvKind.clear_of_other no.2)) no.2
  · exact absurd (hk.symm.trans h') (no.1 rs')

/-- An event alike an access makes that access, but for the holders it defers
the loss of a slot for. -/
theorem Event.Alike.access {e e' : Event} (h : e.Alike e') {a : Access} (hk : e'.kind = .access a) :
    ∃ d, e.kind = .access { a with deferred := d } := by
  rcases h with same | ⟨_, _, _, h', _⟩
  · have same : e'.kind.clear = e.kind.clear := congrArg Event.kind same
    rw [hk] at same
    exact EvKind.access_of_clear same.symm
  · cases hk.symm.trans h'

theorem Event.Alike.objectUse {e e' : Event} (h : e.Alike e') : e.kind.objectUse = e'.kind.objectUse := by
  rcases h with same | ⟨rs, rs', h, h', _⟩
  · rw [← e.kind.objectUse_clear, ← e'.kind.objectUse_clear]
    exact congrArg (fun x : Event => x.kind.objectUse) same.symm
  · rw [h, h']
    rfl

theorem Event.names_clear (e : Event) (r : Root) : e.clear.names r = e.names r := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Event.rebinds_clear (e : Event) (r : Root) : e.clear.rebinds r = e.rebinds r := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem Event.Alike.names {e e' : Event} (h : e.Alike e') {r : Root} (n : e'.names r) : e.names r := by
  rcases h with same | ⟨rs, rs', h, h', same⟩
  · rw [← Event.names_clear, same, Event.names_clear] at n
    exact n
  · unfold Event.names at n ⊢
    rw [h'] at n
    rw [h]
    exact (same r).mpr n

theorem Event.Alike.rebinds {e e' : Event} (h : e.Alike e') {r : Root} (n : e'.rebinds r) : e.rebinds r := by
  rcases h with same | ⟨rs, rs', h, h', _⟩
  · rw [← Event.rebinds_clear, same, Event.rebinds_clear] at n
    exact n
  · unfold Event.rebinds at n
    rw [h'] at n
    exact False.elim n

theorem Event.Alike.ending {e e' : Event} (h : e.Alike e') : e'.ending = e.ending := by
  rcases h with same | ⟨rs, rs', h, h', _⟩
  · rw [← Event.ending_clear, same, Event.ending_clear]
  · simp [Event.ending, h, h']

theorem StepLabel.Spares.congr {x x' y y' : StepLabel} (hx : x.Alike x') (hy : y.Alike y')
    (h : y.Spares x) : y'.Spares x' := by
  obtain ⟨kept, h⟩ := h
  refine ⟨fun g eq b hb act ha => kept g (hx.2.2.1.trans eq) b hb act ((hy.2.2.2 act).mpr ha), ?_⟩
  intro e' he'
  cases some_ : e'.kind.records with
  | true =>
    obtain ⟨b, kb⟩ : ∃ b, e'.kind = .window b := by
      cases k : e'.kind with
      | window b => exact ⟨b, rfl⟩
      | _ => rw [k] at some_; cases some_
    refine ⟨by simp [kb], by simp [kb], by simp [Event.ending, kb], ?_, ?_, ?_⟩
    · exact fun g _ => ⟨fun i _ => ⟨fun point => by simp [kb], by simp [kb]⟩, fun a k => by simp [kb] at k⟩
    · exact fun act _ name n => by simp [Event.names, kb] at n
    · exact fun f' _ rs' _ r _ n => by simp [Event.rebinds, kb] at n
  | false =>
    obtain ⟨e, he, al⟩ := hy.2.1.mem he' some_
    obtain ⟨hs, hj, hend, hg, hn, hr⟩ := h e he
    rw [← hx.1]
    refine ⟨fun k => hs (al.kind k (by simp)), fun k => hj (al.kind k (by simp)), al.ending.trans hend, ?_, ?_, ?_⟩
    · intro g eq
      obtain ⟨h1, h3⟩ := hg g (hx.2.2.1.trans eq)
      refine ⟨fun i mem => ⟨fun point k => (h1 i mem).1 point (al.kind k (by simp)),
        fun k => (h1 i mem).2 (al.kind k (by simp))⟩, fun a k => ?_⟩
      obtain ⟨d, k⟩ := al.access k
      have out := h3 _ k
      exact out
    · exact fun act ha name n => hn act ((hx.2.2.2 act).mpr ha) name (al.names n)
    · intro f' hf' rs' k' r mem n
      obtain ⟨f, hf, alf⟩ := hx.2.1.mem hf' (congrArg EvKind.records k')
      rcases alf with same | ⟨ts, ts', t, t', same⟩
      · have same : f'.kind.clear = f.kind.clear := congrArg Event.kind same
        rw [k'] at same
        exact hr f hf rs' (EvKind.of_clear same.symm (by simp)) r mem (al.rebinds n)
      · have eq : ts' = rs' := EvKind.scopeEnd.inj (t'.symm.trans k')
        subst eq
        exact hr f hf ts t r ((same r).mpr mem) (al.rebinds n)

theorem StepLabel.Independent.congr {x x' y y' : StepLabel} (hx : x.Alike x') (hy : y.Alike y')
    (h : x.Independent y) : x'.Independent y' := by
  obtain ⟨hs, ha, ho, hyx, hxy, hw⟩ := h
  refine ⟨by rw [← hx.1, ← hy.1]; exact hs, ?_, ?_, hyx.congr hx hy, hxy.congr hy hx, ?_⟩
  · intro e' he' f' hf' a b ka kb
    obtain ⟨e, he, ale⟩ := hx.2.1.mem he' (congrArg EvKind.records ka)
    obtain ⟨f, hf, alf⟩ := hy.2.1.mem hf' (congrArg EvKind.records kb)
    obtain ⟨_, ka⟩ := ale.access ka
    obtain ⟨_, kb⟩ := alf.access kb
    have out := ha e he f hf _ _ ka kb
    exact out
  · intro e' he' f' hf' o b b' ub ub'
    obtain ⟨e, he, ale⟩ := hx.2.1.mem he' (EvKind.records_of_use ub)
    obtain ⟨f, hf, alf⟩ := hy.2.1.mem hf' (EvKind.records_of_use ub')
    exact ho e he f hf o b b' (ale.objectUse.trans ub) (alf.objectUse.trans ub')
  · intro e' he' f' hf' a b w ka kb
    obtain ⟨e, he, ale⟩ := hx.2.1.mem he' (congrArg EvKind.records ka)
    obtain ⟨f, hf, alf⟩ := hy.2.1.mem hf' (congrArg EvKind.records kb)
    obtain ⟨_, ka⟩ := ale.access ka
    obtain ⟨_, kb⟩ := alf.access kb
    have out := hw e he f hf _ _ w ka kb
    exact out

/-- Under the environment with every order open, from a machine an execution
reaches: the second of two steps that do not depend on each other, taken one
after the other, is taken first, the first then follows, each with a label
alike its own, to a machine alike the one the two reached. The code may have
another execution with a stuck strand or a race. -/
def StepsExchange : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m₁ m₂ : Machine P) (a b : StepSource),
    Reaches c env.unordered (Machine.start c) m →
    stepAt c env.unordered m a = some m₁ → stepAt c env.unordered m₁ b = some m₂ →
    (stepLabelOf m m₁ a).Independent (stepLabelOf m₁ m₂ b) →
    ∃ m₁' m₂', stepAt c env.unordered m b = some m₁' ∧ stepAt c env.unordered m₁' a = some m₂' ∧
      (stepLabelOf m m₁' b).Alike (stepLabelOf m₁ m₂ b) ∧ (stepLabelOf m₁' m₂' a).Alike (stepLabelOf m m₁ a) ∧
      Machine.Alike m₂ m₂'

/-- Under the environment with every order open, from a machine an execution
reaches: two steps of one machine that do not depend on each other are taken
in either order, each with a label alike its own, to alike machines, where
the host's termination has come at none of the places of the order of host
effects that the two steps together take (`terminatesBy`). Each step alone
takes the first of those places. Where the termination has come at a later
one, the step taken second makes no host effect [HOST-2], and their labels do
not show it. -/
def StepsExchangeDiamond : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m ma mb : Machine P) (a b : StepSource),
    Reaches c env.unordered (Machine.start c) m →
    stepAt c env.unordered m a = some ma → stepAt c env.unordered m b = some mb →
    (∀ i, i < ((stepEvents m ma).filter Event.host).length + ((stepEvents m mb).filter Event.host).length →
      terminatesBy env (m.hostDone + i) = false) →
    (stepLabelOf m ma a).Independent (stepLabelOf m mb b) →
    ∃ mab mba, stepAt c env.unordered ma b = some mab ∧ stepAt c env.unordered mb a = some mba ∧
      (stepLabelOf ma mab b).Alike (stepLabelOf m mb b) ∧ (stepLabelOf mb mba a).Alike (stepLabelOf m ma a) ∧
      Machine.Alike mab mba

/-- Steps respect `Machine.Alike`: a step from a machine an execution reaches
is taken from every alike machine an execution reaches, with a label alike
its own, to an alike machine. -/
def AlikeRespectsSteps : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m m' n : Machine P) (s : StepSource),
    Reaches c env.unordered (Machine.start c) m → Reaches c env.unordered (Machine.start c) m' →
    Machine.Alike m m' → stepAt c env.unordered m s = some n →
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
open reaches from the start, a label a step's label, two
labels independent as `StepLabel.Independent` says, and two states
equivalent when they are alike. -/
theorem exchanges_of (hEx : StepsExchange) (hResp : AlikeRespectsSteps) [Code C P] (c : C) (env : Env) :
    Confluence.Exchanges (labeledStep c env) Machine.Alike (Reaches c env.unordered (Machine.start c))
      StepLabel.Independent := {
  refl := Machine.Alike.refl
  trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  bisim := fun m m' n l g g' e h => by
    obtain ⟨hs, hl⟩ := labeledStep_some.mp h
    obtain ⟨n', hs', hl', e'⟩ := hResp C P c env m m' n l.source g g' e hs
    exact ⟨n', labeledStep_some.mpr ⟨hs', hl'.trans hl⟩, e'⟩
  goodStep := fun _ _ _ g h => g.tail (labeledStep_some.mp h).1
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

/-- `m₁` and `m₂` are reached from one machine, `m₂` with late steps between:
those steps alone where the execution goes on, and where it ended the step
that ended it after them, which `m₁` has without them. A strand may end the
execution while a later member is ahead of an earlier one, and no step
follows the end, so the late steps come before it. That step gives the same
end and like events with the late steps before it and without them, and the
machine `m₁` takes it from is one the execution reaches, which `m₁` alone does
not show: machines that differ in a value the step overwrites lead to the same
one. The orders place the effects of the serial part first, so the late steps
are taken with every order open. -/
def LateAside [Code C P] (c : C) (env : Env) (last m₁ m₂ : Machine P) : Prop :=
  LateReaches c env.unordered last m₁ m₂ ∨
    ∃ (u₁ u₂ : Machine P) (s : StepSource), Reaches c env (Machine.start c) u₁ ∧
      LateReaches c env.unordered last u₁ u₂ ∧
      stepAt c env u₁ s = some m₁ ∧ stepAt c env.unordered u₂ s = some m₂ ∧
      m₁.ended.isSome = true ∧ m₂.ended = m₁.ended ∧
      EventsAlike (stepEvents u₂ m₂) (stepEvents u₁ m₁)

/-- At `m₁`, no source that concerns a strand that is not late at `last`
takes a step under `env`. -/
def NoSerialStep [Code C P] (c : C) (env : Env) (last m₁ : Machine P) : Prop :=
  ∀ s : StepSource, ¬ AfterIncomplete last (m₁.originOf s.concerns) → stepAt c env m₁ s = none

/-- What the simulation compares of two machines in neither of which a strand
owes a step: the end, the store, the members of overlap sites, which strands
have completed, whether every taken site is past its join, and which objects a
statement holds. -/
structure Machine.Matches {P : Type} (m n : Machine P) : Prop where
  ended : m.ended = n.ended
  store : SameStore m.store n.store
  members : ∀ x, x ∈ m.members ↔ x ∈ n.members
  completed : ∀ s, (m.strand? s).map (·.completed) = (n.strand? s).map (·.completed)
  settled : m.Settled ↔ n.Settled
  holding : ∀ o, (∃ st ∈ m.strands, o ∈ st.holding) ↔ (∃ st ∈ n.strands, o ∈ st.holding)

/-- `m₁` and `m₂` rearrange the execution under `env` that reached `m`:
under `env'`, which keeps `env`'s choice at each site and reorders only taken
members' places in the orders, a serial execution reaches `m₁` from the
start, late steps give `m₂` (`LateAside`), and `m`'s history comes to `m₂`'s
by exchanges [HOST-1] allows. `m₂` ends as `m` does, and has the same state of
every shared object and the same objects held; each member of `m` is one of
`m₂`, and each end of a shared object's handle in `m₂` is one `m` has of the
same origin, so no late origin of `m₂` ends one that it does not end in `m`.
`m₂` holds all `m` holds where no strand of `m` owes a step. In the middle of
an object's cleanup, also of one the end of the execution cut short, no serial
execution need do so: the member that ends the last handle in order may be
another one, which completes only once the cleanup is done
(`Fixtures/CleanupTransfer.lean`). -/
structure Rearranged [Code C P] (c : C) (env env' : Env) (m m₁ m₂ : Machine P) : Prop where
  choice : env'.overlap = env.overlap
  reordering : MemberReordering m env env'
  serial : SerialReaches c env' (Machine.start c) m₁
  late : LateAside c env' m m₁ m₂
  ended : m₂.ended = m.ended
  states : ∀ o, m₂.store.root? (.state o) = m.store.root? (.state o)
  holding : ∀ o, (∃ st ∈ m₂.strands, o ∈ st.holding) ↔ (∃ st ∈ m.strands, o ∈ st.holding)
  members : ∀ x ∈ m.members, x ∈ m₂.members
  handleEnds : ∀ e ∈ m₂.trace.toList, ∀ o, e.kind = .handleEnd o →
    (∃ ob, m₂.obj? o = some ob ∧ ob.kind = .shared) →
    ∃ e' ∈ m.trace.toList, e'.kind = e.kind ∧ e'.origin = e.origin
  matched : m.OwesNothing → Machine.Matches m₂ m
  hostOrder : HostOrderAdmits m (history m₂.trace) (history m.trace)

/-- What an execution of a permitted choice under `env` that reached `m`
gives the pieces that rearrange it: the premises the three simulation
statements take (`ChoiceFaithful`, `HandlesFaithful`), the host's termination absent among them
(`HostTerminated`), and no race in its trace, which `ChapterTwelveRaceFree`
gives of them. -/
structure TakenFaithful {C P Q : Type} [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (m : Machine P) : Prop where
  facts : ChoiceFaithful (P := P) c env J T
  handles : HandlesFaithful (P := P) c env
  reached : Reaches c env (Machine.start c) m
  covered : OrdersCover env m
  notTerminated : ¬ HostTerminated m
  raceFree : ¬ Race m.trace

/-- Piece 1 (block M1). (a) A final execution that overlaps nothing, whose
members all returned, is matched by a serial final execution of the
permitted choice with the same store, end and history. (b) A serial
execution of the permitted choice that the host has not terminated is matched
by an execution that overlaps nothing under the same environment, with the
same end and history as the history shows it; where no strand that is not late
at its last machine has a step left, that one is final, holds the same state
of every object no strand holds, and the same store where every taken site is
past its join and no strand owes a step (`Machine.Settled`). Both take the
members' premises of every execution that takes no more sites
(`ChoiceFaithful`), since each speaks of two choices and its proof passes
through those between them; neither speaks of the execution piece 2
rearranges. -/
def SerialMatchesInOrder : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain),
    ChoiceFaithful (P := P) c env J T →
    (∀ m : Machine P, Reaches c env.inOrder (Machine.start c) m → Final c env.inOrder m → MembersReturned m →
      ∃ m', SerialReaches c env (Machine.start c) m' ∧ Final c env m' ∧ SameStore m.store m'.store ∧
        m'.ended = m.ended ∧ (history m.trace).map Event.proj = (history m'.trace).map Event.proj) ∧
    (∀ m₁ : Machine P, SerialReaches c env (Machine.start c) m₁ → ¬ HostTerminated m₁ →
      ∃ m', Reaches c env.inOrder (Machine.start c) m' ∧ m'.ended = m₁.ended ∧
        (history m₁.trace).map Event.proj = (history m'.trace).map Event.proj ∧
        (NoSerialStep c env m₁ m₁ → Final c env.inOrder m' ∧
          (∀ o, (∀ st ∈ m₁.strands, o ∉ st.holding) →
            m'.store.root? (.state o) = m₁.store.root? (.state o)) ∧
          (m₁.Settled → SameStore m₁.store m'.store)))

/-- Piece 2 (block M2b). A faithful execution of the permitted choice is
rearranged, by exchanging steps that do not depend on each other, into a
serial execution followed by late steps; where the execution is final and
ended or left no strand owing a step, no strand that is not late at the serial
part's last machine has a step left there. An order of handle ends may stop a
strand in a cleanup that in serial order another strand owes; the first then
goes on (`Fixtures/CleanupCutByOrder.lean`). -/
def TakenReordersToSerial : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (m : Machine P),
    TakenFaithful c env J T m →
    ∃ (env' : Env) (m₁ m₂ : Machine P), Rearranged c env env' m m₁ m₂ ∧
      (Final c env m → (m.ended = none → m.OwesNothing) → NoSerialStep c env' m₁ m₁)

/-- Piece 3 (block M2c). The late steps of a rearrangement change nothing the
three statements compare: not the end; not the state of an object that no
strand holds, that no late origin created and none of whose handles a late
origin ended (`UntouchedLate`); not which objects a statement holds; and they
add to the history only host events of late origins. -/
def LateStepsLeave : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q)
    (T : CellDomain) (m : Machine P) (env' : Env) (m₁ m₂ : Machine P),
    TakenFaithful c env J T m → Rearranged c env env' m m₁ m₂ →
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

theorem Swaps.mem {α : Type} {ok : α → α → Prop} {l l' : List α} (h : Swaps ok l l') :
    ∀ x, x ∈ l' → x ∈ l := by
  induction h with
  | refl => exact fun _ hx => hx
  | swap pre post l a b _ _ ih =>
    intro x hx
    have h := ih x hx
    simp only [List.mem_append, List.mem_cons] at h ⊢
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

theorem Merge.mem_left {α : Type} {l r out : List α} (h : Merge l r out) : ∀ x, x ∈ l → x ∈ out := by
  induction h with
  | nil => exact fun _ hx => hx
  | left a _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih x hx)
  | right b _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)

/-- The host has terminated an execution exactly where its history holds the
termination's event. -/
theorem hostTerminated_iff {m : Machine P} :
    HostTerminated m ↔ ∃ e ∈ history m.trace, ∃ status, e.kind = .hostTermination status := by
  constructor
  · rintro ⟨e, he, status, hk⟩
    exact ⟨e, List.mem_filter.mpr ⟨he, by simp [Event.host, hk]⟩, status, hk⟩
  · rintro ⟨e, he, status, hk⟩
    exact ⟨e, (List.mem_filter.mp he).1, status, hk⟩

/-- An execution whose history interleaves another's with more host effects
holds the host's termination where that one does. -/
theorem Merge.hostTerminated {m n : Machine P} {late : List Event}
    (h : Merge (history m.trace) late (history n.trace)) (hm : HostTerminated m) : HostTerminated n := by
  obtain ⟨e, he, status, hk⟩ := hostTerminated_iff.mp hm
  exact hostTerminated_iff.mpr ⟨e, h.mem_left e he, status, hk⟩

/-- Histories [HOST-1] admits as one another's rearrangement both hold the
host's termination or neither does. -/
theorem HostOrderAdmits.hostTerminated {m n : Machine P}
    (h : HostOrderAdmits m (history n.trace) (history m.trace)) (hn : HostTerminated n) :
    HostTerminated m := by
  obtain ⟨h₁, hs, hp⟩ := h
  obtain ⟨e, he, status, hk⟩ := hostTerminated_iff.mp hn
  have hm : e.proj ∈ h₁.map Event.proj := by
    rw [hp]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨e', he', same⟩ := List.mem_map.mp hm
  have kind : e'.kind.observed = e.kind.observed := congrArg Prod.snd same
  rw [hk] at kind
  refine hostTerminated_iff.mpr ⟨e', hs.mem e' he', status, ?_⟩
  cases hk' : e'.kind <;> rw [hk'] at kind <;> simp_all [EvKind.observed]

/-- An environment that reorders `env`'s orders and keeps its choice takes no
more sites. -/
theorem MemberReordering.within {m : Machine P} {env env' : Env} (h : MemberReordering m env env')
    (choice : env'.overlap = env.overlap) : env'.Within env := by
  obtain ⟨outcome, writes, termination, value, maps, exhaust, _⟩ := h
  exact ⟨fun o n t => by rw [choice] at t; exact t, exhaust, outcome, writes, termination, value, maps⟩

/-! ## The simulation of a taken member

The comparison is at a position already reached. Only the isolated step
supplies prospective accesses. A suspended starter keeps its position
*before* the row that launched its children. -/

section
variable [Code C P]

/-- A place has the same shape and contents down its whole subtree. -/
def PlaceAgrees (s t : Store) (p : Place) : Prop :=
  s.placeExists p = t.placeExists p ∧
    ∀ q, p.covers q = true → s.get? q = t.get? q

/-- Each step outside the member's subtree preserves the place, from
launch to the position compared. A host production can write through
arguments before the waiting strand resumes [HOST-2, HOST-3]. Use that
strand's origin to locate the step. Inner steps are treated at the join. -/
def OutsidePreserves (c : C) (env : Env) (start m : Machine P) (y : StrandId) (p : Place) : Prop :=
  ∀ u v src, Reaches c env start u → stepAt c env u src = some v → Reaches c env v m →
    ¬ y <+: u.originOf src.concerns → PlaceAgrees u.store v.store p

/-- Steps owed solely to being the last handle can be interspersed with
the releases of program places [EXEC-2]. -/
def Pending.programPlace (m : Machine P) : Pending → Bool
  | .endOfLife _ _ => false
  | .release p _ => (m.cleanupObject? p).isNone
  | .drop _ => true

/-- Whether strand `z` owes a step of an object's cleanup next. -/
def Machine.OwesCleanup (n : Machine P) (z : StrandId) : Prop :=
  ∃ t owed rest, n.strand? z = some t ∧ t.pending = owed :: rest ∧ owed.programPlace n = false

/-- The running control, including the program releases still owed.
Advance the solo side past any leading object cleanup. The actual
side can still owe such steps when it ended the last handle. -/
def MemberControl (m n : Machine P) (st t : Strand P) : Prop :=
  st.frames = t.frames ∧ st.completed = t.completed ∧ st.reach = t.reach ∧
  st.pending.filter (Pending.programPlace m) = t.pending.filter (Pending.programPlace n) ∧
  (∀ p ∈ t.pending.head?, p.programPlace n = true) ∧
  st.mode = .run ∧ t.mode = .run ∧ st.id = t.id ∧ st.member = true ∧ t.member = true ∧
  st.resultTo = none ∧ t.resultTo = none

/-- What the rows and guard tests of an execution keep with no read of a
handle, by routes alone. -/
theorem RowsStayLocalIn.keptBy {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (h : RowsStayLocalIn c env m) : RowsKeptBy FrozenBorrow.Order.Keeps c env m := by
  refine ⟨fun m₀ st f callers s' evs ctl taken mem run idle frames row => ?_,
    fun m₀ st f callers o hd seen next b reads taken mem mode frames len eq => ?_⟩
  · have here := h.1 m₀ st f callers s' evs ctl taken mem run idle frames row
    exact ⟨here.2.2.1, here.2.2.2.1⟩
  · obtain ⟨reached, v, step, rest⟩ := id taken
    exact (h.2.2.2 m₀ st f callers o hd seen next b reads
      ⟨reached, .step _ _ _ (.strand st.id) step rest⟩ mem mode frames len eq).1 taken

/-- An object with a live root is live. -/
theorem Machine.liveAt_of_root {P : Type} {m : Machine P} {o : ObjId} {r : Root}
    (h : m.liveRoot o r = true) : m.liveAt o = true := by
  unfold Machine.liveRoot at h
  unfold Machine.liveAt
  cases found : m.obj? o with
  | none => simp [found] at h
  | some ob =>
    simp only [found, Option.any_some, Bool.and_eq_true] at h ⊢
    exact h.1.2

/-- A handle at a place of a route is one the store holds. -/
theorem FrozenBorrow.Link.stored {l : FrozenBorrow.Link} {s : Store} (at_ : l.atStore s) :
    ∃ q h, s.get? q = some h ∧ l.obj ∈ h.handleList :=
  ⟨l.place, .owned (.handle l.obj), at_, List.mem_cons_self⟩

/-- The object that a route keeps alive has a handle in the store. -/
theorem FrozenBorrow.Order.Keeps.stored {P : Type} {m : Machine P} {actor : StrandId} {o : ObjId}
    (h : FrozenBorrow.Order.Keeps m actor o) : ∃ q h, m.store.get? q = some h ∧ o ∈ h.handleList := by
  obtain ⟨ls, route⟩ := h
  obtain ⟨l, mem, rfl⟩ := route.path.chain.last
  exact FrozenBorrow.Link.stored (route.path.links l mem).1

theorem FrozenBorrow.Order.Keeps.live {P : Type} {m : Machine P} {actor : StrandId} {o : ObjId}
    (h : FrozenBorrow.Order.Keeps m actor o) : m.liveAt o = true := by
  obtain ⟨ls, route⟩ := h
  obtain ⟨l, mem, rfl⟩ := route.path.chain.last
  exact (route.path.links l mem).2

/-- Storage the isolated step may need. The object of a frozen access has a
handle in the store, whether the frame reads it or a caller keeps it. -/
def MemberStorage (n : Machine P) (t : Strand P) (p : Place) : Prop :=
  match p.root with
  | .state o => o ∈ t.reach.holding
  | .frozen o => ∃ q h, n.store.get? q = some h ∧ o ∈ h.handleList
  | .word o => n.privateWord t.id p.root = true ∧ n.liveRoot o p.root = true
  | _ => True

/-- Neither execution has recorded the end of this object's life, a frozen
value's or a word's. A fresh creation can have no record yet on either side. -/
def ObjectRetained (m n : Machine P) (o : ObjId) : Prop :=
  (m.obj? o).all Obj.live = true ∧ (n.obj? o).all Obj.live = true

/-- Keep protected frozen values and words across changes of frame, by
lifetime and not by the isolated machine's selection or confinement at one
moment: the isolated machine at a pause and the one after the last child
need not both hold a word private to the starter. An unused reference can
still select an isolated handle after actual cleanup. -/
def MemberRetained (m n : Machine P) (t : Strand P) (p : Place) : Prop :=
  match p.root with
  | .frozen o | .word o => ObjectRetained m n o
  | _ => MemberStorage n t p

/-- A position of an ordinary or completed child. Agreement on storage is
conditional on protection from outside writes. The place lemma discharges
that condition for the next isolated accesses. -/
structure MemberPosition (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (start n : Machine P) : Prop where
  birth : MemberStart c env m y k start
  alone : StepsAlone c env.solo y (fun _ => True) start n
  strand : m.strand? y = some st
  id : st.id = y
  counts : ∀ o, y <+: o → m.counts o = n.counts o
  /-- The birth remains historical after a retry. A simulation position
  also needs the key in the machine being compared. -/
  currentKey : (y, k) ∈ m.members
  control : ∃ t, n.strand? y = some t ∧ MemberControl m n st t ∧
    ∀ p, MemberRetained m n t p → OutsidePreserves c env start m y p →
      PlaceAgrees m.store n.store p

/-- A step's footprint as obtained from the isolated run, including the
places named by the running frame and changes of activation lifetime.
The handle reads required by `SoloRow` are among these access events.
Object cleanup is justified from its own handle and walk, independently
of whether the other side also ends the object's life. -/
def MemberNeeds (c : C) (env : Env) (n : Machine P) (y : StrandId) (p : Place) : Prop :=
  ∃ t, n.strand? y = some t ∧ MemberStorage n t p ∧
    ((∃ f fs name, t.frames = f :: fs ∧ p = Place.binding f.act name) ∨
      ∃ next, stepBy c env.solo n y = some next ∧
        ((∃ e ∈ stepEvents n next, ∃ a, e.kind = .access a ∧ p = a.place) ∨
          (∃ act name, p = Place.binding act name ∧
            ¬ (act ∈ n.store.acts ↔ act ∈ next.store.acts))))

/-- The reduction accesses are determined at the launch, before the
children have done anything. -/
def TargetsProtected (c : C) (env : Env) (m : Machine P) (y : StrandId) (b : MemberSite P) : Prop :=
  ∀ x : CellPart, b.Uses c env x → ∀ a ∈ x.reductionAccesses b.starter.reach,
    OutsidePreserves c env b.start m y a.place

/-- The starter waits at this very launch. Each completed child has
an isolated return from the common launch, with its own copies still
present. A child still running owes no return. -/
structure MemberWaiting (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (n : Machine P) : Prop where
  launch : b.Occurs c env m
  paused : ∃ start, MemberPosition c env b.before y k b.starter start n
  current : m.strand? y = some st
  waiting : st.mode = .joining ids b.cells b.next
  pending : st.pending = []
  same : b.start.strand? y = some st
  children : ∀ z ∈ ids, ∃ child key, m.strand? z = some child ∧
    (z, key) ∈ b.start.members ∧ (z, key) ∉ b.before.members ∧
    (child.completed = true → ∃ u, MemberPosition c env m z key child b.start u)

/-- The two positions of the simulation. Neither states definedness of
the actual next step. The first includes returns before the parent joins. -/
def MemberComparison (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) : Prop :=
  (∃ start n, MemberPosition c env m y k st start n) ∨
    ∃ b ids n, MemberWaiting c env m y k st b ids n

/-- One result before the turn test. Only preservation needs the turn. -/
def MemberStepResult (c : C) (env : Env) (m : Machine P) (y : StrandId)
    (post : Machine P → Prop) : Prop :=
  ∃ n effects, stepStrand c env m y = .next n effects ∧
    (stepInTurn env m y effects = true → post (commit n effects))

theorem MemberStepResult.defined {c : C} {env : Env} {m : Machine P} {y : StrandId}
    {post : Machine P → Prop} (h : MemberStepResult c env m y post) :
    ∀ why, stepStrand c env m y ≠ .stop (.stuck why) := by
  obtain ⟨n, effects, raw, _⟩ := h
  intro why
  simp [raw]

theorem MemberStepResult.preserved {c : C} {env : Env} {m m' : Machine P} {y : StrandId}
    {post : Machine P → Prop} (h : MemberStepResult c env m y post)
    (step : stepBy c env m y = some m') : post m' := by
  obtain ⟨n, effects, raw, keep⟩ := h
  unfold stepBy at step
  rw [raw] at step
  cases turn : stepInTurn env m y effects with
  | false => simp [turn] at step
  | true =>
    simp [turn] at step
    exact step ▸ keep turn

/-- An ordinary step keeps the member's launch, and the run alone goes on from
the position it was at. At a nested launch the starter pauses at its current
solo position, just before this very step. -/
def MemberAdvance (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (start n next : Machine P) : Prop :=
  ∃ t, (∃ u, MemberPosition c env next y k t start u ∧ StepsAlone c env.solo y (fun _ => True) n u) ∨
    ∃ b ids, MemberWaiting c env next y k t b ids n ∧ t.completed = false ∧
      b.before = m ∧ b.starter = st ∧ b.start = next

/-- Resume from the same launch as the supplied paused position. -/
def MemberResume (c : C) (env : Env) (y : StrandId) (k : MemberKey)
    (b : MemberSite P) (n next : Machine P) : Prop :=
  ∀ start, MemberPosition c env b.before y k b.starter start n →
    ∃ t u, MemberPosition c env next y k t start u ∧ t.completed = false ∧
      (∃ after, stepBy c env.solo n y = some after ∧
        StepsAlone c env.solo y (fun _ => True) after u) ∧
      ∃ f fs, t.frames = f :: fs ∧ f.point = b.next

end

/-! ## Protection of a member's places

The history is on the actual path. The access that will need protection
can instead come from an isolated extension or a pending reduction. -/

/-- #1118. A vacant slot can cease to exist without its lookup changing.
Keep both its existence and the contents of the entire subtree. -/
def MemberPlaceFrame : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (u v : Machine P) (src : StepSource) (p : Place),
    Reaches c env (Machine.start c) u → stepAt c env u src = some v → ¬ InFootprint u v p →
      PlaceAgrees u.store v.store p

/-- The starter remains suspended with its frames and their activations.
The child's redirects include the starter's and reach the member under
comparison through any intervening launches. -/
def MemberSite.Joining (b : MemberSite P) (u : Machine P) (z : StrandId) (r : StrandReach) : Prop :=
  ∃ child parent ids, u.strand? z = some child ∧ child.completed = false ∧
    child.starter = b.starter.id ∧ u.strand? child.starter = some parent ∧
    parent.mode = .joining ids b.cells b.next ∧ z ∈ ids ∧
    parent.frames = b.starter.frames ∧ (∀ f ∈ parent.frames, f.act ∈ u.store.acts) ∧
    parent.reach = b.starter.reach ∧ child.reach.holding = parent.reach.holding ∧
    child.reach.readOnly = parent.reach.readOnly ∧ parent.reach.redirect <:+ child.redirect ∧
    child.redirect <:+ r.redirect ∧
    ∀ i cl, b.cells[i]? = some cl → (cl.places, copyPlace (z, 0) i) ∈ child.redirect

section
variable {Q : Type} [Code C P]

/-- At a divergence within a context keep the two direct siblings, whose
views are compared even when descendants perform the accesses. -/
def MemberDivergence (c : C) (env : Env) (start m u : Machine P) (y s : StrandId) : Prop :=
  (∃ x, x ≠ [] ∧ IsContext u x ∧ ¬ (x <+: y ↔ x <+: s)) ∨
  ∃ b : MemberSite P, ∃ z w k l, b.Occurs c env m ∧ Reaches c env b.start start ∧
    b.Starts z k ∧ b.Starts w l ∧ k.index ≠ l.index ∧
    (z, k) ∈ start.members ∧ (w, l) ∈ start.members ∧ z <+: y ∧ w <+: u.originOf s

/-- The actual member and its enclosing taken launches along every path
between birth and the unfinished position. Private bindings are also
protected from outside reads, which matters for handles to private words. -/
structure MemberHistory (c : C) (env : Env) (start m : Machine P) (y : StrandId)
    (k : MemberKey) (st : Strand P) : Prop where
  birth : MemberStart c env m y k start
  current : m.strand? y = some st
  unfinished : st.completed = false
  running : m.ended = none
  launch : ∃ b : MemberSite P, b.Occurs c env m ∧ b.start = start ∧ b.Starts y k
  ancestors : ∀ z l, (z, l) ∈ start.members → l.taken = true → z <+: y →
    ∃ b : MemberSite P, b.Occurs c env m ∧ b.Starts z l ∧ Reaches c env b.start start ∧
      ∀ u, Reaches c env start u → Reaches c env u m → b.Joining u z st.reach
  live : ∀ u, Reaches c env start u → Reaches c env u m →
    ∃ t, u.strand? y = some t ∧ t.completed = false ∧ t.reach = st.reach ∧
      (∀ f ∈ t.frames, y <+: f.act.1 ∧ f.act ∈ u.store.acts) ∧
      (∀ o ∈ t.reach.holding, ∃ h ∈ u.strands, h.id <+: y ∧ o ∈ h.holding)
  outside : ∀ u v src, Reaches c env start u → stepAt c env u src = some v → Reaches c env v m →
    ¬ y <+: u.originOf src.concerns → MemberDivergence c env start m u y src.concerns ∧
      ∀ act : ActId, y <+: act.1 →
        (act ∈ u.store.acts ↔ act ∈ v.store.acts) ∧
        ∀ e ∈ stepEvents u v, ∀ a, e.kind = .access a →
          ∀ name, a.place.overlaps (Place.binding act name) = false

/-- The pre-row bindings include the reference values used to select
places. No step is needed to compare them. -/
def MemberBindingsAgree (m n : Machine P) (st : Strand P) : Prop :=
  ∀ f fs, st.frames = f :: fs → ∀ name, PlaceAgrees m.store n.store (Place.binding f.act name)

/-- A return writes one of the destinations saved by a call. A tail transfer
replaces the callee activation but retains its destinations and the suspended
caller stack. A program release consumes a place queued by a scope exit or
tail transfer. Locate each operand at the actual row that selected it. -/
def MemberSavedPlace (c : C) (env : Env) (start m : Machine P) (y : StrandId)
    (t : Strand P) (a : Access) : Prop :=
  ∃ u r f fs store evs ctl p, Reaches c env start u ∧ StepTaken c env m u y ∧
    u.strand? y = some r ∧ r.frames = f :: fs ∧ r.mode = .run ∧ r.pending = [] ∧
    execRow r.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl ∧
    LocalTo [u.store] f.act r.reach.redirect p ∧ a.place = r.reached p ∧
    ((∃ entry args dests resume g, ctl = .call entry args dests resume ∧
        t.frames = g :: { f with point := resume } :: fs ∧ g.origin = f.origin ∧
        g.dests = dests ∧ p ∈ dests ∧ a.kind = .write) ∨
     (∃ rel walk rest, ((∃ ends next, ctl = .scopeExit ends rel next) ∨
                         (∃ entry args, ctl = .tail entry args rel)) ∧
        (p, walk) ∈ rel ∧ t.pending = .release a.place walk :: rest ∧ a.kind = .consume))

/-- An operand of the isolated row, a destination of its control, or
the initial write of an object. Frame agreement transports selection to
the actual store. The earlier handle reads belong to the isolated row. -/
def MemberRowPlace (c : C) (m n next : Machine P) (t : Strand P) (a : Access) : Prop :=
  ∃ f fs store evs ctl, t.frames = f :: fs ∧ t.pending = [] ∧
    execRow t.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs ctl ∧
    ((∃ p prior rest, a.place = t.reached p ∧ LocalTo [m.store] f.act t.reach.redirect a.place ∧
        (let stamp := rowStamp c n store t f fs ctl
         ∃ raw, RowEvent.accesses evs = prior ++ raw :: rest ∧ stamp.access raw = a ∧
           HandleSource (FrozenBorrow.Order.Keeps n t.id) n t f prior a.place ∧
           ∀ r ∈ prior, ∃ e ∈ stepEvents n next, e.kind = .access (stamp.access r))) ∨
     (∃ p ∈ ctl.places, a.place = t.reached p ∧ LocalTo [m.store] f.act t.reach.redirect p ∧
        a.kind = .write ∧ a.claim = false ∧ a.admitted t.writes = true) ∨
     (∃ kind walk value dest resume, ctl = .create kind walk value dest resume ∧
        let o := (f.origin, (n.counts f.origin).creations)
        a.place = ⟨kind.root o, []⟩ ∧ n.obj? o = none ∧
        ∃ e ∈ stepEvents n next, e.kind = .create o))

/-- Source of each prospective place. The cover is in the extended solo
trace. The actual launch's members are still listed there. -/
def MemberSources (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (start m n : Machine P) (y : StrandId) : Prop :=
  ∀ p, MemberNeeds c env n y p →
    ∃ t, n.strand? y = some t ∧
      ((∃ f fs name, t.frames = f :: fs ∧ p = Place.binding f.act name) ∨
       ∃ next, stepBy c env.solo n y = some next ∧
         ((∃ act name, p = Place.binding act name ∧ y <+: act.1 ∧
             ¬ (act ∈ n.store.acts ↔ act ∈ next.store.acts)) ∨
          (∃ e ∈ stepEvents n next, ∃ a, e.kind = .access a ∧ p = a.place ∧
            (∀ x ∈ start.members, x ∈ next.members) ∧ EnclosingCover V den next y a ∧
            (MemberRowPlace c m n next t a ∨ MemberSavedPlace c env start m y t a))))

/-- The same interval as `OutsidePreserves`, before applying the frame. -/
def OutsideFootprint (c : C) (env : Env) (start m : Machine P) (y : StrandId) (p : Place) : Prop :=
  ∀ u v src, Reaches c env start u → stepAt c env u src = some v → Reaches c env v m →
    ¬ y <+: u.originOf src.concerns → ¬ InFootprint u v p

/-- A root that is not ordinary, a frozen value or a word, is no binding. -/
theorem OrdinaryRoot.not_binding {r : Root} (h : ¬ OrdinaryRoot r) (act : ActId) (name : String) :
    r ≠ .binding act name := by
  rintro rfl
  exact h trivial

/-- Agreement available before following handles through frozen objects. -/
def OrdinaryNeedsAgree (c : C) (env : Env) (m n : Machine P) (y : StrandId) : Prop :=
  ∀ p, MemberNeeds c env n y p → OrdinaryRoot p.root → PlaceAgrees m.store n.store p

end

/-- #1119. Recover the actual history without a solo execution. -/
def MemberLineage : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st start, (y, k) ∈ m.members → k.taken = true → m.ended = none →
      m.strand? y = some st → st.completed = false → MemberStart c env m y k start →
      MemberHistory c env start m y k st

/-- #1120. Only running positions need a prospective solo access. -/
def MemberPlaceSources : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st start n, MemberHistory c env start m y k st →
      MemberPosition c env m y k st start n → MemberBindingsAgree m n st →
      MemberSources c env V den start m n y

/-- #1121. The waiting interval begins after the child launch. Its
targets come from the starter's reach before the children redirect. -/
def MemberOrdinaryPlaces : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st start, MemberHistory c env start m y k st →
      (∀ n, MemberPosition c env m y k st start n → MemberSources c env V den start m n y →
        ∀ p, MemberNeeds c env n y p → OrdinaryRoot p.root → OutsideFootprint c env start m y p) ∧
      (∀ b ids n, MemberWaiting c env m y k st b ids n → Reaches c env start b.before →
        b.Targets c env V den T → ∀ x : CellPart, b.Uses c env x →
          OutsideFootprint c env b.start m y (b.starter.reached x.cell))

/-- #1122. Follow handle reads from ordinary places. For frozen and word
needs also pass the lifetime fact that makes the position's agreement apply. -/
def MemberObjectPlaces : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st start n, MemberHistory c env start m y k st →
      MemberPosition c env m y k st start n → MemberSources c env V den start m n y →
      OrdinaryNeedsAgree c env m n y →
      ∀ p, MemberNeeds c env n y p → (∃ o, p.root = .frozen o ∨ p.root = .word o) →
        OutsidePreserves c env start m y p ∧
        ∀ o, (p.root = .frozen o ∨ p.root = .word o) → ObjectRetained m n o

/-- #1032. Protect the next isolated step, and every pending target against
steps outside the site. `MemberJoinAvailable` accounts for steps inside it. -/
def MemberPlacesStable : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k (st : Strand P), (y, k) ∈ m.members → k.taken = true → m.ended = none → st.completed = false →
      (∀ start n, MemberPosition c env m y k st start n →
        ∀ p, MemberNeeds c env n y p → PlaceAgrees m.store n.store p) ∧
      (∀ b ids n, MemberWaiting c env m y k st b ids n → TargetsProtected c env m y b)

/-- The same local premises and the same raw step for both branches of
`stepStrand`. Only the postcondition of that step requires its turn. -/
def MemberTransferAt [Code C P] (c : C) (env : Env) (m : Machine P) (y : StrandId)
    (k : MemberKey) (st : Strand P) : Prop :=
  ∀ start n, (y, k) ∈ m.members → k.taken = true → m.ended = none →
    MemberPosition c env m y k st start n → st.completed = false →
    (∀ p, MemberNeeds c env n y p → PlaceAgrees m.store n.store p) →
    MemberStepResult c env m y (MemberAdvance c env m y k st start n)

/-- An ordinary step advances the comparison, possibly to a suspended starter. -/
def MemberStepTransfers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st, MemberTransferAt c env m y k st

/-- Dispatch on the actual queue. Filtering by `Pending.programPlace`
would hide cleanup owed on just one side. -/
def MemberTransfersFor (queue : List Pending → Prop) : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k (st : Strand P), queue st.pending → MemberTransferAt c env m y k st

/-- Rows, including calls, returns, scheduling releases and nested launches. -/
def MemberRowTransfers : Prop := MemberTransfersFor (· = [])

/-- Releases and ends of life, including asymmetric object cleanup. -/
def MemberPendingTransfers : Prop := MemberTransfersFor (· ≠ [])

/-! ## A nested overlap on the starter's solo path -/

/-- A column of returned copies in member order, retaining absent marks.
Each link uses exactly the two starts of the child's contribution proof.
The first execution starts from the identity or absence, the other from
the value left by the preceding member. -/
def Family.CopyChain (T : Owned → Prop) (f : Family) :
    List (Option Held) → Option Held → Option Held → Prop
  | [], current, last => last = current
  | copy :: rest, current, last =>
    ∃ next, f.Leaves T f.initialCopy current copy next ∧ Family.CopyChain T f rest next last

/-- The same launch on two stacks. Entry j becomes a new strand in the
actual execution and frame j above the continuation in isolation. The
machine's private copies occur only on the strand side. The new strand
runs, owes nothing, has not completed and reaches the object the starter's
statement holds. -/
structure JoinLaunch (b : MemberSite P) (ids : List StrandId) (n after : Machine P) : Prop where
  size : ids.length = b.entries.length
  distinct : ids.Nodup
  stack : ∃ (t : Strand P) (frames callers : List (Frame P)),
    b.starter.frames = b.frame :: callers ∧ after.strand? b.starter.id = some t ∧
    t.frames = frames ++ ({ b.frame with point := b.next } :: callers) ∧
    t.reach = b.starter.reach ∧ t.mode = .run ∧ t.pending = [] ∧ t.completed = false ∧
    frames.length = ids.length ∧
    ∀ j z entry args, ids[j]? = some z → b.entries[j]? = some (entry, args) →
      let origin := b.frame.origin
      let count := b.before.counts origin
      let key : MemberKey := { origin, site := count.sites, index := j, taken := true }
      let frame : Frame P := { point := entry, act := (z, 0), origin := z }
      z = origin ++ [count.started + j] ∧ frames[j]? = some frame ∧
      (z, key) ∈ b.start.members ∧ (z, { key with taken := false }) ∈ after.members ∧
      (z, 0) ∉ b.before.store.acts ∧ (z, 0) ∉ n.store.acts ∧
      (z, 0) ∈ b.start.store.acts ∧ (z, 0) ∈ after.store.acts ∧
      (∃ child, b.start.strand? z = some child ∧ child.id = z ∧ child.frames = [frame] ∧
        child.starter = b.starter.id ∧ child.member = true ∧ child.pending = [] ∧
        child.redirect = (((List.range b.cells.length).zip b.cells).map fun (i, cl) =>
          (cl.places, copyPlace (z, 0) i)) ++ b.starter.reach.redirect ∧
        child.mode = .run ∧ child.completed = false ∧
        child.reach.holding = b.starter.reach.holding ∧ child.reach.readOnly = b.starter.reach.readOnly) ∧
      ∀ name : String, name.startsWith copyPrefix = false →
        let p := Place.binding (z, 0) name
        b.start.store.get? p = after.store.get? p ∧
        after.store.get? p = (bindArgs {} (z, 0) args).get? p
  counts : ∀ o, b.starter.id <+: o → b.start.counts o = after.counts o

/-- #1127. Launch on the given paused path, even if there are no entries. -/
def MemberJoinLaunch : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st b ids n start, MemberWaiting c env m y k st b ids n →
      MemberPosition c env b.before y k b.starter start n →
      ∃ after, stepBy c env.solo n y = some after ∧ JoinLaunch b ids n after

/-- The hypotheses at a ready join, before taking the step. -/
structure JoinReady [Code C P] (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (n : Machine P) : Prop where
  member : (y, k) ∈ m.members
  taken : k.taken = true
  live : m.ended = none
  wait : MemberWaiting c env m y k st b ids n
  running : st.completed = false
  ready : waitingAtJoin m ids = none
  targets : TargetsProtected c env m y b

/-- A cell of type `T` takes the values a family can write to it: an
accumulation writes values of `T`, a mark its constant. -/
def Family.WritesTaken (takes : Owned → Bool) (T : Owned → Prop) : Family → Prop
  | .op _ _ => ∀ v, T v → takes v = true
  | .mark x => takes x = true

/-- The inputs the machine needs for reduction. Each target is separate
from the child activations, including their copies. A child's first
activation can be gone already: a self-tail transfer from its first frame
drops it. The cells refer to the store just after the launch row and
before binding the children. -/
structure JoinAvailable [Code C P] (c : C) (env : Env) (T : CellDomain)
    (m : Machine P) (y : StrandId) (st : Strand P) (b : MemberSite P) (ids : List StrandId) : Prop where
  live : m.ended = none
  resources : m.exhausted env = false
  current : m.strand? y = some st
  id : st.id = y
  running : st.completed = false
  pending : st.pending = []
  waiting : st.mode = .joining ids b.cells b.next
  frame : ∃ fs, st.frames = b.frame :: fs
  reach : st.reach = b.starter.reach
  apart : ∀ x x' : CellPart, b.Uses c env x → b.Uses c env x' → x ≠ x' →
    (st.reached x.cell).overlaps (st.reached x'.cell) = false
  targets : ∀ x : CellPart, b.Uses c env x →
    let p := st.reached x.cell
    x.family.Lawful (T x) ∧ x.family.Holds (T x) (m.store.get? p) ∧
    PlaceAgrees m.store b.store p ∧
    (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) ∧
    ∀ a ∈ x.reductionAccesses st.reach,
      a.defined m.store (if a.writes then st.writes else st.reach.holding) = true
  /-- A target that is a map entry receives only entries [PRE-1, PAR-4]. -/
  entries : ∀ x : CellPart, b.Uses c env x →
    x.family.WritesTaken (m.store.takesAt (st.reached x.cell)) (T x)
  /-- What the join combines are parts some member accumulated into. -/
  joined : ∀ x ∈ joinedParts m.store (ids.map fun z => (z, 0)) 0 b.cells, b.Uses c env x
  /-- Every copy still holds the start of a part the join leaves out. -/
  idle : ∀ x : CellPart, x.In b.cells → x ∉ joinedParts m.store (ids.map fun z => (z, 0)) 0 b.cells →
    ∀ z ∈ ids, m.store.get? (x.copy (z, 0)) = x.family.initialCopy
  children : ∀ z ∈ ids,
    ∃ (child : Strand P) (key : MemberKey) (u : Machine P), child.completed = true ∧ child.resultTo = none ∧
      (z, key) ∉ b.before.members ∧ MemberPosition c env m z key child b.start u ∧
      ∀ x : CellPart, x.In b.cells →
        let p := x.copy (z, 0)
        m.store.get? p = u.store.get? p ∧ x.family.Holds (T x) (m.store.get? p) ∧
        (m.store.get? p = none ∨ ∃ v, m.store.get? p = some (.owned v) ∧ T x v)

/-- #1128. Protect the targets through the children and recover each
returned copy, including the identity of a child that made no update. -/
def MemberJoinAvailable : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st b ids n, JoinReady c env m y k st b ids n → JoinAvailable c env T m y st b ids

/-- Read a column before the join drops the activations. -/
def returnedCopies (s : Store) (ids : List StrandId) (x : CellPart) : List (Option Held) :=
  ids.map fun z => s.get? (x.copy (z, 0))

/-- The committed machine and its resumed strand. Reduction specifies
the value for every matching chain, independently of building a chain. -/
structure JoinReduced [Code C P] (c : C) (env : Env) (T : CellDomain) (m : Machine P) (y : StrandId) (st : Strand P)
    (b : MemberSite P) (ids : List StrandId) (next : Machine P) (t : Strand P) : Prop where
  current : next.strand? y = some t
  resumed : t = Strand.goto { st with mode := .run, steps := st.steps + 1 } b.next
  id : t.id = y
  running : t.completed = false
  continuation : ∃ f fs, t.frames = f :: fs ∧ f.point = b.next
  live : next.ended = none
  members : next.members = m.members
  counts : ∀ o, next.counts o = m.counts o
  acts : ∀ a, a ∈ next.store.acts ↔ a ∈ m.store.acts ∧ a ∉ ids.map (fun z => (z, 0))
  dropped : ∀ z ∈ ids, ∀ name, next.store.root? (.binding (z, 0) name) = none
  unchanged : ∀ p : Place, (∀ z ∈ ids, ∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x : CellPart, b.Uses c env x → p.overlaps (st.reached x.cell) = false) → PlaceAgrees m.store next.store p
  endpoint : ∀ x : CellPart, b.Uses c env x →
    let p := st.reached x.cell
    ∀ last, x.family.CopyChain (T x) (returnedCopies m.store ids x) (m.store.get? p) last →
      next.store.get? p = last

/-- #1129. No replay or chain is required to take the raw join step. -/
def MemberJoinReduce : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (T : CellDomain)
    (m : Machine P) y st b ids, JoinAvailable c env T m y st b ids →
      ∃ raw t, stepStrand c env m y = .next raw [] ∧ JoinReduced c env T m y st b ids (commit raw []) t

/-- Object `o` lives at a machine the starter reaches from the cut `q` by
steps alone, each taken at a machine whose running origin lies in child `z`'s
subtree: the replay of `z`'s frames on the starter's stack, which reads the
object only through a handle the starter holds there (#1600). -/
def LivesInReplay [Code C P] (c : C) (env : Env) (b : MemberSite P) (z : StrandId)
    (q : Machine P) (o : ObjId) : Prop :=
  ∃ w, StepsAlone c env.solo b.starter.id (fun x => z <+: x.originOf b.starter.id) q w ∧
    ∃ ob, w.obj? o = some ob ∧ ob.live = true

/-- The input at one child's turn on the starter's stack. Earlier
siblings may already have returned. Match the varied launch store only
at the copies, the child's own arguments and its other program accesses.
Object cleanup after a last handle may differ between the executions. A
frozen value older than the launch is compared only where the replay lives
to read it (`LivesInReplay`): the replay's own handle check gives that at the
step that reads it. -/
structure JoinReplayInput [Code C P] (c : C) (env : Env) (T : CellDomain)
    (b : MemberSite P) (ids : List StrandId) (after : Machine P) (z : StrandId)
    (varied : Store) (v q : Machine P) (current : Strand P) (rest : List (Frame P)) : Prop where
  child : z ∈ ids
  legal : b.CopyStarts T z varied
  isolated : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } v
  complete : ∃ child, v.strand? z = some child ∧ child.completed = true
  earlier : StepsAlone c env.solo b.starter.id (fun a => ¬ z <+: a.originOf b.starter.id) after q
  running : q.strand? b.starter.id = some current ∧ current.mode = .run ∧
    current.pending = [] ∧ current.completed = false ∧ current.reach = b.starter.reach
  frame : rest ≠ [] ∧ ∃ child f, b.start.strand? z = some child ∧ child.frames = [f] ∧
    current.frames = f :: rest
  counts : ∀ o, z <+: o → q.counts o = b.start.counts o
  arguments : (z, 0) ∈ q.store.acts ∧ ∀ name : String, name.startsWith copyPrefix = false →
    q.store.get? (Place.binding (z, 0) name) = varied.get? (Place.binding (z, 0) name)
  copies : ∀ x : CellPart, b.Uses c env x →
    let p := b.starter.reached x.cell
    q.store.placeExists p = true ∧ q.store.get? p = varied.get? (x.copy (z, 0))
  places : ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
    e.kind = .access a → v.objectReleaseAt i = false →
    (∀ j, j < b.cells.length → a.place.root ≠ (copyPlace (z, 0) j).root) →
    (∀ o, a.place.root = .frozen o → b.start.obj? o ≠ none → LivesInReplay c env b z q o) →
    PlaceAgrees q.store varied a.place

/-- What one path holds apart from the parts below it: an owned value that
is neither an aggregate nor a map, or a reference, in full; an aggregate by
its heap bit, its tag and its number of parts; a keyed component by its
default alone, since every index names a child [PRE-1]. -/
inductive HeldShape where
  | whole (h : Held)
  | agg (heap : Bool) (tag : Nat) (width : Nat)
  | map (numbers : EntryDefault)

/-- The shape of a held value (`HeldShape`). -/
def Held.shape : Held → HeldShape
  | .owned (.agg heap tag ps) => .agg heap tag ps.length
  | .owned (.keyed s) => .map s.numbers
  | h => .whole h

/-- What a store shows at one path: whether the place exists, and the
shape it holds. A vacant slot exists and holds nothing. -/
def Store.observe (s : Store) (p : Place) : Bool × Option HeldShape :=
  (s.placeExists p, (s.get? p).map Held.shape)

/-- The roots a comparison of the two executions covers: every root that
names no object; an object's root where the object was born in the child's
subtree `z`; the state of an object the statement around the site holds; and
a one-word cell's word where `alive` holds of it. An older frozen value is
left to `FrozenRootKept`, an older object's cleanup can come at different
steps in the two executions, and the child reaches no other object's state. -/
def ReplayCompared (z : StrandId) (holding : List ObjId) (alive : ObjId → Prop) : Root → Prop
  | .frozen o => z <+: o.1
  | .state o => z <+: o.1 ∨ o ∈ holding
  | .word o => z <+: o.1 ∨ alive o
  | _ => True

/-- Return from the child's first activation to the next frame. Its
private copies on the isolated side survive until the actual join.
On the stack side their values are already at the starter's targets, and
each target exists where the child's copy does, so the next child's input
can name it. `other` compares what the starter's frames select. The frozen
values and words the replay compares (`ReplayCompared`) keep its last
storage relation whether the starter selects them or not: an object born in
the child's subtree has the same record at the return as in the child's
execution, a root off the child's footprint is as at `q`, and one under a
program write of the child is as the child left it (#1162). The child's
isolated return `v` keeps no activation of its subtree but possibly its
first, which the actual join drops (`isolated`); at the cut `q` the child's
first activation was the only one of its subtree (`entry`). A compared ordinary place
no target covers, an enclosing record included, that no write of the child
covers and whose activation the child neither begins nor ends shows at the
return what it showed at `q` (`observed`): the child may have written below
it. A word not born in the child's subtree that the replay has not recorded
dead is as at `q` (`words`): the child claims only words born in its own
subtree (#1602). -/
structure JoinReplayed [Code C P] (c : C) (env : Env) (b : MemberSite P) (z : StrandId)
    (v q : Machine P) (current : Strand P) (rest : List (Frame P)) (out : Machine P) : Prop where
  path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q out
  stack : ∃ steps, out.strand? b.starter.id = some { current with frames := rest, steps }
  acts : ∀ a, a ∈ out.store.acts ↔ a ∈ q.store.acts ∧ a ≠ (z, 0)
  dropped : ∀ name, out.store.root? (.binding (z, 0) name) = none
  isolated : ∀ a : ActId, z <+: a.1 → a ∈ v.store.acts → a = (z, 0)
  entry : ∀ a : ActId, z <+: a.1 → a ∈ q.store.acts → a = (z, 0)
  observed : ∀ p : Place, OrdinaryRoot p.root → (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x : CellPart, b.Uses c env x → (b.starter.reached x.cell).covers p = false) →
    ReplayCompared z current.reach.holding (fun _ => True) p.root →
    (∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
      e.kind = .access a → a.writes = true → a.place.covers p = false) →
    (∀ act name, p.root = .binding act name → (act ∈ b.start.store.acts ↔ act ∈ v.store.acts)) →
    q.store.observe p = out.store.observe p
  counts : ∀ o, out.counts o = if z.isPrefixOf o then v.counts o else q.counts o
  targets : ∀ x : CellPart, b.Uses c env x →
    out.store.get? (b.starter.reached x.cell) = v.store.get? (x.copy (z, 0))
  present : ∀ x : CellPart, b.Uses c env x →
    out.store.placeExists (b.starter.reached x.cell) = v.store.placeExists (x.copy (z, 0))
  other : ∀ t, out.strand? b.starter.id = some t → ∀ p, MemberStorage out t p →
    (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
    (¬ InFootprint b.start v p → PlaceAgrees q.store out.store p) ∧
    (∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
      e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
      a.place.covers p = true → PlaceAgrees v.store out.store p)
  born : ∀ o : ObjId, z <+: o.1 → out.obj? o = v.obj? o
  untouched : ∀ p : Place, ¬ OrdinaryRoot p.root →
    (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
    ReplayCompared z current.reach.holding (fun o => (out.obj? o).all Obj.live = true) p.root →
    ¬ InFootprint b.start v p → PlaceAgrees q.store out.store p
  written : ∀ p : Place, ¬ OrdinaryRoot p.root →
    (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
    ReplayCompared z current.reach.holding
      (fun o => (v.obj? o).all Obj.live = true ∧ (out.obj? o).all Obj.live = true) p.root →
    ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
      e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
      a.place.covers p = true → PlaceAgrees v.store out.store p
  words : ∀ o : ObjId, ¬ z <+: o.1 → (out.obj? o).all Obj.live = true →
    out.store.root? (.word o) = q.store.root? (.word o)

/-- #1165. Replay one completed child with its legal sequential entry values. -/
def MemberJoinReplay : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st b ids n start after, JoinReady c env m y k st b ids n →
      MemberPosition c env b.before y k b.starter start n →
      stepBy c env.solo n y = some after → JoinLaunch b ids n after →
      ∀ z varied v q current rest, JoinReplayInput c env T b ids after z varied v q current rest →
        ∃ out, JoinReplayed c env b z v q current rest out

/-! ## One child on the starter's stack

`MemberJoinReplay` has five parts, the statements below, which
`ConcurrencyProof/JoinReplay.lean` joins. A position of the replay pairs a
machine `u` of the child's execution from its varied copies with a machine
`w` of the starter's from `q`. It keeps lifetime evidence only for objects
born in the child's subtree: a frozen object older than the replay keeps its
root while it lives (`FrozenRootKept`). -/

/-- A frozen object's root keeps its value along every path, under any
inputs, from a machine at which the object exists to one at which it has
not died: only its end of life releases the root, and no step writes it
after the creation [SHARE-1]. The first path, from the start, makes `a` a
machine an execution reaches; the other two may run in isolation. -/
def FrozenRootKept : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env env' : Env) (a m m' : Machine P) (o : ObjId),
    Reaches c env (Machine.start c) a → Reaches c env' a m → Reaches c env' m m' →
    m.obj? o ≠ none → (m'.obj? o).all Obj.live = true →
    m'.store.root? (.frozen o) = m.store.root? (.frozen o)

/-- A strand's steps alone are steps of the execution. -/
theorem StepsAlone.reaches [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    {m n : Machine P} (path : StepsAlone c env s inside m n) : Reaches c env m n := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ _ move _ ih => exact .step _ _ _ (.strand s) move ih

theorem StepsAlone.trans [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    {a m n : Machine P} (first : StepsAlone c env s inside a m) (second : StepsAlone c env s inside m n) :
    StepsAlone c env s inside a n := by
  induction first with
  | refl => exact second
  | step _ _ _ here move _ ih => exact .step _ _ _ here move (ih second)

/-- A frozen value or a word is a whole root, which exists in every store:
equal contents at the root give agreement on every place under it. -/
theorem agreesRoot {p : Place} {a b : Store} {o : ObjId} (target : p.root = .frozen o ∨ p.root = .word o)
    (eq : a.root? p.root = b.root? p.root) : PlaceAgrees a b p := by
  have get : ∀ path, a.get? ⟨p.root, path⟩ = b.get? ⟨p.root, path⟩ := by
    intro path
    simp only [Store.get?, eq]
  constructor
  · have existsEq : a.rootExists p.root = b.rootExists p.root := by
      rcases target with h | h <;> simp [h, Store.rootExists]
    simp only [Store.placeExists, Store.holds, existsEq, get]
  · rintro ⟨root, path⟩ cover
    have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
    subst root
    exact get path

/-- The hypotheses of one application of `MemberJoinReplay`. -/
structure ReplayGiven {Q : Type} [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q)
    (den : Denotes Q) (T : CellDomain) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (n start after : Machine P) (z : StrandId)
    (varied : Store) (v q : Machine P) (current : Strand P) (rest : List (Frame P)) : Prop where
  facts : MemberFacts c env J V den T m
  ready : JoinReady c env m y k st b ids n
  paused : MemberPosition c env b.before y k b.starter start n
  first : stepBy c env.solo n y = some after
  launch : JoinLaunch b ids n after
  input : JoinReplayInput c env T b ids after z varied v q current rest

/-- Place `p` of store `s` and place `p'` of store `t` have the same shape
and contents down their subtrees. -/
def PlaceProjects (s : Store) (p : Place) (t : Store) (p' : Place) : Prop :=
  s.placeExists p = t.placeExists p' ∧
    ∀ path, s.get? ⟨p.root, p.path ++ path⟩ = t.get? ⟨p'.root, p'.path ++ path⟩

/-- No root of an object older than the replay of child `z` holds a handle
of an object born in `z`'s subtree, but the state of an object in
`holding`, which the statement around the site holds through the replay.
An older object's cleanup on one side alone then ends no handle of the
child's objects. -/
def OlderRootsApart (z : StrandId) (holding : List ObjId) (s : Store) : Prop :=
  ∀ (o x : ObjId) (r : Root) (h : Held), ¬ z <+: o.1 → o ∉ holding →
    (r = .state o ∨ r = .frozen o ∨ r = .word o) → s.root? r = some h →
    z <+: x.1 → x ∉ h.handleList

/-- The storage of a position, `u` the child's machine and `w` the
starter's. Each target holds the child's copy. Each later program access of
the child's execution `v` names a place the two stores agree on, so a field
the child writes keeps a sibling it did not write. A compared place the child
has not changed is on the starter as on entry, one under a program write of
the child agrees in both, and an object of the child's subtree has the same
record and walk in both, from its birth through its cleanup. No root of an
older object but the held state holds a handle of one in either store. A
compared ordinary place no target covers, an enclosing record included, that
no write of the child covers and whose activation the child neither begins
nor ends shows on the starter what it showed on entry, though the child may
have written below it: the starter's writes mirror the child's, and its
writes at the targets lie below such a place. A word not born in the child's
subtree that the starter has not recorded dead is as at `q`. -/
structure ReplayStorage [Code C P] (c : C) (env : Env) (b : MemberSite P) (z : StrandId) (v q : Machine P) (current : Strand P)
    (u w : Machine P) : Prop where
  copies : ∀ x : CellPart, b.Uses c env x →
    PlaceProjects w.store (b.starter.reached x.cell) u.store (x.copy (z, 0))
  ahead : ∀ i (e : Event) (a : Access), u.trace.size ≤ i → v.trace[i]? = some e →
    e.kind = .access a → v.objectReleaseAt i = false →
    (∀ j, j < b.cells.length → a.place.root ≠ (copyPlace (z, 0) j).root) →
    ReplayCompared z current.reach.holding
      (fun o => (u.obj? o).all Obj.live = true ∧ (w.obj? o).all Obj.live = true) a.place.root →
    PlaceAgrees w.store u.store a.place
  untouched : ∀ p : Place, (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
    ReplayCompared z current.reach.holding (fun o => (w.obj? o).all Obj.live = true) p.root →
    ¬ InFootprint b.start u p → PlaceAgrees q.store w.store p
  written : ∀ p : Place, (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
    ReplayCompared z current.reach.holding
      (fun o => (u.obj? o).all Obj.live = true ∧ (w.obj? o).all Obj.live = true) p.root →
    ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → u.trace[i]? = some e →
      e.kind = .access a → u.objectReleaseAt i = false → a.writes = true →
      a.place.covers p = true → PlaceAgrees u.store w.store p
  fresh : ∀ o : ObjId, z <+: o.1 → w.obj? o = u.obj? o ∧ w.walk? o = u.walk? o
  older : OlderRootsApart z current.reach.holding u.store ∧
    OlderRootsApart z current.reach.holding w.store
  words : ∀ o : ObjId, ¬ z <+: o.1 → (w.obj? o).all Obj.live = true →
    w.store.root? (.word o) = q.store.root? (.word o)
  observed : ∀ p : Place, OrdinaryRoot p.root → (∀ name, p.root ≠ .binding (z, 0) name) →
    (∀ x : CellPart, b.Uses c env x → (b.starter.reached x.cell).covers p = false) →
    ReplayCompared z current.reach.holding (fun _ => True) p.root →
    (∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → u.trace[i]? = some e →
      e.kind = .access a → a.writes = true → a.place.covers p = false) →
    (∀ act name, p.root = .binding act name → (act ∈ b.start.store.acts ↔ act ∈ u.store.acts)) →
    q.store.observe p = w.store.observe p

/-- A step a strand owes other than the cleanup of an object older than the
replay of child `z`: a program release, a drop, or the end of life or the
release of an object born in the child's subtree. -/
def Pending.replayed (z : StrandId) (m : Machine P) : Pending → Bool
  | .endOfLife o _ => z.isPrefixOf o.1
  | .release p _ => ((m.cleanupObject? p).map fun o => z.isPrefixOf o.1).getD true
  | .drop _ => true

/-- The place on the starter's stack that a place child `z` reaches stands
for: a place under the child's copy of cell `i` is the same suffix under the
place whose value it holds, as the starter reaches it; any other place is
itself. -/
def MemberSite.onStack (b : MemberSite P) (z : StrandId) (p : Place) : Place :=
  match ((List.range b.cells.length).zip b.cells).find? (fun (i, _) => p.root == (copyPlace (z, 0) i).root) with
  | some (_, cl) => (cl.places.above p.path).redirectBy b.starter.reach.redirect
  | none => p

/-- A step child `z` owes as the starter owes it beside the child: the
release of a place on the child's copy is the release of the place it stands
for on the starter's stack (`MemberSite.onStack`). -/
def Pending.onStack (b : MemberSite P) (z : StrandId) : Pending → Pending
  | .release p walk => .release (b.onStack z p) walk
  | x => x

namespace ReplayPlaces

/-- Pending changes owed outside the replayed member's subtree. The
activation receiving a change determines its owner, even for a change
to storage that the starter and the member both reach. -/
def outsideWindow (z : StrandId) (entry : ActId × List WindowExtent) : Bool :=
  !z.isPrefixOf entry.1.1

/-- A pending change belongs to a frame waiting for a call of its own
origin. Adjacent in-order members do not form such a pair. -/
inductive WaitingWindow (a : ActId) : List (Frame P) → Prop
  | here {f g : Frame P} {gs : List (Frame P)} (same : f.origin = g.origin)
      (receiver : a = g.act) : WaitingWindow a (f :: g :: gs)
  | under {f : Frame P} {fs : List (Frame P)} (waiting : WaitingWindow a fs) :
      WaitingWindow a (f :: fs)

/-- The starter keeps its entries in order, and every local entry is
owed to a waiting frame in the member stack. -/
def WindowStack (z : StrandId) (current s t : Strand P) : Prop :=
  s.windows.filter (outsideWindow z) = current.windows ∧
    ∀ x ∈ s.windows, z <+: x.1.1 → WaitingWindow x.1 t.frames

end ReplayPlaces

/-- The child still runs, as strand `t` at `u`. Its frames sit above the
suffix on the starter, which keeps every other part of its record but the
mode, the queue, the objects its own statement holds, the steps and
the temporary changes owed to its waiting frames. The two
reach the same objects and the same places but the child's copies, and their
queues agree but for the cleanup of objects older than the replay, each step
the child owes standing for one the starter owes (`Pending.onStack`). The
child's activations are the starter's above the suffix, every other
activation is as on entry, and each activation of the child's subtree
belongs to a frame, a queued drop or a context a frame started. -/
structure ReplayRunning (b : MemberSite P) (z : StrandId) (q : Machine P) (current : Strand P)
    (rest : List (Frame P)) (u w : Machine P) (t : Strand P) : Prop where
  stack : ∃ s, w.strand? b.starter.id = some s ∧
    s = { current with
      frames := t.frames ++ rest, mode := t.mode, pending := s.pending, holding := s.holding,
      readOnly := s.readOnly, steps := s.steps, windows := s.windows } ∧
    s.reach.holding = t.reach.holding ∧ s.reach.readOnly = t.reach.readOnly ∧
    ReplayPlaces.WindowStack z current s t ∧
    s.pending.filter (Pending.replayed z w) =
      (t.pending.filter (Pending.replayed z u)).map (Pending.onStack b z)
  member : t.member = true
  redirect : t.redirect = (((List.range b.cells.length).zip b.cells).map fun (i, cl) =>
    (cl.places, copyPlace (z, 0) i)) ++ b.starter.reach.redirect
  own : ∀ a : ActId, z <+: a.1 → (a ∈ w.store.acts ↔ a ∈ u.store.acts)
  others : ∀ a : ActId, ¬ z <+: a.1 → (a ∈ w.store.acts ↔ a ∈ q.store.acts)
  frames : ∀ a : ActId, z <+: a.1 → a ∈ u.store.acts →
    a ∈ t.frames.map (·.act) ∨ Pending.drop a ∈ t.pending ∨
      ∃ f ∈ t.frames, ∃ x ∈ f.children, a = (x, 0)

/-- The child has returned: the starter is at the suffix again with the
record it had on entry but its steps, and the child's first activation and
its bindings are gone with every other activation of its subtree. -/
structure ReplayReturned (b : MemberSite P) (z : StrandId) (q : Machine P) (current : Strand P)
    (rest : List (Frame P)) (w : Machine P) : Prop where
  stack : ∃ steps, w.strand? b.starter.id = some { current with frames := rest, steps }
  acts : ∀ a, a ∈ w.store.acts ↔ a ∈ q.store.acts ∧ a ≠ (z, 0)
  dropped : ∀ name, w.store.root? (.binding (z, 0) name) = none

/-- A position of the replay of child `z` on the starter's stack: `u` is on
the child's execution from its varied copies, which goes on to `v`, and `w`
is the starter's machine. While the child runs its frames sit above the
suffix on the starter; once it has returned, the starter has too, and the
child's execution keeps no activation of its subtree but possibly its first,
which its last return leaves to the join. The counts of the child's subtree
are the child's and the others as on entry, and on entry the child's only
activation is its first. The starter's path from `q` is kept apart, since
each step extends it. -/
structure ReplayAt [Code C P] (c : C) (env : Env) (b : MemberSite P) (z : StrandId) (varied : Store)
    (v q : Machine P) (current : Strand P) (rest : List (Frame P)) (u w : Machine P) : Prop where
  begun : StepsAlone c env.solo z (fun _ => True) { b.start with store := varied } u
  remaining : StepsAlone c env.solo z (fun _ => True) u v
  child : ∃ t, u.strand? z = some t ∧ (t.completed = false → ReplayRunning b z q current rest u w t) ∧
    (t.completed = true → ReplayReturned b z q current rest w ∧
      ∀ a : ActId, z <+: a.1 → a ∈ u.store.acts → a = (z, 0))
  counts : ∀ o, w.counts o = if z.isPrefixOf o then u.counts o else q.counts o
  entry : ∀ a : ActId, z <+: a.1 → a ∈ q.store.acts → a = (z, 0)
  storage : ReplayStorage c env b z v q current u w

/-- #1166. The position at the child's turn, before either execution takes a
step. The two launches give the child's frame, reach and copies, and the
earlier siblings' path leaves the child's counts, activation and objects as
the launch made them. -/
def MemberReplayEntry : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after z varied v q current rest,
    ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest →
    ReplayAt c env b z varied v q current rest { b.start with store := varied } q

/-- #1167. A step of the running child that owes nothing has one step of the
starter beside it, once the starter owes nothing either: the starter's row
reaches each operand at the target in place of the copy and has the child's
control, and the two steps keep the storage relation through the control's
destinations, releases and creations. -/
def MemberReplayAccess : Prop :=
  FrozenRootKept →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after z varied v q current rest,
    ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest →
    ∀ (u w u' : Machine P) (t s : Strand P),
      StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w →
      ReplayAt c env b z varied v q current rest u w →
      u.strand? z = some t → t.completed = false → t.pending = [] →
      w.strand? b.starter.id = some s → s.pending = [] → stepBy c env.solo u z = some u' →
      ∃ w', stepBy c env.solo w b.starter.id = some w' ∧
        (∀ f fs store evs ctl, t.mode = .run → t.frames = f :: fs →
          execRow t.reach (Code.rowAt c f.point f.act) u.store [] = .ok store evs ctl →
          ∃ store' evs', execRow s.reach (Code.rowAt c f.point f.act) w.store [] = .ok store' evs' ctl) ∧
        ReplayStorage c env b z v q current u' w'

/-- #1614. The steps a running child owes. The starter's cleanup of objects
older than the replay ends after finitely many steps; the child's cleanup of
such an object needs no step of the starter; and every other step the child
owes has the step it stands for on the starter's stack beside it
(`Pending.onStack`), which leaves the two queues agreeing. Each keeps the
storage relation, whose records of the child's objects cover their creation
and their cleanup. The objects the statements around the site hold live in
both runs (`SoloHeldObjectsLive`), so neither side's cleanup releases their
state. -/
def MemberReplayCleanup : Prop :=
  SoloHeldObjectsLive →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after z varied v q current rest,
    ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest →
    ∀ (u w : Machine P) (t : Strand P),
      StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w →
      ReplayAt c env b z varied v q current rest u w → u.strand? z = some t → t.completed = false →
      (∃ w₁, StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w₁ ∧
        ReplayAt c env b z varied v q current rest u w₁ ∧
        ∃ s₁, w₁.strand? b.starter.id = some s₁ ∧ (s₁.pending.head?.all (Pending.replayed z w₁)) = true) ∧
      ∀ x xs u', t.pending = x :: xs → stepBy c env.solo u z = some u' →
        (Pending.replayed z u x = false →
          ReplayStorage c env b z v q current u' w ∧
          ∃ t', u'.strand? z = some t' ∧
            t'.pending.filter (Pending.replayed z u') = xs.filter (Pending.replayed z u)) ∧
        (Pending.replayed z u x = true → ∀ s ys, w.strand? b.starter.id = some s →
          s.pending = Pending.onStack b z x :: ys →
          ∃ w', stepBy c env.solo w b.starter.id = some w' ∧ ReplayStorage c env b z v q current u' w' ∧
            ∃ t' s', u'.strand? z = some t' ∧ w'.strand? b.starter.id = some s' ∧
              s'.pending.filter (Pending.replayed z w') =
                (t'.pending.filter (Pending.replayed z u')).map (Pending.onStack b z))

/-- #1614. The paired release of `MemberReplayCleanup`: a release the running
child owes that is no cleanup of an object older than the replay, beside the
release of the place it stands for on the starter's stack
(`Pending.onStack`), which the starter owes at its head. The starter's step
is defined and keeps the storage relation, and the two queues agree after
both steps. `MemberReplayCleanup` follows from it (`memberReplayCleanup_of`). -/
def MemberReplayRelease : Prop :=
  SoloHeldObjectsLive →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after z varied v q current rest,
    ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest →
    ∀ (u w u' : Machine P) (t : Strand P) (p : Place) (walk : Owned → List ObjId) (xs : List Pending),
      StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w →
      ReplayAt c env b z varied v q current rest u w → u.strand? z = some t → t.completed = false →
      t.pending = .release p walk :: xs → stepBy c env.solo u z = some u' →
      Pending.replayed z u (.release p walk) = true →
      ∀ s ys, w.strand? b.starter.id = some s →
        s.pending = Pending.onStack b z (.release p walk) :: ys →
        ∃ w', stepBy c env.solo w b.starter.id = some w' ∧ ReplayStorage c env b z v q current u' w' ∧
          ∃ t' s', u'.strand? z = some t' ∧ w'.strand? b.starter.id = some s' ∧
            s'.pending.filter (Pending.replayed z w') =
              (t'.pending.filter (Pending.replayed z u')).map (Pending.onStack b z)

/-- #1168. One step of the child extends the position by a finite segment of
the starter's, empty for cleanup only the child owes: a row, through a call,
a nested launch in order, a return within the child or the child's return
to the suffix, and each step the child owes, with the starter's frames,
activations and counts following the child's. A release of the whole state
of an object the statement around the site holds is no cleanup on either
side, since that object lives in both runs (`SoloHeldObjectsLive`). -/
def MemberReplayControl : Prop :=
  FrozenRootKept → SoloHeldObjectsLive → MemberReplayAccess → MemberReplayCleanup →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after z varied v q current rest,
    ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest →
    ∀ u w u', StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q w →
      ReplayAt c env b z varied v q current rest u w → stepBy c env.solo u z = some u' →
      ∃ w', StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) w w' ∧
        ReplayAt c env b z varied v q current rest u' w'

/-- #1170. At the child's return each target holds the copy the child's
execution leaves, and every place the starter's remaining frames need
outside the child's activation and the targets is as on entry where the
child did not change it and as the child left it under a program write.
A frozen object older than the replay that the starter still selects lives,
since every stored handle does. -/
def MemberReplayStorage : Prop :=
  FrozenRootKept →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after z varied v q current rest,
    ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest →
    ∀ out, StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q out →
      ReplayAt c env b z varied v q current rest v out →
      (∀ x : CellPart, b.Uses c env x →
        out.store.get? (b.starter.reached x.cell) = v.store.get? (x.copy (z, 0))) ∧
      ∀ t, out.strand? b.starter.id = some t → ∀ p, MemberStorage out t p →
        (∀ name, p.root ≠ .binding (z, 0) name) →
        (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
        (¬ InFootprint b.start v p → PlaceAgrees q.store out.store p) ∧
        (∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
          e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
          a.place.covers p = true → PlaceAgrees v.store out.store p)

/-- Keep the same boundary machines for all cells. One segment runs
one child's frames, and each link relates the actual returned copy to
the values on entry to and return from those frames. -/
inductive JoinSegments [Code C P] (c : C) (env : Env) (T : CellDomain)
    (m : Machine P) (y : StrandId) (st : Strand P) (b : MemberSite P) :
    List StrandId → Machine P → Machine P → Prop where
  | nil (q) : JoinSegments c env T m y st b [] q q
  | cons (z zs q out u) :
      StepsAlone c env.solo y (fun a => z <+: a.originOf y) q out →
      (∀ x : CellPart, b.Uses c env x →
        let p := st.reached x.cell
        x.family.Leaves (T x) x.family.initialCopy (q.store.get? p)
          (m.store.get? (x.copy (z, 0))) (out.store.get? p)) →
      JoinSegments c env T m y st b zs out u →
      JoinSegments c env T m y st b (z :: zs) q u

/-- The remaining path and the comparison at its end. Once the
reduction agrees with every replayed target, the storage comparison
also covers enclosing aggregates and other protected places. -/
structure JoinOrdered [Code C P] (c : C) (env : Env) (T : CellDomain) (m : Machine P)
    (y : StrandId) (st : Strand P) (b : MemberSite P) (ids : List StrandId)
    (start after next : Machine P) (t : Strand P) (u : Machine P) : Prop where
  initial : ∀ x : CellPart, b.Uses c env x →
    m.store.get? (st.reached x.cell) = after.store.get? (st.reached x.cell)
  segments : JoinSegments c env T m y st b ids after u
  counts : ∀ o, y <+: o → m.counts o = u.counts o
  control : ∃ s, u.strand? y = some s ∧ MemberControl next u t s ∧
    ((∀ x : CellPart, b.Uses c env x →
      next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell)) →
    ∀ p, MemberRetained next u s p → OutsidePreserves c env start next y p →
      PlaceAgrees next.store u.store p)

/-- Assemble the single-child replays in entry order, starting
immediately after the isolated launch on this particular paused path.
`memberJoinOrder_of` (#1131) gives it from the six statements below. -/
def MemberJoinOrder : Prop :=
  MemberJoinReplay →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st b ids n start after next t, JoinReady c env m y k st b ids n →
      MemberPosition c env b.before y k b.starter start n →
      stepBy c env.solo n y = some after → JoinLaunch b ids n after →
      JoinAvailable c env T m y st b ids → stepBy c env m y = some next →
      JoinReduced c env T m y st b ids next t →
      ∃ u, JoinOrdered c env T m y st b ids start after next t u

/-! ### The six parts of the ordered replay

Each part reads the inputs of `MemberJoinOrder` through `JoinOrderInputs`
and the children already replayed through `JoinPrefix`. A part that needs
another reads its statement as a premise. The ordinary and object inputs of
a later child compare the cut with the actual launch store at the accesses
of the child's isolated return from that launch, so no lifetime argument
sees a varied copy value: #1163 moves them once to the varied start. -/

/-- The inputs `MemberJoinOrder` gives, from the facts at the ready join to
the committed reduction. -/
structure JoinOrderInputs {Q : Type} [Code C P] (c : C) (env : Env) (J : Judges Q)
    (V : Views Q) (den : Denotes Q) (T : CellDomain) (m : Machine P) (y : StrandId)
    (k : MemberKey) (st : Strand P) (b : MemberSite P) (ids : List StrandId)
    (n start after next : Machine P) (t : Strand P) : Prop where
  facts : MemberFacts c env J V den T m
  ready : JoinReady c env m y k st b ids n
  paused : MemberPosition c env b.before y k b.starter start n
  launch : stepBy c env.solo n y = some after
  launched : JoinLaunch b ids n after
  available : JoinAvailable c env T m y st b ids
  step : stepBy c env m y = some next
  reduced : JoinReduced c env T m y st b ids next t

/-- What one child's isolated returns `u` and `v` share when its copies
start from `s` and from `t`, as `MemberSite.Contributions` relates them. -/
def JoinContribution (b : MemberSite P) (T : CellDomain) (z : StrandId)
    (s t : Store) (u v : Machine P) : Prop :=
  v.strand? z = u.strand? z ∧ v.trace = u.trace ∧ v.origins = u.origins ∧
    v.objects = u.objects ∧ v.store.acts = u.store.acts ∧
    (∀ p : Place, (∀ a n, p.root = .binding a n → ¬ z <+: a.1) →
      v.store.get? p = u.store.get? p) ∧
    ∀ x : CellPart, x.In b.cells →
      let p := x.copy (z, 0)
      x.family.Leaves (T x) (s.get? p) (t.get? p) (u.store.get? p) (v.store.get? p)

/-- The children replayed on the starter's isolated stack from the launch
`after`, in entry order: `done` are replayed and `rest` remain at `q`. An
extension keeps the child's position `u` from the actual launch, its varied
legal start and return `v`, the replay's input and result, and the link of
every cell across the same two boundaries. Building one asks for no
agreement at the eventual join. -/
inductive JoinPrefix [Code C P] (c : C) (env : Env) (T : CellDomain) (m : Machine P)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (after : Machine P) :
    List StrandId → List StrandId → Machine P → Prop where
  | launch : JoinPrefix c env T m st b ids after [] ids after
  | extend (done rest : List StrandId) (z : StrandId) (q : Machine P) (child : Strand P)
      (key : MemberKey) (u : Machine P) (varied : Store) (v : Machine P) (current : Strand P)
      (frames : List (Frame P)) (out : Machine P) :
      JoinPrefix c env T m st b ids after done (z :: rest) q →
      MemberPosition c env m z key child b.start u →
      JoinReplayInput c env T b ids after z varied v q current frames →
      JoinContribution b T z b.start.store varied u v →
      JoinReplayed c env b z v q current frames out →
      (∀ x : CellPart, b.Uses c env x →
        let p := st.reached x.cell
        x.family.Leaves (T x) x.family.initialCopy (q.store.get? p)
          (m.store.get? (x.copy (z, 0))) (out.store.get? p)) →
      JoinPrefix c env T m st b ids after (done ++ [z]) rest out

/-- At a cut `q` whose next child is `z`: the child's activation and
arguments are the launch's, and the cut agrees with the actual launch store
at every ordinary program access the child's isolated return `u` makes
outside its copies, held state included. -/
def JoinOrdinaryInput (b : MemberSite P) (q : Machine P) (z : StrandId) (u : Machine P) : Prop :=
  (z, 0) ∈ q.store.acts ∧
  (∀ name : String, name.startsWith copyPrefix = false →
    q.store.get? (Place.binding (z, 0) name) = b.start.store.get? (Place.binding (z, 0) name)) ∧
  ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → u.trace[i]? = some e →
    e.kind = .access a → u.objectReleaseAt i = false → OrdinaryRoot a.place.root →
    (∀ j, j < b.cells.length → a.place.root ≠ (copyPlace (z, 0) j).root) →
    PlaceAgrees q.store b.start.store a.place

/-- The same comparison at the frozen and word accesses of the return. A
frozen value that exists at the launch is compared where the replay of the
child lives to read it (`LivesInReplay`), as `JoinReplayInput.places` is. A
word, and a frozen value born in the child's subtree, are compared always
(#1600). -/
def JoinObjectInput [Code C P] (c : C) (env : Env) (b : MemberSite P) (z : StrandId)
    (q u : Machine P) : Prop :=
  ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → u.trace[i]? = some e →
    e.kind = .access a → u.objectReleaseAt i = false → ¬ OrdinaryRoot a.place.root →
    (∀ o, a.place.root = .frozen o → b.start.obj? o ≠ none → LivesInReplay c env b z q o) →
    PlaceAgrees q.store b.start.store a.place

/-- No object of a child's subtree exists at the actual launch, nor at a
cut of the replay before the child's turn. -/
def JoinChildrenFresh : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ z ∈ ids, ∀ o : ObjId, z <+: o.1 →
      b.start.obj? o = none ∧
      ∀ done rest q, JoinPrefix c env T m st b ids after done rest q → z ∈ rest → q.obj? o = none

/-- The matching fact for a shared object's state (`AbsentRootsEmpty` has the
frozen values and the words): where no object record exists, no state root
does, at every machine an execution passes through and on a member's run alone
from an actual birth [EXEC-2]. A child that creates a shared object writes
its state root, so a comparison at that root rests on it. `absentStateRootsEmpty`
(`ConcurrencyProof/ObjectRoots.lean`) proves it. -/
def AbsentStateRootsEmpty : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ o : ObjId,
      (∀ u, PassesThrough c env m u → u.obj? o = none → u.store.root? (.state o) = none) ∧
      ∀ y k start, MemberStart c env m y k start →
        ∀ u, StepsAlone c env.solo y (fun _ => True) start u → u.obj? o = none →
          u.store.root? (.state o) = none

/-- What the two launches give before any child is replayed: the targets
at the isolated launch, the starter's frames, the children's fresh origins
and the counts beneath the starter outside the children's subtrees. -/
structure JoinStarted [Code C P] (c : C) (env : Env) (m : Machine P) (y : StrandId) (st : Strand P) (b : MemberSite P)
    (ids : List StrandId) (after : Machine P) : Prop where
  initial : ∀ x : CellPart, b.Uses c env x →
    m.store.get? (st.reached x.cell) = after.store.get? (st.reached x.cell) ∧
    after.store.placeExists (st.reached x.cell) = true
  frames : st.frames = b.starter.frames
  fresh : ∀ z ∈ ids, ∀ o, z <+: o → after.counts o = b.start.counts o
  outside : ∀ o, y <+: o → (∀ z ∈ ids, ¬ z <+: o) → m.counts o = after.counts o

/-- #1159. The launch on the isolated stack corresponds to the actual one,
through readiness. -/
def MemberJoinStart : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    JoinStarted c env m y st b ids after

/-- A machine of an execution, or of one strand's run alone from one. -/
def SoloReached [Code C P] (c : C) (env : Env) (u : Machine P) : Prop :=
  ∃ w y, Reaches c env (Machine.start c) w ∧ StepsAlone c env.solo y (fun _ => True) w u

/-- #1160. Equal observations at every path under a place give agreement
there; and a step keeps a path's observation unless it writes the path or a
place above it, or begins or ends the activation of its binding. A write
below the path, a redirected access and an object's cleanup are among the
writes a step's events name, on the actual and on the isolated paths. -/
def MemberJoinPaths : Prop :=
  (∀ (s t : Store) (p : Place), (∀ q, p.covers q = true → s.observe q = t.observe q) →
    PlaceAgrees s t p) ∧
  ∀ (C P : Type) [Code C P] (c : C) (env env' : Env) (u v : Machine P) (src : StepSource)
    (p : Place), SoloReached c env u → stepAt c env' u src = some v →
    (∀ e ∈ stepEvents u v, ∀ a, e.kind = .access a → a.writes = true →
      a.place.covers p = false) →
    (∀ act name, p.root = .binding act name → (act ∈ u.store.acts ↔ act ∈ v.store.acts)) →
    u.store.observe p = v.store.observe p

/-- #1161. At every cut, the next child's ordinary inputs from the actual
launch, against its isolated return from that launch.
`memberJoinInputs_of` (`ConcurrencyProof/JoinInputs.lean`) gives it from
the four statements below. -/
def MemberJoinInputs : Prop :=
  MemberJoinStart → MemberJoinPaths →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ done z rest q, JoinPrefix c env T m st b ids after done (z :: rest) q →
    ∀ child key u, MemberPosition c env m z key child b.start u →
      JoinOrdinaryInput b q z u

/-! #### The four parts of a later child's ordinary inputs

`MemberJoinInputs` follows by induction over the cuts of `JoinPrefix`. At
the launch, `JoinLaunch` gives the child's activation and arguments and
`MemberJoinLaunchInputs` its other accesses. Across each earlier sibling,
`JoinReplayed.other` keeps every place outside the sibling's footprint, and
`MemberJoinSiblingsApart` puts there the child's arguments and accesses. The
footprint is that of the sibling's return from the actual launch, since
`JoinContribution` gives the varied return the same trace and activations.
`MemberChildSources` gives the side conditions of `JoinReplayed.other`. -/

/-- An access event of a child's isolated return `u` after the launch that
is not an object's cleanup. -/
def ChildAccess (b : MemberSite P) (u : Machine P) (a : Access) : Prop :=
  ∃ i e, b.start.trace.size ≤ i ∧ u.trace[i]? = some e ∧ e.kind = .access a ∧
    u.objectReleaseAt i = false

/-- Such an access of child `z` at an ordinary root outside its copies: one
that `JoinOrdinaryInput` compares. -/
def ChildOrdinaryAccess (b : MemberSite P) (z : StrandId) (u : Machine P) (a : Access) : Prop :=
  ChildAccess b u a ∧ OrdinaryRoot a.place.root ∧
    ∀ j, j < b.cells.length → a.place.root ≠ (copyPlace (z, 0) j).root

/-- Where the accesses of child `z`'s isolated return `u` from the actual
launch lie, over the whole run. -/
structure ChildSources (b : MemberSite P) (ids : List StrandId) (z : StrandId)
    (u : Machine P) : Prop where
  /-- The run keeps the members the launch lists. -/
  members : ∀ x ∈ b.start.members, x ∈ u.members
  /-- An ordinary access is to storage the child owns or to a place the
  starter's redirects reach. -/
  own : ∀ a, ChildAccess b u a → OrdinaryRoot a.place.root →
    OwnRoot z a.place.root ∨ ∃ p, a.place = b.starter.reached p
  /-- The object state it accesses is held by the starter's statement or
  belongs to an object the child's subtree created, which the actual launch
  does not have. -/
  held : ∀ a, ChildAccess b u a → ∀ o, a.place.root = .state o →
    o ∈ b.starter.reach.holding ∨ (z <+: o.1 ∧ b.start.obj? o = none)
  /-- No object cleanup of the run releases the state the starter holds, and
  one it releases of an object the actual launch does not have belongs to the
  child's subtree. -/
  kept : ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → u.trace[i]? = some e →
    e.kind = .access a → u.objectReleaseAt i = true → ∀ o, a.place.root = .state o →
      o ∉ b.starter.reach.holding ∧ (b.start.obj? o = none → z <+: o.1)
  /-- No access overlaps a target of the site. -/
  targets : ∀ a, ChildAccess b u a → ∀ x : CellPart, x.In b.cells →
    a.place.overlaps (b.starter.reached x.cell) = false
  /-- No ordinary access is to storage a sibling owns. -/
  siblings : ∀ a, ChildAccess b u a → OrdinaryRoot a.place.root →
    ∀ z' ∈ ids, z' ≠ z → ¬ OwnRoot z' a.place.root
  /-- Every event of the run after the launch is made inside the child: the
  cover `ObligationsSound` gives holds of the events of its origins only. -/
  origin : ∀ (i : Nat) (e : Event), b.start.trace.size ≤ i → u.trace[i]? = some e →
    z <+: e.origin
  /-- No ordinary access outside the child's own storage lies under one of
  the site's original cells: the child's redirects send each place under a
  cell to its copy, whose root is not the cell's. -/
  cells : ∀ a, ChildAccess b u a → OrdinaryRoot a.place.root → ¬ OwnRoot z a.place.root →
    ∀ cl ∈ b.cells, cl.places.covers a.place ≠ true

/-- #1595, #1644 (`ConcurrencyProof/JoinChildSources.lean`). Where a child's
accesses lie over its whole isolated run from the actual launch. -/
def MemberChildSources : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ z ∈ ids, ∀ child key u, MemberPosition c env m z key child b.start u →
      ChildSources b ids z u

/-- #1596 (`ConcurrencyProof/JoinChildLocal.lean`). A binding that a child's
isolated run accesses outside the child's own storage lies on the starter's
side of every context. A start passes only values [WAIT-3], so the
references the run holds stay within the starter's context. -/
def MemberChildLocal : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ z ∈ ids, ∀ child key u, MemberPosition c env m z key child b.start u →
      ∀ a, ChildOrdinaryAccess b z u a → ¬ OwnRoot z a.place.root →
        ∀ act name, a.place.root = .binding act name →
          ∀ x, IsContext m x → (x <+: b.starter.id ↔ x <+: act.1)

/-- #1597 (`ConcurrencyProof/JoinLaunchInputs.lean`). Before any child is
replayed, the isolated launch agrees with the actual one at every ordinary
access of a child's return outside its copies. -/
def MemberJoinLaunchInputs : Prop :=
  MemberChildSources → MemberChildLocal →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ z ∈ ids, ∀ child key u, MemberPosition c env m z key child b.start u →
      ∀ a, ChildOrdinaryAccess b z u a → PlaceAgrees after.store b.start.store a.place

/-- Neither child `z`'s arguments nor its ordinary accesses outside its
copies in `u` are under the footprint of a sibling's isolated run to `u'`
from the actual launch. -/
def SiblingApart (b : MemberSite P) (z : StrandId) (u u' : Machine P) : Prop :=
  (∀ name : String, name.startsWith copyPrefix = false →
    ¬ InFootprint b.start u' (Place.binding (z, 0) name)) ∧
  ∀ a, ChildOrdinaryAccess b z u a → ¬ InFootprint b.start u' a.place

/-- #1598 (`ConcurrencyProof/JoinSiblingsApart.lean`). Each sibling's
isolated run from the actual launch leaves a child's inputs alone
(`SiblingApart`). -/
def MemberJoinSiblingsApart : Prop :=
  MemberChildSources →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ z ∈ ids, ∀ z' ∈ ids, z ≠ z' → ∀ child key u child' key' u',
      MemberPosition c env m z key child b.start u →
      MemberPosition c env m z' key' child' b.start u' → SiblingApart b z u u'

/-- #1162. At every cut, the next child's frozen and word inputs, given its
ordinary ones; and after every child, the starter's protected frozen values
and words, which the two executions may clean up in different steps. The
comparison is by lifetime (`MemberRetained`), not by selection and not by a
word's confinement at one machine: it covers every frozen value and every
word neither execution has recorded dead, those that existed before a
segment and those a child created and left alive at its return, selected or
not. `JoinReplayed.other` gives only the selected ones; `JoinReplayed.born`,
`untouched`, `written` and `words` give the replay's comparison of the
others. `memberJoinObjects_of` gives it from the six statements after
`MemberJoinStorage`. -/
def MemberJoinObjects : Prop :=
  MemberJoinStart → MemberJoinPaths →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    (∀ done z rest q, JoinPrefix c env T m st b ids after done (z :: rest) q →
      ∀ child key u, MemberPosition c env m z key child b.start u →
        JoinOrdinaryInput b q z u → JoinObjectInput c env b z q u) ∧
    ∀ u, JoinPrefix c env T m st b ids after ids [] u → ∀ s, u.strand? y = some s →
      MemberControl next u t s →
      (∀ x : CellPart, b.Uses c env x →
        next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell)) →
      ∀ p : Place, ¬ OrdinaryRoot p.root → MemberRetained next u s p →
        OutsidePreserves c env start next y p → PlaceAgrees next.store u.store p

/-- #1163. Replay every child in entry order, its inputs moved once to its
varied legal start and its return, and resume at the continuation with the
counts beneath the starter. With no entries the end is `after`. -/
def MemberJoinSegments : Prop :=
  MemberJoinReplay → MemberJoinStart → MemberJoinPaths →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    (∀ done z rest q, JoinPrefix c env T m st b ids after done (z :: rest) q →
      ∀ child key u, MemberPosition c env m z key child b.start u →
        JoinOrdinaryInput b q z u ∧ JoinObjectInput c env b z q u) →
    ∃ u, JoinPrefix c env T m st b ids after ids [] u ∧
      (∀ o, y <+: o → m.counts o = u.counts o) ∧
      ∃ s, u.strand? y = some s ∧ MemberControl next u t s

/-- #1164. After every child, the ordinary places the starter protects
agree once the reductions agree, enclosing records and the dropped child
activations included. Where the children's isolated returns lie and the
origins of their events (#1595) separate a child's isolated write from a
sibling's actual one. -/
def MemberJoinStorage : Prop :=
  MemberJoinStart → MemberJoinPaths → MemberChildSources →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ u, JoinPrefix c env T m st b ids after ids [] u → ∀ s, u.strand? y = some s →
      MemberControl next u t s →
      (∀ x : CellPart, b.Uses c env x →
        next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell)) →
      ∀ p : Place, OrdinaryRoot p.root → MemberRetained next u s p →
        OutsidePreserves c env start next y p → PlaceAgrees next.store u.store p

/-! ### The four parts of the object comparison (#1162)

`MemberJoinObjects` follows from six statements. Three are lifetime facts
of objects: how one step can change an object's record and roots, that an
object with no record has empty roots, and that no object of a child's
subtree exists before its turn. Three read them as premises: the frozen and
word inputs at a cut, the frozen values after the last child, and the
starter's private words after the last child. -/

/-- One step from a machine an execution reaches, possibly after steps under
other inputs, as in a run alone. An object that exists keeps existing and a
dead one stays dead. A new object is born only by a step of its origin,
which records its creation. The frozen root changes only where the step
creates the object or the object is dead after it, its end of life and the
later release of its root both. The word root changes in those cases too,
and where an access of the step writes the word, a claim [EXEC-2, SHARE-1,
SHARE-3]. -/
def ObjectRootSteps : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env env' : Env) (a m m' : Machine P) (src : StepSource)
    (o : ObjId),
    Reaches c env (Machine.start c) a → Reaches c env' a m → stepAt c env' m src = some m' →
    (m.obj? o ≠ none → m'.obj? o ≠ none) ∧
    ((m.obj? o).all Obj.live = false → (m'.obj? o).all Obj.live = false) ∧
    (m.obj? o = none → m'.obj? o ≠ none →
      o.1 = m.originOf src.concerns ∧ ∃ e ∈ stepEvents m m', e.kind = .create o) ∧
    (m.store.root? (.frozen o) ≠ m'.store.root? (.frozen o) →
      (m.obj? o = none ∧ m'.obj? o ≠ none) ∨ (m'.obj? o).all Obj.live = false) ∧
    (m.store.root? (.word o) ≠ m'.store.root? (.word o) →
      (m.obj? o = none ∧ m'.obj? o ≠ none) ∨ (m'.obj? o).all Obj.live = false ∨
      ∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧
        a.place.root = .word o)

/-- An object with no record has an empty frozen root and an empty word, at
every machine an execution passes through and on a member's run alone from
an actual birth [EXEC-2]. -/
def AbsentRootsEmpty : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ o : ObjId,
      (∀ u, PassesThrough c env m u → u.obj? o = none →
        u.store.root? (.frozen o) = none ∧ u.store.root? (.word o) = none) ∧
      ∀ y k start, MemberStart c env m y k start →
        ∀ u, StepsAlone c env.solo y (fun _ => True) start u → u.obj? o = none →
          u.store.root? (.frozen o) = none ∧ u.store.root? (.word o) = none

/-- The first half of `MemberJoinObjects`: at every cut, the next child's
frozen and word inputs, given its ordinary ones. -/
def JoinObjectInputsHold : Prop :=
  ObjectRootSteps → AbsentRootsEmpty → JoinChildrenFresh → MemberJoinStart → MemberJoinPaths →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ done z rest q, JoinPrefix c env T m st b ids after done (z :: rest) q →
      ∀ child key u, MemberPosition c env m z key child b.start u →
        JoinOrdinaryInput b q z u → JoinObjectInput c env b z q u

/-- The second half of `MemberJoinObjects` at a frozen value: after every
child, a frozen value neither execution has recorded dead agrees, one older
than the launch or one a child created, selected or not. -/
def JoinFrozenAgree : Prop :=
  ObjectRootSteps → AbsentRootsEmpty → JoinChildrenFresh → MemberJoinStart → MemberJoinPaths →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ u, JoinPrefix c env T m st b ids after ids [] u → ∀ s, u.strand? y = some s →
      MemberControl next u t s →
      (∀ x : CellPart, b.Uses c env x →
        next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell)) →
      ∀ (o : ObjId) (p : Place), p.root = .frozen o → MemberRetained next u s p →
        OutsidePreserves c env start next y p → PlaceAgrees next.store u.store p

/-- The second half of `MemberJoinObjects` at a word: after every child, a
word neither execution has recorded dead agrees, one older than the launch or
one a child created, selected or not. #1639 proves it. -/
def JoinWordsAgree : Prop :=
  ObjectRootSteps → AbsentRootsEmpty → JoinChildrenFresh → MemberJoinStart → MemberJoinPaths →
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P) y k st b ids n start after next t,
    JoinOrderInputs c env J V den T m y k st b ids n start after next t →
    ∀ u, JoinPrefix c env T m st b ids after ids [] u → ∀ s, u.strand? y = some s →
      MemberControl next u t s →
      (∀ x : CellPart, b.Uses c env x →
        next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell)) →
      ∀ (o : ObjId) (p : Place), p.root = .word o → MemberRetained next u s p →
        OutsidePreserves c env start next y p → PlaceAgrees next.store u.store p

/-- #1034. The completed children and protection from outsiders suffice
for the join. The children must be shown to use their copies, and the
reductions to preserve one another's locations. Resume at an ordinary
position on the same isolated path, after executing the site in order. -/
def MemberJoinTransfers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st b ids n, (y, k) ∈ m.members → k.taken = true → m.ended = none →
      MemberWaiting c env m y k st b ids n → st.completed = false →
      waitingAtJoin m ids = none → TargetsProtected c env m y b →
      MemberStepResult c env m y (MemberResume c env y k b n)

/-! ## Induction on finite execution prefixes -/

/-- #1133. The same source facts hold at every earlier machine, including
the cover of that machine's trace with its own object records. -/
def MemberFactsRestrict : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ u, PassesThrough c env m u → MemberFacts c env J V den T u

/-- #1134. Old entries persist through the step up to any private retirement.
Host production adds none.
New taken members start at the successor itself. Only a taken launch
requires all its new entries to be taken, since in-order frames also
have member keys. -/
def MemberBirths : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m next : Machine P) (src : StepSource),
    MemberFacts c env J V den T m → MemberFacts c env J V den T next →
    m.ended = none → next.ended = none → stepAt c env m src = some next →
      StepRecords m next src.concerns ∧
      (∀ y k, (y, k) ∈ next.members → (y, k) ∉ m.members → k.taken = true →
        m.strand? y = none ∧ ∃ st : Strand P, st.completed = false ∧
          MemberPosition c env next y k st next next) ∧
      ∀ b : MemberSite P, b.Occurs c env next → b.before = m → b.start = next →
        ∀ y k, (y, k) ∈ next.members → (y, k) ∉ m.members → k.taken = true

/-- #1135. A step by another strand or a host production keeps the lookup
even for a waiting starter. It preserves ordinary and completed positions
with both endpoints of the isolated path unchanged. OutsidePreserves
accounts for writes at production, before the waiting context resumes. -/
def MemberOtherSteps : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m next : Machine P) (src : StepSource),
    MemberFacts c env J V den T m → MemberFacts c env J V den T next →
    m.ended = none → next.ended = none → stepAt c env m src = some next →
    ∀ y k st, (y, k) ∈ m.members → k.taken = true →
      StepSource.strand y ≠ src → m.strand? y = some st →
      next.strand? y = some st ∧
      ∀ start n, MemberPosition c env m y k st start n → MemberPosition c env next y k st start n

/-- Save the waiting record at launch. As the children run, their
current positions come from the same family as the starter's. -/
structure MemberSuspension [Code C P] (c : C) (env : Env) (m : Machine P)
    (birth : StrandId → MemberKey → Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (n : Machine P) : Prop where
  incomplete : st.completed = false
  saved : MemberWaiting c env b.start y k st b ids n
  path : Reaches c env b.start m
  paused : MemberPosition c env b.before y k b.starter (birth y k) n
  /-- Only the children in this join belong to the suspended batch. -/
  added : ∀ z ∈ ids, ∀ key, (z, key) ∈ b.start.members → (z, key) ∉ b.before.members →
    (z, key) ∈ m.members ∧ key.taken = true ∧ birth z key = b.start

/-- One assignment of launches for the whole prefix, including children
that have returned and whose starter still has to join them. -/
def MemberPrefixFamily [Code C P] (c : C) (env : Env) (m : Machine P)
    (birth : StrandId → MemberKey → Machine P) : Prop :=
  ∀ y k, (y, k) ∈ m.members → k.taken = true →
    ∃ st, m.strand? y = some st ∧
      ((∃ n, MemberPosition c env m y k st (birth y k) n) ∨
        ∃ b ids n, MemberSuspension c env m birth y k st b ids n)

/-- #1132. Each finite prefix has a family, even when an earlier member
never returns. The assignment is chosen before looking up any member. -/
def MemberPrefixPositions : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    m.ended = none → ∃ birth, MemberPrefixFamily c env m birth

/-- #1132. The induction over finite prefixes, from the restriction, the
births, the other strands' steps and the stable places, all proved, and the
ordinary and join transfers, which it takes as premises. -/
def MemberPrefixInduction : Prop :=
  MemberStepTransfers → MemberJoinTransfers → MemberPrefixPositions

/-- The comparison needed at a step follows from the prefix family (#1035). -/
def MemberPrefixesMatch : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k (st : Strand P), (y, k) ∈ m.members → k.taken = true → m.ended = none →
      m.strand? y = some st → st.completed = false → MemberComparison c env m y k st

/-- No member of a taken site is stuck [SAFE-1]. The premises concern
the source judgments, individual isolated runs and the prefix already
taken. The first member need never return [PAR-1, PAR-2]. -/
def TakenMemberStepsDefined : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
      ∀ why, stepStrand c env m y ≠ .stop (.stuck why)

end Kernel
