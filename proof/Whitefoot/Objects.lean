module

public import Whitefoot.Heap

/-!
# The machine's state, objects and their lifecycle (EXEC-2, EXEC-6)

The machine's state is the store, the objects, the strands and the trace of
the events so far. An object is created by a step of its own, gains handles
by shares, loses them by consumption, close or release, and ends its life in
a step of its own after its last handle ends. A release consumes a place and
ends each handle the value is or holds.
-/

@[expose] public section


namespace Kernel

/-- An object: its kind, the number of its handles that have not ended, an
atomic statement on it that has begun and not completed counting as one, how
many have ended, and whether its life has not ended. -/
structure Obj where
  kind : ObjKind
  handles : Nat
  ended : Nat := 0
  live : Bool := true
  /-- How many claims of its word a one-word cell has had: a guard that read
  the word before a later claim reads it again [SHARE-3]. -/
  claims : Nat := 0
  deriving DecidableEq, Repr

/-- Twice the steps strand `t` has taken, and one more while it has the host's
outcome yet to take. -/
def Strand.taken {P : Type} (t : Strand P) : Nat :=
  2 * t.steps + match t.mode with
    | .host _ _ _ _ (some _) => 1
    | _ => 0

/-- The machine's state.
`record` keeps the trace of events, which happens-before and races read; a
run that reads neither may leave it off. -/
structure Machine (P : Type) where
  store : Store := {}
  objects : List (ObjId × Obj) := []
  strands : List (Strand P) := []
  trace : Array Event := #[]
  record : Bool := true
  /-- All results in order at entry return, or the single status of a context end or host termination. -/
  ended : Option (List Held) := none
  /-- The host supplied the status by terminating the execution [HOST-2].
  Handle counts need its source even when recording is off. -/
  endedByHost : Bool := false
  /-- The shared effects so far. -/
  shared : Nat := 0
  /-- The host outcomes produced so far. -/
  hostDone : Nat := 0
  /-- The ends of the execution so far. -/
  ends : Nat := 0
  /-- For each object created so far, the order in which the release of its
  state or value at its end of life ends the handles that value holds, the
  derived walk of the value's type [STOR-3]; given by its creation. -/
  walks : List (ObjId × (Owned → List ObjId)) := []
  /-- What each origin has used so far; an origin with no entry has used
  nothing but its first activation. -/
  origins : List (StrandId × Counts) := []
  /-- Members available for lookup by origin. -/
  members : List (StrandId × MemberKey) := []
  /-- Overlap in a retired attempt still counts for STATE-1. -/
  retiredOverlap : Bool := false
  /-- Steps of completed members no longer in the lookup table. This
  contributes to prefix induction, never to a newly installed strand. -/
  retiredTaken : Nat := 0
  /-- Bindings whose current lifetime has ended in an activation still in
  the store. A whole-root write begins a new lifetime at a reused root. -/
  endedBindings : List Root := []
  /-- The point each overlap site reached so far was launched at, by the
  origin that reached it and how many sites that origin reached before. No
  step reads it. -/
  launches : List ((StrandId × Nat) × P) := []
  /-- Original window places changed by members while an ordinary caller
  waits. Discharged at its return, independently of trace recording. -/
  memberWindows : List (ActId × Place) := []

/-- No parallel group's permission was taken in the execution up to the
machine: each member ran in order on the strand that reached its group, or no
group was reached [PAR-1]. This includes failed guard attempts. -/
def NoneTaken {P : Type} (m : Machine P) : Prop :=
  m.retiredOverlap = false ∧ ∀ x ∈ m.members, x.2.taken = false

namespace Machine

variable {P : Type}

/-- The strand with an identity. -/
def strand? (m : Machine P) (s : StrandId) : Option (Strand P) :=
  m.strands.find? (·.id == s)

/-- The machine with a strand replaced. -/
def setStrand (m : Machine P) (st : Strand P) : Machine P :=
  { m with strands := m.strands.map fun x => if x.id == st.id then st else x }

/-- An object. -/
def obj? (m : Machine P) (o : ObjId) : Option Obj :=
  (m.objects.find? (·.1 == o)).map (·.2)

/-- The walk an object's creation gave. -/
def walk? (m : Machine P) (o : ObjId) : Option (Owned → List ObjId) :=
  (m.walks.find? (·.1 == o)).map (·.2)

/-- The machine with an object replaced. -/
def setObj (m : Machine P) (o : ObjId) (ob : Obj) : Machine P :=
  { m with objects := m.objects.map fun (i, x) => if i == o then (i, ob) else (i, x) }

/-- The machine with a site's launch recorded. -/
def noteLaunch (m : Machine P) (o : StrandId) (site : Nat) (pt : P) : Machine P :=
  { m with launches := ((o, site), pt) :: m.launches }

/-- What an origin has used so far. -/
def counts (m : Machine P) (o : StrandId) : Counts :=
  ((m.origins.find? (·.1 == o)).map (·.2)).getD {}

theorem noteLaunch_counts (m : Machine P) (o : StrandId) (site : Nat) (pt : P) (y : StrandId) :
    (m.noteLaunch o site pt).counts y = m.counts y := rfl

theorem noteLaunch_strands (m : Machine P) (o : StrandId) (site : Nat) (pt : P) :
    (m.noteLaunch o site pt).strands = m.strands := rfl

theorem noteLaunch_store (m : Machine P) (o : StrandId) (site : Nat) (pt : P) :
    (m.noteLaunch o site pt).store = m.store := rfl

/-- The machine with an origin's counts replaced. -/
def setCounts (m : Machine P) (o : StrandId) (c : Counts) : Machine P :=
  { m with origins := (o, c) :: m.origins.filter (·.1 != o) }

/-- The origin of strand `s`'s running activation. -/
def originOf (m : Machine P) (s : StrandId) : StrandId :=
  match m.strand? s with
  | some st => st.origin
  | none => s

/-- Update binding lifetimes from the events a step makes. -/
def noteBindingEvent (ended : List Root) : EvKind → List Root
  | .scopeEnd roots => roots.foldl (fun ended r => match r with
      | .binding .. => if ended.contains r then ended else r :: ended
      | _ => ended) ended
  | .access a =>
    if a.kind == .write && a.place.path.isEmpty then ended.filter (· != a.place.root)
    else ended
  | .refBind r _ _ => ended.filter (· != r)
  | _ => ended

namespace Notices

abbrev Key := ActId × Place

def added (b : WindowBoundary) : List Key :=
  b.receivers.flatMap fun a => b.changes.filterMap fun w =>
    let shared := match w.base.root with
      | .binding act _ => act.1.isPrefixOf a.1
      | _ => true
    if shared then some (a, w.base) else none

def keeps (b : WindowBoundary) (k : Key) := !(b.delivered && k.1 == b.caller)

end Notices

/-- Keep a single notification per waiting activation and physical window.
A member's private roots never name storage in an ancestor origin. -/
def noteMemberWindow (pending : List (ActId × Place)) : EvKind → List (ActId × Place)
  | .window b => (pending.filter (Notices.keeps b) ++ Notices.added b).eraseDups
  | _ => pending

/-- Keep binding lifetimes even when tracing is disabled. -/
def noteBindings (m : Machine P) (ks : List EvKind) : Machine P :=
  { m with endedBindings := ks.foldl noteBindingEvent m.endedBindings
           memberWindows := ks.foldl noteMemberWindow m.memberWindows }

@[simp] theorem noteBindings_trace (m : Machine P) (ks : List EvKind) :
    (m.noteBindings ks).trace = m.trace := rfl

/-- Record changes to binding lifetimes, and append the events with the
origin of the strand's running activation when tracing is enabled. -/
def emit (m : Machine P) (s : StrandId) (ks : List EvKind) : Machine P :=
  if m.record then
    let o := m.originOf s
    { m with
      trace := m.trace ++ (ks.map fun k => ({ strand := s, kind := k, origin := o } : Event)).toArray
      endedBindings := (m.noteBindings ks).endedBindings
      memberWindows := (m.noteBindings ks).memberWindows }
  else m.noteBindings ks

/-- The machine with the events of its trace from index `n` on marked as
made by a step of the host (`Event.byHost`). -/
def markHost (m : Machine P) (n : Nat) : Machine P :=
  { m with trace := m.trace.extract 0 n ++
      (m.trace.extract n m.trace.size).map fun e => { e with byHost := true } }

/-- Production keeps the earlier trace and changes only the source of
the events appended by the host. -/
theorem markHost_append {m n : Machine P} {es : List Event}
    (tr : n.trace.toList = m.trace.toList ++ es) :
    (n.markHost m.trace.size).trace.toList =
      m.trace.toList ++ es.map fun e => { e with byHost := true } := by
  simp only [markHost, Array.toList_append, Array.toList_map,
    Array.toList_extract, ← Array.length_toList, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero]
  rw [tr, List.take_left, List.drop_left, List.length_append,
    Nat.add_sub_cancel_left, List.take_length]

/-- The machine with the claims of each one-word cell an access claims
counted. -/
def noteClaims (m : Machine P) (accs : List Access) : Machine P :=
  accs.foldl (fun m a =>
    match a.claim, a.place.root with
    | true, .word w =>
      match m.obj? w with
      | some ob => m.setObj w { ob with claims := ob.claims + 1 }
      | none => m
    | _, _ => m) m

end Machine

variable {P : Type}

/-- A write by a lifecycle step to a place a row names, such as the binding
that receives a new handle: it is defined as a row's write is. -/
def lifecycleWrite (m : Machine P) (s : StrandId) (holding : List ObjId) (dest : Place)
    (v : Held) : Except String (Machine P) :=
  let a : Access := { kind := .write, place := dest }
  match a.defined m.store holding, m.store.put dest (some v) with
  | true, some store => .ok (({ m with store } : Machine P).emit s (EvKind.ofWrite a dest v))
  | _, _ => .error whyWriteUndefined

-- spec EXEC-2 90d389c0876859d6
/-- The creation of an object, a step of its own: it makes an object distinct
from every object that exists, its identity `o` being the creating origin and
the count of the objects that origin created before (`applyControl`); moves
the value it receives into the object's root; and gives one handle to the
object, written to `dest`. `walk` is the order in which the release at its
end of life ends the handles its state or value holds [STOR-3]. -/
def create (m : Machine P) (s : StrandId) (holding : List ObjId) (o : ObjId) (kind : ObjKind)
    (walk : Owned → List ObjId) (value : Owned) (dest : Place) : Except String (Machine P) :=
  let root : Place := ⟨kind.root o, []⟩
  let m : Machine P :=
    { m with store := m.store.setRoot root.root (some (.owned value)),
             objects := m.objects ++ [(o, { kind, handles := 1 })],
             walks := m.walks ++ [(o, walk)] }
  let m := m.emit s [.create o, .access { kind := .write, place := root }]
  lifecycleWrite m s holding dest (.owned (.handle o))

/-- A share: a further handle to the object `o` names, written to `dest`.
Its argument is a handle of the object, so it is defined only while the
object has a handle that has not ended. -/
def share (m : Machine P) (s : StrandId) (holding : List ObjId) (o : ObjId) (dest : Place) :
    Except String (Machine P) :=
  match m.obj? o with
  | some ob =>
    if ob.handles != 0 then
      lifecycleWrite ((m.setObj o { ob with handles := ob.handles + 1 }).emit s [.share o])
        s holding dest (.owned (.handle o))
    else .error "a share of an object every handle of which has ended"
  | none => .error "a share of no object"

-- spec EXEC-2 9c61a5e7d432507d
/-- The end of one handle of `o`: by its consumption, by a close (`receiver`,
the place the close's result goes to), by its release, or by the completion
of an atomic statement, which counted as one handle from the step that began
it. Ends execute one at a time, so each object's ends are totally ordered;
which strand ends one first is an input (`Inputs.handleEndOrder`), which the
scheduler follows. The end of the last handle owes the object's end of
life. -/
def endHandle (m : Machine P) (s : StrandId) (o : ObjId) (receiver : Option Place) :
    Except String (Machine P × List Pending) :=
  match m.obj? o with
  | none => .error "the end of a handle of no object"
  | some ob =>
    if ob.handles == 0 then .error "the end of a handle of an object that has none"
    else
      let ob' := { ob with handles := ob.handles - 1, ended := ob.ended + 1 }
      let m := (m.setObj o ob').emit s [.handleEnd o]
      if ob'.handles == 0 then
        .ok (m, [.endOfLife o (if ob.kind == .shared then receiver else none)])
      else .ok (m, [])

/-- The ends of handles of several objects, in order. -/
def endHandles (m : Machine P) (s : StrandId) : List ObjId → Except String (Machine P × List Pending)
  | [] => .ok (m, [])
  | o :: os =>
    match endHandle m s o none with
    | .error e => .error e
    | .ok (m, p) =>
      match endHandles m s os with
      | .error e => .error e
      | .ok (m, q) => .ok (m, p ++ q)

/-- The value a close returns for a state it receives: `Some` holding the
state, in the representation of every enum value [PRE-1]. -/
def Held.received : Held → Held
  | .owned v => .owned (.agg false 1 (.full v .nil))
  | h => h

theorem Held.received_targets (v : Held) : v.received.targets = v.targets := by cases v <;> rfl

-- spec EXEC-2 9e7de7b46a976671
/-- An object's end of life, a step of its own after the end of its last
handle: when that end was a close of a shared object, the close receives the
state, which moves to the close's place and belongs to its caller; otherwise
the object's state or value is released once, by the release step it owes,
which walks it as its creation said. The strand whose step ended that last
handle takes this step from its `pending` list before its next row
(`stepStrand`), so a step that ends the last handles of two objects leaves
both ends of life to that strand.
-/
def endOfLife (m : Machine P) (s : StrandId) (o : ObjId) (receiver : Option Place) :
    Except String (Machine P × List Pending) :=
  match m.obj? o with
  | none => .error "the end of life of no object"
  | some ob =>
    if !ob.live then .error "a second end of life of an object" else
    let root : Place := ⟨ob.kind.root o, []⟩
    let m := (m.setObj o { ob with live := false }).emit s [.endOfLife o receiver.isSome]
    match receiver with
    | none =>
      match m.walk? o with
      | some walk => .ok (m, [.release root walk])
      | none => .error "the end of life of an object whose creation gave no walk"
    | some r =>
      if !m.store.placeExists r then .error "a close whose place does not exist" else
      match m.store.get? root with
      | none => .error "the end of life of an object whose root holds no value"
      | some state =>
        match (m.store.setRoot root.root none).put r (some state.received) with
        | none => .error "a close whose place names no part"
        | some store =>
          .ok (({ m with store } : Machine P).emit s
            [.access { kind := .consume, place := root }, .access { kind := .write, place := r }], [])

-- spec EXEC-3 d3a591000f795ef2
-- spec EXEC-5 1af4813764e92acd
-- spec EXEC-6 a9496c81d46324e2
-- spec EXEC-6 1ae0d0b0e733a13f
/-- A release of the value a place holds, a step that consumes the place: it
is defined exactly when the place holds a value; it releases the parts the
value owns, in the order `walk` gives them, the derived walk of the place's
type, which the step that owes the release carries [STOR-3]; frees each allocation
the value owns, and ends each handle the value is or holds. A value whose
release does no work is consumed with no other effect. It executes no row,
so no release executes code a program wrote; where releases are is decided
by the rows that ask for them [STOR-3, LIV-1]. -/
def release (walk : Owned → List ObjId) (m : Machine P) (s : StrandId) (p : Place) :
    Except String (Machine P × List Pending) :=
  match m.store.get? p, m.store.put p none with
  | some h, some store =>
    let m := ({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]
    match h with
    | .ref _ _ => .ok (m, [])
    | .range _ _ _ => .ok (m, [])
    | .owned v =>
      let m := if v.allocations == 0 then m else m.emit s [.free v.allocations]
      endHandles m s (walk v)
  | _, _ => .error "a release of a place that holds no value"

/-- A close, a shared effect [SHARE-3]: it consumes the handle a place holds,
and that end of the handle may be the last, whose end of life gives the state
to `dest`. The root of `dest` admits that write as it admits a row's
[EXEC-2]: a close gives no state to a frozen value, to a constant, or to an
object's state outside a statement that may write it. -/
def close (m : Machine P) (s : StrandId) (holding : List ObjId) (handle dest : Place) :
    Except String (Machine P × List Pending) :=
  let a : Access := { kind := .consume, place := handle }
  let w : Access := { kind := .write, place := dest }
  match a.defined m.store holding, w.admitted holding, m.store.get? handle, m.store.put handle none with
  | true, true, some (.owned (.handle o)), some store =>
    endHandle (({ m with store } : Machine P).emit s [.access a, .close o]) s o (some dest)
  | _, false, _, _ => .error "a close whose place does not admit the state's write"
  | _, _, _, _ => .error "a close of a place that holds no handle"

-- spec SHARE-2 68d11f1e3039559a
/-- An atomic statement begins on one of the objects it names, having read a
handle of each: from this step it counts as one handle of the object, until it
completes [EXEC-2]; it takes effect at a later step [SHARE-3]. It read a handle
of the object, so it is defined only while the object has a handle that has not
ended. -/
def beginStatement (m : Machine P) (s : StrandId) (o : ObjId) : Except String (Machine P) :=
  match m.obj? o with
  | some ob =>
    if ob.handles != 0 then .ok ((m.setObj o { ob with handles := ob.handles + 1 }).emit s [.atomicBegin o])
    else .error "an atomic statement on an object every handle of which has ended"
  | none => .error "an atomic statement on no object"

/-- An atomic statement begins on each object it names, in order. -/
def beginStatements (m : Machine P) (s : StrandId) : List ObjId → Except String (Machine P)
  | [] => .ok m
  | o :: os =>
    match beginStatement m s o with
    | .error e => .error e
    | .ok m => beginStatements m s os

/-- What each begin on one object keeps, a statement's begin on all of its
objects keeps. -/
theorem beginStatements_keeps {R : Machine P → Prop} {s : StrandId} {os : List ObjId}
    (one : ∀ {m n : Machine P} {o : ObjId}, o ∈ os → R m → beginStatement m s o = .ok n → R n)
    {m n : Machine P} (h : R m) (ok : beginStatements m s os = .ok n) : R n := by
  induction os generalizing m with
  | nil =>
    simp only [beginStatements, Except.ok.injEq] at ok
    exact ok ▸ h
  | cons o os ih =>
    simp only [beginStatements] at ok
    split at ok
    · cases ok
    · rename_i first
      exact ih (fun mem => one (List.mem_cons_of_mem _ mem)) (one (List.mem_cons_self ..) h first) ok

/-- An atomic statement completes on each object of the list, those it holds,
in order, ending the handle it counted as for each; its completion is no shared
effect. -/
def completeStatement (m : Machine P) (s : StrandId) : List ObjId →
    Except String (Machine P × List Pending)
  | [] => .ok (m, [])
  | o :: os =>
    match endHandle (m.emit s [.atomicEnd o]) s o none with
    | .error e => .error e
    | .ok (m, p) =>
      match completeStatement m s os with
      | .error e => .error e
      | .ok (m, q) => .ok (m, p ++ q)

end Kernel

namespace Kernel

namespace PlaceFrame

variable {P : Type} {b m n : Machine P}

theorem trace_note : ∀ (as : List Access) (m : Machine P), (m.noteClaims as).trace = m.trace
  | [], _ => rfl
  | a :: as, m => by
    have ih := trace_note as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

end PlaceFrame

end Kernel

namespace Kernel

section

variable {P : Type}

/-- The strand a machine finds by an identity has that identity. -/
theorem strand?_id {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) : st.id = s := by
  have h₁ : m.strands.find? (·.id == s) = some st := h
  have h₂ := List.find?_some h₁
  simpa using h₂

end

end Kernel

namespace Kernel

namespace CountSteps

section Parts

variable {P : Type} {m : Machine P}

theorem claims_objects : ∀ (as : List Access) (m : Machine P) {o : ObjId} {ob : Obj},
    (o, ob) ∈ (m.noteClaims as).objects → ∃ ob', (o, ob') ∈ m.objects
  | [], _, _, ob, h => ⟨ob, h⟩
  | a :: as, m, o, ob, h => by
    have ih := fun n : Machine P => claims_objects as n (o := o) (ob := ob)
    unfold Machine.noteClaims at ih h
    rw [List.foldl_cons] at h
    obtain ⟨ob', h⟩ := ih _ h
    split at h
    · split at h
      · obtain ⟨⟨i, x⟩, mem, eq⟩ := List.mem_map.mp h
        simp only at eq
        split at eq <;> · cases eq; exact ⟨_, mem⟩
      · exact ⟨_, h⟩
    · exact ⟨_, h⟩

end Parts

end CountSteps

end Kernel

namespace Kernel

namespace Hold

variable {P : Type} {m : Machine P}

theorem endHandle_pend {m m' : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endHandle m s o recv = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro it hit; simp at hit; done)
    | (cases h; intro it hit; simp at hit; exact ⟨_, _, hit⟩)

theorem endHandles_pend {s : StrandId} : ∀ (os : List ObjId) (m m' : Machine P) (pend : List Pending),
    endHandles m s os = .ok (m', pend) → ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r
  | [], m, m', pend, h => by
    simp only [endHandles] at h
    cases h
    intro it hit
    simp at hit
  | o :: os, m, m', pend, h => by
    simp only [endHandles] at h
    cases h1 : endHandle m s o none with
    | error e => simp [h1] at h
    | ok r1 =>
      obtain ⟨m2, p⟩ := r1
      cases h2 : endHandles m2 s os with
      | error e => simp [h1, h2] at h
      | ok r2 =>
        obtain ⟨m3, q⟩ := r2
        simp only [h1, h2] at h
        cases h
        intro it hit
        rcases List.mem_append.mp hit with hp | hq
        · exact endHandle_pend h1 it hp
        · exact endHandles_pend os _ _ q h2 it hq

/-- The ends of handles a release or a completed statement owes are ends of life. -/
theorem release_pend {walk : Owned → List ObjId} {m m' : Machine P} {s : StrandId} {p : Place}
    {pend : List Pending} (h : release walk m s p = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro it hit; simp at hit; done)
    | exact endHandles_pend _ _ _ _ h

/-- An end of life queues only the release of its object's root. -/
theorem endOfLife_pend {m m' : Machine P} {s : StrandId} {o : ObjId} {recv : Option Place}
    {pend : List Pending} (h : endOfLife m s o recv = .ok (m', pend)) :
    ∀ it ∈ pend, ∃ (k : ObjKind) (o' : ObjId) (w : Owned → List ObjId),
      it = Pending.release ⟨k.root o', []⟩ w := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro it hit; simp at hit; done)
    | (cases h; intro it hit; simp at hit; exact ⟨_, _, _, hit⟩)

end Hold

end Kernel

namespace Kernel

namespace OwedEnds

variable {P : Type} {m : Machine P}

theorem self_setStrand {x st : Strand P} (h : x ∈ m.strands) (id : x.id = st.id) : st ∈ (m.setStrand st).strands :=
  List.mem_map.mpr ⟨x, h, by simp [id]⟩

end OwedEnds

end Kernel
