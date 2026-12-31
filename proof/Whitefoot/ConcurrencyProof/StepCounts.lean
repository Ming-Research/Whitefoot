module

public import Whitefoot.ConcurrencyProof.FrameReads
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.ConcurrencyProof.ReplaySides

/-! # The ordered effects a step takes and the events it makes

A machine counts the shared effects, the host effects and the ends of the
execution so far, and each object the ends of its handles; a step advances
each count by the effects of that kind it took. The events the step adds name
the same effects in the same order (`effectsOf`), and each such event has the
origin of the strand's running activation as the step began, which the step's
turn reads (`inTurn`). `Tally` pairs the two through the operations a step
composes; `strandTally` proves it by cases on the step function, and
`stepCountsFromEvents` counts them for a step of any source.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace StepCounts

variable {P : Type}

/-! ## Events by kind -/

/-- The ordered effects an event names, in the order the step that makes it
takes them; none where the inputs do not order it. The host's termination,
which no strand's step makes, is given the effect that no such step lists. -/
def effectsOf : EvKind → List Effect
  | .access x => if x.shared then [.shared] else []
  | .create _ => []
  | .share _ => []
  | .start _ => []
  | .join _ => []
  | .atomicBegin _ => []
  | .atomicEffect _ point => if point then [.shared] else []
  | .atomicEnd _ => []
  | .close _ => [.shared]
  | .handleEnd o => [.handleEnd o]
  | .endOfLife _ _ => []
  | .hostCall _ _ _ => [.host]
  | .hostProduce _ _ _ => [.host]
  | .hostResume _ => [.host]
  | .hostNow _ _ _ _ _ _ => [.host]
  | .free _ => []
  | .refBind _ _ _ => []
  | .window _ => []
  | .scopeEnd _ => []
  | .ended => [.host, .ending]
  | .hostTermination _ => [.inner]

/-- An event that is no ordered effect. -/
def Plain (k : EvKind) : Prop := effectsOf k = []

theorem plainAccess {x : Access} (h : x.shared = false) : Plain (.access x) := by
  show (if x.shared = true then [Effect.shared] else []) = []
  rw [h]
  rfl

/-- Whether an event is one of the effects of the kind `x` (`Env.readBack`). -/
def ordered (x : Effect) (e : Event) : Bool :=
  match x with
  | .inner => false
  | .shared => e.shared
  | .host => e.host
  | .handleEnd o => e.kind == .handleEnd o
  | .ending => e.kind == .ended

/-- An event a strand's step makes names one effect of each kind it is of. -/
theorem effects_count (e : Event) (own : Effect.inner ∉ effectsOf e.kind) {x : Effect} (hx : x ≠ .inner) :
    (effectsOf e.kind).count x = if ordered x e = true then 1 else 0 := by
  obtain ⟨s, k, o, b⟩ := e
  cases x with
  | inner => exact absurd rfl hx
  | shared =>
    cases k with
    | access a => cases ha : a.shared <;> simp [effectsOf, ordered, Event.shared, ha]
    | atomicEffect i point => cases point <;> simp [effectsOf, ordered, Event.shared]
    | _ => first | rfl | simp [effectsOf, ordered, Event.shared]
  | host =>
    cases k with
    | access a => cases ha : a.shared <;> simp [effectsOf, ordered, Event.host, ha]
    | atomicEffect i point => cases point <;> simp [effectsOf, ordered, Event.host]
    | hostTermination v => exact (own (List.mem_cons_self : Effect.inner ∈ [Effect.inner])).elim
    | _ => first | rfl | simp [effectsOf, ordered, Event.host, List.count_cons]
  | handleEnd i =>
    cases k with
    | access a => cases ha : a.shared <;> simp [effectsOf, ordered, ha]
    | atomicEffect i point => cases point <;> simp [effectsOf, ordered]
    | handleEnd i' => by_cases h : i' = i <;> simp [effectsOf, ordered, h]
    | _ => first | rfl | simp [effectsOf, ordered, List.count_cons]
  | ending =>
    cases k with
    | access a => cases ha : a.shared <;> simp [effectsOf, ordered, ha]
    | atomicEffect i point => cases point <;> simp [effectsOf, ordered]
    | _ => first | rfl | simp [effectsOf, ordered, List.count_cons]

theorem ordered_effects {e : Event} (own : Effect.inner ∉ effectsOf e.kind) {x : Effect} (hx : x ≠ .inner)
    (h : ordered x e = true) : effectsOf e.kind ≠ [] := by
  intro empty
  have c := effects_count e own hx
  rw [empty, h] at c
  simp at c

/-- Of an event a strand's step makes, the end it is is the execution's. -/
theorem ordered_ending {e : Event} (own : Effect.inner ∉ effectsOf e.kind) :
    e.ending = ordered .ending e := by
  obtain ⟨s, k, o, b⟩ := e
  cases k with
  | hostTermination v => exact (own (List.mem_cons_self : Effect.inner ∈ [Effect.inner])).elim
  | _ => first | rfl | simp [Event.ending, ordered]

theorem events_count {new : List Event} (own : Effect.inner ∉ new.flatMap fun e => effectsOf e.kind)
    {x : Effect} (hx : x ≠ .inner) :
    new.countP (ordered x) = (new.flatMap fun e => effectsOf e.kind).count x := by
  induction new with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons] at own ⊢
    rw [List.countP_cons, List.count_append, effects_count e (fun h => own (List.mem_append_left _ h)) hx,
      ih fun h => own (List.mem_append_right _ h), Nat.add_comm]

/-- A write or a consumption that is no claim is no shared effect. -/
theorem notShared {x : Access} (h : x.kind ≠ .read) (h' : x.claim = false) : x.shared = false := by
  unfold Access.shared
  split
  · simp [h, h']
  · rfl

theorem plainWrite (p : Place) : Plain (.access { kind := .write, place := p }) :=
  plainAccess (notShared (by simp) rfl)

theorem plainConsume (p : Place) : Plain (.access { kind := .consume, place := p }) :=
  plainAccess (notShared (by simp) rfl)

theorem plainOne {k : EvKind} (h : Plain k) : ∀ k' ∈ [k], Plain k' := by
  intro k' hk
  rw [List.mem_singleton.mp hk]
  exact h

theorem plainArgs (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, Plain k := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases ht : v.targets with
  | none => simp [ht] at he
  | some ts =>
    simp [ht] at he
    subst he
    exact rfl

theorem plainExit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, Plain k := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  exact rfl

/-! ## The tally of a machine's operations -/

/-- How many handles of object `o` have ended; none of an object that does
not exist. -/
def endedOf (m : Machine P) (o : ObjId) : Nat := ((m.obj? o).map (·.ended)).getD 0

theorem endedOf_of {m : Machine P} {o : ObjId} {ob : Obj} (h : m.obj? o = some ob) : endedOf m o = ob.ended := by
  unfold endedOf
  rw [h]
  rfl

/-- Machine `n`, built from `m` by a step of strand `y`, has `m`'s counts of
shared effects, host effects and ends, which the step's commit advances, and
an object's count of ended handles advanced; and it appended to its trace
events that name the effects `es` in order, each such event one of `y` with
the origin `y` had at `m`. -/
structure Tally (y : StrandId) (m n : Machine P) (es : List Effect) : Prop where
  shared : n.shared = m.shared
  host : n.hostDone = m.hostDone
  ends : n.ends = m.ends
  record : n.record = m.record
  objects : ∀ o, endedOf n o = endedOf m o + es.count (.handleEnd o)
  own : Effect.inner ∉ es
  events : ∃ new : List Event, n.trace.toList = m.trace.toList ++ new ∧
    (new.flatMap fun e => effectsOf e.kind) = es ∧
    ∀ e ∈ new, effectsOf e.kind ≠ [] → e.strand = y ∧ e.origin = m.originOf y

variable {a m n u : Machine P} {es fs : List Effect} {y : StrandId}

theorem endedOf_same (h : n.objects = m.objects) (o : ObjId) : endedOf n o = endedOf m o := by
  unfold endedOf Machine.obj?
  rw [h]

theorem originOf_same (h : n.strands = m.strands) (y : StrandId) : n.originOf y = m.originOf y := by
  unfold Machine.originOf Machine.strand?
  rw [h]

/-- An operation that changes no count and makes no event. -/
theorem Tally.quiet (trace : n.trace = m.trace) (record : n.record = m.record) (shared : n.shared = m.shared)
    (host : n.hostDone = m.hostDone) (ends : n.ends = m.ends) (objects : ∀ o, endedOf n o = endedOf m o) :
    Tally y m n [] :=
  ⟨shared, host, ends, record, objects, (fun h => by cases h), [], by rw [trace, List.append_nil], rfl,
    fun _ h => by cases h⟩

/-- An operation that changes no count and no object and makes no event. -/
theorem Tally.silent (trace : n.trace = m.trace) (record : n.record = m.record) (shared : n.shared = m.shared)
    (host : n.hostDone = m.hostDone) (ends : n.ends = m.ends) (objects : n.objects = m.objects) :
    Tally y m n [] :=
  .quiet trace record shared host ends (endedOf_same objects)

theorem Tally.refl (m : Machine P) : Tally y m m [] := .silent rfl rfl rfl rfl rfl rfl

/-- One operation and then another, the first keeping the strands, whose
origins the events of the second read. -/
theorem Tally.trans (h : Tally y m n es) (same : n.strands = m.strands) (k : Tally y n u fs) :
    Tally y m u (es ++ fs) := by
  obtain ⟨new, tr, f1, o1⟩ := h.events
  obtain ⟨new', tr', f2, o2⟩ := k.events
  refine ⟨k.shared.trans h.shared, k.host.trans h.host, k.ends.trans h.ends, k.record.trans h.record,
    fun o => ?_, fun x => (List.mem_append.mp x).elim h.own k.own,
    new ++ new', by rw [tr', tr, List.append_assoc], by rw [List.flatMap_append, f1, f2], ?_⟩
  · rw [k.objects, h.objects, List.count_append, Nat.add_assoc]
  · intro e he ne
    rcases List.mem_append.mp he with he | he
    · exact o1 e he ne
    · obtain ⟨hs, ho⟩ := o2 e he ne
      exact ⟨hs, ho.trans (originOf_same same y)⟩

/-- `Tally.trans` after an operation that takes no ordered effect. -/
theorem Tally.before (h : Tally y m n []) (same : n.strands = m.strands) (k : Tally y n u fs) :
    Tally y m u fs := by
  have t := h.trans same k
  rwa [List.nil_append] at t

/-- Then an operation that takes no ordered effect. -/
theorem Tally.more (h : Tally y m n es) (k : Tally y n u []) : Tally y m u es := by
  obtain ⟨new, tr, f1, o1⟩ := h.events
  obtain ⟨new', tr', f2, _⟩ := k.events
  refine ⟨k.shared.trans h.shared, k.host.trans h.host, k.ends.trans h.ends, k.record.trans h.record,
    fun o => (k.objects o).trans (h.objects o), h.own,
    new ++ new', by rw [tr', tr, List.append_assoc], by rw [List.flatMap_append, f1, f2, List.append_nil], ?_⟩
  intro e he ne
  rcases List.mem_append.mp he with he | he
  · exact o1 e he ne
  · exact absurd (List.flatMap_eq_nil_iff.mp f2 e he) ne

/-- The events a strand makes, where they end no handle. -/
theorem emitTally (hr : m.record = true) (y : StrandId) {ks : List EvKind} (e : ks.flatMap effectsOf = es)
    (own : Effect.inner ∉ es) (no : ∀ o, es.count (.handleEnd o) = 0) : Tally y m (m.emit y ks) es := by
  have eq := FrameStep.emit_eq m y ks hr
  refine ⟨by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, fun o => ?_, own,
    FrameStep.emitted m y ks, ?_, ?_, ?_⟩
  · rw [no o]
    exact endedOf_same (by rw [eq]; rfl) o
  · rw [eq]
    exact FrameStep.trace_toList_append _ _
  · unfold FrameStep.emitted
    rw [List.flatMap_map]
    exact e
  · intro x hx _
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, rfl⟩

theorem none_of {ks : List EvKind} (h : ∀ k ∈ ks, Plain k) : ks.flatMap effectsOf = [] :=
  List.flatMap_eq_nil_iff.mpr h

theorem Tally.emit (h : Tally y m n es) {ks : List EvKind} (plain : ∀ k ∈ ks, Plain k) :
    Tally y m (n.emit y ks) es := by
  refine h.more ?_
  cases hr : n.record with
  | true => exact emitTally hr _ (none_of plain) (fun h => by cases h) fun _ => rfl
  | false =>
    have eq : n.emit y ks = n.noteBindings ks := by
      simp [Machine.emit, hr]
    rw [eq]
    exact .silent rfl rfl rfl rfl rfl rfl

theorem Tally.setStrand (h : Tally y m n es) (st : Strand P) : Tally y m (n.setStrand st) es :=
  h.more (.silent rfl rfl rfl rfl rfl rfl)

theorem Tally.setCounts (h : Tally y m n es) (o : StrandId) (k : Counts) : Tally y m (n.setCounts o k) es :=
  h.more (.silent rfl rfl rfl rfl rfl rfl)

theorem Tally.noteLaunch (h : Tally y m n es) (o : StrandId) (site : Nat) (pt : P) :
    Tally y m (n.noteLaunch o site pt) es :=
  h.more (.silent rfl rfl rfl rfl rfl rfl)

/-- An object's record changes, but for the ends of its handles. -/
theorem Tally.setObj (h : Tally y m n es) {o : ObjId} {ob ob' : Obj} (found : n.obj? o = some ob)
    (same : ob'.ended = ob.ended) : Tally y m (n.setObj o ob') es := by
  refine h.more (.quiet rfl rfl rfl rfl rfl fun o' => ?_)
  by_cases e : o' = o
  · subst e
    rw [endedOf_of (FrameReads.obj?_set found ob'), endedOf_of found, same]
  · unfold endedOf
    rw [FrameStep.obj?_setObj_other n ob' e]

theorem Tally.store (h : Tally y m n es) (t : Store) : Tally y m { n with store := t } es :=
  h.more (.silent rfl rfl rfl rfl rfl rfl)

theorem Tally.ended (h : Tally y m n es) (v : List Held) : Tally y m { n with ended := some v } es :=
  h.more (.silent rfl rfl rfl rfl rfl rfl)

theorem Tally.drops (h : Tally y m n es) (acts : List ActId) : Tally y m (n.dropActivations acts) es :=
  h.more (.silent rfl rfl rfl rfl rfl rfl)

theorem Tally.claims (h : Tally y m n es) (xs : List Access) : Tally y m (n.noteClaims xs) es := by
  induction xs generalizing n with
  | nil => exact h
  | cons x xs ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    apply ih
    split <;> try exact h
    split <;> first | exact h | exact h.setObj (by assumption) (by rfl)

theorem Tally.lastReturn (h : Tally y m n es) (act : ActId) : Tally y m (n.lastReturn y act) es := by
  rcases Machine.lastReturn_cases n y act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit (plainExit _ _)).drops _

theorem Tally.write (h : Tally y m n es) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite n y hs p v = .ok u) : Tally y m u es := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  cases ok
  refine (h.store _).emit fun k hk => ?_
  rcases ReplaySides.ofWrite_kinds k hk with rfl | ⟨r, ts, b, rfl⟩
  · exact plainWrite p
  · exact rfl

theorem Tally.writes {hs : List ObjId} {ps : List (Place × Held)} (h : Tally y m n es)
    (ok : writePairs n y hs ps = .ok u) : Tally y m u es := by
  induction ps generalizing n with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact h
  | cons pair rest ih =>
    obtain ⟨q, w⟩ := pair
    simp only [writePairs] at ok
    split at ok
    · rename_i hw
      exact ih (h.write hw) ok
    · cases ok

theorem endedOf_new {i : ObjId} {b : Obj} (h : u.objects = n.objects ++ [(i, b)]) (fresh : b.ended = 0)
    (o : ObjId) : endedOf u o = endedOf n o := by
  unfold endedOf Machine.obj?
  rw [h, List.find?_append]
  cases n.objects.find? (·.1 == o) with
  | some x => rfl
  | none =>
    show ((([(i, b)] : List (ObjId × Obj)).find? (·.1 == o)).map (·.2) |>.map (·.ended)).getD 0 = 0
    by_cases e : (i == o) = true
    · simp [e, fresh]
    · simp [e]

theorem Tally.create (h : Tally y m n es) {hs : List ObjId} {i : ObjId} {k : ObjKind} {w : Owned → List ObjId}
    {v : Owned} {p : Place} (ok : Kernel.create n y hs i k w v p = .ok u) : Tally y m u es := by
  simp only [Kernel.create] at ok
  refine Tally.write (Tally.emit (h.more (by exact .quiet rfl rfl rfl rfl rfl fun o => endedOf_new rfl rfl o)) ?_) ok
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact rfl
  · exact plainWrite _

theorem Tally.share (h : Tally y m n es) {hs : List ObjId} {i : ObjId} {p : Place}
    (ok : Kernel.share n y hs i p = .ok u) : Tally y m u es := by
  simp only [Kernel.share] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact Tally.write ((h.setObj (by assumption) (by rfl)).emit (plainOne (by exact rfl))) ok

theorem Tally.begin (h : Tally y m n es) {i : ObjId} (ok : beginStatement n y i = .ok u) : Tally y m u es := by
  simp only [beginStatement] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact (h.setObj (by assumption) (by rfl)).emit (plainOne (by exact rfl))

/-- The end of a handle, one ordered effect of its object. -/
theorem handleTally (hr : n.record = true) {i : ObjId} {ob ob' : Obj} (found : n.obj? i = some ob)
    (one : ob'.ended = ob.ended + 1) :
    Tally y n ((n.setObj i ob').emit y [.handleEnd i]) [.handleEnd i] := by
  have eq := FrameStep.emit_eq (n.setObj i ob') y [.handleEnd i] (by exact hr)
  refine ⟨by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]; rfl, fun o => ?_, by simp,
    FrameStep.emitted (n.setObj i ob') y [.handleEnd i], ?_, rfl, ?_⟩
  · have same : endedOf ((n.setObj i ob').emit y [.handleEnd i]) o = endedOf (n.setObj i ob') o :=
      endedOf_same (by rw [eq]; rfl) o
    rw [same]
    by_cases e : o = i
    · subst e
      rw [endedOf_of (FrameReads.obj?_set found ob'), endedOf_of found, one]
      simp
    · have miss : List.count (Effect.handleEnd o) [Effect.handleEnd i] = 0 := by
        simp [Ne.symm e]
      rw [miss, Nat.add_zero]
      unfold endedOf
      rw [FrameStep.obj?_setObj_other n ob' e]
  · rw [eq]
    exact FrameStep.trace_toList_append _ _
  · intro x hx _
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, rfl⟩

theorem endOne (hr : n.record = true) {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle n y i r = .ok (u, ps)) : Tally y n u [.handleEnd i] := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact handleTally hr (by assumption) (by rfl))

theorem endMany {is : List ObjId} {ps : List Pending} (hr : n.record = true)
    (ok : endHandles n y is = .ok (u, ps)) : Tally y n u (is.map Effect.handleEnd) := by
  induction is generalizing n ps with
  | nil =>
    simp only [endHandles] at ok
    cases ok
    exact .refl _
  | cons i is ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    have one := endOne hr first
    have t := one.trans (endHandle_strands first) (ih (one.record.trans hr) rest)
    exact t

theorem Tally.begins (h : Tally y m n es) {is : List ObjId} (ok : beginStatements n y is = .ok u) :
    Tally y m u es :=
  beginStatements_keeps (R := fun v => Tally y m v es) (fun _ kept one => kept.begin one) h ok

theorem completeTally {is : List ObjId} {ps : List Pending} (hr : n.record = true)
    (ok : completeStatement n y is = .ok (u, ps)) : Tally y n u (is.map Effect.handleEnd) := by
  induction is generalizing n ps with
  | nil =>
    simp only [completeStatement] at ok
    cases ok
    exact .refl _
  | cons i is ih =>
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    have base : Tally y n (n.emit y [.atomicEnd i]) [] := (Tally.refl n).emit (plainOne (by exact rfl))
    have one := base.before (Machine.emit_strands _ _ _) (endOne (base.record.trans hr) first)
    have t := one.trans ((endHandle_strands first).trans (Machine.emit_strands _ _ _))
      (ih (one.record.trans hr) rest)
    exact t

/-- A release ends the handles its walk of the value lists, in that order. -/
theorem releaseTally (hr : n.record = true) {w : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release w n y p = .ok (u, ps))
    (some' : ∀ v, n.store.get? p = some (.owned v) → es = (w v).map Effect.handleEnd)
    (none' : (∀ v, n.store.get? p ≠ some (.owned v)) → es = []) : Tally y n u es := by
  simp only [Kernel.release] at ok
  split at ok <;> try contradiction
  rename_i h t got _
  have base : Tally y n (({ n with store := t } : Machine P).emit y
      [.access { kind := .consume, place := p }]) [] :=
    ((Tally.refl n).store t).emit (plainOne (plainConsume p))
  have same : (({ n with store := t } : Machine P).emit y
      [.access { kind := .consume, place := p }]).strands = n.strands := Machine.emit_strands _ _ _
  cases h with
  | owned v =>
    rw [some' v got]
    dsimp only at ok
    split at ok
    · exact base.before same (endMany (base.record.trans hr) ok)
    · have freed := base.emit (ks := [.free v.allocations]) (plainOne (by exact rfl))
      exact freed.before ((Machine.emit_strands _ _ _).trans same) (endMany (freed.record.trans hr) ok)
  | ref _ _ =>
    rw [none' fun v e => by rw [got] at e; cases e]
    dsimp only at ok
    cases ok
    exact base
  | range _ _ _ =>
    rw [none' fun v e => by rw [got] at e; cases e]
    dsimp only at ok
    cases ok
    exact base

theorem Tally.life (h : Tally y m n es) {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife n y i r = .ok (u, ps)) : Tally y m u es := by
  simp only [endOfLife] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact (h.setObj (by assumption) (by rfl)).emit (plainOne (by exact rfl)))
    | (cases ok
       refine (((h.setObj (by assumption) (by rfl)).emit (plainOne (by exact rfl))).store _).emit ?_
       intro e he
       simp only [List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl
       · exact plainConsume _
       · exact plainWrite _)

/-- A place a lifecycle write may write is no one-word cell's word. -/
theorem writtenPlain {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite n y hs p v = .ok u) :
    Plain (.access { kind := .read, place := p }) := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i hd _
  simp only [Access.defined, Bool.and_eq_true] at hd
  refine plainAccess ?_
  have adm := hd.2
  unfold Access.admitted at adm
  unfold Access.shared
  split
  · rename_i hw
    have hw : p.root = _ := hw
    simp [hw] at adm
  · rfl

theorem plainCopies (acts : List ActId) (cl : CellPart) :
    ∀ k ∈ acts.map fun act => EvKind.access { kind := .read, place := cl.copy act }, Plain k := by
  intro k hk
  obtain ⟨act, _, rfl⟩ := List.mem_map.mp hk
  exact rfl

theorem Tally.reduceOne (h : Tally y m n es) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell n y r acts cl = .ok u) : Tally y m u es := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | exact Tally.write (h.emit (plainCopies acts cl)) ok
    | (refine Tally.write (h.emit ?_) ok
       intro k hk
       rcases List.mem_cons.mp hk with rfl | hk
       · exact writtenPlain ok
       · exact plainCopies acts cl k hk)
    | (cases ok; exact h.emit (plainCopies acts cl))

theorem Tally.reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat}
    (h : Tally y m n es) (ok : reduceCells n y r acts i cells = .ok u) : Tally y m u es :=
  reduceCells_keeps (R := fun u => Tally y m u es) ok
    (fun ks reads => h.emit fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      exact rfl)
    (fun _ _ _ _ g first => g.reduceOne first)

theorem Tally.results {r : StrandReach} {ids : List StrandId} (h : Tally y m n es)
    (ok : joinResults n y r ids = .ok u) : Tally y m u es := by
  induction ids generalizing n with
  | nil =>
    simp only [joinResults] at ok
    cases ok
    exact h
  | cons i is ih =>
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | exact ih h ok
      | (rename_i hw; exact ih (h.write hw) ok)

theorem Tally.launch {o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} {i : Nat} (h : Tally y m n es) :
    Tally y m (startMembers n y o site cells r i entries).1 es := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    unfold startNext
    refine Tally.emit (h.more (by exact .silent rfl rfl rfl rfl rfl rfl)) ?_
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact rfl
    · exact plainArgs _ _ k hk

theorem Tally.inOrder {o : StrandId} {site : Nat} {entries : List (P × List (String × Held))} {i : Nat}
    (h : Tally y m n es) : Tally y m (inOrderMembers n o site i entries).1 es := by
  induction entries generalizing n i with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨pt, args⟩ := e
    rw [inOrderMembers_cons]
    exact ih (h.more (.silent rfl rfl rfl rfl rfl rfl))

/-! ## A row -/

theorem rowEffects (stamp : WindowStamp) (evs : List RowEvent) : (stamp.kinds evs).flatMap effectsOf =
    ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared := by
  induction evs with
  | nil => unfold WindowStamp.kinds; cases stamp.boundary <;> rfl
  | cons e evs ih =>
    change (stamp.kind e :: stamp.kinds evs).flatMap effectsOf = _
    rw [List.flatMap_cons, ih]
    cases e with
    | access x v =>
      have eq : RowEvent.accesses (.access x v :: evs) = x :: RowEvent.accesses evs := rfl
      rw [eq, List.filter_cons]
      show (if x.shared = true then [Effect.shared] else []) ++ _ = _
      cases x.shared <;> rfl
    | refBind r ts b => rfl

theorem rowTally (hr : a.record = true) (t : Store) (y : StrandId) (evs : List RowEvent) (stamp : WindowStamp) :
    Tally y a ((({ a with store := t } : Machine P).emit y (stamp.kinds evs)).noteClaims
        (RowEvent.accesses evs))
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  have base : Tally y a ({ a with store := t } : Machine P) [] := .silent rfl rfl rfl rfl rfl rfl
  have events : Tally y ({ a with store := t } : Machine P) (({ a with store := t } : Machine P).emit y
      (stamp.kinds evs)) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) :=
    emitTally (by exact hr) y (rowEffects stamp evs)
      (fun h => by obtain ⟨_, _, e⟩ := List.mem_map.mp h; cases e)
      fun o => List.count_eq_zero.mpr fun h => by obtain ⟨_, _, e⟩ := List.mem_map.mp h; cases e
  exact (base.before rfl events).claims _

/-- What a control adds to the effects of its row. -/
def Adds (y : StrandId) (m n : Machine P) (eff es : List Effect) : Prop :=
  ∃ more, es = eff ++ more ∧ Tally y m n more

theorem adds_none {eff : List Effect} (h : Tally y m n []) : Adds y m n eff eff :=
  ⟨[], (List.append_nil _).symm, h⟩

theorem controls {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} (hr : m.record = true)
    {ctl : Control P} {accs : List Access} {eff es : List Effect}
    (ok : applyControl env m st f callers ctl accs eff = .next n es) : Adds st.id m n eff es := by
  have h : Tally st.id m m [] := .refl m
  cases ctl <;> simp only [applyControl] at ok
  case goto =>
    cases ok
    exact adds_none (h.setStrand _)
  case call entry args dests resume =>
    cases ok
    exact adds_none (((((h.store _).emit (plainArgs _ _)).setCounts _ _)).setStrand _)
  case ret results =>
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok
         have base := h.ended (results.map Held.owned)
         have last : Tally st.id ({ m with ended := some (results.map Held.owned) } : Machine P)
             (({ m with ended := some (results.map Held.owned) } : Machine P).emit st.id [.ended])
             [.host, .ending] := emitTally (by exact hr) _ rfl (by simp) fun _ => rfl
         exact ⟨_, rfl, base.before rfl last⟩)
      | (rename_i hw
         cases ok
         exact adds_none ((h.write hw).setStrand _))
      | (cases ok
         exact adds_none ((h.lastReturn _).setStrand _))
      | (rename_i hw
         cases ok
         exact adds_none ((((h.emit (plainExit _ _)).drops [f.act]).writes hw).setStrand _))
  case tail entry args rel =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact adds_none (((((h.store _).emit (plainArgs _ _)).setCounts _ _)).setStrand _)
  case start entry args dest next walk =>
    cases ok
    refine adds_none (Tally.setStrand (Tally.emit (h.more (by exact .silent rfl rfl rfl rfl rfl rfl)) ?_) _)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact rfl
    · exact plainArgs _ _ k hk
  case join =>
    cases ok
    exact adds_none (h.setStrand _)
  case joinOne =>
    split at ok
    · cases ok
      exact adds_none (h.setStrand _)
    · cases ok
  case overlap entries cells next =>
    split at ok
    · cases ok
      exact adds_none (((h.setCounts _ _).launch.noteLaunch _ _ _).setStrand _)
    · cases ok
      refine adds_none ((((h.setCounts _ _).inOrder.emit ?_).noteLaunch _ _ _).setStrand _)
      intro k hk
      obtain ⟨⟨frame, _, args⟩, _, hb⟩ := List.mem_flatMap.mp hk
      exact plainArgs frame.act args k hb
  case create =>
    split at ok
    · rename_i hc
      cases ok
      exact adds_none (((h.create hc).setCounts _ _).setStrand _)
    · cases ok
  case share =>
    split at ok
    · rename_i hc
      cases ok
      exact adds_none ((h.share hc).setStrand _)
    · cases ok
  case close handle dest next =>
    split at ok
    · rename_i hc
      cases ok
      simp only [Kernel.close] at hc
      split at hc <;> try contradiction
      rename_i got _
      rw [got]
      have sh : effectsOf (.access { kind := .consume, place := st.reached handle }) = [] := plainConsume _
      refine ⟨_, rfl, Tally.setStrand ?_ _⟩
      refine Tally.trans (es := [Effect.shared]) ?_ ?_ (endOne ?_ hc)
      · refine Tally.before (n := { m with store := _ }) (h.store _) (by exact rfl)
          (emitTally (es := [.shared]) (by exact hr) _ ?_
          (fun h => nomatch List.mem_singleton.mp h) fun _ => rfl)
        rw [List.flatMap_cons, sh]
        rfl
      · exact Machine.emit_strands _ _ _
      · rw [FrameStep.emit_eq _ _ _ (by exact hr)]
        exact hr
    · cases ok
  case scopeExit ends rel next =>
    split at ok
    · cases ok
      refine adds_none (Tally.setStrand ?_ _)
      split
      · exact h
      · exact h.emit (plainOne (by exact rfl))
    · cases ok
  case atomicBegin =>
    split at ok
    · cases ok
    · split at ok
      · rename_i hc
        cases ok
        exact adds_none ((h.begins hc).setStrand _)
      · cases ok
  case atomicEnd =>
    split at ok
    · rename_i hc
      cases ok
      exact ⟨_, rfl, (completeTally hr hc).setStrand _⟩
    · cases ok
  case host fn args waits dest writes next =>
    have g := h.setCounts f.origin
      { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }
    split at ok
    · split at ok
      · cases ok
      · cases ok
        exact ⟨_, rfl,
          (g.before rfl (emitTally (es := [.host]) (by exact hr) _ rfl (by simp) fun _ => rfl)).setStrand _⟩
    · split at ok
      · cases ok
      · rename_i hw
        split at ok
        · rename_i hd
          cases ok
          exact ⟨_, rfl, (((g.before rfl (emitTally (es := [.host]) (by exact hr) _ (by exact rfl) (by simp)
            fun _ => rfl)).writes hw).write hd).setStrand _⟩
        · cases ok
  case input =>
    split at ok
    · rename_i hw
      cases ok
      exact adds_none (((h.write hw).setCounts _ _).setStrand _)
    · cases ok
  case endExecution fn args status dest =>
    split at ok
    · cases ok
    · cases ok
      have g := h.ended [status]
      exact ⟨_, rfl, (g.before rfl (emitTally (es := [.host, .host, .ending]) (by exact hr) _ rfl (by simp)
        fun _ => rfl)).setCounts _ _⟩

/-! ## The other steps -/

theorem owed (hr : a.record = true) {st : Strand P} {p : Pending} (ok : pendingStep a st p = .next n es) :
    Tally st.id a n es := by
  have h : Tally st.id a a [] := .refl a
  cases p with
  | release q w =>
    cases done : Kernel.release w a st.id q with
    | error _ => simp [pendingStep, done] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, done] at ok
      cases ok
      refine Tally.setStrand (releaseTally hr done ?_ ?_) _
      · intro v e
        simp only [e]
      · intro no
        split
        · rename_i e
          exact absurd e (no _)
        · rfl
  | endOfLife i r =>
    cases done : endOfLife a st.id i r with
    | error _ => simp [pendingStep, done] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, done] at ok
      cases ok
      exact (h.life done).setStrand _
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      exact ((h.emit (plainExit _ _)).drops [act]).setStrand _

/-- A guard's test, which reads no one-word cell, makes no shared effect. -/
theorem testShared {hs : List ObjId} {t : Test} {st : Store} {acc reads : List Access} {b : Bool}
    (ok : evalTest hs t st acc = .ok (b, reads)) (h : ∀ x ∈ acc, x.shared = false) :
    ∀ x ∈ reads, x.shared = false := by
  induction t generalizing acc with
  | read p k ih =>
    have plain : ({ kind := .read, place := p } : Access).shared = false := by
      unfold Access.shared
      split
      · rename_i w hw
        have hw : p.root = .word w := hw
        simp [evalTest, hw] at ok
      · rfl
    simp only [evalTest] at ok
    split at ok
    · cases ok
    · refine ih _ ok ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · rw [List.mem_singleton.mp hx]
        exact plain
    · cases ok
  | result b' =>
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ok.2 ▸ h
  | outside why => simp [evalTest] at ok

theorem atomics (hr : a.record = true) {st : Strand P} {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : P} (ok : atomicStep a st o header seen next = .next n es) :
    Tally st.id a n es := by
  have h : Tally st.id a a [] := .refl a
  simp only [atomicStep] at ok
  split at ok
  · rename_i p _
    split at ok <;> try contradiction
    rename_i root _ _
    cases ok
    refine (emitTally (by exact hr) _ ?_ (by simp) fun _ => rfl).setStrand _
    have word : ({ kind := .read, place := p } : Access).shared = true := by
      unfold Access.shared
      rw [show ({ kind := .read, place := p } : Access).place.root = _ from root]
      rfl
    have one : effectsOf (.access { kind := .read, place := p }) = [.shared] := by
      show (if ({ kind := .read, place := p } : Access).shared = true then [Effect.shared] else []) = [.shared]
      rw [word]
      rfl
    rw [List.flatMap_cons, one]
    rfl
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i test
        cases ok
        have plain := testShared test (fun _ h => by cases h)
        refine (emitTally (by exact hr) _ ?_ (by simp) fun _ => rfl).setStrand _
        unfold Atomic.effects
        rw [List.cons_append, List.flatMap_cons, none_of]
        · rfl
        · intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
            rfl
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
            exact plainAccess (plain x hx)
      · split at ok
        · cases ok
          exact h.setStrand _
        · cases ok

/-- The effects a strand's step takes are those its events name. -/
theorem strandTally {C : Type} [Code C P] {c : C} {env : Env} {s : StrandId} (hr : a.record = true)
    (ok : stepStrand c env a s = .next n es) : Tally s a n es := by
  obtain ⟨going, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape ok
  have hid : x.id = s := by
    have hf : a.strands.find? (·.id == s) = some x := hs
    simpa using List.find?_some hf
  subst hid
  have h : Tally x.id a a [] := .refl a
  simp only [stepStrand, going, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases hp : x.pending with
  | cons p rest =>
    simp only [hp] at ok
    have t := owed hr ok
    exact t
  | nil =>
    cases mode : x.mode <;> simp only [hp, mode] at ok
    case run =>
      unfold rowStep at ok
      split at ok
      · cases ok
      · rename_i f callers frames
        split at ok
        · cases ok
        · rename_i store evs ctl hrow
          have row := rowTally hr store x.id evs (rowStamp c a store x f callers ctl)
          obtain ⟨more, rfl, t⟩ := controls (row.record.trans hr) ok
          exact row.trans ((Machine.noteClaims_strands _ _).trans (Machine.emit_strands _ _ _)) t
    case joining ids cells next =>
      split at ok
      · cases ok
      · split at ok
        · rename_i hr'
          split at ok
          · rename_i hj
            cases ok
            refine ((((((h.emit ?_).reduceAll hr').results hj).emit ?_).drops _).setStrand _)
            · intro k hk
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
              exact rfl
            · intro k hk
              obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
              exact plainExit _ act k hk
          · cases ok
        · cases ok
    case host k dest writes next produced =>
      split at ok
      · cases ok
      · split at ok
        · rename_i hw
          cases ok
          exact (Tally.write (emitTally (es := [.host]) (by exact hr) _ (by exact rfl) (by simp) fun _ => rfl)
            hw).setStrand _
        · cases ok
    case atomic =>
      have t := atomics hr ok
      exact t

theorem stepEvents_append {new : List Event} (tr : n.trace.toList = m.trace.toList ++ new) :
    stepEvents m n = new := by
  show n.trace.toList.drop m.trace.size = new
  rw [tr, ← Array.length_toList, List.drop_left]

/-- After the commit each count has advanced by its events. -/
theorem Tally.committed (h : Tally y m n es) :
    (commit n es).shared = m.shared + (stepEvents m (commit n es)).countP Event.shared ∧
      (commit n es).hostDone = m.hostDone + (stepEvents m (commit n es)).countP Event.host ∧
      (commit n es).ends = m.ends + (stepEvents m (commit n es)).countP Event.ending := by
  obtain ⟨new, tr, f, _⟩ := h.events
  have ev : stepEvents m (commit n es) = new := stepEvents_append tr
  have own : Effect.inner ∉ new.flatMap fun e => effectsOf e.kind := by
    rw [f]
    exact h.own
  have ending : new.countP Event.ending = new.countP (ordered .ending) :=
    List.countP_congr fun e he => by
      rw [ordered_ending (e := e) fun x => own (List.mem_flatMap.mpr ⟨e, he, x⟩)]
  have shared : new.countP Event.shared = es.count .shared :=
    (events_count own (x := .shared) (by simp)).trans (by rw [f])
  have host : new.countP Event.host = es.count .host :=
    (events_count own (x := .host) (by simp)).trans (by rw [f])
  have ends : new.countP Event.ending = es.count .ending :=
    (ending.trans (events_count own (x := .ending) (by simp))).trans (by rw [f])
  rw [ev, shared, host, ends]
  exact ⟨congrArg (· + _) h.shared, congrArg (· + _) h.host, congrArg (· + _) h.ends⟩

/-- A step's host events are as many as the places of the order of host
effects it takes. -/
theorem hostCount (t : Tally y m n es) :
    ((stepEvents m (commit n es)).filter Event.host).length = es.count .host := by
  have counted : n.hostDone + es.count .host =
      m.hostDone + (stepEvents m (commit n es)).countP Event.host := t.committed.2.1
  have host := t.host
  rw [← List.countP_eq_length_filter]
  omega

/-- Marking events as the host's changes none of their kinds. -/
theorem markTally (h : Tally y m n es) : Tally y m (n.markHost m.trace.size) es := by
  obtain ⟨new, tr, f, o⟩ := h.events
  refine ⟨h.shared, h.host, h.ends, h.record, h.objects, h.own, _, Machine.markHost_append tr, ?_, ?_⟩
  · rw [List.flatMap_map]
    exact f
  · intro e he ne
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact o e' he' ne

theorem produceTally {env : Env} {s : StrandId} (hr : a.record = true) (ok : produceStep env a s = some n) :
    ∃ b, n = commit b [.host] ∧ Tally s a b [.host] := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    exact ⟨_, rfl, (markTally
      (Tally.writes (emitTally (es := [.host]) (by exact hr) s (by exact rfl) (by simp) fun _ => rfl)
        hpairs)).setStrand _⟩

/-- The host's termination makes one event, a host effect and an end. -/
theorem terminated {env : Env} (hr : a.record = true) (ok : terminateStep env a = some n) :
    ∃ status, n.trace.toList = a.trace.toList ++
        [{ strand := [], kind := .hostTermination status, origin := [], byHost := true }] ∧
      n.shared = a.shared ∧ n.hostDone = a.hostDone + 1 ∧ n.ends = a.ends + 1 ∧ n.record = a.record ∧
      n.objects = a.objects ∧ n.ended = some [status] := by
  unfold terminateStep at ok
  split at ok <;> try contradiction
  rename_i status _
  split at ok <;> try contradiction
  cases ok
  refine ⟨status, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [commit, hr]

end StepCounts

open StepCounts FrameStep in
/-- A step advances the machine's counts of shared effects, of host effects
and of ends by the events of each kind it makes. -/
theorem stepCountsFromEvents : StepCountsFromEvents := by
  intro C P _ c env m m' s reach step
  have hr := (inv_reaches reach (inv_start c)).record
  cases s with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, eff, raw⟩ := stepBy_next step
    simp only [stepBy, raw] at step
    split at step
    · cases step
      exact (strandTally hr raw).committed
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨b, rfl, t⟩ := produceTally hr step
      exact t.committed
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨_, tr, shared, host, ends, _⟩ := terminated hr step
      rw [stepEvents_append tr]
      exact ⟨shared, host, ends⟩
    · cases step

end Kernel
