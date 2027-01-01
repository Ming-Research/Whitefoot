module

public import Whitefoot.Reachability
public import Whitefoot.CleanupTransfers
public import Whitefoot.ConcurrencyProof.ReplayOwed
public import Whitefoot.Walk

/-!
# The parts of the moved cleanup, and how they compose

`CleanupTransfers` compares steps of a machine with steps of its drained form.
Between the two stand the machines some of whose owed cleanups are done
(`Machine.CleanedReaches`), which need not be machines an execution reaches.
`Machine.Cleanable` says what of such a machine the cleanups rely on. The
statements here are of cleanups among themselves (`CleanupsSettle`), of
cleanups and a step beside them (`StepBesideCleanup`), and of a step where an
object has another count of handles (`StepsIgnoreHandleCounts`), which the
proofs of the exchange of drained steps use. `cleanupTransfers_of` gives
`CleanupTransfers` from the first two and the three statements of drained steps.

An object's end of life and the release of its root are done as one here
(`Machine.cleanObject`): `Machine.splitCleanup` reads them as a cleanup where
they are neighbours among the strand's events, as the strand's own steps make
them. Were the strand's own next step taken between the two, they would not
be.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-! ## Machines some of whose cleanups are done -/

/-- `Machine.cleanFirst` of the strand named `s`. -/
def Machine.cleanAt (n : Machine P) (s : StrandId) : Option (Machine P) := (n.strand? s).bind n.cleanFirst

/-- The machine after the first owed cleanup of a frozen or one-word object
in the queue of strand `s` is done whole: the object's end of life and the
release of its root, or the release alone where the end of life is behind
it. -/
def Machine.cleanObject (n : Machine P) (s : StrandId) : Option (Machine P) :=
  (n.strand? s).bind fun st =>
    match st.pending.find? n.cleanupEntry with
    | some (.endOfLife _ _) => (n.cleanAt s).bind (·.cleanAt s)
    | _ => n.cleanAt s

/-- Cleanups of frozen and one-word objects, each whole, of any strands in any
order, bring the first machine to the second. -/
inductive Machine.CleanedReaches : Machine P → Machine P → Prop where
  | refl (n : Machine P) : Machine.CleanedReaches n n
  | step (n n₁ n₂ : Machine P) (s : StrandId) :
      n.cleanObject s = some n₁ → Machine.CleanedReaches n₁ n₂ → Machine.CleanedReaches n n₂

theorem Machine.CleanedReaches.tail {n k k₁ : Machine P} (h : n.CleanedReaches k) {s : StrandId}
    (clean : k.cleanObject s = some k₁) : n.CleanedReaches k₁ := by
  induction h with
  | refl n => exact .step n k₁ k₁ s clean (.refl k₁)
  | step n n₁ n₂ t first _ ih => exact .step n n₁ k₁ t first (ih clean)

/-- Whether an owed step is part of the cleanup of object `o`: its end of
life, or the release of its root after it. -/
def Machine.cleans (n : Machine P) (o : ObjId) : Pending → Bool
  | .endOfLife o' _ => o' == o
  | .release p _ => n.cleanupObject? p == some o
  | .drop _ => false

/-- Every live object counts at least the handles of it the store holds. A
machine an execution reaches counts all it holds (`HandlesCountedIn`); the
cleanups of frozen and one-word objects need no more than this. -/
def StoredHandlesCounted (n : Machine P) : Prop :=
  ∀ (o : ObjId) (ob : Obj), n.obj? o = some ob → ob.live = true → (storeHandles n.store).count o ≤ ob.handles

theorem HandlesCountedIn.stored {n : Machine P} (h : HandlesCountedIn n) : StoredHandlesCounted n := by
  intro o ob found live
  rw [h o ob found live]
  unfold handlesHeld storeHandles
  omega

/-- What the cleanups of frozen and one-word objects rely on, of a machine
that need not be reached. Each clause reads only what two equivalent machines
agree on (`Machine.AlikeButCleanup`), so that a step of the one leads to such
a machine where the step of the other does (`EquivalentSteps.lean`). -/
structure Machine.Cleanable (n : Machine P) : Prop where
  distinct : n.Distinct
  counted : StoredHandlesCounted n
  noShared : FrozenHoldsNoShared n
  owned : CleanupOwned n
  /-- The cleanup of an object is owed once. -/
  once : ∀ o, n.unshared o = true → (n.strands.flatMap (·.pending)).countP (n.cleans o) ≤ 1
  /-- A release of a frozen or one-word object's root is owed only after the
  object's end of life, as the first cleanup of its queue, and the end of life
  is its strand's last event. -/
  follows : ∀ st ∈ n.strands, ∀ (before after : List Pending) (p : Place) (walk : Owned → List ObjId)
      (o : ObjId),
    st.pending = before ++ .release p walk :: after → p.root = .frozen o ∨ p.root = .word o →
    n.cleanupObject? p = some o ∧ (∀ x ∈ before, n.cleanupEntry x = false) ∧
      (strandEvents n.trace st.id).getLast?.map (·.kind) = some (.endOfLife o false)
  done : ∀ st ∈ n.strands, st.completed = true → st.pending = []
  /-- `follows` reads what the cleanups record. -/
  recorded : n.record = true
  /-- No strand's events name the end of life of an object that lives.
  Otherwise the end of that life would make a cleanup of events before it
  (`Machine.splitCleanup`), of which `Machine.AlikeButCleanup` compares less
  than of a strand's own. -/
  lives : ∀ (s : StrandId), ∀ e ∈ strandEvents n.trace s, ∀ (o : ObjId) (toClose : Bool),
    e.kind = .endOfLife o toClose → ∃ ob, n.obj? o = some ob ∧ ob.live = false

/-! ## The statements of the parts -/

/-- The cleanups of machines with program points in `P` among themselves. -/
structure MachinesSettle (P : Type) : Prop where
  /-- One step of a cleanup, wherever it stands in its queue, leaves the
  drained form as it was. -/
  step : ∀ (n n₁ : Machine P) (s : StrandId), n.Cleanable → n.cleanAt s = some n₁ →
    n₁.Cleanable ∧ Machine.AlikeButCleanup n.drain n₁.drain
  /-- Equivalent machines have equivalent drained forms. -/
  respects : ∀ n n' : Machine P, n.Cleanable → n'.Cleanable → Machine.AlikeButCleanup n n' →
    Machine.AlikeButCleanup n.drain n'.drain
  /-- The drain does cleanups each whole, and leaves none owed. -/
  drains : ∀ n : Machine P, n.Cleanable → n.CleanedReaches n.drain ∧
    ∀ st ∈ n.drain.strands, ∀ x ∈ st.pending, n.drain.cleanupEntry x = false
  /-- A cleanup takes no strand's next step from it, but one that is a cleanup
  itself, and makes none of another kind a cleanup. -/
  heads : ∀ (n n₁ : Machine P) (t : StrandId), n.Cleanable → n.cleanObject t = some n₁ →
    ∀ s, n.cleansNext s = false →
      n₁.cleansNext s = false ∧
        (n₁.strand? s).map (·.pending.head?) = (n.strand? s).map (·.pending.head?)

/-- *Cleanups among themselves.* A machine an execution reaches is one the
cleanups can be done of, in any order to equivalent machines
(`MachinesSettle`); and the strands `who` names come to the end of the
cleanups they owe next. -/
def CleanupsSettle : Prop :=
  (∀ P : Type, MachinesSettle P) ∧
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m : Machine P),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m → m.ended = none →
    m.Cleanable ∧
    ∀ who : StrandId → Prop, ∃ m₁, CleanupReaches c env who m m₁ ∧ ∀ s, who s → m₁.cleansNext s = false

/-- *Cleanups and a step beside them.* Where a strand's next step is no
cleanup and not the host's termination, it is taken before the cleanups of any
objects exactly when it is taken after them, with labels alike, and the
machines after both have equivalent drained forms. The two need not be
equivalent themselves: where a cleanup and the step end the two handles of an
inner object, the order decides which strand owes the inner object's cleanup. -/
def StepBesideCleanup : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (m n : Machine P) (s : StepSource),
    CleanupPremises c env → Reaches c env.unordered (Machine.start c) m → m.ended = none →
    m.CleanedReaches n → m.sourceCleans s = false → s ≠ .terminate →
    (∀ m', stepAt c env.unordered m s = some m' →
      ∃ n', stepAt c env.unordered n s = some n' ∧
        (drainedLabelOf n n' s).Alike (drainedLabelOf m m' s) ∧ Machine.AlikeButCleanup m'.drain n'.drain) ∧
    ∀ n', stepAt c env.unordered n s = some n' → ∃ m', stepAt c env.unordered m s = some m'

/-- An object with `up` more and `down` fewer handles counted. -/
def Obj.recount (ob : Obj) (up down : Nat) : Obj := { ob with handles := ob.handles + up - down }

/-- `n` with `up o` more and `down o` fewer handles counted of each object
`o`. With `down` the counts themselves, `up` gives any others. -/
def Machine.recount (n : Machine P) (up down : ObjId → Nat) : Machine P :=
  { n with objects := n.objects.map fun x => (x.1, x.2.recount (up x.1) (down x.1)) }

/-- Whether an owed step is no end of life of an object whose count
changed. -/
def keepsOwed (up down : ObjId → Nat) : Pending → Bool
  | .endOfLife o _ => up o == down o
  | _ => true

/-- How many ends of life a step that ends `ends` handles of an object owes,
where it had `count`. -/
def lifeOwed (ends count : Nat) : Nat := if ends ≠ 0 ∧ ends = count then 1 else 0

/-- What a step that ends `ends o` handles of each object `o` queues, `ps`
from a machine that counts `count o` and `qs` from the one recounted: the
same but for the ends of life of the objects whose count changed, each owed
exactly where the step ends the last handle counted. -/
structure OwedApart (up down count ends : ObjId → Nat) (ps qs : List Pending) : Prop where
  others : ps.filter (keepsOwed up down) = qs.filter (keepsOwed up down)
  owed : ∀ o, up o ≠ down o → Reachability.due ps o = lifeOwed (ends o) (count o) ∧
    Reachability.due qs o = lifeOwed (ends o) (count o + up o - down o)

/-- `k'` is the machine after the step of strand `s` from a recounted machine
that brings the machine itself, where it counts `count`, to `k`: the same but
for the counts, and for what a step that ends handles puts at the head of the
strand's queue. -/
inductive Recounted (up down count ends : ObjId → Nat) (s : StrandId) (k k' : Machine P) : Prop
  | same (eq : k' = k.recount up down) (none : ∀ o, ends o = 0)
  | queued (m : Machine P) (st : Strand P) (ps qs rest : List Pending) (id : st.id = s)
      (left : k = m.setStrand { st with pending := ps ++ rest })
      (right : k' = (m.recount up down).setStrand { st with pending := qs ++ rest })
      (apart : OwedApart up down count ends ps qs)

/-- The handles of object `o` the step from `n` to `k` ended. -/
def stepEnds (n k : Machine P) (o : ObjId) : Nat := (stepEvents n k).countP (·.kind == .handleEnd o)

/-- *A step where objects have other handle counts.* The count of an object
that has a handle may be any other that is not zero and covers the ends the
step makes, more or fewer, of a shared object too: the step is the same but
for the counts and for the end of the object's life, which its strand owes
exactly where the new count comes to zero. So whether an end of an object's
handle is the last decides who owes the end of its life and nothing else in
the step. -/
def StepsIgnoreHandleCounts : Prop :=
  ∀ (C P : Type) [Code C P] (c : C) (env : Env) (n k : Machine P) (s : StepSource) (up down : ObjId → Nat),
    n.record = true → (∀ x ∈ n.objects, x.1.2 < (n.counts x.1.1).creations) →
    stepAt c env n s = some k →
    (∀ o, up o ≠ down o → 0 < n.outstanding o ∧ down o < n.outstanding o + up o ∧
      down o + stepEnds n k o ≤ n.outstanding o + up o) →
    ∃ k', stepAt c env (n.recount up down) s = some k' ∧
      Recounted up down n.outstanding (stepEnds n k) s.concerns k k'

/-! ## The handles a machine counts -/

theorem outstanding_some {m : Machine P} {o : ObjId} {ob : Obj} (h : m.obj? o = some ob) :
    m.outstanding o = ob.handles := by simp [Machine.outstanding, h]

theorem outstanding_same {m n : Machine P} (h : n.objects = m.objects) (o : ObjId) :
    n.outstanding o = m.outstanding o := by simp only [Machine.outstanding, Machine.obj?, h]

theorem outstanding_claims (m : Machine P) (xs : List Access) (o : ObjId) :
    (m.noteClaims xs).outstanding o = m.outstanding o :=
  congrArg (·.getD 0) (HeldLive.handles_noteClaims xs m o)

/-- The end of a handle counts one off its object. -/
theorem outstanding_endHandle {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endHandle m s o r = .ok (n, ps)) (i : ObjId) :
    n.outstanding i + [o].count i = m.outstanding i := by
  unfold endHandle at h
  split at h
  · cases h
  · rename_i ob hob
    split at h
    · cases h
    · rename_i z
      have z : ob.handles ≠ 0 := by simpa using z
      have after : ((m.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s
          [.handleEnd o]).outstanding i + [o].count i = m.outstanding i := by
        rw [HandleCount.outstanding_emit]
        unfold Machine.outstanding
        rw [ReplayOwed.obj_set]
        by_cases e : i = o
        · subst e
          rw [hob]
          simp
          omega
        · have c : [o].count i = 0 := List.count_eq_zero.mpr (by simpa using e)
          rw [c]
          cases m.obj? i <;> simp [e]
      dsimp only at h
      split at h <;> (cases h; exact after)

/-! ## What a cleanup step keeps -/

/-- What a release or an end of life keeps, before its strand's queue is
set. -/
structure Settled (m n : Machine P) : Prop where
  strands : n.strands = m.strands
  ended : n.ended = m.ended
  store : Reachability.Clean m.store → Reachability.Clean n.store
  objects : n.objects.map (·.1) = m.objects.map (·.1)
  past : history n.trace = history m.trace

namespace Settled

theorem trans {m n k : Machine P} (h : Settled m n) (g : Settled n k) : Settled m k :=
  ⟨g.strands.trans h.strands, g.ended.trans h.ended, g.store ∘ h.store, g.objects.trans h.objects,
    g.past.trans h.past⟩

theorem setObj (m : Machine P) (o : ObjId) (ob : Obj) : Settled m (m.setObj o ob) := by
  refine ⟨rfl, rfl, id, ?_, rfl⟩
  show (m.objects.map fun (i, x) => if i == o then (i, ob) else (i, x)).map (·.1) = _
  rw [List.map_map]
  refine List.map_congr_left fun ⟨i, x⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split <;> rfl

theorem withStore (m : Machine P) {t : Store} (h : Reachability.Clean m.store → Reachability.Clean t) :
    Settled m { m with store := t } := ⟨rfl, rfl, h, rfl, rfl⟩

theorem emit (m : Machine P) (s : StrandId) {ks : List EvKind}
    (own : ∀ k ∈ ks, ∀ o, ({ strand := s, kind := k, origin := o } : Event).host = false) :
    Settled m (m.emit s ks) := by
  refine ⟨Machine.emit_strands _ _ _, ?_, ?_, ?_, ?_⟩
  · unfold Machine.emit
    split <;> rfl
  · rw [Machine.emit_store]
    exact id
  · unfold Machine.emit
    split <;> rfl
  · unfold Machine.emit
    split
    · have none : (ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)).filter
          Event.host = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        simp [own k hk]
      show (m.trace ++ (ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray
        ).toList.filter Event.host = m.trace.toList.filter Event.host
      rw [FrameStep.trace_toList_append, List.filter_append, none, List.append_nil]
    · rfl

theorem endHandle {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : Kernel.endHandle m s o r = .ok (n, ps)) : Settled m n := by
  simp only [Kernel.endHandle] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact (Settled.setObj _ _ _).trans (Settled.emit _ _ (by simp [Event.host])))

theorem endHandles {s : StrandId} : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Kernel.endHandles m s os = .ok (n, ps) → Settled m n
  | [], m, n, ps, ok => by
    simp only [Kernel.endHandles, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, _⟩ := ok
    exact ⟨rfl, rfl, id, rfl, rfl⟩
  | o :: os, m, n, ps, ok => by
    cases first : Kernel.endHandle m s o none with
    | error e => simp [Kernel.endHandles, first] at ok
    | ok a =>
      obtain ⟨m₁, p⟩ := a
      cases rest : Kernel.endHandles m₁ s os with
      | error e => simp [Kernel.endHandles, first, rest] at ok
      | ok b =>
        obtain ⟨m₂, q⟩ := b
        simp only [Kernel.endHandles, first, rest, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, _⟩ := ok
        exact (Settled.endHandle first).trans (Settled.endHandles rest)

theorem release {m n : Machine P} {s : StrandId} {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m s p = .ok (n, ps)) : Settled m n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i put
    have first := (Settled.withStore m fun h => h.put put).trans
      (Settled.emit _ s (ks := [.access { kind := .consume, place := p }]) (by simp [Event.host]))
    repeat' split at ok
    all_goals first
      | (cases ok; exact first)
      | exact first.trans (Settled.endHandles ok)
      | exact (first.trans (Settled.emit _ _ (by simp [Event.host]))).trans (Settled.endHandles ok)
  · cases ok

theorem endOfLife {m n : Machine P} {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : Kernel.endOfLife m s o r = .ok (n, ps)) : Settled m n := by
  simp only [Kernel.endOfLife] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact (Settled.setObj _ _ _).trans (Settled.emit _ _ (by simp [Event.host])))
    | (rename_i put
       cases ok
       exact ((Settled.setObj _ _ _).trans (Settled.emit _ _ (by simp [Event.host]))).trans
        ((Settled.withStore _ fun h => (h.set _ _).put put).trans (Settled.emit _ _ (by simp [Event.host]))))

theorem distinct {m n : Machine P} (h : Settled m n) (d : m.Distinct) : n.Distinct :=
  ⟨(h.store ⟨d.roots, d.acts⟩).1, (h.store ⟨d.roots, d.acts⟩).2, by rw [h.objects]; exact d.objects,
    by rw [h.strands]; exact d.strands⟩

end Settled

theorem Machine.Distinct.setStrand {m : Machine P} (d : m.Distinct) (st : Strand P) :
    (m.setStrand st).Distinct :=
  ⟨d.roots, d.acts, d.objects, by rw [OwnStep.setStrand_ids]; exact d.strands⟩

/-- A release or an end of life a strand owes changes the machine in a way
that does not depend on the strand's record, puts what it brings at the head
of the queue and makes no ordered effect. -/
theorem owedStep {m n : Machine P} {u : Strand P} {x : Pending} {e : List Effect}
    (noDrop : ∀ a, x ≠ .drop a) (h : pendingStep m u x = .next n e) :
    ∃ (m₁ : Machine P) (pend : List Pending), Settled m m₁ ∧
      (∀ v : Strand P, v.id = u.id →
        pendingStep m v x = .next (m₁.setStrand { v with pending := pend ++ v.pending }) e) ∧
      n = m₁.setStrand { u with pending := pend ++ u.pending } ∧ ∀ f ∈ e, ∃ o, f = .handleEnd o := by
  cases x with
  | drop a => exact absurd rfl (noDrop a)
  | endOfLife o r =>
    cases life : endOfLife m u.id o r with
    | error _ => simp [pendingStep, life] at h
    | ok z =>
      obtain ⟨m₁, pend⟩ := z
      simp only [pendingStep, life, StrandStep.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨m₁, pend, Settled.endOfLife life, fun v same => ?_, rfl, fun f hf => by cases hf⟩
      simp only [pendingStep, same, life]
  | release p walk =>
    cases freed : release walk m u.id p with
    | error _ => simp [pendingStep, freed] at h
    | ok z =>
      obtain ⟨m₁, pend⟩ := z
      simp only [pendingStep, freed, StrandStep.next.injEq] at h
      obtain ⟨rfl, ends⟩ := h
      refine ⟨m₁, pend, Settled.release freed, fun v same => ?_, rfl, ?_⟩
      · rw [← ends]
        simp only [pendingStep, same, freed]
      · rw [← ends]
        intro f hf
        split at hf
        · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hf
          exact ⟨o, rfl⟩
        · cases hf

theorem pendingStep_distinct {m n : Machine P} {u : Strand P} {x : Pending} {e : List Effect}
    (h : pendingStep m u x = .next n e) (d : m.Distinct) : n.Distinct ∧ n.ended = m.ended := by
  have owed : (∀ a, x ≠ .drop a) → n.Distinct ∧ n.ended = m.ended := by
    intro noDrop
    obtain ⟨m₁, pend, kept, _, rfl, _⟩ := owedStep noDrop h
    exact ⟨(kept.distinct d).setStrand _, kept.ended⟩
  cases x with
  | endOfLife o r => exact owed (by simp)
  | release p walk => exact owed (by simp)
  | drop a =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · injection h with h _
      subst h
      have emitted : ∀ ks, (m.emit u.id ks).objects = m.objects ∧ (m.emit u.id ks).ended = m.ended := by
        intro ks
        unfold Machine.emit
        split <;> exact ⟨rfl, rfl⟩
      have clean : Reachability.Clean ((m.emit u.id (activationEnd m a)).store.dropActivation a) := by
        rw [Machine.emit_store]
        exact Reachability.Clean.drop ⟨d.roots, d.acts⟩ a
      refine ⟨Machine.Distinct.setStrand (m := (m.emit u.id (activationEnd m a)).dropActivation a)
        ⟨clean.1, clean.2, ?_, ?_⟩ _, (emitted _).2⟩
      · show ((m.emit u.id (activationEnd m a)).objects.map (·.1)).Nodup
        rw [(emitted _).1]
        exact d.objects
      · show ((m.emit u.id (activationEnd m a)).strands.map (·.id)).Nodup
        rw [Machine.emit_strands]
        exact d.strands

/-! ## Machines that list no name twice -/

/-- A machine an execution reaches lists no name twice. -/
theorem distinct_of_reaches [Code C P] {c : C} {env : Env} {m : Machine P}
    (path : Reaches c env (Machine.start c) m) : m.Distinct :=
  have wf := reachableWellFormed C P c env m path
  ⟨wf.2.1, activationIds_nodup path, creationFresh C P c env m path, wf.1⟩

theorem cleanFirst_distinct {m n : Machine P} {st : Strand P} (h : m.cleanFirst st = some n) (d : m.Distinct) :
    n.Distinct ∧ n.ended = m.ended := by
  unfold Machine.cleanFirst at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i step
      obtain ⟨st', _, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨d', e⟩ := pendingStep_distinct step d
      exact ⟨d'.setStrand _, e⟩
    · cases h

/-- The drained form lists no name twice either, and has ended where the
machine has. -/
theorem drain_distinct {m : Machine P} (d : m.Distinct) : m.drain.Distinct ∧ m.drain.ended = m.ended := by
  unfold Machine.drain
  generalize 2 * m.objects.length = fuel
  induction fuel generalizing m with
  | zero => exact ⟨d, rfl⟩
  | succ fuel ih =>
    unfold Machine.drainFor
    split
    · rename_i m₁ one
      obtain ⟨st, _, first⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨d₁, e₁⟩ := cleanFirst_distinct first d
      exact ⟨(ih d₁).1, (ih d₁).2.trans e₁⟩
    · exact ⟨d, rfl⟩

/-- A machine that owes nothing is its own drained form. -/
theorem drain_of_owesNothing {m : Machine P} (h : m.OwesNothing) : m.drain = m := by
  have none : m.cleanOne = none := by
    unfold Machine.cleanOne
    rw [List.find?_eq_none.mpr fun st mem => by simp [h st mem]]
    rfl
  unfold Machine.drain
  cases 2 * m.objects.length with
  | zero => rfl
  | succ fuel => simp only [Machine.drainFor, none]

/-! ## Equivalence and labels -/

theorem Machine.AlikeButCleanup.symm {m n : Machine P} (h : Machine.AlikeButCleanup m n) :
    Machine.AlikeButCleanup n m :=
  ⟨fun r => (h.store r).symm, fun a => (h.acts a).symm, fun r => (h.bindingEnds r).symm,
    fun o => (h.objects o).symm, fun o => (h.walks o).symm, fun s => (h.strands s).symm,
    fun o => (h.counts o).symm, fun x => (h.members x).symm, h.record.symm, h.ended.symm, h.shared.symm,
    h.hostDone.symm, h.ends.symm, fun s => (h.events s).symm, fun k => (h.cleanups k).symm⟩

theorem DrainedLabel.Alike.refl (x : DrainedLabel) : x.Alike x :=
  ⟨⟨rfl, EventsAlike.refl _, rfl, fun _ => Iff.rfl⟩, rfl⟩

theorem DrainedLabel.Alike.symm {x y : DrainedLabel} (h : x.Alike y) : y.Alike x := ⟨h.1.symm, h.2.symm⟩

theorem DrainedLabel.Alike.trans {x y z : DrainedLabel} (h : x.Alike y) (g : y.Alike z) : x.Alike z :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem splitCleanup_congr {m n : Machine P} (h : ∀ o, m.obj? o = n.obj? o) :
    ∀ (es : List Event) (owed : Option (ObjId × Bool)), m.splitCleanup owed es = n.splitCleanup owed es
  | [], _ => by simp only [Machine.splitCleanup]
  | e :: es, owed => by
    have kinds : m.unshared = n.unshared := funext fun o => by simp only [Machine.unshared, h]
    have roots : m.cleanupObject? = n.cleanupObject? := funext fun p => by
      simp only [Machine.cleanupObject?, h]
    simp only [Machine.splitCleanup, kinds, roots, splitCleanup_congr h es]

theorem look_setStrand (m : Machine P) (v : Strand P) (s : StrandId) :
    (m.setStrand v).strand? s = (m.strand? s).map fun a => if s = v.id then v else a := by
  by_cases same : s = v.id
  · cases look : m.strand? s with
    | some y => rw [FrameStep.strand?_setStrand_self m same.symm look]; simp [same]
    | none =>
      have absent := List.find?_eq_none.mp look
      refine List.find?_eq_none.mpr fun x mem => ?_
      have named : x.id ∈ m.strands.map (·.id) := by
        rw [← OwnStep.setStrand_ids m v]
        exact List.mem_map_of_mem mem
      obtain ⟨y, hy, e⟩ := List.mem_map.mp named
      rw [← e]
      exact absent y hy
  · rw [FrameStep.strand?_setStrand_other m same]
    cases m.strand? s <;> simp [same]

theorem setStrand_twice (m : Machine P) {v w : Strand P} (h : v.id = w.id) :
    (m.setStrand v).setStrand w = m.setStrand w := by
  have strands : ((m.setStrand v).setStrand w).strands = (m.setStrand w).strands := by
    show (m.strands.map fun x => if x.id == v.id then v else x).map (fun x => if x.id == w.id then w else x) =
      m.strands.map fun x => if x.id == w.id then w else x
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    by_cases e : a.id = v.id
    · simp [e, h]
    · have e' : a.id ≠ w.id := h ▸ e
      simp [e, e']
  show ({ m with strands := ((m.setStrand v).setStrand w).strands } : Machine P) = m.setStrand w
  rw [strands]
  rfl

/-- Two records of a strand that differ in the count of its steps and the
window changes it carries alone make equivalent machines. -/
theorem alike_setStrand (m : Machine P) {v w : Strand P} (h : v.untimed = w.untimed) :
    Machine.AlikeButCleanup (m.setStrand v) (m.setStrand w) := by
  have id : v.id = w.id := congrArg Strand.id (a₁ := v.untimed) (a₂ := w.untimed) h
  have split : ∀ es, (m.setStrand v).splitCleanup none es = (m.setStrand w).splitCleanup none es :=
    fun es => splitCleanup_congr (m := m.setStrand v) (n := m.setStrand w) (fun _ => rfl) es none
  refine ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun s => ?_, fun _ => rfl,
    fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, fun s => ?_, fun k => ?_⟩
  · rw [look_setStrand, look_setStrand, ← id]
    cases m.strand? s with
    | none => rfl
    | some a => by_cases hs : s = v.id <;> simp [hs, h]
  · show EventsAlike ((m.setStrand v).splitCleanup none (unrecorded (strandEvents m.trace s))).1
      ((m.setStrand w).splitCleanup none (unrecorded (strandEvents m.trace s))).1
    rw [split]
    exact EventsAlike.refl _
  · show List.count k (((m.trace.toList.map (·.strand)).eraseDups).flatMap fun s =>
        ((m.setStrand v).splitCleanup none (unrecorded (strandEvents m.trace s))).2) =
      List.count k (((m.trace.toList.map (·.strand)).eraseDups).flatMap fun s =>
        ((m.setStrand w).splitCleanup none (unrecorded (strandEvents m.trace s))).2)
    simp only [split]

/-! ## A cleanup step of an execution -/

theorem live_of_step [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StepSource}
    (step : stepAt c env m s = some m') : m.ended = none := by
  cases e : m.ended with
  | none => rfl
  | some v =>
    rw [endedTakesNoStep C P c env m s (by simp [e])] at step
    cases step

/-- A cleanup step a strand takes is the one `Machine.cleanAt` does, but that
it counts as a step of the strand. -/
theorem cleanupStep_cleanAt [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (cleans : m.cleansNext s = true) (step : stepAt c env.unordered m (.strand s) = some m') :
    m'.ended = m.ended ∧ m.QuietTo m' ∧ ∃ n, m.cleanAt s = some n ∧ Machine.AlikeButCleanup n m' := by
  have live := live_of_step step
  unfold Machine.cleansNext at cleans
  cases look : m.strand? s with
  | none => simp [look] at cleans
  | some st =>
    simp only [look, Bool.and_eq_true, Bool.not_eq_true'] at cleans
    obtain ⟨active, head⟩ := cleans
    cases owes : st.pending with
    | nil => simp [owes] at head
    | cons x rest =>
      have entry : m.cleanupEntry x = true := by simpa [owes] using head
      have noDrop : ∀ a, x ≠ .drop a := by
        rintro a rfl
        simp [Machine.cleanupEntry] at entry
      simp only [stepAt, stepBy] at step
      rw [stepStrand_pending live look active exhausted_unordered owes] at step
      split at step
      · rename_i n e run
        split at step
        · injection step with step
          obtain ⟨m₁, pend, kept, form, rfl, effects⟩ := owedStep noDrop run
          have uncounted : ∀ f : Effect, (∀ o, f ≠ .handleEnd o) → e.count f = 0 := fun f no =>
            List.count_eq_zero.mpr fun mem => (effects f mem).elim fun o same => no o same
          have same : commit (m₁.setStrand { st with
              steps := st.steps + 1, pending := pend ++ rest }) e =
              m₁.setStrand { st with steps := st.steps + 1, pending := pend ++ rest } := by
            unfold commit
            rw [uncounted .shared (by simp), uncounted .host (by simp), uncounted .ending (by simp)]
            rfl
          have after : m' = m₁.setStrand { st with steps := st.steps + 1, pending := pend ++ rest } :=
            step.symm.trans same
          have looked : ∀ t, m₁.strand? t = m.strand? t := fun t => by
            unfold Machine.strand?
            rw [kept.strands]
          have id : st.id = s := by simpa using List.find?_some look
          subst after
          refine ⟨kept.ended, ⟨kept.past, fun t => ?_⟩,
            m₁.setStrand { st with pending := pend ++ rest }, ?_, alike_setStrand _ rfl⟩
          · rw [look_setStrand, looked]
            by_cases ht : t = s
            · subst ht
              rw [look]
              simp only [Option.map_some]
              split <;> rfl
            · have ne : t ≠ st.id := fun h => ht (h.trans id)
              cases m.strand? t <;> simp [ne]
          · have none : (x :: rest).takeWhile (fun p => !m.cleanupEntry p) = [] := by
              rw [List.takeWhile_cons]
              simp [entry]
            have found : (m₁.setStrand { st with pending := pend ++ rest }).strand? st.id =
                some { st with pending := pend ++ rest } :=
              FrameStep.strand?_setStrand_self m₁ rfl (by rw [looked, id, look])
            unfold Machine.cleanAt
            rw [look]
            show m.cleanFirst st = _
            unfold Machine.cleanFirst
            simp only [owes, none, List.length_nil, List.drop_zero, form { st with pending := rest } rfl, found,
              Option.map_some, List.nil_append]
            exact congrArg some (setStrand_twice m₁ rfl)
        · cases step
      · cases step

/-! ## The composition -/

namespace CleanupParts

variable [Code C P] {c : C} {env : Env}

theorem quietTo_trans {m n k : Machine P} (h : m.QuietTo n) (g : n.QuietTo k) : m.QuietTo k :=
  ⟨g.1.trans h.1, fun s => (g.2 s).trans (h.2 s)⟩

theorem cleanObject_kept (settle : MachinesSettle P) {n n₁ : Machine P} {s : StrandId} (ok : n.Cleanable)
    (clean : n.cleanObject s = some n₁) : n₁.Cleanable := by
  unfold Machine.cleanObject at clean
  obtain ⟨st, _, clean⟩ := Option.bind_eq_some_iff.mp clean
  split at clean
  · obtain ⟨k, first, second⟩ := Option.bind_eq_some_iff.mp clean
    exact (settle.step k n₁ s (settle.step n k s ok first).1 second).1
  · exact (settle.step n n₁ s ok clean).1

theorem cleaned_kept (settle : MachinesSettle P) {n k : Machine P} (path : n.CleanedReaches k)
    (ok : n.Cleanable) : k.Cleanable := by
  induction path with
  | refl => exact ok
  | step n n₁ n₂ s clean _ ih => exact ih (cleanObject_kept settle ok clean)

/-- What a strand owes next stays where it is no cleanup. -/
theorem heads_along (settle : MachinesSettle P) {n k : Machine P} (path : n.CleanedReaches k) (ok : n.Cleanable)
    {s : StrandId} (own : n.cleansNext s = false) :
    k.cleansNext s = false ∧ (k.strand? s).map (·.pending.head?) = (n.strand? s).map (·.pending.head?) := by
  induction path with
  | refl => exact ⟨own, rfl⟩
  | step n n₁ n₂ t clean _ ih =>
    obtain ⟨own₁, head⟩ := settle.heads n n₁ t ok clean s own
    obtain ⟨own₂, head₂⟩ := ih (cleanObject_kept settle ok clean) own₁
    exact ⟨own₂, head₂.trans head⟩

/-- A cleanup step leaves the drained form as it was. -/
theorem cleanupStep_drain (settle : CleanupsSettle) (premises : CleanupPremises c env) {m m' : Machine P}
    (reached : Reaches c env.unordered (Machine.start c) m) {s : StrandId} (cleans : m.cleansNext s = true)
    (step : stepAt c env.unordered m (.strand s) = some m') : Machine.AlikeButCleanup m.drain m'.drain := by
  have live := live_of_step step
  obtain ⟨ended, _, n, clean, alike⟩ := cleanupStep_cleanAt cleans step
  have ok := (settle.2 C P c env m premises reached live).1
  have ok' := (settle.2 C P c env m' premises (reached.tail step) (ended.trans live)).1
  obtain ⟨okn, same⟩ := (settle.1 P).step m n s ok clean
  exact same.trans ((settle.1 P).respects n m' okn ok' alike)

theorem cleanupReaches_drain (settle : CleanupsSettle) (premises : CleanupPremises c env) {who : StrandId → Prop}
    {m m₁ : Machine P} (path : CleanupReaches c env who m m₁)
    (reached : Reaches c env.unordered (Machine.start c) m) (live : m.ended = none) :
    m₁.ended = none ∧ m.QuietTo m₁ ∧ Machine.AlikeButCleanup m.drain m₁.drain := by
  induction path with
  | refl m => exact ⟨live, ⟨rfl, fun _ => rfl⟩, .refl _⟩
  | step m m' m'' s _ cleans step _ ih =>
    obtain ⟨ended, quiet, _⟩ := cleanupStep_cleanAt cleans step
    obtain ⟨live', quiet', alike⟩ := ih (reached.tail step) (ended.trans live)
    exact ⟨live', quietTo_trans quiet quiet', (cleanupStep_drain settle premises reached cleans step).trans alike⟩

theorem projects (settle : CleanupsSettle) (beside : StepBesideCleanup) : CleanupProjects := by
  intro C P _ c env m m' s premises reached step
  have live := live_of_step step
  constructor
  · intro cleans
    cases s with
    | strand x => exact cleanupStep_drain settle premises reached cleans step
    | host x => cases cleans
    | terminate => cases cleans
  · intro own strand
    have ok := (settle.2 C P c env m premises reached live).1
    obtain ⟨k', step', label, alike⟩ := (beside C P c env m m.drain s premises reached live
      ((settle.1 P).drains m ok).1 own strand).1 m' step
    exact ⟨k'.drain, drainedStep_some.mpr ⟨strand, k', step', label, rfl⟩, alike⟩

theorem expands (settle : CleanupsSettle) (beside : StepBesideCleanup) (respect : DrainedStepsRespect) :
    CleanupExpands := by
  intro C P _ c env m d d' l premises reached distinct alike step
  have base := distinct_of_reaches reached
  have good : Drained c env d := ⟨distinct, m, reached, alike⟩
  obtain ⟨e, again, distinct', _⟩ := respect C P c env d d d' l premises good good (.refl d) step
  obtain rfl : d' = e := Option.some.inj (step.symm.trans again)
  have live : m.ended = none := by
    obtain ⟨_, _, taken, _⟩ := drainedStep_some.mp step
    exact ((drain_distinct base).2.symm.trans alike.ended).trans (live_of_step taken)
  obtain ⟨m₁, path, own⟩ := (settle.2 C P c env m premises reached live).2 (· = l.source.concerns)
  obtain ⟨live₁, quiet, same⟩ := cleanupReaches_drain settle premises path reached live
  have reached₁ := reaches_append reached path.reaches
  obtain ⟨e, step₁, _, alike₁⟩ := respect C P c env d m₁.drain d' l premises good
    ⟨(drain_distinct (distinct_of_reaches reached₁)).1, m₁, reached₁, .refl _⟩ (alike.symm.trans same) step
  obtain ⟨strand, u, taken, label, rfl⟩ := drainedStep_some.mp step₁
  have own₁ : m₁.sourceCleans l.source = false := by
    cases src : l.source with
    | strand x =>
      show m₁.cleansNext x = false
      exact own x (by rw [src]; rfl)
    | host x => rfl
    | terminate => rfl
  obtain ⟨there, back⟩ := beside C P c env m₁ m₁.drain l.source premises reached₁ live₁
    ((settle.1 P).drains m₁ (settle.2 C P c env m₁ premises reached₁ live₁).1).1 own₁ strand
  obtain ⟨m₂, final⟩ := back u taken
  obtain ⟨u', taken', label', alike'⟩ := there m₂ final
  obtain rfl : u = u' := Option.some.inj (taken.symm.trans taken')
  exact ⟨distinct', m₁, m₂, path, quiet, final, label'.symm.trans label, alike'.trans alike₁.symm⟩

theorem finishes (settle : CleanupsSettle) : CleanupFinishes := by
  intro C P _ c env m premises reached live nothing
  obtain ⟨m₁, path, own⟩ := (settle.2 C P c env m premises reached live).2 fun _ => True
  obtain ⟨live₁, quiet, same⟩ := cleanupReaches_drain settle premises path reached live
  have reached₁ := reaches_append reached path.reaches
  have ok := (settle.2 C P c env m₁ premises reached₁ live₁).1
  have owes : m₁.OwesNothing := by
    intro st mem
    have look := strand?_of_nodup ok.distinct.strands mem
    have head := (heads_along (settle.1 P) ((settle.1 P).drains m₁ ok).1 ok (own st.id trivial)).2
    have record := same.strands st.id
    rw [look] at head
    cases found : m₁.drain.strand? st.id with
    | none => rw [found] at head; cases head
    | some y =>
      rw [found] at head record
      cases there : m.drain.strand? st.id with
      | none => rw [there] at record; cases record
      | some z =>
        rw [there] at record
        have empty : z.pending = [] := nothing z (List.mem_of_find?_eq_some there)
        have queues : z.pending = y.pending :=
          congrArg Strand.pending (a₁ := z.untimed) (a₂ := y.untimed) (Option.some.inj record)
        have heads : y.pending.head? = st.pending.head? := Option.some.inj head
        rw [← queues, empty] at heads
        exact List.head?_eq_none_iff.mp heads.symm
  refine ⟨m₁, path, quiet, owes, ?_⟩
  rw [drain_of_owesNothing owes] at same
  exact same

end CleanupParts

/-- The moved cleanup from its parts. -/
theorem cleanupTransfers_of (settle : CleanupsSettle) (beside : StepBesideCleanup) (respect : DrainedStepsRespect)
    (exchange : DrainedStepsExchange) (pass : DrainedStepsPass) : CleanupTransfers :=
  ⟨CleanupParts.expands settle beside respect, CleanupParts.finishes settle, CleanupParts.projects settle beside,
    respect, exchange, pass⟩

end Kernel
