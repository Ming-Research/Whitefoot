import Whitefoot.OwnProofs.OwedRetire
import Whitefoot.OwnProofs.ReferenceNames
import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.ExitHoldWait
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowAgrees
import Whitefoot.OwnProofs.RowSelection
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.TailArguments
import Whitefoot.OwnProofs.WaitingCreate
import Whitefoot.OwnProofs.WriteSource

/-!
# A step keeps what the other strands read (#1514)

A strand's frames read bindings of their own strand's activations, named
constants and the states the strand holds (`StrandLocal.Readable`). A step of
another strand writes bindings of its own activations, states it holds and
the state of an object it creates, and begins and ends no activation of a
strand that has a frame. So each event the step adds is apart from what the
frames read (`Quiet`), and with `frameWrites` and `frameRecords` the store at
those roots and the strand's own record are as they were before the step.
The one fact the invariant states of the whole store, that each range
reference holds distinct slots of its base, is kept as well: the row keeps it,
every value written after the row is an owned one, and a call passes ranges
formed from the store its row leaves.

No such step ends a reference to the whole state of an object either
(`SparesStates`), whichever strand holds the object: a row moves a value from
an own-mode binding alone, and only bindings leave scope. A waiting atomic
statement's binding is such a reference (`WaitingValid.lean`).

`OtherStrandsAgree.lean` concludes the other strands' agreement.
-/

namespace Kernel

namespace OtherStrands

open StrandLocal

variable {P : Type}

/-! ## Events apart from a set of roots -/

/-- An event of this kind takes no object's state away whole: it is no
consumption of one, but for the marked take of an update, which writes the
state back [OP-12], and ends no state's root. -/
def SparesStates (k : EvKind) : Prop :=
  (∀ a, k = .access a → a.kind = .consume → a.updateTarget = false → ∀ o, a.place ≠ ⟨.state o, []⟩) ∧
  (∀ rs, k = .scopeEnd rs → ∀ o, Root.state o ∉ rs)

/-- An event of this kind binds, writes, consumes or ends no root `Z` names,
takes no object's state away whole, and completes no atomic statement. -/
def KindApart (Z : Root → Prop) (k : EvKind) : Prop :=
  ((∀ q ts b, k = .refBind q ts b → ¬ Z q) ∧
    (∀ a, k = .access a → a.kind ≠ .read → ¬ Z a.place.root) ∧
    (∀ rs, k = .scopeEnd rs → ∀ x ∈ rs, ¬ Z x)) ∧ SparesStates k ∧ ∀ o, k ≠ .atomicEnd o

/-- An event apart from the roots `Z` names, which takes no object's state away
whole, and completes a statement only as a strand whose bindings `Z` does not
name. -/
def EventApart (Z : Root → Prop) (e : Event) : Prop :=
  EvApart Z e ∧ SparesStates e.kind ∧ ∀ o, e.kind = .atomicEnd o → ∀ a x, a.1 = e.strand → ¬ Z (.binding a x)

variable {Z : Root → Prop}

private theorem eventApart_of_kind {e : Event} (h : KindApart Z e.kind) : EventApart Z e :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2, fun o ends => (h.2.2 o ends).elim⟩, h.2.1, fun o ends => (h.2.2 o ends).elim⟩

private theorem plain_kind {k : EvKind} (bind : ∀ q ts b, k ≠ .refBind q ts b) (access : ∀ a, k ≠ .access a)
    (scope : ∀ rs, k ≠ .scopeEnd rs) (completes : ∀ o, k ≠ .atomicEnd o := by simp) : KindApart Z k :=
  ⟨⟨fun q ts b h => (bind q ts b h).elim, fun a h => (access a h).elim, fun rs h => (scope rs h).elim⟩,
    ⟨fun a h => (access a h).elim, fun rs h => (scope rs h).elim⟩, completes⟩

private theorem access_kind {a : Access} (h : a.kind ≠ .read → ¬ Z a.place.root) (stays : a.kind ≠ .consume) :
    KindApart Z (.access a) := by
  refine ⟨⟨fun _ _ _ e => (by cases e), fun b e => ?_, fun _ e => (by cases e)⟩, ⟨fun b e => ?_,
    fun _ e => (by cases e)⟩, fun _ e => (by cases e)⟩
  · cases e
    exact h
  · cases e
    exact fun takes => (stays takes).elim

private theorem scope_kind {rs : List Root} (h : ∀ x ∈ rs, ¬ Z x) (states : ∀ x ∈ rs, ∀ o, x ≠ Root.state o) :
    KindApart Z (.scopeEnd rs) := by
  refine ⟨⟨fun _ _ _ e => (by cases e), fun _ e => (by cases e), fun ss e => ?_⟩, ⟨fun _ e => (by cases e),
    fun ss e => ?_⟩, fun _ e => (by cases e)⟩
  · cases e
    exact h
  · cases e
    exact fun o mem => states _ mem o rfl

private theorem bind_kind {act : ActId} {args : List (String × Held)} (h : ∀ x, ¬ Z (.binding act x)) :
    ∀ k ∈ bindEvents act args, KindApart Z k := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, eq⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  refine ⟨⟨fun q us b e => ?_, fun _ e => (by cases e), fun _ e => (by cases e)⟩, ⟨fun _ e => (by cases e),
    fun _ e => (by cases e)⟩, fun _ e => (by cases e)⟩
  cases e
  exact h x

private theorem end_kind {m : Machine P} {act : ActId} (h : ∀ x, ¬ Z (.binding act x)) :
    ∀ k ∈ activationEnd m act, KindApart Z k := by
  intro k hk
  obtain ⟨roots, rfl, own⟩ := OwedRetire.activationEnd_own hk
  refine scope_kind (fun r hr => ?_) fun r hr o => ?_
  · obtain ⟨x, rfl⟩ := own r hr
    exact h x
  · obtain ⟨x, rfl⟩ := own r hr
    exact fun e => by cases e

/-! ## Range references -/

private theorem ranges_set {s : Store} {r : Root} {v : Option Held} (old : rangesWellFormed s = true)
    (new : ∀ x, v = some x → rangeHeldOk (r, x) = true) : rangesWellFormed (s.setRoot r v) = true := by
  apply List.all_eq_true.mpr
  intro z hz
  cases v with
  | none => exact List.all_eq_true.mp old z (List.mem_filter.mp hz).1
  | some x =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact new x rfl
    · exact List.all_eq_true.mp old z (List.mem_filter.mp hz).1

private theorem ranges_kept {s t : Store} {p : Place} {v : Option Held} (put : s.put p v = some t)
    (owned : ∀ x, v = some x → ∃ w, x = .owned w) (old : rangesWellFormed s = true) :
    rangesWellFormed t = true := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at put
    cases put
    exact ranges_set old fun x hx => by obtain ⟨w, rfl⟩ := owned x hx; rfl
  | cons i rest =>
    simp only [Store.put] at put
    split at put <;> try contradiction
    all_goals
      obtain ⟨w, _, hw⟩ := Option.map_eq_some_iff.mp put
      subst t
      exact ranges_set old fun x hx => by cases hx; rfl

private theorem ranges_put {s t : Store} {p : Place} {v : Owned} (put : s.put p (some (.owned v)) = some t)
    (old : rangesWellFormed s = true) : rangesWellFormed t = true :=
  ranges_kept put (fun x hx => ⟨v, by cases hx; rfl⟩) old

private theorem ranges_bind {s : Store} {act : ActId} {args : List (String × Held)}
    (old : rangesWellFormed s = true) (new : ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true) :
    rangesWellFormed (bindArgs s act args) = true := by
  apply List.all_eq_true.mpr
  intro z hz
  rcases Kernel.bindArgs_roots s act args z hz with hz | ⟨x, v, hv, rfl⟩
  · exact List.all_eq_true.mp old z hz
  · exact new (x, v) hv _

/-! ## What the operations of a step keep -/

/-- From `m` to `n` the events added are apart from the roots `Z` names, no
activation of such a root begins or ends, and range references stay well
formed. -/
structure Quiet (Z : Root → Prop) (m n : Machine P) : Prop where
  record : n.record = true
  acts : ∀ a x, Z (.binding a x) → (a ∈ n.store.acts ↔ a ∈ m.store.acts)
  events : ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EventApart Z e
  ranges : rangesWellFormed m.store = true → rangesWellFormed n.store = true

namespace Quiet

variable {a m n : Machine P} {y : StrandId} {holding : List ObjId}

theorem refl (record : m.record = true) : Quiet Z m m :=
  ⟨record, fun _ _ _ => Iff.rfl, ⟨[], by simp, fun _ h => by cases h⟩, id⟩

/-- A change of neither the store nor the trace. -/
theorem same (h : Quiet Z a m) (record : n.record = m.record) (store : n.store = m.store)
    (trace : n.trace = m.trace) : Quiet Z a n := by
  refine ⟨record.trans h.record, ?_, ?_, ?_⟩
  · rw [store]
    exact h.acts
  · rw [trace]
    exact h.events
  · rw [store]
    exact h.ranges

theorem emit (h : Quiet Z a m) (y : StrandId) (ks : List EvKind) (apart : ∀ k ∈ ks, KindApart Z k) :
    Quiet Z a (m.emit y ks) := by
  obtain ⟨old, before, quiet⟩ := h.events
  obtain ⟨new, after, kinds⟩ := ExitSeparate.emit_new m y ks h.record
  refine ⟨(Machine.emit_record m y ks).trans h.record, ?_, ⟨old ++ new, ?_, fun e he => ?_⟩, ?_⟩
  · rw [Machine.emit_store]
    exact h.acts
  · rw [after, before, Array.append_assoc]
    simp
  · rcases List.mem_append.mp he with he | he
    · exact quiet e he
    · exact eventApart_of_kind (apart _ (kinds e he))
  · rw [Machine.emit_store]
    exact h.ranges

theorem stored (h : Quiet Z a m) {t : Store}
    (acts : ∀ b x, Z (.binding b x) → (b ∈ t.acts ↔ b ∈ m.store.acts))
    (ranges : rangesWellFormed m.store = true → rangesWellFormed t = true) :
    Quiet Z a ({ m with store := t } : Machine P) :=
  ⟨h.record, fun b x hz => (acts b x hz).trans (h.acts b x hz), h.events, fun old => ranges (h.ranges old)⟩

/-- The mark that the host made the events of a step changes the kind of none. -/
theorem marked (h : Quiet Z m n) : Quiet Z m (n.markHost m.trace.size) := by
  obtain ⟨new, after, apart⟩ := h.events
  refine ⟨h.record, h.acts, ⟨new.map fun e => { e with byHost := true }, ?_, fun e he => ?_⟩, h.ranges⟩
  · apply Array.ext'
    rw [Machine.markHost_append (m := m) (n := n) (es := new) (by rw [after]; simp)]
    simp
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact apart x hx

/-- A lifecycle write of an owned value. Nothing writes a constant. -/
theorem write (h : Quiet Z a m) {p : Place} {v : Owned} (ok : lifecycleWrite m y holding p (.owned v) = .ok n)
    (unread : (∀ c, p.root ≠ .constant c) → ¬ Z p.root) : Quiet Z a n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t defined put
    cases ok
    have other : ¬ Z p.root := by
      apply unread
      intro c root
      simp [Access.defined, Access.admitted, root] at defined
    have kinds : EvKind.ofWrite { kind := .write, place := p } p (.owned v) =
        [.access { kind := .write, place := p }] := by
      cases path : p.path <;>
        simp [EvKind.ofWrite, RowEvent.ofWrite, path, Held.targets, RowEvent.toEvKind]
    rw [kinds]
    refine (h.stored ?_ (ranges_put put)).emit y _ ?_
    · intro b x _
      rw [FrameStep.put_acts put]
    · intro k hk
      rw [List.mem_singleton.mp hk]
      exact access_kind (fun _ => other) (by simp)
  · cases ok

private theorem written_one {p : Place} {v : Owned} (record : m.record = true)
    (ok : lifecycleWrite m y holding p (.owned v) = .ok n) :
    n.record = true ∧ ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧
      ∀ e ∈ new, e.kind = .access { kind := .write, place := p } := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t defined put
    cases ok
    have kinds : EvKind.ofWrite { kind := .write, place := p } p (.owned v) =
        [.access { kind := .write, place := p }] := by
      cases path : p.path <;>
        simp [EvKind.ofWrite, RowEvent.ofWrite, path, Held.targets, RowEvent.toEvKind]
    rw [kinds]
    obtain ⟨new, after, all⟩ := ExitSeparate.emit_new ({ m with store := t } : Machine P) y
      [.access { kind := .write, place := p }] record
    exact ⟨(Machine.emit_record _ _ _).trans record, new, after, fun e he => List.mem_singleton.mp (all e he)⟩
  · cases ok

/-- The writes of owned values to listed places add one write of one of those
places each. -/
theorem written_places {xs : List (Place × Held)} (record : m.record = true)
    (ok : writePairs m y holding xs = .ok n) (owned : ∀ z ∈ xs, ∃ v, z.2 = .owned v) :
    ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧
      ∀ e ∈ new, ∃ z ∈ xs, e.kind = .access { kind := .write, place := z.1 } := by
  induction xs generalizing m with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact ⟨[], by simp, fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p, v⟩ := x
    obtain ⟨w, eq⟩ := owned _ List.mem_cons_self
    have eq' : v = .owned w := eq
    subst eq'
    simp only [writePairs] at ok
    split at ok
    · rename_i written
      obtain ⟨kept, new, after, one⟩ := written_one record written
      obtain ⟨more, last, rest⟩ := ih kept ok fun z hz => owned z (List.mem_cons_of_mem _ hz)
      refine ⟨new ++ more, by rw [last, after, Array.append_assoc]; simp, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact ⟨_, List.mem_cons_self, one e he⟩
      · obtain ⟨z, hz, kind⟩ := rest e he
        exact ⟨z, List.mem_cons_of_mem _ hz, kind⟩
    · cases ok

private theorem owned_of_plain {v : Held} (h : v.targets = none) : ∃ w, v = .owned w := by
  cases v with
  | owned w => exact ⟨w, rfl⟩
  | ref _ => cases h
  | range _ _ => cases h

private theorem writeAdmitted {p : Place} {v : Held} (written : lifecycleWrite m y holding p v = .ok n) :
    ({ kind := .write, place := p } : Access).admitted holding = true := by
  simp only [lifecycleWrite] at written
  split at written
  · rename_i defined _
    exact (Bool.and_eq_true_iff.mp defined).2
  · cases written

theorem pairsAdmitted (h : Quiet Z a m) {xs : List (Place × Held)} (ok : writePairs m y holding xs = .ok n)
    (owned : ∀ z ∈ xs, ∃ v, z.2 = .owned v)
    (unread : ∀ z ∈ xs, ({ kind := .write, place := z.1 } : Access).admitted holding = true →
      (∀ c, z.1.root ≠ .constant c) → ¬ Z z.1.root) : Quiet Z a n := by
  induction xs generalizing m with
  | nil => simp only [writePairs] at ok; cases ok; exact h
  | cons x xs ih =>
    obtain ⟨p, v⟩ := x
    obtain ⟨w, eq⟩ := owned _ List.mem_cons_self
    have eq' : v = .owned w := eq
    subst eq'
    simp only [writePairs] at ok
    split at ok
    · rename_i written
      exact ih (h.write written (unread _ List.mem_cons_self (writeAdmitted written))) ok
        (fun z hz => owned z (List.mem_cons_of_mem _ hz)) (fun z hz => unread z (List.mem_cons_of_mem _ hz))
    · cases ok

theorem pairs (h : Quiet Z a m) {xs : List (Place × Held)} (ok : writePairs m y holding xs = .ok n)
    (owned : ∀ z ∈ xs, ∃ v, z.2 = .owned v)
    (unread : ∀ z ∈ xs, (∀ c, z.1.root ≠ .constant c) → ¬ Z z.1.root) : Quiet Z a n := by
  exact h.pairsAdmitted ok owned fun z hz _ => unread z hz

theorem joined {reach : StrandReach} {ids : List StrandId} (h : Quiet Z a m)
    (ok : joinResults m y reach ids = .ok n)
    (results : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none)
    (unread : ∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      ¬ Z (d.redirectBy reach.redirect).root) : Quiet Z a n := by
  induction ids generalizing m with
  | nil => simp only [joinResults] at ok; cases ok; exact h
  | cons i ids ih =>
    have later : ∀ j ∈ ids, ∀ x ∈ m.strands, x.id = j → ∀ d, x.resultTo = some d →
        ¬ Z (d.redirectBy reach.redirect).root := fun j hj => unread j (List.mem_cons_of_mem _ hj)
    simp only [joinResults] at ok
    cases found : m.strand? i with
    | none =>
      simp only [found] at ok
      exact ih h ok results later
    | some x =>
      simp only [found] at ok
      have mem : x ∈ m.strands := List.mem_of_find?_eq_some found
      cases goes : x.resultTo with
      | none =>
        simp only [goes] at ok
        exact ih h ok results later
      | some d =>
        cases value : x.result with
        | none => (simp only [goes, value] at ok) <;> cases ok
        | some v =>
          simp only [goes, value] at ok
          obtain ⟨w, rfl⟩ := owned_of_plain (results x mem v value)
          cases written : lifecycleWrite m y reach.writeHolding (d.redirectBy reach.redirect) (.owned w) with
          | error err => (simp only [written] at ok) <;> cases ok
          | ok u =>
            simp only [written] at ok
            have strands := lifecycleWrite_strands written
            refine ih (h.write written fun _ =>
              unread i List.mem_cons_self x mem (ExitOthers.strand_id found) d goes) ok ?_ ?_
            · rw [strands]
              exact results
            · rw [strands]
              exact later

theorem created (h : Quiet Z a m) {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned}
    {d : Place} (ok : create m y holding o kind walk v d = .ok n) (state : ¬ Z (kind.root o))
    (unread : ¬ Z d.root) : Quiet Z a n := by
  simp only [create] at ok
  refine Quiet.write ?_ ok fun _ => unread
  refine Quiet.emit ?_ _ _ ?_
  · refine (h.stored (t := m.store.setRoot (kind.root o) (some (.owned v))) (fun _ _ _ => Iff.rfl)
      (fun old => ranges_set old fun x hx => by cases hx; rfl)).same rfl rfl rfl
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact plain_kind (by simp) (by simp) (by simp)
    · rw [List.mem_singleton.mp hk]
      exact access_kind (fun _ => state) (by simp)

private theorem plain_one {k : EvKind} (h : KindApart Z k) : ∀ x ∈ [k], KindApart Z x := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

private theorem replaced (h : Quiet Z a m) (o : ObjId) (ob : Obj) : Quiet Z a (m.setObj o ob) :=
  h.same rfl rfl rfl

theorem installed (h : Quiet Z a m) (x : Strand P) : Quiet Z a (m.setStrand x) :=
  h.same rfl rfl rfl

theorem shared (h : Quiet Z a m) {o : ObjId} {d : Place} (ok : Kernel.share m y holding o d = .ok n)
    (unread : ¬ Z d.root) : Quiet Z a n := by
  simp only [Kernel.share] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact ((h.replaced _ _).emit _ _ (plain_one (plain_kind (by simp) (by simp) (by simp)))).write ok
        fun _ => unread

theorem begun (h : Quiet Z a m) {o : ObjId} (ok : beginStatement m y o = .ok n) : Quiet Z a n := by
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact (h.replaced _ _).emit _ _ (plain_one (plain_kind (by simp) (by simp) (by simp))))

theorem allBegun (h : Quiet Z a m) {os : List ObjId} (ok : beginStatements m y os = .ok n) : Quiet Z a n :=
  beginStatements_keeps (R := Quiet Z a) (fun _ kept one => kept.begun one) h ok

private theorem handleEnded (h : Quiet Z a m) {o : ObjId} {recv : Option Place} {ps : List Pending}
    (ok : endHandle m y o recv = .ok (n, ps)) : Quiet Z a n := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact (h.replaced _ _).emit _ _ (plain_one (plain_kind (by simp) (by simp) (by simp))))

/-- A close of the handle a place holds whose root `Z` does not name and which
is no object's state. -/
theorem closed (h : Quiet Z a m) {p d : Place} {ps : List Pending}
    (ok : Kernel.close m y holding p d = .ok (n, ps)) (unread : ¬ Z p.root) (whole : ∀ o, p.root ≠ .state o) :
    Quiet Z a n := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i o t _ _ _ put
    refine Quiet.handleEnded (Quiet.emit (h.stored (fun b x _ => ?_)
      (ranges_kept put fun _ hx => by cases hx)) y _ fun k hk => ?_) ok
    · rw [FrameStep.put_acts put]
    · rcases List.mem_cons.mp hk with rfl | hk
      · refine ⟨⟨fun _ _ _ e => (by cases e), fun b e => ?_, fun _ e => (by cases e)⟩, ⟨fun b e => ?_,
          fun _ e => (by cases e)⟩, fun _ e => (by cases e)⟩
        · cases e
          exact fun _ => unread
        · cases e
          exact fun _ _ o' eq => whole o' (congrArg Place.root eq)
      · rw [List.mem_singleton.mp hk]
        exact plain_kind (by simp) (by simp) (by simp)
  · cases ok
  · cases ok

/-- A strand whose bindings `Z` does not name completes its statement on an
object whose state `Z` does not name either. -/
private theorem completes (h : Quiet Z a m) {o : ObjId} (own : ∀ b x, b.1 = y → ¬ Z (.binding b x))
    (state : ¬ Z (.state o)) : Quiet Z a (m.emit y [.atomicEnd o]) := by
  obtain ⟨old, before, quiet⟩ := h.events
  have after : (m.emit y [.atomicEnd o]).trace =
      m.trace ++ [(⟨y, .atomicEnd o, m.originOf y, false⟩ : Event)].toArray := by
    unfold Machine.emit
    simp [h.record]
  refine ⟨(Machine.emit_record m y _).trans h.record, ?_, ⟨old ++ [⟨y, .atomicEnd o, m.originOf y, false⟩], ?_,
    fun e he => ?_⟩, ?_⟩
  · rw [Machine.emit_store]
    exact h.acts
  · rw [after, before, Array.append_assoc]
    simp
  · rcases List.mem_append.mp he with he | he
    · exact quiet e he
    · rw [List.mem_singleton.mp he]
      refine ⟨⟨nofun, nofun, nofun, fun o' eq => ?_⟩, ⟨nofun, nofun⟩, fun _ _ b x same => own b x same⟩
      cases eq
      exact state
  · rw [Machine.emit_store]
    exact h.ranges

theorem completed (h : Quiet Z a m) {os : List ObjId} {ps : List Pending}
    (own : ∀ b x, b.1 = y → ¬ Z (.binding b x)) (states : ∀ o ∈ os, ¬ Z (.state o))
    (ok : completeStatement m y os = .ok (n, ps)) : Quiet Z a n := by
  induction os generalizing m ps with
  | nil => simp only [completeStatement] at ok; cases ok; exact h
  | cons o os ih =>
    simp only [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i u us ended
      split at ok
      · cases ok
      · rename_i w ws rest
        cases ok
        exact ih ((h.completes own (states o List.mem_cons_self)).handleEnded ended)
          (fun x hx => states x (List.mem_cons_of_mem _ hx)) rest

/-- The end of a statement adds the completion of each object it held, and
nothing else about a root `Z` names. -/
theorem completed_events {os : List ObjId} {m : Machine P} {ps : List Pending} (record : m.record = true)
    (states : ∀ o ∈ os, ¬ Z (.state o)) (ok : completeStatement m y os = .ok (n, ps)) :
    ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart Z e := by
  induction os generalizing m ps with
  | nil =>
    simp only [completeStatement] at ok
    cases ok
    exact ⟨[], by simp, fun _ h => by cases h⟩
  | cons o os ih =>
    simp only [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i u us ended
      split at ok
      · cases ok
      · rename_i w ws rest
        cases ok
        obtain ⟨first, begun, kinds⟩ := ExitSeparate.emit_new m y [.atomicEnd o] record
        have quiet := (Quiet.refl (Z := Z) ((Machine.emit_record m y [.atomicEnd o]).trans record)).handleEnded ended
        obtain ⟨second, grown, apart⟩ := quiet.events
        obtain ⟨third, last, others⟩ :=
          ih quiet.record (fun x hx => states x (List.mem_cons_of_mem _ hx)) rest
        refine ⟨first ++ (second ++ third), by rw [last, grown, begun]; simp [Array.append_assoc], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · have kind := List.mem_singleton.mp (kinds e he)
          refine ⟨fun q ts b eq => ?_, fun a eq => ?_, fun rs eq => ?_, fun x eq => ?_⟩
          · rw [kind] at eq; cases eq
          · rw [kind] at eq; cases eq
          · rw [kind] at eq; cases eq
          · rw [kind] at eq
            cases eq
            exact states o List.mem_cons_self
        · exact (List.mem_append.mp he).elim (fun he => (apart e he).1) (others e)

private theorem drops_store (acts : List ActId) (s : Store) (own : ∀ b ∈ acts, ∀ x, ¬ Z (.binding b x)) :
    (∀ b x, Z (.binding b x) → (b ∈ (acts.foldl Store.dropActivation s).acts ↔ b ∈ s.acts)) ∧
      (rangesWellFormed s = true → rangesWellFormed (acts.foldl Store.dropActivation s) = true) := by
  induction acts generalizing s with
  | nil => exact ⟨fun _ _ _ => Iff.rfl, id⟩
  | cons act acts ih =>
    obtain ⟨live, ranges⟩ := ih (s.dropActivation act) fun b hb => own b (List.mem_cons_of_mem _ hb)
    refine ⟨fun b x hz => (live b x hz).trans ?_, fun old => ranges ?_⟩
    · have ne : b ≠ act := by
        rintro rfl
        exact own b List.mem_cons_self x hz
      show b ∈ s.acts.filter (· != act) ↔ _
      simp [ne]
    · exact List.all_eq_true.mpr fun z hz => List.all_eq_true.mp old z (List.mem_filter.mp hz).1

theorem dropped (h : Quiet Z a m) (acts : List ActId) (own : ∀ b ∈ acts, ∀ x, ¬ Z (.binding b x)) :
    Quiet Z a (m.dropActivations acts) := by
  obtain ⟨live, ranges⟩ := drops_store acts m.store own
  exact (h.stored live ranges).same rfl rfl rfl

theorem retired (h : Quiet Z a m) (y : StrandId) (act : ActId) (own : ∀ x, ¬ Z (.binding act x)) :
    Quiet Z a ((m.emit y (activationEnd m act)).dropActivation act) := by
  refine (h.emit y _ (end_kind own)).dropped [act] fun b hb => ?_
  rw [List.mem_singleton.mp hb]
  exact own

theorem bound (h : Quiet Z a m) (act : ActId) (args : List (String × Held))
    (own : ∀ x, ¬ Z (.binding act x)) (ranged : ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true) :
    Quiet Z a ({ m with store := bindArgs m.store act args } : Machine P) := by
  refine h.stored (fun b x hz => ?_) fun old => ranges_bind old ranged
  have ne : b ≠ act := by
    rintro rfl
    exact own x hz
  rw [(FrameStep.bindArgs_roots m.store act args).1]
  simp [ne]

/-! ## The control of a row -/

/-- No root `Z` names is one that a control writes, binds or ends, for the
control of a row of frame `f`: a return ends the frame's activation and writes
the places it saved, and a scope exit ends the bindings it names. -/
structure Unread (Z : Root → Prop) (m : Machine P) (f : Frame P) (callers : List (Frame P))
    (ctl : Control P) : Prop where
  own : ∀ r, ctl = .ret r → ∀ x, ¬ Z (.binding f.act x)
  ends : ∀ es rs n, ctl = .scopeExit es rs n → ∀ x ∈ es, ¬ Z (.binding f.act x)
  called : ∀ x, ¬ Z (.binding (f.origin, (m.counts f.origin).acts) x)
  started : ∀ x, ¬ Z (.binding (f.origin ++ [(m.counts f.origin).started], 0) x)
  state : ∀ kind : ObjKind, ¬ Z (kind.root (f.origin, (m.counts f.origin).creations))
  created : ∀ kind w v d n, ctl = .create kind w v d n → ¬ Z d.root
  shared : ∀ o d n, ctl = .share o d n → ¬ Z d.root
  closed : ∀ handle d n, ctl = .close handle d n → ∃ x, handle = .binding f.act x ∧ ¬ Z (.binding f.act x)
  saved : ∀ r, ctl = .ret r → callers ≠ [] → ∀ d ∈ f.dests, (∀ c, d.root ≠ .constant c) → ¬ Z d.root
  passed : ∀ entry args dests n, ctl = .call entry args dests n →
    ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true
  given : ∀ entry args dest n walk, ctl = .start entry args dest n walk →
    ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true
  handed : ∀ entry args rel, ctl = .tail entry args rel → ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true
  read : ∀ d n, ctl = .input d n → ¬ Z d.root
  hosts : ∀ name args waits d ws n, ctl = .host name args waits d ws n →
    ∀ q ∈ d :: ws, (∀ c, q.root ≠ .constant c) → ¬ Z q.root

variable {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {accs : List Access}
  {eff e : List Effect}

private theorem lastReturn (h : Quiet Z a m) (y : StrandId) (act : ActId) (own : ∀ x, ¬ Z (.binding act x)) :
    Quiet Z a (m.lastReturn y act) := by
  rcases Machine.lastReturn_cases m y act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact h.retired y act own

private theorem landed {r : List Owned} (straight : st.redirect = []) (received : Bool) :
    ∀ z ∈ (if received = true then (f.dests.map st.reached).zip (r.map Held.owned) else []),
      (∃ v, z.2 = .owned v) ∧ z.1 ∈ f.dests := by
  rintro ⟨p, v⟩ hz
  split at hz
  · obtain ⟨hp, hv⟩ := List.of_mem_zip hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    rw [Strand.reached_nil straight]
    exact ⟨⟨w, rfl⟩, hd⟩
  · cases hz

private theorem places {r : List Owned} (straight : st.redirect = [])
    (saved : ∀ d ∈ f.dests, (∀ c, d.root ≠ .constant c) → ¬ Z d.root) (received : Bool) :
    ∀ z ∈ (if received = true then (f.dests.map st.reached).zip (r.map Held.owned) else []),
      (∃ v, z.2 = .owned v) ∧ ((∀ c, z.1.root ≠ .constant c) → ¬ Z z.1.root) :=
  fun z hz => ⟨(landed straight received z hz).1, saved _ (landed straight received z hz).2⟩

private theorem returned (h : Quiet Z a m) {r : List Owned} (straight : st.redirect = [])
    (un : Unread Z m f callers (.ret r)) (ok : applyControl env m st f callers (.ret r) accs eff = .next n e) :
    Quiet Z a n := by
  have own := un.own r rfl
  cases callers with
  | nil =>
    simp only [applyControl] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; exact (h.lastReturn st.id f.act own).installed _)
      | (rename_i written; cases ok; exact (h.write written fun _ => own _).installed _)
      | (cases ok; refine Quiet.emit ?_ _ _ (plain_one (plain_kind (by simp) (by simp) (by simp)))
         exact h.same rfl rfl rfl)
  | cons g rest =>
    have landing := fun received => places (r := r) straight (un.saved r rfl (by simp)) received
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (rename_i written
         cases ok
         exact ((h.retired st.id f.act own).pairs written (fun z hz => (landing _ z hz).1)
           (fun z hz => (landing _ z hz).2)).installed _)
      | (cases ok; refine Quiet.emit ?_ _ _ (plain_one (plain_kind (by simp) (by simp) (by simp)))
         exact h.same rfl rfl rfl)

/-- A return to a waiting frame ends its own activation, then writes the
places it saved, whatever their roots. -/
theorem returned_writes (h : Quiet Z a m) {r : List Owned} {g : Frame P} {rest : List (Frame P)}
    (straight : st.redirect = []) (own : ∀ x, ¬ Z (.binding f.act x))
    (ok : applyControl env m st f (g :: rest) (.ret r) accs eff = .next n e) :
    ∃ u, Quiet Z a u ∧ ∃ new : List Event, n.trace = u.trace ++ new.toArray ∧
      ∀ e ∈ new, ∃ d ∈ f.dests, e.kind = .access { kind := .write, place := d } := by
  have landing := fun received => landed (f := f) (r := r) straight received
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (rename_i written
       cases ok
       have ended := h.retired st.id f.act own
       obtain ⟨new, after, all⟩ := written_places ended.record written (fun z hz => (landing _ z hz).1)
       refine ⟨_, ended, new, after, fun e he => ?_⟩
       obtain ⟨z, hz, kind⟩ := all e he
       exact ⟨z.1, (landing _ z hz).2, kind⟩)

theorem control (h : Quiet Z a m) {ctl : Control P} (kind : (ctl.realizable || ctl.concurrent) = true)
    (straight : st.redirect = []) (un : Unread Z m f callers ctl) (vals : HostCalls.supplied env m f.origin ctl)
    (completes : ∀ next, ctl = .atomicEnd next →
      (∀ b x, b.1 = st.id → ¬ Z (.binding b x)) ∧ ∀ o ∈ st.holding, ¬ Z (.state o))
    (ok : applyControl env m st f callers ctl accs eff = .next n e) : Quiet Z a n := by
  cases ctl
  case goto =>
    simp only [applyControl] at ok
    cases ok
    exact h.installed _
  case scopeExit ends rel next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      refine Quiet.installed ?_ _
      split
      · exact h
      · exact h.emit _ _ (plain_one (scope_kind
        (fun x hx => by obtain ⟨y, mem, rfl⟩ := List.mem_map.mp hx; exact un.ends _ _ _ rfl y mem)
        fun x hx _ e => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; cases e))
    · cases ok
  case call entry args dests resume =>
    simp only [applyControl] at ok
    cases ok
    have bound := (h.bound (f.origin, (m.counts f.origin).acts) args un.called (un.passed _ _ _ _ rfl)).emit
      st.id _ (bind_kind (args := args) un.called)
    exact bound.same rfl rfl rfl
  case tail entry args rel =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    cases ok
    have bound := (h.bound (f.origin, (m.counts f.origin).acts) args un.called (un.handed _ _ _ rfl)).emit
      st.id _ (bind_kind (args := args) un.called)
    exact bound.same rfl rfl rfl
  case ret => exact h.returned straight un ok
  case create obj walk value dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i made
      cases ok
      rw [Strand.reached_nil straight] at made
      exact (h.created made (un.state obj) (un.created _ _ _ _ _ rfl)).same rfl rfl rfl
    · cases ok
  case start entry args dest next walk =>
    simp only [applyControl] at ok
    cases ok
    refine Quiet.installed (Quiet.emit ?_ _ _ ?_) _
    · exact (h.bound (f.origin ++ [(m.counts f.origin).started], 0) args un.started
        (un.given _ _ _ _ _ rfl)).same rfl rfl rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact plain_kind (by simp) (by simp) (by simp)
      · exact bind_kind un.started k hk
  case join =>
    simp only [applyControl] at ok
    cases ok
    exact h.installed _
  case joinOne =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      exact h.installed _
    · cases ok
  case share o dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i made
      cases ok
      rw [Strand.reached_nil straight] at made
      exact (h.shared made (un.shared _ _ _ rfl)).installed _
    · cases ok
  case close handle dest next =>
    obtain ⟨x, place, unread⟩ := un.closed _ _ _ rfl
    simp only [applyControl] at ok
    split at ok
    · rename_i ends
      cases ok
      rw [Strand.reached_nil straight, place] at ends
      exact (h.closed ends unread (by simp [Place.binding])).installed _
    · cases ok
  case atomicBegin =>
    simp only [applyControl] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (rename_i begins; cases ok; exact (h.allBegun begins).installed _)
  case atomicEnd =>
    simp only [applyControl] at ok
    split at ok
    · rename_i ends
      cases ok
      exact (h.completed (completes _ rfl).1 (completes _ rfl).2 ends).installed _
    · cases ok
  case input dest next =>
    simp only [applyControl] at ok
    split at ok
    · rename_i written
      cases ok
      obtain ⟨w, eq⟩ := owned_of_plain
        (show (env.inputs.inputValue f.origin (m.counts f.origin).inputs).targets = none from vals)
      rw [eq, Strand.reached_nil straight] at written
      exact (h.write written fun _ => un.read _ _ rfl).same rfl rfl rfl
    · cases ok
  case host name args waits dest writes next =>
    have apart := un.hosts _ _ _ _ _ _ rfl
    simp only [applyControl] at ok
    cases waits with
    | true =>
      simp only [↓reduceIte] at ok
      split at ok
      · cases ok
      · cases ok
        refine Quiet.installed (Quiet.emit ?_ _ _ (plain_one (plain_kind (by simp) (by simp) (by simp)))) _
        exact h.same rfl rfl rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      split at ok
      · cases ok
      · rename_i first
        split at ok
        · rename_i second
          cases ok
          have given := HostCalls.host_pairs (at' := st.reached) vals
          obtain ⟨w, eq⟩ := owned_of_plain given.1
          rw [eq, Strand.reached_nil straight] at second
          refine Quiet.installed (Quiet.write (Quiet.pairs (Quiet.emit ?_ _ _
            (plain_one (plain_kind (by simp) (by simp) (by simp)))) first ?_ ?_) second
            (apart dest List.mem_cons_self)) _
          · exact h.same rfl rfl rfl
          · exact fun z hz => owned_of_plain (given.2 z hz)
          · rintro ⟨p, v⟩ hz
            obtain ⟨hp, _⟩ := List.of_mem_zip hz
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            show (∀ c, (st.reached q).root ≠ .constant c) → ¬ Z (st.reached q).root
            rw [Strand.reached_nil straight]
            exact apart q (List.mem_cons_of_mem _ hq)
        · cases ok
  case endExecution name args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      refine Quiet.same (m := ({ m with ended := some status } : Machine P).emit st.id
        [.hostCall name args (m.counts f.origin).hostCalls, .ended]) ?_ rfl rfl rfl
      refine Quiet.emit (m := { m with ended := some status }) (h.same rfl rfl rfl) _ _ fun k hk => ?_
      rcases List.mem_cons.mp hk with rfl | hk
      · exact plain_kind (by simp) (by simp) (by simp)
      · rw [List.mem_singleton.mp hk]
        exact plain_kind (by simp) (by simp) (by simp)
  all_goals simp [Control.realizable, Control.concurrent] at kind

/-! ## What a host call adds to the trace -/

/-- An event that says nothing of a root `Z` names, or that writes one of the
places `ps`. -/
def OnlyAt (Z : Root → Prop) (ps : List Place) (e : Event) : Prop :=
  EvApart Z e ∨ ∃ p ∈ ps, e.kind = .access { kind := .write, place := p }

/-- From `m` to `n` the events added say nothing of a root `Z` names, but for
writes of the places `ps`. -/
structure Adds (Z : Root → Prop) (ps : List Place) (m n : Machine P) : Prop where
  record : n.record = true
  events : ∃ new : List Event, n.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, OnlyAt Z ps e

namespace Adds
variable {ps : List Place}

theorem refl (record : m.record = true) : Adds Z ps m m := ⟨record, [], by simp, fun _ h => by cases h⟩

theorem trans {u : Machine P} (h : Adds Z ps a m) (next : Adds Z ps m u) : Adds Z ps a u := by
  obtain ⟨old, before, all⟩ := h.events
  obtain ⟨new, after, more⟩ := next.events
  exact ⟨next.record, old ++ new, by rw [after, before, Array.append_assoc]; simp,
    fun e he => (List.mem_append.mp he).elim (all e) (more e)⟩

theorem quiet (h : Quiet Z m n) : Adds Z ps m n := by
  obtain ⟨new, after, all⟩ := h.events
  exact ⟨h.record, new, after, fun e he => .inl (all e he).1⟩

theorem same (h : Adds Z ps a m) (record : n.record = m.record) (trace : n.trace = m.trace) : Adds Z ps a n :=
  ⟨record.trans h.record, by rw [trace]; exact h.events⟩

theorem write (record : m.record = true) {p : Place} {v : Owned}
    (ok : lifecycleWrite m y holding p (.owned v) = .ok n) (mem : p ∈ ps) : Adds Z ps m n := by
  obtain ⟨kept, new, after, one⟩ := written_one record ok
  exact ⟨kept, new, after, fun e he => .inr ⟨p, mem, one e he⟩⟩

theorem pairs {xs : List (Place × Held)} (record : m.record = true) (ok : writePairs m y holding xs = .ok n)
    (owned : ∀ z ∈ xs, ∃ v, z.2 = .owned v) (mem : ∀ z ∈ xs, z.1 ∈ ps) : Adds Z ps m n := by
  induction xs generalizing m with
  | nil =>
    simp only [writePairs] at ok
    cases ok
    exact .refl record
  | cons x xs ih =>
    obtain ⟨p, v⟩ := x
    obtain ⟨w, eq⟩ := owned _ List.mem_cons_self
    have eq' : v = .owned w := eq
    subst eq'
    simp only [writePairs] at ok
    split at ok
    · rename_i written
      have one : Adds Z ps m _ := .write record written (mem _ List.mem_cons_self)
      exact one.trans (ih one.record ok (fun z hz => owned z (List.mem_cons_of_mem _ hz))
        fun z hz => mem z (List.mem_cons_of_mem _ hz))
    · cases ok

/-- The mark that the host made the events of a step changes the kind of none. -/
theorem marked (h : Adds Z ps m n) : Adds Z ps m (n.markHost m.trace.size) := by
  obtain ⟨new, after, all⟩ := h.events
  refine ⟨h.record, new.map fun e => { e with byHost := true }, ?_, fun e he => ?_⟩
  · apply Array.ext'
    rw [Machine.markHost_append (m := m) (n := n) (es := new) (by rw [after]; simp)]
    simp
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact all x hx

/-- The writes the host gives values for are of the places the call names. -/
private theorem given {dest : Place} {writes : List Place} {vs : List Held} (straight : st.redirect = []) :
    ∀ z ∈ (writes.map st.reached).zip vs, z.1 ∈ dest :: writes := by
  intro z hz
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp (List.of_mem_zip (a := z.1) (b := z.2) hz).1
  rw [← eq, Strand.reached_nil straight]
  exact List.mem_cons_of_mem _ hq

/-- The control of a host call records the call and writes at most the places
it names. -/
theorem host (record : m.record = true) {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : P} (straight : st.redirect = [])
    (vals : HostCalls.supplied env m f.origin (.host name args waits dest writes next))
    (ok : applyControl env m st f callers (.host name args waits dest writes next) accs eff = .next n e) :
    Adds Z (dest :: writes) m n := by
  have h : Quiet Z m m := .refl record
  simp only [applyControl] at ok
  cases waits with
  | true =>
    simp only [↓reduceIte] at ok
    split at ok
    · cases ok
    · cases ok
      refine .quiet (Quiet.installed (Quiet.emit ?_ _ _ (plain_one (plain_kind (by simp) (by simp) (by simp)))) _)
      exact h.same rfl rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    · rename_i first
      split at ok
      · rename_i second
        cases ok
        have gives := HostCalls.host_pairs (at' := st.reached) vals
        obtain ⟨w, eq⟩ := owned_of_plain gives.1
        rw [eq, Strand.reached_nil straight] at second
        have called : Quiet Z m _ := Quiet.emit (h.same (n := m.setCounts f.origin
          { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }) rfl rfl rfl) st.id
          [.hostNow name args (m.counts f.origin).hostCalls
            (env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls)
            (((writes.map st.reached).zip (env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)).map Prod.snd)
            accs] (plain_one (plain_kind (by simp) (by simp) (by simp)))
        have wrote : Adds Z (dest :: writes) _ _ :=
          .pairs called.record first (fun z hz => owned_of_plain (gives.2 z hz)) (given straight)
        exact (((Adds.quiet called).trans wrote).trans (.write wrote.record second List.mem_cons_self)).same rfl rfl
      · cases ok

/-- The step that takes the outcome of a host call writes its place. -/
theorem resumed (record : m.record = true) {k : Nat} {dest : Place} {writes : List Place} {v : Held} {s : StrandId}
    (straight : st.redirect = []) (plain : v.targets = none)
    (ok : lifecycleWrite (m.emit s [.hostResume k]) s st.writes (st.reached dest) v = .ok n) :
    Adds Z (dest :: writes) m n := by
  obtain ⟨w, eq⟩ := owned_of_plain plain
  rw [eq, Strand.reached_nil straight] at ok
  have taken : Quiet Z m (m.emit s [.hostResume k]) :=
    (Quiet.refl record).emit s _ (plain_one (plain_kind (by simp) (by simp) (by simp)))
  exact (Adds.quiet taken).trans (.write taken.record ok List.mem_cons_self)

/-- The host's production of an outcome records it and writes at most the
places the call lets the host write. -/
theorem produced (record : m.record = true) {k : Nat} {dest : Place} {writes : List Place} {v : Held}
    {vs : List Held} {s : StrandId} (straight : st.redirect = [])
    (plain : ∀ q ∈ (writes.map st.reached).zip vs, q.2.targets = none)
    (ok : produce m s st.writes k v ((writes.map st.reached).zip vs) = .ok n) :
    Adds Z (dest :: writes) m n := by
  obtain ⟨u, wrote, rfl⟩ := HostCalls.produce_step ok
  have made : Quiet Z m _ :=
    (Quiet.refl record).emit s [.hostProduce k v (((writes.map st.reached).zip vs).map Prod.snd)]
      (plain_one (plain_kind (by simp) (by simp) (by simp)))
  exact ((Adds.quiet made).trans (.pairs made.record wrote (fun z hz => owned_of_plain (plain z hz))
    (given straight))).marked

end Adds

/-! ## A strand that waits -/

theorem guarded (h : Quiet Z a m) {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (ok : atomicStep m st o hd seen next = .next n e) : Quiet Z a n := by
  simp only [atomicStep] at ok
  split at ok
  · split at ok
    · cases ok
      exact (h.emit _ _ (plain_one (access_kind (fun ne => (ne rfl).elim) (by simp)))).installed _
    · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i reads tested
        cases ok
        refine (h.emit _ _ fun k hk => ?_).installed _
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
          exact plain_kind (by simp) (by simp) (by simp)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          have reading := StepWalk.evalTest_reads tested (fun _ h => by cases h) x hx
          exact access_kind (fun ne => (ne reading).elim) (by rw [reading]; simp)
      · split at ok
        · cases ok
          exact h.installed _
        · cases ok

end Quiet

/-! ## The row -/

section
variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s t : StrandId} {st other : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- A row keeps every range reference well formed, those a self-tail transfer passes too, and
moves no object's state away whole: it takes values from bindings of its
activation and from slots of a window. -/
theorem row_keeps (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) :
    rangesWellFormed store = true ∧
      (∀ entry args dests n, ctl = .call entry args dests n →
        ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true) ∧
      (∀ entry args dest n walk, ctl = .start entry args dest n walk →
        ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true) ∧
      (∀ entry args rel, ctl = .tail entry args rel → ∀ z ∈ args, ∀ r : Root, rangeHeldOk (r, z.2) = true) ∧
      ∀ a ∈ RowEvent.accesses evs, a.kind = .consume → a.updateTarget = false →
        ∀ o, a.place ≠ ⟨.state o, []⟩ := by
  obtain ⟨reach, agree, found, _, share, history, _⟩ := hfrom
  have stack := agree.2 run.2.1 s st found
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, frames] at stack
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := stack
  rw [← frames] at agrees
  have old := ExitOthers.rangesWellFormed_of_frameAgrees agrees
  have inside : ∃ node, b.nodes[j]? = some node := by
    obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point'.symm.trans point))
    have exec := res
    unfold Realized.result at exec
    rw [exec] at hz
    obtain ⟨_, _, node, hat, _, _⟩ := stepRealizes_ok hz
    obtain ⟨b', body', _, atNode, _⟩ := nodeAt?_some hat
    obtain rfl := Option.some.inj (body'.symm.trans body)
    exact ⟨node, atNode⟩
  obtain ⟨node, atNode⟩ := inside
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atNode
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _, store, events := evs, ctl
      reached := reach, running := run, point, body, atNode, state
      out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res
      agrees, shared := Realized.shares_of_running share run point body state, history }
  have ranges : rangesWellFormed store = true :=
    ExitOthers.rangesWellFormed_of_frameAgrees
      (rowEventsAgreeShared C P Ty R m s st f fn j b node a _ store evs ctl reach run point body atNode
        state d.out agrees d.shared history res)
  refine ⟨ranges, fun entry args dests n eq => ?_, ?_, fun entry args rel eq => d.tailRanges eq, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, whole, _⟩ := rowCallArguments d eq
    exact whole
  · rintro entry args dest n walk eq ⟨x, v⟩ mem r
    have plain := StackOrder.arguments d.toRowWhole
    rw [show d.toRowRun.ctl = _ from eq] at plain
    have none : v.targets = none := plain (x, v) mem
    cases v with
    | range _ _ => cases none
    | owned _ => rfl
    | ref _ => rfl
  · intro a mem takes mark o whole
    obtain ⟨x, rfl⟩ := SelectionKept.access_of d.toRowRun mem
    rcases WriteSource.consume_origin d.toRowContext x takes mark with
      ⟨y, root⟩ | ⟨_, _, _, _, _, _, _, _, k, i, place⟩
    · rw [whole] at root
      cases root
    · rw [place] at whole
      have path := congrArg Place.path whole
      simp [Place.below] at path

/-- A share writes the further handle to a binding of its frame. -/
theorem share_own {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {es : List (Ev Ty)} {u : Store} {act : ActId} {o : ObjId} {d : Place}
    {n : P} (h : controlMatches c fn prog nodeOf val st0 es u act (.share o d n) = true) :
    ∃ x p, es.getLast? = some (.handle x p) ∧ d = Place.binding act x := by
  unfold controlMatches at h
  generalize nodeReleases c st0 es = pair at h
  obtain ⟨_, _⟩ := pair
  have last := (Bool.and_eq_true_iff.mp h).2
  split at last
  · rename_i eq
    simp only [Bool.and_eq_true, beq_iff_eq] at last
    exact ⟨_, _, eq, last.1.1⟩
  · cases last

/-- A root that is no constant, that a frame of strand `s` reaches and whose
state the strand holds is nothing another strand reads. -/
private theorem reached_unread (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (ne : t ≠ s) (hother : m.strand? t = some other) (own : f.act.1 = s) {r : Root}
    (within : ExitFacts.accessible f.act r) (held : ExitFacts.stateHeld st.holding r) :
    (∀ c, r ≠ .constant c) → ¬ Readable t other.holding r := by
  intro plain
  cases r with
  | binding b x => exact OwedRetire.own_unread (within.1.trans own) ne
  | constant c => exact (plain c rfl).elim
  | state o => exact (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother o held
  | _ => exact id

/-- What a row's control writes, binds and ends is nothing another strand reads. -/
private theorem unread (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (ne : t ≠ s)
    (hother : m.strand? t = some other) :
    Quiet.Unread (Readable t other.holding) (m.afterRow st.id store evs) f callers ctl ∧
      (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨_, passed, given, handed, _⟩ := row_keeps hfrom run frames res
  obtain ⟨reach, agree, found, _⟩ := hfrom
  have live := run.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have sid : st.id = s := ExitOthers.strand_id found
  have head : f ∈ st.frames := by
    rw [frames]
    exact List.mem_cons_self
  have ids : ∀ g ∈ st.frames, g.act.1 = s := fun g hg => (ExitHistory.frame_ids reach live mem g hg).trans sid
  have origin : f.origin = s := (StackOrder.frameOrigin reach mem f head).trans (ids f head)
  have own : ∀ g ∈ st.frames, ∀ x, ¬ Readable t other.holding (.binding g.act x) :=
    fun g hg _ => OwedRetire.own_unread (ids g hg) ne
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, input, node, hat, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  refine ⟨?_, controlMatches_realizable matched⟩
  constructor
  · exact fun _ _ => own f head
  · exact fun _ _ _ _ x _ => own f head x
  · intro _
    exact OwedRetire.own_unread (a := (f.origin, _)) origin ne
  · intro x named
    rw [Machine.afterRow_counts] at named
    have child : f.origin ++ [(m.counts f.origin).started] = t := named
    have below := (FrameStep.inv_reaches reach.2.2.1 (FrameStep.inv_start R.code)).ids other memT
    rw [ExitOthers.strand_id hother, ← child] at below
    exact Nat.lt_irrefl _ (below f.origin (m.counts f.origin).started (List.prefix_refl _))
  · intro kind named
    rw [Machine.afterRow_counts] at named
    cases kind with
    | shared => exact Hold.unheld reach hother f.origin named
    | _ => exact named
  · rintro kind w v d n rfl
    obtain ⟨x, _, _, _, rfl, _⟩ := WaitingCreate.destination reach run res
    exact own f head x
  · rintro o d n rfl
    obtain ⟨x, _, _, rfl⟩ := share_own matched
    exact own f head x
  · rintro handle d n rfl
    obtain ⟨_, y, _, eq, _⟩ := controlMatches_close matched
    exact ⟨y, eq, own f head y⟩
  · intro _ _ waits d hd plain
    cases callers with
    | nil => exact (waits rfl).elim
    | cons g rest =>
      have stack := agree.2 live s st found
      rw [Strand.awaited_run run.2.2.2.2.1, frames] at stack
      obtain ⟨_, _, _, waiting, _⟩ := stack
      obtain ⟨_, _, _, _, _, _, _, position⟩ := waiting.ready d hd
      rcases typedAt_stack_root (Bool.and_eq_true_iff.mp position).1 with
        ⟨k, hk, x, root⟩ | ⟨c, root⟩ | ⟨o, root⟩ | ⟨x, root⟩
      · rw [root]
        exact own k (by rw [frames]; exact List.mem_cons_of_mem _ hk) x
      · exact (plain c root).elim
      · have held := (stateRootsHeld C P Ty R m s st reach live found f head).1 d hd
        rw [root] at held ⊢
        exact (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother o held
      · have near := (StackOrder.destsBelow reach mem f head d hd).1
        rw [root] at near ⊢
        exact OwedRetire.own_unread (near.1.trans (ids f head)) ne
  · exact passed
  · exact given
  · exact handed
  · rintro d n rfl
    obtain ⟨x, _, _, rfl, _⟩ := controlMatches_input matched
    exact own f head x
  · rintro name args waits d ws n rfl q hq
    exact reached_unread reach live found ne hother (ids f head) (StackOrder.hostPlaces reach run res q hq)
      (StateHeld.host_held atomicStackHolds reach run frames res q hq)

/-- The row of a step, its records and the store it leaves. -/
private theorem row_quiet (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (ne : t ≠ s)
    (hother : m.strand? t = some other) :
    Quiet (Readable t other.holding) m (m.afterRow st.id store evs) := by
  obtain ⟨ranges, _, _, _, spares⟩ := row_keeps hfrom run frames res
  obtain ⟨reach, agree, found, _⟩ := hfrom
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have stack := agree.2 run.2.1 s st found
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, frames] at stack
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := stack
  rw [← frames] at agrees
  have fid : f.act.1 = s :=
    (ExitHistory.frame_ids reach run.2.1 mem f (by rw [frames]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).within
  have outside := ExitSeparate.exit_writes_apart reach run res ⟨fn, j, b, a, point, body, state, agrees⟩ fid within
    ne ((atomicStackHolds C P Ty R m s st reach run.2.1 found).2.2 t other ne hother)
  have exec : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl := res
  obtain ⟨sameStore, records⟩ := ExitSeparate.row_apart exec outside
  have recording := ExitHistory.recording reach
  refine ⟨(Machine.afterRow_record m st.id store evs).trans recording, ?_, ?_, ?_⟩
  · rw [Machine.afterRow_store]
    exact sameStore.act
  · obtain ⟨new, after, kinds⟩ := ExitSeparate.afterRow_new m st.id store evs recording
    refine ⟨new, after, fun e he => ?_⟩
    obtain ⟨ev, hev, kind⟩ := kinds e he
    refine ⟨ExitOthers.evApart_of_rowApart (records ev hev) kind,
      ⟨fun a access takes mark => ?_, fun rs ends => ?_⟩, fun o ends => ?_⟩
    · rw [kind] at access
      cases ev with
      | access b v =>
        simp only [RowEvent.toEvKind, EvKind.access.injEq] at access
        subst access
        exact spares _ (List.mem_filterMap.mpr ⟨_, hev, rfl⟩) takes mark
      | refBind => simp [RowEvent.toEvKind] at access
    · rw [kind] at ends
      cases ev <;> simp [RowEvent.toEvKind] at ends
    · rw [kind] at ends
      cases ev <;> simp [RowEvent.toEvKind] at ends
  · rw [Machine.afterRow_store]
    exact fun _ => ranges

/-- A join uses the shape and results already established on arrival. -/
structure JoinSource (R : Realized C P Ty) (m : Machine P) : Prop where
  names : namesFormed R.prog = true
  record : m.record = true
  shape : Strands.StrandsShape R.tc R.prog R.nodeOf m
  own : Strands.FramesOwn m.strands
  results : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.targets = none

theorem JoinSource.of_reached (reach : R.Reached m) : JoinSource R m := by
  obtain ⟨shape, own⟩ := reached_inv1 reach.1 reach.2.2.1
  exact ⟨(Realized.bodyChecks_of_realizes (R := R) reach.1).names, ExitHistory.recording reach,
    shape, own, StackOrder.result_plain reach⟩

omit [DecidableEq Ty] in
/-- A strand's step at a join, where `Z` names no source binding of the activation
that joins and no binding of the first activation of a strand joined. -/
private theorem joiningApartAt (reach : JoinSource R m) (found : m.strand? s = some st)
    {ids : List StrandId} {next : P} {g : Frame P} {n : Machine P} {e : List Effect}
    (mode : st.mode = .joining ids [] next) (pending : st.pending = [])
    (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next) {Z : Root → Prop}
    (own : ∀ x, machineName x = false → ¬ Z (.binding g.act x)) (ended : ∀ i ∈ ids, ∀ x, ¬ Z (.binding (i, 0) x))
    (step : stepStrand R.code R.env m s = .next n e) : Quiet Z m n := by
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := reach.shape
  have straight : st.redirect = [] := (shape.2.2 st mem).redirect
  have results : ∀ i ∈ ids, ∀ x ∈ m.strands, x.id = i → ∀ d, x.resultTo = some d →
      ¬ Z (d.redirectBy st.reach.redirect).root := by
    intro i hi x hx xid d goes
    have here : Strands.strandAt m.strands i = some x := by
      rw [← xid]
      exact strand?_of_nodup shape.1 hx
    obtain ⟨_, _, _, _, _, body, atNode, _, dest, _⟩ := joins
    have eq : d.redirectBy st.reach.redirect = d := by
      rw [Hold.reach_redirect_nil _ straight]
      first | rfl | simp [Place.redirectBy]
    rw [eq]
    rcases dest with ⟨_, silent⟩ | ⟨name, i', y, last, only, at', result⟩
    · have none := silent i hi
      rw [here] at none
      simp [goes] at none
    · rw [only] at hi
      rw [List.mem_singleton.mp hi] at here
      obtain rfl := Option.some.inj (here.symm.trans at')
      obtain rfl := Option.some.inj (goes.symm.trans result)
      exact own name (ReleaseOwners.event_names reach.names (List.mem_of_getElem? body) _
        (List.mem_of_getElem? atNode) _ (Ev.mem_of_getLast? last) name (by simp [Ev.names]))
  simp only [stepStrand, live, found, going, supplied, pending, mode, Bool.false_eq_true, ↓reduceIte] at step
  split at step
  · cases step
  split at step
  · rename_i m₃ reduced
    split at step
    · rename_i m₄ joined
      cases step
      simp only [reduceCells_nil] at reduced
      cases reduced
      have start : Quiet Z m (m.emit s (ids.map EvKind.join)) := by
        refine (Quiet.refl reach.record).emit s _ fun k hk => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
        exact plain_kind (by simp) (by simp) (by simp)
      have written := start.joined joined
        (by rw [Machine.emit_strands]; exact reach.results)
        (by rw [Machine.emit_strands]; exact results)
      refine Quiet.installed (Quiet.dropped (written.emit s _ fun k hk => ?_) _ ?_) _
      · obtain ⟨b, hb, hk⟩ := List.mem_flatMap.mp hk
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact end_kind (ended i hi) k hk
      · intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact ended i hi
    · cases step
  · cases step

/-- A strand's step at a join, where `Z` names no source binding of the activation
that joins and no binding of the first activation of a strand joined. -/
theorem joining_apart (reach : R.Reached m) (found : m.strand? s = some st)
    {ids : List StrandId} {next : P} {g : Frame P} {n : Machine P} {e : List Effect}
    (mode : st.mode = .joining ids [] next) (pending : st.pending = [])
    (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next) {Z : Root → Prop}
    (own : ∀ x, machineName x = false → ¬ Z (.binding g.act x)) (ended : ∀ i ∈ ids, ∀ x, ¬ Z (.binding (i, 0) x))
    (step : stepStrand R.code R.env m s = .next n e) : Quiet Z m n := by
  exact joiningApartAt (JoinSource.of_reached reach) found mode pending joins own ended step

omit [DecidableEq Ty] in
/-- A strand's step at a join, for a strand that has a frame: the strands
joined have completed and hold none. -/
theorem joiningQuietAt (reach : JoinSource R m) (found : m.strand? s = some st)
    {ids : List StrandId} {next : P} {g : Frame P} {rest : List (Frame P)} {n : Machine P} {e : List Effect}
    (mode : st.mode = .joining ids [] next) (frames : st.frames = g :: rest) (pending : st.pending = [])
    (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next) (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ [])
    (step : stepStrand R.code R.env m s = .next n e) : Quiet (Readable t other.holding) m n := by
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := reach.shape
  have done := Hold.joining_done live found going supplied pending mode step
  have own : g.act.1 = s :=
    (reach.own st mem g (by rw [frames]; exact List.mem_cons_self)).1.trans
      (ExitOthers.strand_id found)
  refine joiningApartAt reach found mode pending joins (fun _ _ => OwedRetire.own_unread own ne) ?_ step
  intro i hi x named
  have eq : i = t := named
  subst eq
  have waits := List.find?_eq_none.mp (show ids.find? _ = none from done) i hi
  simp only [hother] at waits
  have completed : other.completed = true := by simpa using waits
  exact busy ((shape.2.2 other (List.mem_of_find?_eq_some hother)).done completed)

private theorem hostWriteApart {c : C} {env : Env} (reach : Reaches c env (Machine.start c) m)
    (found : m.strand? s = some st) (ne : t ≠ s) (hother : m.strand? t = some other)
    (empty : st.within = []) {act : ActId} (own : act.1 = s) {p : Place}
    (accessible : ExitFacts.accessible act p.root)
    (admitted : ({ kind := .write, place := p } : Access).admitted st.writes = true)
    (plain : ∀ c, p.root ≠ .constant c) : ¬ Readable t other.holding p.root := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  cases root : p.root with
  | binding b x =>
    rw [root] at accessible
    exact OwedRetire.own_unread (accessible.1.trans own) ne
  | constant c => exact (plain c root).elim
  | state o =>
    have writable : o ∈ st.writes := by simpa [Access.admitted, root] using admitted
    have held := StrandReach.writeHolding_sub (r := st.reach) writable
    have here : o ∈ st.holding := by
      unfold Strand.reach at held
      split at held
      · simp [empty] at held
      · exact held
    exact heldApart reach st mem other (List.mem_of_find?_eq_some hother)
      (by rw [ExitOthers.strand_id found, ExitOthers.strand_id hother]; exact Ne.symm ne) o here
  | _ => exact id

/-- A successful resume writes a single owned result at the saved destination. -/
theorem resumeAt {c : C} {env : Env} {e : List Effect}
    (reach : Reaches c env (Machine.start c) m) (record : m.record = true)
    (owners : Strands.FramesOwn m.strands) (straight : st.redirect = []) (empty : st.within = [])
    (found : m.strand? s = some st) (pending : st.pending = [])
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : st.mode = .host k dest writes next produced)
    (vals : env.inputs.hostValues st.origin k writes = true)
    (given : produced = none ∨ produced = some (env.inputs.hostOutcome st.origin k))
    (places : ∃ g rest, st.frames = g :: rest ∧ ∀ q ∈ dest :: writes, ExitFacts.accessible g.act q.root)
    (ne : t ≠ s) (hother : m.strand? t = some other)
    (step : stepStrand c env m s = .next m' e) : Quiet (Readable t other.holding) m m' := by
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  obtain ⟨v, m₁, out, written, rfl⟩ := HostCalls.resume_step live found going supplied pending mode step
  obtain ⟨w, eq⟩ : ∃ w, v = .owned w := by
    rcases given with none' | some'
    · rw [none'] at out
      cases out
    · rw [some'] at out
      cases out
      exact Quiet.owned_of_plain (HostCalls.host_pairs (at' := st.reached) vals).1
  obtain ⟨g, _, frames, within⟩ := places
  have own : g.act.1 = s :=
    (owners st (List.mem_of_find?_eq_some found) g (by rw [frames]; exact List.mem_cons_self)).1.trans
      (ExitOthers.strand_id found)
  rw [eq, Strand.reached_nil straight] at written
  refine Quiet.installed (Quiet.write ((Quiet.refl record).emit s _
    (Quiet.plain_one (plain_kind (by simp) (by simp) (by simp)))) written ?_) _
  exact hostWriteApart (p := dest) reach found ne hother empty own (within dest List.mem_cons_self)
    (Quiet.writeAdmitted written)

/-- A step of a strand that owes nothing. -/
theorem step_quiet (hfrom : R.StepFrom m s st m') (pending : st.pending = []) (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    Quiet (Readable t other.holding) m m' := by
  obtain ⟨reach, _, found, stepped, _⟩ := id hfrom
  obtain ⟨n, e, step, rfl⟩ := ConsumeKeeps.stepBy_commit stepped
  suffices Quiet (Readable t other.holding) m n from this.same rfl rfl rfl
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  rcases shape.mode with mode | ⟨g, rest, ids, next, frames, mode, joins⟩ |
      ⟨g, rest, o, hd, seen, next, frames, mode, _, _⟩ | ⟨g, rest, k, dest, writes, produced, frames, mode⟩
  · rw [stepStrand_row live found going supplied pending mode] at step
    unfold rowStep at step
    rw [show ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach from rfl] at step
    cases frames : st.frames with
    | nil => simp [frames] at step
    | cons f callers =>
      have run : RunningFrame R.code R.env m s st f :=
        ⟨reach.2.2.1, live, found, pending, mode, callers, frames⟩
      have sid : st.id = s := ExitOthers.strand_id found
      cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
      | stuck why => simp [frames, res] at step
      | ok store evs ctl =>
        obtain ⟨un, kind⟩ := unread hfrom run frames res ne hother
        simp only [frames, res] at step
        exact Quiet.control (st := { st with frames := f :: callers, steps := st.steps + 1 })
          (row_quiet hfrom run frames res ne hother) kind shape.redirect un
          (HostCalls.supplied_counts (funext (Machine.afterRow_counts _ _ _ _))
            (HostCalls.supplied_at reach.1 run going res))
          (fun _ _ => ⟨fun b x same => OwedRetire.own_unread (same.trans sid) ne,
            (atomicStackHolds C P Ty R m s st reach live found).2.2 t other ne hother⟩) step
  · exact joiningQuietAt (JoinSource.of_reached reach) found mode frames pending joins ne hother busy step
  · simp only [stepStrand, live, found, going, supplied, pending, mode, Bool.false_eq_true, ↓reduceIte] at step
    exact (Quiet.refl (ExitHistory.recording reach)).guarded step
  · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
    exact resumeAt reach.2.2.1 (ExitHistory.recording reach) (reached_inv1 reach.1 reach.2.2.1).2
      shape.redirect shape.within found pending mode vals given (StackOrder.waitingPlaces reach mem mode)
      ne hother step

omit [DecidableEq Ty] in
/-- A successful host write itself checks state access. Only the
binding bounds and host values need to come from the waiting call. -/
theorem productionAt (reach : Reaches R.code R.env (Machine.start R.code) m)
    (shapes : Strands.StrandsShape R.tc R.prog R.nodeOf m) (owners : Strands.FramesOwn m.strands)
    (waiting : ∀ st ∈ m.strands, ∀ k dest writes next, st.mode = .host k dest writes next none →
      R.env.inputs.hostValues st.origin k writes = true ∧
        ∃ g rest, st.frames = g :: rest ∧ ∀ q ∈ dest :: writes, ExitFacts.accessible g.act q.root)
    (record : m.record = true)
    (step : stepAt R.code R.env m (.host s) = some m') (ne : t ≠ s) (hother : m.strand? t = some other) :
    Quiet (Readable t other.holding) m m' := by
  obtain ⟨st, k, dest, writes, next, n, live, found, going, mode, produced, rfl⟩ := Strands.stepAt_host step
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := shapes.2.2 st mem
  obtain ⟨u, written, rfl⟩ := HostCalls.produce_step produced
  obtain ⟨vals, g, rest, frames, within⟩ := waiting st mem k dest writes next mode
  have own : g.act.1 = s :=
    ((owners st mem g (by rw [frames]; exact List.mem_cons_self)).1).trans
      (ExitOthers.strand_id found)
  have whole : Quiet (Readable t other.holding) m u := by
    refine Quiet.pairsAdmitted ((Quiet.refl record).emit s _
      (Quiet.plain_one (plain_kind (by simp) (by simp) (by simp)))) written (fun z hz => ?_) fun z hz admitted plain => ?_
    · exact Quiet.owned_of_plain ((HostCalls.host_pairs (at' := st.reached) vals).2 z hz)
    · obtain ⟨p, hp, eq⟩ := List.mem_map.mp (List.of_mem_zip (a := z.1) (b := z.2) hz).1
      rw [← eq, Strand.reached_nil shape.redirect] at admitted plain ⊢
      exact hostWriteApart (p := p) reach found ne hother shape.within own
        (within p (List.mem_cons_of_mem _ hp)) admitted plain
  exact (whole.marked.installed
    { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) }).same rfl rfl rfl

/-- The host's production of the outcome strand `s` waits for. -/
theorem production_quiet (reach : R.Reached m) (record : m.record = true)
    (step : stepAt R.code R.env m (.host s) = some m') (ne : t ≠ s) (hother : m.strand? t = some other) :
    Quiet (Readable t other.holding) m m' := by
  obtain ⟨shape, own⟩ := reached_inv1 reach.1 reach.2.2.1
  refine productionAt (R := R) reach.2.2.1 shape own ?_ record step ne hother
  intro st mem k dest writes next mode
  exact ⟨(HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode).1,
    StackOrder.waitingPlaces reach mem mode⟩

/-- The roots a step's events and activations leave alone hold what they held. -/
theorem same_of_quiet {c : C} {env : Env} {Z : Root → Prop} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m') (quiet : Quiet Z m m') :
    SameOn Z m.store m'.store := by
  refine ⟨fun r hr => ?_, fun b x hz => quiet.acts b x hz⟩
  apply Classical.byContradiction
  intro changed
  obtain ⟨new, after, apart⟩ := quiet.events
  have events : stepEvents m m' = new := by
    unfold stepEvents
    rw [after]
    simp
  rcases frameWrites C P c env m m' src ⟨r, []⟩ reach step changed with
    ⟨e, he, a, kind, writes, meets⟩ | ⟨b, x, root, moved⟩
  · rw [events] at he
    have away := (apart e he).1.2.1 a kind (by simpa [Access.writes] using writes)
    have ne : a.place.root ≠ r := by
      rintro rfl
      exact away hr
    rw [ov_overlaps_of_root (y := ⟨r, []⟩) ne] at meets
    cases meets
  · have root : r = .binding b x := root
    subst root
    exact moved (quiet.acts b x hr).symm

/-- The root of a release a strand owes is none another strand can read: a
binding of an activation of its own, or the root of an object whose life has
ended, which no strand holds. -/
theorem release_unread (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st) (ne : t ≠ s)
    (hother : m.strand? t = some other) {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (due : st.pending = .release p walk :: tail) : ¬ Readable t other.holding p.root := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have origin := pendingHeadOrigin C P Ty R m s st _ tail reach live found due
  rcases origin with ⟨k, o, rfl⟩ | ⟨f, callers, frames, x, root, _⟩ | ⟨a, _, own, rfl, _⟩ | ⟨a, x, _, own, root, _⟩
  · cases k with
    | frozen => exact id
    | word => exact id
    | shared =>
      intro held
      obtain ⟨b, here, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
        (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [due]; exact List.mem_cons_self) rfl
      obtain ⟨b', here', alive⟩ :=
        reach.statementsLive other (List.mem_of_find?_eq_some hother) o (Or.inl held)
      obtain rfl := Option.some.inj (here.symm.trans here')
      rw [dead] at alive
      cases alive
  · rw [root]
    exact OwedRetire.own_unread
      ((ExitHistory.frame_ids reach live mem f (by rw [frames]; exact List.mem_cons_self)).trans
        (ExitOthers.strand_id found)) ne
  · exact OwedRetire.own_unread own ne
  · rw [root]
    exact OwedRetire.own_unread own ne

/-- Exactly the queue information needed to protect a different strand. -/
structure PendingApart (s t : StrandId) (st other : Strand P) : Prop where
  delivery : ∀ {o d tail}, st.pending = .endOfLife o (some d) :: tail →
    ∃ a x, d = Place.binding a x ∧ a.1 = s
  release : ∀ {p w tail}, st.pending = .release p w :: tail → ¬ Readable t other.holding p.root
  drop : ∀ {a tail}, st.pending = .drop a :: tail → a.1 = s

theorem pendingApart (reach : R.Reached m) (live : m.ended = none) (found : m.strand? s = some st)
    (ne : t ≠ s) (hother : m.strand? t = some other) : PendingApart s t st other := by
  refine ⟨?_, fun due => release_unread reach live found ne hother due, ?_⟩
  · intro o d tail due
    have receiver : ExitFacts.lifeReceiver R st.frames (some d) tail :=
      pendingHeadOrigin C P Ty R m s st (.endOfLife o (some d)) tail reach live found due
    obtain ⟨f, callers, x, frames, eq⟩ := receiver.root
    exact ⟨f.act, x, eq, (ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) f
      (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)⟩
  · intro a tail due
    exact (pendingHeadOrigin C P Ty R m s st (.drop a) tail reach live found due).2.1

omit [DecidableEq Ty] in
theorem pendingReads {c : C} {env : Env} (step : stepBy c env m s = some m')
    (found : m.strand? s = some st) (pending : st.pending ≠ []) (ne : t ≠ s)
    (hother : m.strand? t = some other) (later : m'.statementsLive)
    (apart : PendingApart s t st other) :
    SameOn (Readable t other.holding) m.store m'.store := by
  cases due : st.pending with
  | nil => exact absurd due pending
  | cons head tail =>
    cases head with
    | endOfLife o receiver =>
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      have store : m'.store = m₁.store := by rw [after]; rfl
      have strands : m'.strands =
          Strands.setL m.strands { st with steps := st.steps + 1, pending := pend ++ tail } := by
        rw [after, ← endOfLife_strands ends]
        rfl
      have sid : st.id = s := ExitOthers.strand_id found
      rw [store]
      refine ⟨fun r hr => StoreSame.endOfLife_same ends fun d to => ?_,
        fun b n _ => by rw [StoreSame.endOfLife_acts ends]⟩
      subst to
      obtain ⟨act, x, rfl, own⟩ := apart.delivery due
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        exact ConsumeKeeps.life_unheld later ends (by rw [after]; rfl) strands
          (fun same => (ne ((ExitOthers.strand_id hother).symm.trans (same.trans sid))).elim)
          (List.mem_of_find?_eq_some hother) hr
      · rintro rfl
        exact hr
      · rintro rfl
        exact hr
      · rintro rfl
        exact OwedRetire.own_unread own ne hr
    | release p walk =>
      have unread := apart.release due
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, put, extends', _⟩ := ConsumeKeeps.release_shape released
      have kept := ConsumeKeeps.Released.of_put put
      have eq : m'.store = store := by
        rw [after]
        exact extends'.store
      rw [eq]
      refine ⟨fun r hr => kept.root r ?_, fun b n _ => by rw [kept.acts]⟩
      rintro rfl
      exact unread hr
    | drop a =>
      have own := apart.drop due
      obtain ⟨X, e, _, _, _, after⟩ := OwedRetire.drop_step_shape step found due
      have eq : m'.store = m.store.dropActivation a := by
        rw [after]
        show ((m.emit s (activationEnd m a)).dropActivation a).store = _
        rw [Machine.dropActivation_store, Machine.emit_store]
      rw [eq]
      refine ⟨fun r hr => RootKept.dropActivation_same m.store a ?_, fun b n hb => ?_⟩
      · rintro x rfl
        exact OwedRetire.own_unread own ne hr
      · have apart : b ≠ a := by
          rintro rfl
          exact OwedRetire.own_unread own ne hb
        show b ∈ m.store.acts.filter (· != a) ↔ _
        simp [apart]


/-- A step of a strand, one it owes included, leaves every root another strand
with a frame can read as it was. What a step owes writes no store, or consumes
a binding of an activation of its own strand, or the root of an object whose
life has ended, which no strand holds. -/
theorem other_reads_kept (hfrom : R.StepFrom m s st m') (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    SameOn (Readable t other.holding) m.store m'.store := by
  obtain ⟨reach, _, found, step, _⟩ := id hfrom
  by_cases pending : st.pending = []
  · exact same_of_quiet (src := .strand s) reach.2.2.1 step (step_quiet hfrom pending ne hother busy)
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  exact pendingReads step found pending ne hother hfrom.next_live (pendingApart reach live found ne hother)

omit [DecidableEq Ty] in
theorem pendingEvents {c : C} {env : Env} (step : stepBy c env m s = some m')
    (found : m.strand? s = some st) (pending : st.pending ≠ []) (ne : t ≠ s)
    (hother : m.strand? t = some other) (later : m'.statementsLive)
    (apart : PendingApart s t st other) (record : m.record = true) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable t other.holding) e := by
  cases due : st.pending with
  | nil => exact absurd due pending
  | cons head tail =>
    cases head with
    | endOfLife o receiver =>
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      cases receiver with
      | none =>
        obtain ⟨new, trace, kinds⟩ := (ConsumeKeeps.endOfLife_shape ends).1.trace record
        exact ⟨new, by rw [after]; exact trace, fun e he =>
          OwedRetire.evApart_of_harmless (d := .word o) (.inl (kinds e he)) id⟩
      | some d =>
        -- the delivery consumes the root of the ended object and writes a binding of its own strand
        obtain ⟨act, x, rfl, own⟩ := apart.delivery due
        obtain ⟨ob, _, _, _, strands, _, traced⟩ := ConsumeKeeps.life_shape ends
        obtain ⟨evs, a, grows, kinds⟩ := traced record
        have sid : st.id = s := ExitOthers.strand_id found
        have unheld : ¬ Readable t other.holding (ob.kind.root o) := by
          cases ob.kind with
          | frozen => exact id
          | word => exact id
          | shared =>
            exact ConsumeKeeps.life_unheld later ends (by rw [after]; rfl)
              (st' := { st with steps := st.steps + 1, pending := pend ++ tail }) (by rw [after, ← strands]; rfl)
              (fun same => (ne ((ExitOthers.strand_id hother).symm.trans (same.trans sid))).elim)
              (List.mem_of_find?_eq_some hother)
        refine ⟨evs ++ [⟨s, .access { kind := .write, place := Place.binding act x }, a, false⟩], ?_, fun e he => ?_⟩
        · rw [show m'.trace = m₁.trace by rw [after]; rfl, grows]
          apply Array.ext'
          simp
        rcases List.mem_append.mp he with he | he
        · have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
          rw [kinds] at kind
          simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
          refine OwedRetire.evApart_of_harmless (d := ob.kind.root o) ?_ unheld
          rcases kind with kind | kind
          · exact .inl (by rw [kind]; trivial)
          · exact .inr (by rw [kind]; exact ⟨rfl, rfl, rfl⟩)
        · rw [List.mem_singleton.mp he]
          refine ⟨fun _ _ _ e => (by cases e), fun w e _ => ?_, fun _ e => (by cases e), fun _ e => (by cases e)⟩
          have e : EvKind.access { kind := .write, place := Place.binding act x } = .access w := e
          cases e
          exact OwedRetire.own_unread own ne
    | release p walk =>
      obtain ⟨m₁, pend, e, released, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, _, extends', _⟩ := ConsumeKeeps.release_shape released
      obtain ⟨new, trace, kinds⟩ := extends'.trace record
      exact ⟨new, by rw [after]; exact trace, fun e he =>
        OwedRetire.evApart_of_harmless (d := p.root) (kinds e he) (apart.release due)⟩
    | drop a =>
      have own := apart.drop due
      obtain ⟨X, e, _, _, _, after⟩ := OwedRetire.drop_step_shape step found due
      obtain ⟨new, trace, kinds⟩ := ExitSeparate.emit_new m s (activationEnd m a) record
      refine ⟨new, by rw [after]; exact trace, fun x hx => ?_⟩
      obtain ⟨roots, eq, mine⟩ := OwedRetire.activationEnd_own (kinds x hx)
      refine ExitOthers.evApart_scopeEnd eq fun r hr => ?_
      obtain ⟨n, rfl⟩ := mine r hr
      exact OwedRetire.own_unread own ne

/-- Nor does such a step add an event that puts a reference into one of these
roots, or that ends a reference through one of them. -/
theorem other_events_apart (hfrom : R.StepFrom m s st m') (ne : t ≠ s)
    (hother : m.strand? t = some other) (busy : other.frames ≠ []) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart (Readable t other.holding) e := by
  obtain ⟨reach, _, found, step, _⟩ := id hfrom
  by_cases pending : st.pending = []
  · obtain ⟨new, trace, apart⟩ := (step_quiet hfrom pending ne hother busy).events
    exact ⟨new, trace, fun e he => (apart e he).1⟩
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  exact pendingEvents step found pending ne hother hfrom.next_live (pendingApart reach live found ne hother)
    (ExitHistory.recording reach)

end

end OtherStrands

end Kernel
