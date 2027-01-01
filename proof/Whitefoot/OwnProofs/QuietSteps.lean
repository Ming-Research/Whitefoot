module

public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.ExitHoldWait
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.RowAgrees
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.OwnProofs.StateHeld
public import Whitefoot.OwnProofs.Suspended
public import Whitefoot.OwnProofs.TailArguments
public import Whitefoot.OwnProofs.WriteSource

/-!
# Steps apart from a set of roots (#1514)

A step leaves the roots a set `Z` names alone where it binds, writes, consumes
and ends none of them (`Quiet`). Whether it does is read off the row it takes
and the control after it, or off what its strand owes: the statements here
take what is known of `Z` as premises (`Unread`, `step_apart`, `owed_apart`).
`OtherStrands.lean` applies them to the roots another strand can read, and
`FrozenFrames.lean` to the frozen values stored handles name.
-/

@[expose] public section


namespace Kernel

namespace OwedRetire

open StrandLocal

/-- The events of a release are apart from every root but the one it consumes. -/
theorem evApart_of_harmless {Z : Root → Prop} {d : Root} {e : Event} (h : ConsumeKeeps.Harmless d e)
    (hd : ¬ Z d) : EvApart Z e := by
  have h' : ConsumeKeeps.InertKind e.kind ∨ ConsumeKeeps.ConsumeKind d e.kind := h
  refine ⟨fun q ts b hk => ?_, fun a hk _ hz => ?_, fun rs hk => ?_, fun o hk => ?_,
    fun w hk => by rw [hk] at h'; exact (h'.elim id id : False).elim⟩
  · rw [hk] at h'
    exact (h'.elim id id : False).elim
  · rw [hk] at h'
    rcases h' with h' | h'
    · exact h'
    · obtain ⟨_, _, hr⟩ := h'
      exact hd (hr ▸ hz)
  · rw [hk] at h'
    exact (h'.elim id id : False).elim
  · rw [hk] at h'
    exact (h'.elim id id : False).elim

/-- The scope end of a retiring activation names bindings of it only. -/
theorem activationEnd_own {P : Type} {m : Machine P} {act : ActId} {k : EvKind}
    (h : k ∈ activationEnd m act) :
    ∃ roots, k = .scopeEnd roots ∧ ∀ r ∈ roots, ∃ n, r = .binding act n := by
  unfold activationEnd at h
  generalize hl : (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = l at h
  cases l with
  | nil => cases h
  | cons r0 rs =>
    refine ⟨r0 :: rs, List.mem_singleton.mp h, fun r hr => ?_⟩
    rw [← hl] at hr
    obtain ⟨n, e, _⟩ := (SameOn.mem_activationRoots m.store act r).mp (List.mem_filter.mp hr).1
    exact ⟨n, e⟩

/-- The step that retires an activation: the activation's end and its removal,
and the strand after it, with the frames and the mode it had and the rest of
what it owed. -/
theorem drop_step_shape {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {a : ActId} {tail : List Pending} (hstep : stepBy c env m s = some m')
    (hst : m.strand? s = some st) (hp : st.pending = Pending.drop a :: tail) :
    ∃ (X : Strand P) (e : List Effect), X.id = s ∧ X.frames = st.frames ∧
      (X.pending = tail ∧ X.mode = st.mode) ∧ m' = commit (((m.emit s (activationEnd m a)).dropActivation a).setStrand X) e := by
  obtain ⟨n, e, hs, hm'⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, ⟨st0, hst0, hc⟩, hx⟩ := stepStrand_next_shape hs
  have e0 : st0 = st := Option.some.inj (hst0.symm.trans hst)
  subst e0
  have hid : st0.id = s := strand?_id hst
  rw [stepStrand_pending hend hst hc hx hp] at hs
  simp only [pendingStep] at hs
  split at hs
  · cases hs
  · injection hs with h1 h2
    subst h1
    rw [hid] at hm'
    refine ⟨_, e, ?_, ?_, ⟨?_, ?_⟩, hm'⟩ <;> rfl

end OwedRetire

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
    (∀ rs, k = .scopeEnd rs → ∀ x ∈ rs, ¬ Z x)) ∧ SparesStates k ∧ (∀ o, k ≠ .atomicEnd o) ∧
    ∀ w, k = .window w → ∀ r ∈ w.holders, ¬ Z r

/-- An event apart from the roots `Z` names, which takes no object's state away
whole, and completes a statement only as a strand whose bindings `Z` does not
name. -/
def EventApart (Z : Root → Prop) (e : Event) : Prop :=
  EvApart Z e ∧ SparesStates e.kind ∧ ∀ o, e.kind = .atomicEnd o → ∀ a x, a.1 = e.strand → ¬ Z (.binding a x)

variable {Z : Root → Prop}

private theorem eventApart_of_kind {e : Event} (h : KindApart Z e.kind) : EventApart Z e :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2, fun o ends => (h.2.2.1 o ends).elim, h.2.2.2⟩, h.2.1,
    fun o ends => (h.2.2.1 o ends).elim⟩

theorem plain_kind {k : EvKind} (bind : ∀ q ts b, k ≠ .refBind q ts b) (access : ∀ a, k ≠ .access a)
    (scope : ∀ rs, k ≠ .scopeEnd rs) (completes : ∀ o, k ≠ .atomicEnd o := by simp)
    (windows : ∀ w, k ≠ .window w := by simp) : KindApart Z k :=
  ⟨⟨fun q ts b h => (bind q ts b h).elim, fun a h => (access a h).elim, fun rs h => (scope rs h).elim⟩,
    ⟨fun a h => (access a h).elim, fun rs h => (scope rs h).elim⟩, completes,
    fun w h => (windows w h).elim⟩

private theorem access_kind {a : Access} (h : a.kind ≠ .read → ¬ Z a.place.root) (stays : a.kind ≠ .consume) :
    KindApart Z (.access a) := by
  refine ⟨⟨fun _ _ _ e => (by cases e), fun b e => ?_, fun _ e => (by cases e)⟩, ⟨fun b e => ?_,
    fun _ e => (by cases e)⟩, fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · cases e
    exact h
  · cases e
    exact fun takes => (stays takes).elim

private theorem scope_kind {rs : List Root} (h : ∀ x ∈ rs, ¬ Z x) (states : ∀ x ∈ rs, ∀ o, x ≠ Root.state o) :
    KindApart Z (.scopeEnd rs) := by
  refine ⟨⟨fun _ _ _ e => (by cases e), fun _ e => (by cases e), fun ss e => ?_⟩, ⟨fun _ e => (by cases e),
    fun ss e => ?_⟩, fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · cases e
    exact h
  · cases e
    exact fun o mem => states _ mem o rfl

theorem bind_kind {act : ActId} {args : List (String × Held)} (h : ∀ x, ¬ Z (.binding act x)) :
    ∀ k ∈ bindEvents act args, KindApart Z k := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, eq⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  refine ⟨⟨fun q us b e => ?_, fun _ e => (by cases e), fun _ e => (by cases e)⟩, ⟨fun _ e => (by cases e),
    fun _ e => (by cases e)⟩, fun _ e => (by cases e), fun _ e => (by cases e)⟩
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

theorem owned_of_plain {v : Held} (h : v.targets = none) : ∃ w, v = .owned w := by
  cases v with
  | owned w => exact ⟨w, rfl⟩
  | ref _ => cases h
  | range _ _ => cases h

theorem pairs (h : Quiet Z a m) {xs : List (Place × Held)} (ok : writePairs m y holding xs = .ok n)
    (owned : ∀ z ∈ xs, ∃ v, z.2 = .owned v)
    (unread : ∀ z ∈ xs, (∀ c, z.1.root ≠ .constant c) → ¬ Z z.1.root) : Quiet Z a n := by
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
      exact ih (h.write written (unread _ List.mem_cons_self)) ok
        (fun z hz => owned z (List.mem_cons_of_mem _ hz)) (fun z hz => unread z (List.mem_cons_of_mem _ hz))
    · cases ok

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

theorem plain_one {k : EvKind} (h : KindApart Z k) : ∀ x ∈ [k], KindApart Z x := by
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
          fun _ e => (by cases e)⟩, fun _ e => (by cases e), fun _ e => (by cases e)⟩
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
      refine ⟨⟨nofun, nofun, nofun, fun o' eq => ?_, nofun⟩, ⟨nofun, nofun⟩, fun _ _ b x same => own b x same⟩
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
          refine ⟨fun q ts b eq => ?_, fun a eq => ?_, fun rs eq => ?_, fun x eq => ?_, fun w eq => ?_⟩
          · rw [kind] at eq; cases eq
          · rw [kind] at eq; cases eq
          · rw [kind] at eq; cases eq
          · rw [kind] at eq
            cases eq
            exact states o List.mem_cons_self
          · rw [kind] at eq; cases eq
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
  started : ∀ entry args dest next walk, ctl = .start entry args dest next walk → ∀ x, ¬ Z (.binding (f.origin ++ [(m.counts f.origin).started], 0) x)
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
    · exact (h.bound (f.origin ++ [(m.counts f.origin).started], 0) args (un.started _ _ _ _ _ rfl)
        (un.given _ _ _ _ _ rfl)).same rfl rfl rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact plain_kind (by simp) (by simp) (by simp)
      · exact bind_kind (un.started _ _ _ _ _ rfl) k hk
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
      refine Quiet.same (m := ({ m with ended := some [status] } : Machine P).emit st.id
        [.hostCall name args (m.counts f.origin).hostCalls, .ended]) ?_ rfl rfl rfl
      refine Quiet.emit (m := { m with ended := some [status] }) (h.same rfl rfl rfl) _ _ fun k hk => ?_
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
variable {C Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s t : StrandId} {st other : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- A row keeps every range reference well formed, those a self-tail transfer passes too, and
moves no object's state away whole: it takes values from bindings of its
activation and from slots of a window. -/
theorem row_keeps (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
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
      out := SeqRun.outAt_of (R := R) body (pass.atNode lt).after, result := res
      agrees, shared := SeqRun.shares_of_running share run point body state, history }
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
    rcases WriteSource.consume_origin d.toRowContext.toInput x takes mark with
      ⟨y, root⟩ | ⟨_, _, _, _, _, _, _, _, k, i, place⟩
    · rw [whole] at root
      cases root
    · rw [place] at whole
      have path := congrArg Place.path whole
      simp [Place.below] at path

/-- The control of a realized row is one the machine has a step for. -/
theorem row_realizable (reach : R.Reached m) (run : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) : (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hz
  simp only [stepActs, Bool.and_eq_true] at acts
  exact controlMatches_realizable acts.2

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

/-- A row's records and the store it leaves are quiet where the row leaves the
activations `Z` names and its records are apart from the roots it names. -/
theorem row_apart (hfrom : R.StepFrom m s st m') (run : R.Running m s st f)
    (frames : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) {Z : Root → Prop}
    (acts : ∀ b x, Z (.binding b x) → (b ∈ store.acts ↔ b ∈ m.store.acts)) (records : ∀ ev ∈ evs, ExitSeparate.RowApart Z ev) :
    Quiet Z m (m.afterRow st.id store evs) := by
  obtain ⟨ranges, _, _, _, spares⟩ := row_keeps hfrom run frames res
  have recording := ExitHistory.recording hfrom.1
  refine ⟨(Machine.afterRow_record m st.id store evs).trans recording, ?_, ?_, ?_⟩
  · rw [Machine.afterRow_store]
    exact acts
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

/-- A strand's step at a join, where `Z` names no source binding of the activation
that joins and no binding of the first activation of a strand joined. -/
theorem joining_apart (reach : R.Reached m) (found : m.strand? s = some st)
    {ids : List StrandId} {next : P} {g : Frame P} {n : Machine P} {e : List Effect}
    (mode : st.mode = .joining ids [] next) (pending : st.pending = [])
    (joins : Strands.Joining R.tc R.prog R.nodeOf m.strands g ids next) {Z : Root → Prop}
    (own : ∀ x, machineName x = false → ¬ Z (.binding g.act x)) (ended : ∀ i ∈ ids, ∀ x, ¬ Z (.binding (i, 0) x))
    (step : stepStrand R.code R.env m s = .next n e) : Quiet Z m n := by
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have shape := (reached_inv1 reach.1 reach.2.2.1).1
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
      obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
      exact own name (ReleaseOwners.event_names names (List.mem_of_getElem? body) _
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
        refine (Quiet.refl (ExitHistory.recording reach)).emit s _ fun k hk => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
        exact plain_kind (by simp) (by simp) (by simp)
      have written := start.joined joined
        (by rw [Machine.emit_strands]; exact StackOrder.result_plain reach)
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

/-- A step of a strand that owes nothing is apart from the roots `Z` names where
its row and the control after it are (`row`), a completed statement's strand and
states are none of them (`completes`), nor the bindings a join ends or writes
(`joins`), nor the place of a host's outcome (`resumes`). -/
theorem step_apart (hfrom : R.StepFrom m s st m') (pending : st.pending = []) {Z : Root → Prop}
    (row : ∀ f callers store evs ctl, R.Running m s st f → st.frames = f :: callers →
      R.result m st f = .ok store evs ctl →
      (∀ entry args dest next walk, ctl = .start entry args dest next walk →
        R.order.home (f.origin ++ [(m.counts f.origin).started]) = f.origin ++ [(m.counts f.origin).started]) →
      Quiet Z m (m.afterRow st.id store evs) ∧ Quiet.Unread Z (m.afterRow st.id store evs) f callers ctl)
    (completes : (∀ b x, R.order.home b.1 = s → ¬ Z (.binding b x)) ∧ ∀ o ∈ st.holding, ¬ Z (.state o))
    (joins : ∀ g rest ids next, st.frames = g :: rest → st.mode = .joining ids [] next →
      (∀ n e, stepStrand R.code R.env m s = .next n e → ∀ i ∈ ids, ∀ x, ¬ Z (.binding (i, 0) x)))
    (resumes : ∀ k dest writes next produced, st.mode = .host k dest writes next produced →
      (∀ c, dest.root ≠ .constant c) → ¬ Z dest.root) : Quiet Z m m' := by
  obtain ⟨reach, _, found, stepped, _⟩ := id hfrom
  obtain ⟨n, e, step, rfl⟩ := ConsumeKeeps.stepBy_commit stepped
  suffices Quiet Z m n from this.same rfl rfl rfl
  have whole := step
  obtain ⟨live, ⟨st', found', going⟩, supplied⟩ := stepStrand_next_shape step
  obtain rfl := Option.some.inj (found.symm.trans found')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have sid : st.id = s := ExitOthers.strand_id found
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
  rcases shape.mode with mode | ⟨g, rest, ids, next, frames, mode, joined⟩ |
      ⟨g, rest, o, hd, seen, next, frames, mode, _, _⟩ | ⟨g, rest, k, dest, writes, produced, frames, mode⟩
  · rw [stepStrand_row live found going supplied pending mode] at step
    unfold rowStep at step
    rw [show ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach from rfl] at step
    cases frames : st.frames with
    | nil => simp [frames] at step
    | cons f callers =>
      cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
      | stuck why => simp [frames, res] at step
      | ok store evs ctl =>
        have run : R.Running m s st f :=
          ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm supplied⟩, live, found, pending, mode, callers, frames⟩
        simp only [frames, res] at step
        replace step := reach.plain run frames step
        obtain ⟨quiet, un⟩ := row f callers store evs ctl run frames res fun entry args dest next walk starts => by
          subst starts
          have started : R.order.home (f.origin ++ [((m.afterRow st.id store evs).counts f.origin).started]) =
              f.origin ++ [((m.afterRow st.id store evs).counts f.origin).started] :=
            Strands.started_home step fun _ mem => hfrom.next_reached.2.2.1.home mem
          rwa [Machine.afterRow_counts] at started
        exact Quiet.control (st := { st with frames := f :: callers, steps := st.steps + 1 })
          quiet (row_realizable reach run res) shape.redirect un
          (HostCalls.supplied_counts (funext (Machine.afterRow_counts _ _ _ _))
            (HostCalls.supplied_at reach.1 run going res))
          (fun _ _ => ⟨fun b x same => completes.1 b x (by rw [same, reach.2.2.1.home mem, sid]), completes.2⟩) step
  · have own : R.order.home g.act.1 = s := (ExitHistory.frame_ids reach live mem g (by rw [frames]; exact List.mem_cons_self)).trans sid
    exact joining_apart reach found mode pending joined (fun x _ => completes.1 _ x own)
      (joins g rest ids next frames mode n e whole) step
  · simp only [stepStrand, live, found, going, supplied, pending, mode, Bool.false_eq_true, ↓reduceIte] at step
    exact (Quiet.refl (ExitHistory.recording reach)).guarded step
  · obtain ⟨vals, given⟩ := HostCalls.supplied_waiting reach.1 reach.2.2.1 mem mode
    obtain ⟨v, m₁, out, written, rfl⟩ := HostCalls.resume_step live found going supplied pending mode step
    obtain ⟨w, eq⟩ : ∃ w, v = .owned w := by
      rcases given with none' | some'
      · rw [none'] at out
        cases out
      · rw [some'] at out
        cases out
        exact Quiet.owned_of_plain (HostCalls.host_pairs (at' := st.reached) vals).1
    rw [eq, Strand.reached_nil shape.redirect] at written
    exact Quiet.installed (Quiet.write ((Quiet.refl (ExitHistory.recording reach)).emit s _
      (Quiet.plain_one (plain_kind (by simp) (by simp) (by simp)))) written (resumes _ _ _ _ _ mode)) _

/-- What a step that a strand owes adds to the trace is apart from the roots `Z`
names, where the root of a release is none of them (`released`), nor a binding of
an activation that ends (`dropped`), nor a root of an object whose life ends
(`ended`) or a binding of the frame its state goes to (`taken`). -/
theorem owed_apart (hfrom : R.StepFrom m s st m') (pending : st.pending ≠ []) {Z : Root → Prop}
    (released : ∀ p walk tail, st.pending = .release p walk :: tail → ¬ Z p.root)
    (dropped : ∀ a tail, st.pending = .drop a :: tail → ∀ x, ¬ Z (.binding a x))
    (ended : ∀ o recv tail, st.pending = .endOfLife o recv :: tail → ∀ k : ObjKind, ¬ Z (k.root o))
    (taken : ∀ f callers, st.frames = f :: callers → ∀ x, ¬ Z (.binding f.act x)) :
    ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧ ∀ e ∈ new, EvApart Z e := by
  obtain ⟨reach, _, found, step, _⟩ := id hfrom
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  have record := ExitHistory.recording reach
  cases due : st.pending with
  | nil => exact absurd due pending
  | cons head tail =>
    have origin := pendingHeadOrigin C P Ty R m s st head tail reach live found due
    cases head with
    | endOfLife o receiver =>
      obtain ⟨m₁, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape step found due
      cases receiver with
      | none =>
        obtain ⟨new, trace, kinds⟩ := (ConsumeKeeps.endOfLife_shape ends).1.trace record
        exact ⟨new, by rw [after]; exact trace, fun e he =>
          OwedRetire.evApart_of_harmless (d := .word o) (.inl (kinds e he)) (ended o _ tail due .word)⟩
      | some d =>
        -- the delivery consumes the root of the ended object and writes a binding of its own strand
        have from_ : ExitFacts.lifeReceiver R st.frames (some d) tail := origin
        obtain ⟨f, callers, x, frames, rfl⟩ := from_.root
        obtain ⟨ob, _, _, _, _, _, traced⟩ := ConsumeKeeps.life_shape ends
        obtain ⟨evs, a, grows, kinds⟩ := traced record
        refine ⟨evs ++ [⟨s, .access { kind := .write, place := Place.binding f.act x }, a, false⟩], ?_, fun e he => ?_⟩
        · rw [show m'.trace = m₁.trace by rw [after]; rfl, grows]
          apply Array.ext'
          simp
        rcases List.mem_append.mp he with he | he
        · have kind := List.mem_map_of_mem (f := fun e : Event => e.kind) he
          rw [kinds] at kind
          simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
          refine OwedRetire.evApart_of_harmless (d := ob.kind.root o) ?_ (ended o _ tail due ob.kind)
          rcases kind with kind | kind
          · exact .inl (by rw [kind]; trivial)
          · exact .inr (by rw [kind]; exact ⟨rfl, rfl, rfl⟩)
        · rw [List.mem_singleton.mp he]
          refine ⟨fun _ _ _ e => (by cases e), fun w e _ => ?_, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e)⟩
          have e : EvKind.access { kind := .write, place := Place.binding f.act x } = .access w := e
          cases e
          exact taken f callers frames x
    | release p walk =>
      obtain ⟨m₁, pend, e, release, after⟩ := ConsumeKeeps.release_step_shape step found due
      obtain ⟨store, _, extends', _⟩ := ConsumeKeeps.release_shape release
      obtain ⟨new, trace, kinds⟩ := extends'.trace record
      exact ⟨new, by rw [after]; exact trace, fun e he =>
        OwedRetire.evApart_of_harmless (d := p.root) (kinds e he) (released p walk tail due)⟩
    | drop a =>
      obtain ⟨X, e, _, _, _, after⟩ := OwedRetire.drop_step_shape step found due
      obtain ⟨new, trace, kinds⟩ := ExitSeparate.emit_new m s (activationEnd m a) record
      refine ⟨new, by rw [after]; exact trace, fun x hx => ?_⟩
      obtain ⟨roots, eq, mine⟩ := OwedRetire.activationEnd_own (kinds x hx)
      refine ExitOthers.evApart_scopeEnd eq fun r hr => ?_
      obtain ⟨n, rfl⟩ := mine r hr
      exact dropped a tail due n

end

end OtherStrands

end Kernel
