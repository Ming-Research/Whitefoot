module

public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.HandleOrder
public import Whitefoot.OwnProofs.HandleCount

/-! # The places a step puts a handle in and takes it from (#1949)

`Edit` relates two stores and the kinds of the events made between them, for
the handles of one object: a place holds such a handle after them because it
did before, because a write among them covers it, or because the step began
its activation; and it stops holding one because an access among them writes
it, or because the step ended its activation. `placed` proves it of every step
by the walk over the step function (`StepWalk`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HandleSteps

open FrameStep

/-! ## Two stores and the events between them -/

/-- Place `p` holds a handle to `o`. -/
abbrev In (t : Store) (p : Place) (o : ObjId) : Prop := t.get? p = some (.owned (.handle o))

/-- A write among `ks` covers `p`. -/
def Wrote (ks : List EvKind) (p : Place) : Prop :=
  ∃ a, EvKind.access a ∈ ks ∧ a.kind = .write ∧ a.place.covers p = true

/-- An access among `ks` that writes covers `p`. -/
def Took (ks : List EvKind) (p : Place) : Prop :=
  ∃ a, EvKind.access a ∈ ks ∧ a.writes = true ∧ a.place.covers p = true

theorem Wrote.left {ks ls : List EvKind} {p : Place} (h : Wrote ks p) : Wrote (ks ++ ls) p := by
  obtain ⟨a, mem, r⟩ := h
  exact ⟨a, List.mem_append_left _ mem, r⟩

theorem Wrote.right {ks ls : List EvKind} {p : Place} (h : Wrote ls p) : Wrote (ks ++ ls) p := by
  obtain ⟨a, mem, r⟩ := h
  exact ⟨a, List.mem_append_right _ mem, r⟩

theorem Wrote.took {ks : List EvKind} {p : Place} (h : Wrote ks p) : Took ks p := by
  obtain ⟨a, mem, k, r⟩ := h
  exact ⟨a, mem, by simp [Access.writes, k], r⟩

/-- How the places that hold a handle to `o` differ between the stores `t` and
`t'`, the events of kinds `ks` being made between them. `F` holds of the
places of an activation begun meanwhile, and `G` of those of one ended. -/
structure Edit (o : ObjId) (F G : Place → Prop) (t t' : Store) (ks : List EvKind) : Prop where
  gain : ∀ p, In t' p o → In t p o ∨ Wrote ks p ∨ F p
  lose : ∀ p, In t p o → In t' p o ∨ Took ks p ∨ G p
  /-- A place taken holds a handle again only where one is put there. -/
  used : ∀ p, Took ks p → In t' p o → Wrote ks p ∨ F p

namespace Edit

variable {o : ObjId} {F G : Place → Prop} {t t' u v : Store} {ks ls : List EvKind} {q : Place}

theorem trans (e : Edit o F G t u ks) (f : Edit o F G u v ls) : Edit o F G t v (ks ++ ls) := by
  refine ⟨fun p h => ?_, fun p h => ?_, fun p took h => ?_⟩
  · rcases f.gain p h with h | h | h
    · rcases e.gain p h with h | h | h
      · exact .inl h
      · exact .inr (.inl h.left)
      · exact .inr (.inr h)
    · exact .inr (.inl h.right)
    · exact .inr (.inr h)
  · rcases e.lose p h with h | ⟨a, mem, r⟩ | h
    · rcases f.lose p h with h | ⟨a, mem, r⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨a, List.mem_append_right _ mem, r⟩)
      · exact .inr (.inr h)
    · exact .inr (.inl ⟨a, List.mem_append_left _ mem, r⟩)
    · exact .inr (.inr h)
  · obtain ⟨a, mem, r⟩ := took
    rcases List.mem_append.mp mem with mem | mem
    · rcases f.gain p h with h | h | h
      · exact (e.used p ⟨a, mem, r⟩ h).imp Wrote.left id
      · exact .inl h.right
      · exact .inr h
    · exact (f.used p ⟨a, mem, r⟩ h).imp Wrote.right id

/-- The store stays, and no access among the events takes a value. -/
theorem still (h : ∀ a, EvKind.access a ∈ ks → a.writes = true → a.kind = .write) :
    Edit o F G t t ks :=
  ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ ⟨a, mem, w, c⟩ _ => .inl ⟨a, mem, h a mem w, c⟩⟩

theorem quiet (h : ∀ k ∈ ks, k.writes = false) : Edit o F G t t ks :=
  still fun a mem w => by
    have no : a.writes = false := h _ mem
    rw [w] at no
    cases no

/-- A write of `q` leaves the handles at the places it does not cover. -/
theorem apart {w : Option Held} {p : Place} (put : t.put q w = some t') (away : q.covers p ≠ true) :
    In t' p o ↔ In t p o := by
  have e := PlaceFrame.put_held put away
  constructor
  · intro h
    unfold In at h ⊢
    rw [h] at e
    cases g : t.get? p with
    | none =>
      rw [g] at e
      cases e
    | some x =>
      rw [g] at e
      have e' : Held.shape (.owned (.handle o)) = x.shape := Option.some.inj e
      exact congrArg some (PlaceFrame.shape_whole (e'.symm.trans rfl))
  · intro h
    unfold In at h ⊢
    rw [h] at e
    cases g : t'.get? p with
    | none =>
      rw [g] at e
      cases e
    | some x =>
      rw [g] at e
      have e' : x.shape = Held.shape (.owned (.handle o)) := Option.some.inj e
      exact congrArg some (PlaceFrame.shape_whole (e'.trans rfl))

/-- A write of `q`, of which the events tell. -/
theorem wrote {w : Option Held} (put : t.put q w = some t')
    (made : ∃ a, EvKind.access a ∈ ks ∧ a.kind = .write ∧ a.place = q)
    (only : ∀ a, EvKind.access a ∈ ks → a.writes = true → a.place = q) : Edit o F G t t' ks := by
  obtain ⟨a, mem, k, rfl⟩ := made
  have covered : ∀ p, a.place.covers p = true → Wrote ks p := fun p c => ⟨a, mem, k, c⟩
  refine ⟨fun p h => ?_, fun p h => ?_, fun p took _ => ?_⟩
  · by_cases c : a.place.covers p = true
    · exact .inr (.inl (covered p c))
    · exact .inl ((apart put c).mp h)
  · by_cases c : a.place.covers p = true
    · exact .inr (.inl (covered p c).took)
    · exact .inl ((apart put c).mpr h)
  · obtain ⟨b, mem', w', c⟩ := took
    rw [only b mem' w'] at c
    exact .inl (covered p c)

/-- A place under one that holds no value holds none. -/
theorem none_under {p : Place} (none : t.get? q = none) (c : q.covers p = true) : ¬ In t p o := by
  obtain ⟨root, d, path⟩ := ov_covers_iff.mp c
  intro h
  have e := StorePut.get?_append t q d
  rw [none, path, ← root] at e
  unfold In at h
  have h' : t.get? ⟨p.root, p.path⟩ = some (.owned (.handle o)) := h
  rw [e] at h'
  cases d <;> cases h'

/-- The consumption of `q`, of which the events tell. -/
theorem consumed (put : t.put q none = some t')
    (made : ∃ a, EvKind.access a ∈ ks ∧ a.writes = true ∧ a.place = q)
    (only : ∀ a, EvKind.access a ∈ ks → a.writes = true → a.place = q) : Edit o F G t t' ks := by
  obtain ⟨a, mem, k, rfl⟩ := made
  have empty := StateProof.get?_put_self put
  refine ⟨fun p h => ?_, fun p h => ?_, fun p took h => ?_⟩
  · by_cases c : a.place.covers p = true
    · exact absurd h (none_under empty c)
    · exact .inl ((apart put c).mp h)
  · by_cases c : a.place.covers p = true
    · exact .inr (.inl ⟨a, mem, k, c⟩)
    · exact .inl ((apart put c).mpr h)
  · obtain ⟨b, mem', w', c⟩ := took
    rw [only b mem' w'] at c
    exact absurd h (none_under empty c)

theorem in_root {p : Place} (h : In t p o) : (t.root? p.root).isSome = true := by
  cases r : t.root? p.root with
  | some _ => rfl
  | none =>
    unfold In at h
    rw [get?_of_root?_none r] at h
    cases h

/-- An activation the store did not have begins. -/
theorem bind {act : ActId} (args : List (String × Held)) (bound : FrameStep.Bound t) (new : act ∉ t.acts)
    (fresh : ∀ p n, p.root = .binding act n → F p) (h : ∀ k ∈ ks, k.writes = false) :
    Edit o F G t (bindArgs t act args) ks := by
  have other : ∀ p : Place, (∀ n, p.root ≠ .binding act n) →
      ((bindArgs t act args).get? p = t.get? p) := fun p ne =>
    get?_of_root ((bindArgs_roots t act args).2 _ ne)
  have none' : ∀ p, Took ks p → False := by
    rintro p ⟨a, mem, w, _⟩
    have no : a.writes = false := h _ mem
    rw [w] at no
    cases no
  refine ⟨fun p i => ?_, fun p i => ?_, fun p took _ => (none' p took).elim⟩
  · by_cases b : ∃ n, p.root = .binding act n
    · obtain ⟨n, e⟩ := b
      exact .inr (.inr (fresh p n e))
    · refine .inl ?_
      unfold In at i ⊢
      rw [other p fun n e => b ⟨n, e⟩] at i
      exact i
  · by_cases b : ∃ n, p.root = .binding act n
    · obtain ⟨n, e⟩ := b
      have some' := in_root i
      rw [e] at some'
      exact absurd (bound act n some') new
    · refine .inl ?_
      unfold In at i ⊢
      rw [other p fun n e => b ⟨n, e⟩]
      exact i

/-- An activation ends. -/
theorem drop {act : ActId} (gone : ∀ p n, p.root = .binding act n → In t p o → G p) :
    Edit o F G t (t.dropActivation act) [] := by
  refine ⟨fun p i => ?_, fun p i => ?_, fun _ ⟨_, mem, _⟩ _ => by cases mem⟩
  · by_cases b : ∃ n, p.root = .binding act n
    · obtain ⟨n, e⟩ := b
      have some' := in_root i
      rw [e, root?_drop_self] at some'
      cases some'
    · refine .inl ?_
      unfold In at i ⊢
      rw [get?_of_root (root?_drop_other t act fun n e => b ⟨n, e⟩)] at i
      exact i
  · by_cases b : ∃ n, p.root = .binding act n
    · obtain ⟨n, e⟩ := b
      exact .inr (.inr (gone p n e i))
    · refine .inl ?_
      unfold In at i ⊢
      rw [get?_of_root (root?_drop_other t act fun n e => b ⟨n, e⟩)]
      exact i

theorem stamped (w : WindowStamp) {es : List RowEvent}
    (e : Edit o F G t u (es.map RowEvent.toEvKind)) : Edit o F G t u (w.kinds es) := by
  have wrote : ∀ p, Wrote (es.map RowEvent.toEvKind) p → Wrote (w.kinds es) p := by
    rintro p ⟨a, mem, hw, covers⟩
    exact ⟨w.access a, w.of_raw mem, hw, covers⟩
  refine ⟨fun p h => (e.gain p h).imp id (Or.imp (wrote p) id), ?_, ?_⟩
  · intro p h
    refine (e.lose p h).imp id (Or.imp ?_ id)
    rintro ⟨a, mem, hw, covers⟩
    exact ⟨w.access a, w.of_raw mem, hw, covers⟩
  · rintro p ⟨a, mem, hw, covers⟩ h
    obtain ⟨raw, hr, rfl⟩ := w.mem.mp mem
    obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp hr
    apply Or.imp (wrote p) id
    apply e.used p _ h
    cases x <;> cases eq
    exact ⟨_, List.mem_map.mpr ⟨_, hx, rfl⟩, hw, covers⟩

end Edit

/-- A place that holds a handle lies in a root whose value's release does
work. -/
theorem In.work {t : Store} {p : Place} {o : ObjId} (h : In t p o) :
    ∃ w, (p.root, w) ∈ t.roots ∧ w.releaseWork = true := by
  obtain ⟨w, mem, has⟩ := Store.handleAtRoot h (o := o) (by simp [Held.handleList, Owned.handles])
  refine ⟨w, mem, ?_⟩
  cases r : w.releaseWork with
  | true => rfl
  | false =>
    rw [HandleCount.no_held_handles r] at has
    cases has

theorem ofWrite_only {a b : Access} {p : Place} {v : Held} (h : EvKind.access b ∈ EvKind.ofWrite a p v) :
    b = a := by
  rcases ReplaySides.ofWrite_kinds _ h with e | ⟨_, _, _, e⟩
  · exact EvKind.access.inj e
  · cases e

/-- A row's accesses tell of what it does to the store. -/
theorem row_edit {P : Type} {o : ObjId} {F G : Place → Prop} {r : StrandReach} :
    ∀ (row : Row P) (t : Store) (acc : List RowEvent) (t' : Store) (evs : List RowEvent) (c : Control P),
      execRow r row t acc = .ok t' evs c →
        ∃ new, evs = acc ++ new ∧ Edit o F G t t' (new.map RowEvent.toEvKind) := by
  intro row
  induction row with
  | read p k ih =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    split at ok
    · obtain ⟨new, eq, e⟩ := ih _ _ _ _ _ _ ok
      refine ⟨_, eq.trans (List.append_assoc _ _ _), ?_⟩
      rw [List.map_append]
      refine Edit.trans (Edit.quiet fun _ hk => ?_) e
      rw [List.mem_singleton.mp hk]
      rfl
    · cases ok
  | consume p k mark ih =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    split at ok
    · rename_i hv t1 dfd get put
      obtain ⟨new, eq, e⟩ := ih _ _ _ _ _ _ ok
      refine ⟨_, eq.trans (List.append_assoc _ _ _), ?_⟩
      rw [List.map_append]
      refine Edit.trans (Edit.consumed put ⟨_, List.mem_cons_self, rfl, rfl⟩ fun _ mem _ => ?_) e
      cases List.mem_singleton.mp mem
      rfl
    · cases ok
  | write p v next ih =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    split at ok
    · rename_i t1 dfd put
      obtain ⟨new, eq, e⟩ := ih _ _ _ _ _ ok
      refine ⟨_, eq.trans (List.append_assoc _ _ _), ?_⟩
      rw [List.map_append]
      exact Edit.trans (Edit.wrote put ⟨_, access_mem_ofWrite _ _ _, rfl, rfl⟩ fun _ mem _ => by
        rw [ofWrite_only mem]) e
    · cases ok
  | claim p update k ih =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    split at ok
    · split at ok
      · obtain ⟨new, eq, e⟩ := ih _ _ _ _ _ _ ok
        refine ⟨_, eq.trans (List.append_assoc _ _ _), ?_⟩
        rw [List.map_append]
        refine Edit.trans (Edit.still fun _ mem _ => ?_) e
        cases List.mem_singleton.mp mem
        rfl
      · split at ok
        · rename_i put
          obtain ⟨new, eq, e⟩ := ih _ _ _ _ _ _ ok
          refine ⟨_, eq.trans (List.append_assoc _ _ _), ?_⟩
          rw [List.map_append]
          refine Edit.trans (Edit.wrote put ⟨_, List.mem_cons_self, rfl, rfl⟩ fun _ mem _ => ?_) e
          cases List.mem_singleton.mp mem
          rfl
        · cases ok
    · cases ok
  | outside why =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    cases ok
  | finish c' =>
    intro t acc t' evs c ok
    simp only [execRow] at ok
    cases ok
    exact ⟨[], by simp, Edit.quiet fun _ h => by cases h⟩

/-! ## Two machines -/

section
variable {P : Type} {o : ObjId} {F G : Place → Prop} {m n u : Machine P} {y : StrandId} {hs : List ObjId}
  {p : Place}

/-- `n` appends events to the trace of `m`, and its store is edited as they
tell. -/
structure Went (o : ObjId) (F G : Place → Prop) (m n : Machine P) : Prop where
  record : n.record = m.record
  edit : m.record = true → ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧
    Edit o F G m.store n.store (es.map (·.kind))

namespace Went

theorem same (store : n.store = m.store) (trace : n.trace = m.trace) (record : n.record = m.record) :
    Went o F G m n :=
  ⟨record, fun _ => ⟨[], by simp [trace], by rw [store]; exact Edit.quiet fun _ h => by cases h⟩⟩

theorem refl (m : Machine P) : Went o F G m m := same rfl rfl rfl

theorem trans (h : Went o F G m n) (g : Went o F G n u) : Went o F G m u := by
  refine ⟨g.record.trans h.record, fun r => ?_⟩
  obtain ⟨es, tr, e⟩ := h.edit r
  obtain ⟨fs, tr', f⟩ := g.edit (h.record.trans r)
  exact ⟨es ++ fs, by rw [tr', tr, List.append_assoc], by rw [List.map_append]; exact e.trans f⟩

/-- The events of kinds `ks`, made at a machine whose store they tell of. -/
theorem emits {ks : List EvKind} (e : Edit o F G m.store u.store ks) (trace : u.trace = m.trace)
    (record : u.record = m.record) : Went o F G m (u.emit y ks) := by
  refine ⟨(Machine.emit_record _ _ _).trans record, fun r =>
    ⟨ks.map fun k => ({ strand := y, kind := k, origin := u.originOf y } : Event), ?_, ?_⟩⟩
  · exact (PlaceFrame.emit_trace u y ks (record.trans r)).trans (by rw [trace])
  · rw [Machine.emit_store, List.map_map]
    have id : (ks.map ((fun e : Event => e.kind) ∘
        fun k => ({ strand := y, kind := k, origin := u.originOf y } : Event))) = ks := by
      simp [Function.comp_def]
    rw [id]
    exact e

theorem emit (m : Machine P) (y : StrandId) {ks : List EvKind} (h : ∀ k ∈ ks, k.writes = false) :
    Went o F G m (m.emit y ks) := emits (Edit.quiet h) rfl rfl

/-- The event of a release that frees storage takes no value. -/
theorem freed (m : Machine P) (y : StrandId) (k : Nat) : Went o F G m (m.emit y [.free k]) :=
  emits (u := m) (Edit.still fun _ mem => by simp at mem) rfl rfl

theorem setObj (m : Machine P) (x : ObjId) (ob : Obj) : Went o F G m (m.setObj x ob) := same rfl rfl rfl

theorem write {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Went o F G m n := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t _ put
  cases ok
  exact emits (u := { m with store := t })
    (Edit.wrote put ⟨_, access_mem_ofWrite _ _ _, rfl, rfl⟩ fun _ mem _ => by rw [ofWrite_only mem]) rfl rfl

theorem writes : ∀ {ps : List (Place × Held)} {m : Machine P}, writePairs m y hs ps = .ok n → Went o F G m n
  | [], m, ok => by
    rw [writePairs] at ok
    cases ok
    exact refl _
  | (q, v) :: ps, m, ok => by
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact (write hw).trans (writes ok)
    · cases ok

theorem create {k : ObjKind} {walk : Owned → List ObjId} {v : Owned} {x : ObjId}
    (ok : Kernel.create m y hs x k walk v p = .ok n) : Went o F G m n := by
  unfold Kernel.create at ok
  dsimp only at ok
  refine Went.trans (emits (u := { m with
      store := m.store.setRoot (k.root x) (some (.owned v))
      objects := m.objects ++ [(x, { kind := k, handles := 1 })]
      walks := m.walks ++ [(x, walk)] })
    (Edit.wrote (q := ⟨k.root x, []⟩) (w := some (.owned v)) rfl
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩ fun _ mem _ => ?_) rfl rfl) (write ok)
  simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or, EvKind.access.injEq] at mem
  rw [mem]

theorem share {x : ObjId} (ok : Kernel.share m y hs x p = .ok n) : Went o F G m n := by
  unfold Kernel.share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ((setObj _ _ _).trans (emit _ _ (by simp [EvKind.writes]))).trans (write ok)

theorem begins {x : ObjId} (ok : beginStatement m y x = .ok n) : Went o F G m n := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact (setObj _ _ _).trans (emit _ _ (by simp [EvKind.writes]))

theorem endHandle {x : ObjId} {r : Option Place} {ps : List Pending}
    (ok : Kernel.endHandle m y x r = .ok (n, ps)) : Went o F G m n := by
  simp only [Kernel.endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact (setObj _ _ _).trans (emit _ _ (by simp [EvKind.writes])))

theorem endHandles : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    Kernel.endHandles m y os = .ok (n, ps) → Went o F G m n
  | [], m, ps, ok => by
    cases ok
    exact refl _
  | x :: os, m, ps, ok => by
    rw [Kernel.endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact (endHandle first).trans (endHandles rest)

theorem complete : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Went o F G m n
  | [], m, ps, ok => by
    cases ok
    exact refl _
  | x :: os, m, ps, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact ((emit _ _ (by simp [EvKind.writes])).trans (endHandle first)).trans (complete rest)

theorem close {q d : Place} {ps : List Pending} (ok : Kernel.close m y hs q d = .ok (n, ps)) :
    Went o F G m n := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i x t _ _ _ put
  refine (emits (u := { m with store := t }) (Edit.consumed put ⟨_, List.mem_cons_self, rfl, rfl⟩
    fun _ mem _ => ?_) rfl rfl).trans (endHandle ok)
  simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, EvKind.access.injEq] at mem
  rw [mem]

theorem release {walk : Owned → List ObjId} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Went o F G m n := by
  unfold Kernel.release at ok
  split at ok <;> try contradiction
  rename_i w t _ put
  have changed : Went o F G m
      (({ m with store := t } : Machine P).emit y [.access { kind := .consume, place := p }]) := by
    refine emits (u := { m with store := t }) (Edit.consumed put ⟨_, List.mem_cons_self, rfl, rfl⟩
      fun _ mem _ => ?_) rfl rfl
    cases List.mem_singleton.mp mem
    rfl
  repeat' split at ok
  all_goals first
    | (cases ok; exact changed)
    | exact changed.trans (endHandles ok)
    | exact (changed.trans (freed _ _ _)).trans (endHandles ok)

theorem life {x : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y x r = .ok (n, ps)) : Went o F G m n := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob _
  split at ok <;> try contradiction
  have first : Went o F G m ((m.setObj x { ob with live := false }).emit y [.endOfLife x r.isSome]) :=
    (setObj _ _ _).trans (emit _ _ (by simp [EvKind.writes]))
  cases r with
  | none =>
    simp only at ok
    split at ok <;> try contradiction
    cases ok
    exact first
  | some r =>
    simp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i t put
    cases ok
    refine first.trans (emits (u := { (m.setObj x { ob with live := false }).emit y
      [.endOfLife x true] with store := t }) ?_ rfl rfl)
    refine Edit.trans (ks := [.access { kind := .consume, place := ⟨ob.kind.root x, []⟩ }])
      (ls := [.access { kind := .write, place := r }])
      (Edit.consumed (q := ⟨ob.kind.root x, []⟩) (Store.put_root _ _ _) ⟨_, List.mem_cons_self, rfl, rfl⟩
        fun _ mem _ => ?_)
      (Edit.wrote put ⟨_, List.mem_cons_self, rfl, rfl⟩ fun _ mem _ => ?_)
    all_goals
      cases List.mem_singleton.mp mem
      rfl

theorem copies {acts : List ActId} {cl : CellPart} :
    ∀ k ∈ acts.map fun a => EvKind.access { kind := .read, place := cl.copy a }, k.writes = false := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  rfl

theorem reduce {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Went o F G m n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · refine (emit _ _ fun k hk => ?_).trans (write ok)
        rcases List.mem_cons.mp hk with rfl | hk
        · rfl
        · exact copies k hk
    · cases ok
  · split at ok
    · exact (emit _ _ copies).trans (write ok)
    · cases ok
      exact emit _ _ copies

theorem reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {m : Machine P} {i : Nat}
    (ok : reduceCells m y r acts i cells = .ok n) : Went o F G m n :=
  reduceCells_keeps (R := Went o F G m) ok
    (fun ks reads => emit _ _ fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      rfl)
    (fun _ _ _ _ g first => g.trans (reduce first))

theorem results {r : StrandReach} : ∀ {ids : List StrandId} {m : Machine P},
    joinResults m y r ids = .ok n → Went o F G m n
  | [], _, ok => by
    cases ok
    exact refl _
  | _ :: _, _, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact results ok
      | (rename_i _ hw; exact (write hw).trans (results ok))

/-- An activation ends whose places `G` holds of. -/
theorem drop (m : Machine P) {act : ActId}
    (gone : ∀ p n, p.root = .binding act n → In m.store p o → G p) :
    Went o F G m (m.dropActivation act) :=
  ⟨rfl, fun _ => ⟨[], by simp [Machine.dropActivation, Machine.dropActivations],
    by rw [Machine.dropActivation_store]; exact Edit.drop gone⟩⟩

end Went

/-! ## The walk -/

/-- Place `p` belongs to an activation that is not in `a`. -/
def Begun (a : Machine P) (p : Place) : Prop :=
  ∃ act n, p.root = .binding act n ∧ act ∉ a.store.acts

/-- Place `p` holds a handle to `o` at the end of its activation, which the
step of strand `s` at `a` ends after checking it. -/
def Gone (a : Machine P) (s : StrandId) (o : ObjId) (p : Place) : Prop :=
  ∃ act n t, p.root = .binding act n ∧ Drops a s act ∧ DropChecked a s t act ∧ In t p o

/-- The machine `m` a step of strand `s` at `a` has built so far. -/
structure Moves (o : ObjId) (s : StrandId) (a m : Machine P) : Prop where
  rel : FrameStep.Rel s a m
  went : Went o (Begun a) (Gone a s o) a m

variable {s : StrandId} {a : Machine P}

theorem Moves.next (h : Moves o s a m) (rel : FrameStep.Rel s a n) (g : Went o (Begun a) (Gone a s o) m n) :
    Moves o s a n := ⟨rel, h.went.trans g⟩

theorem Moves.callFresh (h : Moves o s a m) (x : StrandId) :
    (x, (m.counts x).acts) ∉ m.store.acts := fun mem =>
  Nat.lt_irrefl _ (h.rel.now.acts _ mem).1

theorem Moves.childFresh (h : Moves o s a m) (x : StrandId) :
    (x ++ [(m.counts x).started], 0) ∉ m.store.acts := fun mem =>
  FrameReach.notReserved m x (h.rel.now.acts _ mem).2

theorem started_quiet (z : StrandId) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start z :: bindEvents act args, k.writes = false := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · rfl
  · exact StepWalk.stillArgs _ _ k hk

theorem Moves.launch {x : StrandId} (ho : a.originOf s = x) (hx : ∃ z, a.strand? s = some z) (y : StrandId)
    (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Moves o s a m →
      Moves o s a (startMembers m y x site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine Moves.launch ho hx y site cells r rest _ (k + 1)
      (h.next (h.rel.memberNext ho hx y site cells r k entry args) ?_)
    exact Went.emits (u := startBase m y x site cells r k entry args)
      (Edit.bind _ h.rel.now.bound (h.childFresh x) (fun _ n e => ⟨_, n, e, h.rel.freshChild x⟩)
        (started_quiet _ _ _)) rfl rfl

theorem Moves.inOrder {x : StrandId} (ho : a.originOf s = x) (hx : ∃ z, a.strand? s = some z) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Moves o s a m →
      Moves o s a (inOrderMembers m x site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    refine Moves.inOrder ho hx site rest _ (i + 1) (h.next (h.rel.inOrderStep ho hx site i args) ?_)
    refine ⟨rfl, fun _ => ⟨[], by simp [inOrderNext, Machine.setCounts], ?_⟩⟩
    exact Edit.bind args h.rel.now.bound (h.childFresh x) (fun _ n e => ⟨_, n, e, h.rel.freshChild x⟩)
      fun _ mem => by cases mem

theorem walk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) (o : ObjId) :
    StepWalk c env s (Moves (P := P) o s) where
  pending := by
    intro a n x st p es h hs ok hid hp hfr hst hm hr
    refine ⟨(frameWalk c env s).pending h.rel hs ok hid hp hfr hst hm hr, ?_⟩
    cases p with
    | release q w =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i done
      cases ok
      exact (Went.release done).trans (.same rfl rfl rfl)
    | endOfLife o' r =>
      simp only [pendingStep] at ok
      split at ok <;> try contradiction
      rename_i done
      cases ok
      exact (Went.life done).trans (.same rfl rfl rfl)
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · rename_i none
        cases ok
        refine ((Went.emit _ _ (StepWalk.stillExit _ _)).trans (Went.drop _ fun _ _ root i => ?_)).trans
          (.same rfl rfl rfl)
        rw [Machine.emit_store] at i
        obtain ⟨w, mem, work⟩ := i.work
        refine absurd (List.any_eq_true.mpr ⟨w, List.mem_filterMap.mpr ⟨_, mem, ?_⟩, work⟩) none
        simp [root]
  row := by
    intro a r code t evs ctl y stamp h ok own loc
    refine ⟨(frameWalk c env s).row h.rel ok own loc, ?_⟩
    obtain ⟨new, eq, e⟩ := row_edit (o := o) (F := Begun a) (G := Gone a s o) code a.store [] t evs ctl ok
    obtain rfl : evs = new := by simpa using eq
    exact (Went.emits (u := { a with store := t }) (e.stamped stamp) rfl rfl).trans
      (.same (Machine.noteClaims_store _ _) (PlaceFrame.trace_note _ _) (Machine.noteClaims_record _ _))
  set := fun h hs hid owes fr adm adv from' takes =>
    h.next ((frameWalk c env s).set h.rel hs hid owes fr adm adv from' takes) (.same rfl rfl rfl)
  emit := fun h t w loc => h.next ((frameWalk c env s).emit h.rel t w loc) (.emit _ _ w)
  ended := fun h => h.next ((frameWalk c env s).ended h.rel) (.same rfl rfl rfl)
  drop := fun h owed left => h.next ((frameWalk c env s).drop h.rel owed left)
    (.drop _ fun _ n root i => ⟨_, n, _, root, owed, left, i⟩)
  note := fun h => h.next ((frameWalk c env s).note h.rel) (.same rfl rfl rfl)
  write := fun h ok own => h.next ((frameWalk c env s).write h.rel ok own) (.write ok)
  counts := fun h ho ha hs hc => h.next ((frameWalk c env s).counts h.rel ho ha hs hc) (.same rfl rfl rfl)
  call := fun {_ m _ x args} h ho hx => h.next ((frameWalk c env s).call h.rel ho hx)
    ((Went.emits (u := { m with store := bindArgs m.store (x, (m.counts x).acts) args })
      (Edit.bind args h.rel.now.bound (h.callFresh x) (fun _ n e => ⟨_, n, e, h.rel.freshCall x⟩)
        (StepWalk.stillArgs _ _)) rfl rfl).trans (.same rfl rfl rfl))
  start := fun {_ _ _ x _ args _ _} h ho hx from' =>
    h.next ((frameWalk c env s).start h.rel ho hx from')
      (Went.emits (Edit.bind args h.rel.now.bound (h.childFresh x)
        (fun _ n e => ⟨_, n, e, h.rel.freshChild x⟩) (started_quiet _ _ _)) rfl rfl)
  launch := fun h ho hx => Moves.launch ho hx _ _ _ _ _ _ _ h
  inOrder := fun h ho hx => Moves.inOrder ho hx _ _ _ _ h
  create := fun h ho ok from' own first => h.next ((frameWalk c env s).create h.rel ho ok from' own first)
    ((Went.create ok).trans (.same rfl rfl rfl))
  share := fun h ok own source => h.next ((frameWalk c env s).share h.rel ok own source) (.share ok)
  close := fun h ok hs hid hp fr adv hm hr own reach takes =>
    h.next ((frameWalk c env s).close h.rel ok hs hid hp fr adv hm hr own reach takes)
      ((Went.close ok).trans (.same rfl rfl rfl))
  begin := fun h ok source => h.next ((frameWalk c env s).begin h.rel ok source) (.begins ok)
  complete := fun h ok hs hid hp fr adv hm hr takes =>
    h.next ((frameWalk c env s).complete h.rel ok hs hid hp fr adv hm hr takes)
      ((Went.complete ok).trans (.same rfl rfl rfl))
  reduce := fun h ok own => h.next ((frameWalk c env s).reduce h.rel ok own) (.reduceAll ok)
  results := fun h ok own => h.next ((frameWalk c env s).results h.rel ok own) (.results ok)
  commit := fun h => h.next ((frameWalk c env s).commit h.rel) (.same rfl rfl rfl)

theorem hostWalk (s : StrandId) (o : ObjId) : HostWalk s (Moves (P := P) o s) where
  mark := by
    intro a m h
    refine ⟨(frameHost s).mark h.rel, h.went.record, fun r => ?_⟩
    obtain ⟨es, tr, e⟩ := h.went.edit r
    refine ⟨_, Machine.markHost_append tr, ?_⟩
    rw [List.map_map]
    exact e
  produced := fun h g hs same shape =>
    g.next ((frameHost s).produced h.rel g.rel hs same shape) (.same rfl rfl rfl)
  hostEnded := by
    intro a m v h
    refine h.next ((frameHost s).hostEnded h.rel) ⟨rfl, fun r => ?_⟩
    refine ⟨[{ strand := [], kind := .hostTermination v, origin := [], byHost := true }], ?_, ?_⟩
    · show (if m.record then m.trace.push _ else m.trace).toList = _
      rw [ite_eq_left r, Array.toList_push]
    · exact Edit.quiet fun _ hk => by
        rw [List.mem_singleton.mp hk]
        rfl

/-- The places that hold a handle to `o` after a step, and those that held one
before it, as the step's events and the activations it begins and ends
tell. -/
theorem placed {C : Type} [Code C P] {c : C} {env : Env} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) (o : ObjId) :
    Edit o (Begun m) (Gone m src.concerns o) m.store n.store ((stepEvents m n).map (·.kind)) := by
  have inv := inv_reaches reach (inv_start c)
  have moved := (walk c env src.concerns o).source (hostWalk src.concerns o) ⟨.refl inv, .refl m⟩ step
  obtain ⟨es, tr, e⟩ := moved.went.edit inv.record
  rw [StepCounts.stepEvents_append tr]
  exact e

end

end HandleSteps
end Kernel
