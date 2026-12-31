module

public import Whitefoot.SafetyProof.FirstHistory
public import Whitefoot.SafetyProof.MemberFirst

@[expose] public section

namespace Kernel.MemberEntry

/-- The lookup is in the actual starter or in the arguments at a
particular batch index. Neither case inspects the installed store. -/
def FromBatch (u : Machine SourcePt) (g : Frame SourcePt) (es : Launch.Entries SourcePt)
    (cs : List Cell) (p : Place) (h : Held) : Prop :=
  let act := fun i => (g.origin ++ [(u.counts g.origin).started + i], 0)
  ((∀ i, i < es.length → ∀ x, p.root ≠ .binding (act i) x) ∧ u.store.get? p = some h) ∨
  ∃ i e x, es[i]? = some e ∧ p.root = .binding (act i) x ∧
    (bindArgs {} (act i) (e.2 ++ Launch.copies cs)).get? p = some h

theorem FromBatch.get {u b : Machine SourcePt} {st g es cs q p h}
    (batch : Batch u b st g es cs q) (origin : FromBatch u g es cs p h) :
    b.store.get? p = some h := by
  rcases origin with ⟨other, got⟩ | ⟨i,e,x,atIndex,root,got⟩
  · exact ((batch.installed.agrees p other).2 p (ov_covers_refl p)).symm.trans got
  · unfold Store.get? at got ⊢
    rw [root, batch.bindings i e atIndex x]
    rw [root] at got
    exact got

/-- Whole arguments need only a name in the actual list. The last
occurrence wins even in the presence of duplicates. -/
theorem namedArgument (act : ActId) (args : List (String × Held)) (x : String)
    (mem : x ∈ args.map Prod.fst) :
    ∃ h, (bindArgs {} act args).get? (Place.binding act x) = some h := by
  suffices ∃ pre v rest, args = pre ++ (x,v) :: rest ∧ x ∉ rest.map Prod.fst by
    obtain ⟨pre,v,rest,rfl,last⟩ := this
    exact ⟨v, lastArgument {} act pre x v rest last⟩
  induction args with
  | nil => cases mem
  | cons a rest ih =>
    by_cases later : x ∈ rest.map Prod.fst
    · obtain ⟨pre,v,tail,rfl,last⟩ := ih later
      exact ⟨a::pre,v,tail,rfl,last⟩
    · obtain ⟨n,v⟩ := a
      have eq : x = n := (List.mem_cons.mp mem).resolve_right later
      subst n
      exact ⟨[],v,rest,rfl,later⟩

/-- A binding outside the batch uses only pre-launch liveness. -/
theorem Batch.liveRoot {u b : Machine SourcePt} {st g es cs q}
    (batch : Batch u b st g es cs q) (root : Root)
    (live : ∀ a x, root = .binding a x →
      (∀ i, i < es.length → a ≠ (g.origin ++ [(u.counts g.origin).started + i], 0)) →
      a ∈ u.store.acts) : b.store.rootExists root = true := by
  cases root <;> try rfl
  case binding a x =>
    by_cases fresh : ∃ i, ∃ _ : i < es.length,
        a = (g.origin ++ [(u.counts g.origin).started + i], 0)
    · obtain ⟨i,lt,rfl⟩ := fresh
      rw [Store.rootExists, List.contains_iff_mem]
      exact (batch.installed.entry i _ (List.getElem?_eq_getElem lt)).2.2.1
    · have apart := fun i lt eq => fresh ⟨i,lt,eq⟩
      have same := (batch.installed.agrees (Place.binding a x)
        (fun i lt _ eq => apart i lt (Root.binding.inj eq).1)).1
      simpa [Store.placeExists, Store.rootExists, Place.binding, List.contains_iff_mem,
        live a x rfl apart] using same.symm

/-- The source of a value after an edit. A claim may leave its old
word. A write supplies the value and its descendants. When a part
was consumed or replaced, use the enclosing root rebuilt by the edit. -/
inductive EditedValue (s t : Store) (a : Access) : Place → Held → Prop where
  | unchanged {p h} (same : t = s) (old : s.get? p = some h) : EditedValue s t a p h
  | below {v d h} (put : s.put a.place (some v) = some t)
      (part : StorePut.descend (some v) d = some h) :
      EditedValue s t a ⟨a.place.root, a.place.path ++ d⟩ h
  | enclosing {p : Place} {h v} (whole : t = s.setRoot a.place.root (some v))
      (root : p.root = a.place.root) (shorter : p.path.length < a.place.path.length)
      (part : StorePut.descend (some v) p.path = some h) : EditedValue s t a p h

theorem EditedValue.get {s t a p h} (e : EditedValue s t a p h) : t.get? p = some h := by
  cases e with
  | unchanged same old => exact same.symm ▸ old
  | below put part =>
    rw [StorePut.get?_append, StateProof.get?_put_self put]
    exact part
  | @enclosing _ _ v whole root _ part =>
    obtain ⟨r,d⟩ := p
    change r = _ at root
    change StorePut.descend _ d = _ at part
    subst r
    rw [whole]
    have got : (s.setRoot a.place.root (some v)).get? ⟨a.place.root, []⟩ = some v :=
      Store.root?_setRoot_self _ _ _
    exact (StorePut.get?_append _ ⟨a.place.root,[]⟩ d).trans (by rw [got]; exact part)

/-- An observation comes from the launch or from an earlier update.
The latter may change a descendant of the root being observed. -/
inductive Observation (origin : Place → Held → Prop) (r : StrandReach) (start : Row SourcePt) (initial : Store)
    (events : List RowEvent) (p : Place) (h : Held) : Prop where
  | birth (got : origin p h)
      (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps p = false)
  | edit {row s pre a added next t}
      (before : RowPrefix r start initial row s pre)
      (move : RowAdvance r row s a added next t) (write : a.writes = true) (hit : a.place.overlaps p = true)
      (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
      (got : EditedValue s t a p h)
      (kept : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
        b.writes = true → b.place.overlaps p = false)

variable {origin : Place → Held → Prop} {r : StrandReach} {start row : Row SourcePt} {initial t : Store} {events : List RowEvent}
  {p : Place} {h : Held}

theorem Observation.get (obs : Observation origin r start initial events p h)
    (birth : ∀ p h, origin p h → initial.get? p = some h)
    (path : RowPrefix r start initial row t events) : t.get? p = some h := by
  cases obs with
  | birth got kept => exact (keptSince .entry path (Nat.zero_le _) p kept).trans (birth _ _ got)
  | edit before move _ _ lt got kept =>
    have prior := before.step move
    apply Eq.trans _ got.get
    apply keptSince prior path
    · rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton]
      exact lt
    · rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton]
      exact kept

/-- A whole destination can be vacant. A component uses the shape of
the last observed parent and the index or keyed encoding of this value. -/
inductive Slot (origin : Place → Held → Prop) (r : StrandReach) (start : Row SourcePt) (initial : Store)
    (events : List RowEvent) : Place → Held → Prop where
  | whole {root v} : Slot origin r start initial events ⟨root, []⟩ v
  | part {root path hp tag parts i v}
      (seen : Observation origin r start initial events ⟨root,path⟩ (.owned (.agg hp tag parts)))
      (bound : i < parts.length) :
      Slot origin r start initial events ⟨root,path ++ [i]⟩ (.owned v)
  | key {root path entries i v}
      (seen : Observation origin r start initial events ⟨root,path⟩ (.owned (.keyed entries)))
      (pack : (Sparse.pack entries.numbers i (some v)).isSome = true) :
      Slot origin r start initial events ⟨root,path ++ [i]⟩ (.owned v)

theorem Slot.writable (slot : Slot origin r start initial events p h)
    (birth : ∀ p h, origin p h → initial.get? p = some h)
    (path : RowPrefix r start initial row t events)
    (live : initial.rootExists p.root = true) : t.placeExists p = true ∧ FitsWrite t p h := by
  rw [← rootAtCut path] at live
  cases slot with
  | whole =>
    refine ⟨?_, ?_⟩
    · simp [Store.placeExists, live]
    · cases h <;> rfl
  | part seen bound =>
    have parent := seen.get birth path
    exact ⟨StorePut.slotExists live parent bound, by
      simp [FitsWrite, Store.takesAt, Store.selectsEntry, parent, keyedRead]⟩
  | key seen pack =>
    have parent := seen.get birth path
    exact ⟨StorePut.keyExists live parent, by
      simp [FitsWrite, Store.takesAt, Store.selectsEntry, parent, keyedRead, pack]⟩

#print axioms Slot.writable
end Kernel.MemberEntry
