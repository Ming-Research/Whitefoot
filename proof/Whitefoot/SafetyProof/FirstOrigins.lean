module

public import Whitefoot.SafetyProof.SourceFirst

/-! # Where what a member's first row finds comes from

A value found at a cut of the first row is traced back to the launch or to the
last earlier edit of the same row, and a place that takes a write is traced to
the parent that was seen there. The proofs follow the prefix alone: what shows
that the value is there, or that the place takes the write, is a premise and
concerns the store before the access. -/

@[expose] public section


namespace Kernel.MemberEntry

/-- What the launch's store holds is an argument at a batch index or
was held before the launch. -/
theorem FromBatch.ofGet {u b : Machine SourcePt} {st g es cs q p h}
    (batch : Batch u b st g es cs q) (got : b.store.get? p = some h) : FromBatch u g es cs p h := by
  by_cases fresh : ∃ i, ∃ _ : i < es.length, ∃ x,
      p.root = .binding (g.origin ++ [(u.counts g.origin).started + i], 0) x
  · obtain ⟨i, lt, x, root⟩ := fresh
    have atIndex := List.getElem?_eq_getElem lt
    refine .inr ⟨i, _, x, atIndex, root, ?_⟩
    unfold Store.get? at got ⊢
    rw [root, batch.bindings i _ atIndex x] at got
    rw [root]
    exact got
  · have other : ∀ i, i < es.length → ∀ x,
        p.root ≠ .binding (g.origin ++ [(u.counts g.origin).started + i], 0) x :=
      fun i lt x eq => fresh ⟨i, lt, x, eq⟩
    exact .inl ⟨other, ((batch.installed.agrees p other).2 p (ov_covers_refl p)).trans got⟩

/-- An activation outside the batch that stands after the launch stood
before it. -/
theorem Batch.liveBefore {u b : Machine SourcePt} {st g es cs q}
    (batch : Batch u b st g es cs q) {a : ActId} {x : String}
    (live : b.store.rootExists (.binding a x) = true)
    (apart : ∀ i, i < es.length → a ≠ (g.origin ++ [(u.counts g.origin).started + i], 0)) :
    a ∈ u.store.acts := by
  have same := (batch.installed.agrees (Place.binding a x)
    (fun i lt _ eq => apart i lt (Root.binding.inj eq).1)).1
  have held : u.store.placeExists (Place.binding a x) = true :=
    same.trans (by simpa [Store.placeExists, Place.binding] using live)
  simpa [Store.placeExists, Store.rootExists, Place.binding, List.contains_iff_mem] using held

/-- What a place an edit reaches holds after it comes from that edit. -/
theorem EditedValue.ofGet {r : StrandReach} {row next : Row SourcePt} {s t : Store} {a : Access}
    {added : List RowEvent} {p : Place} {h : Held} (move : RowAdvance r row s a added next t)
    (hit : a.place.overlaps p = true) (got : t.get? p = some h) : EditedValue s t a p h := by
  rcases move.storeEffect with ⟨same, _⟩ | ⟨v, put, _, _⟩
  · exact .unchanged same (same ▸ got)
  by_cases below : a.place.covers p = true
  · obtain ⟨root, d, path⟩ := ov_covers_iff.mp below
    obtain ⟨pr, pp⟩ := p
    dsimp only at root path
    subst root path
    have value := (StorePut.get?_append t a.place d).symm.trans got
    rw [StateProof.get?_put_self put] at value
    cases v with
    | none => cases d <;> simp [StorePut.descend] at value
    | some v => exact .below put value
  · have above := (Bool.or_eq_true_iff.mp hit).resolve_left below
    obtain ⟨root, d, path⟩ := ov_covers_iff.mp above
    have shorter : p.path.length < a.place.path.length := by
      rcases Nat.lt_or_ge p.path.length a.place.path.length with lt | ge
      · exact lt
      · have none : d = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length path
          rw [List.length_append] at this
          omega)
        rw [none, List.append_nil] at path
        exact (below (ov_covers_iff.mpr ⟨root.symm, path ▸ List.prefix_refl _⟩)).elim
    obtain ⟨w, eq⟩ := ExitSeparate.put_setRoot put
    have whole : t.get? ⟨a.place.root, []⟩ = w := by
      rw [eq]
      exact Store.root?_setRoot_self _ _ _
    have same : (⟨a.place.root, [] ++ p.path⟩ : Place) = p := by
      rw [root]
      rfl
    have value : StorePut.descend (t.get? ⟨a.place.root, []⟩) p.path = some h :=
      (StorePut.get?_append t ⟨a.place.root, []⟩ p.path).symm.trans ((congrArg t.get? same).trans got)
    rw [whole] at value
    cases w with
    | none => cases path' : p.path <;> rw [path'] at value <;> simp [StorePut.descend] at value
    | some w => exact .enclosing eq root.symm shorter value

variable {origin : Place → Held → Prop} {r : StrandReach} {start row : Row SourcePt} {initial t : Store}
  {events more : List RowEvent} {p : Place} {h : Held}

/-- Accesses that leave the place alone keep where its value came from. -/
theorem Observation.extend (obs : Observation origin r start initial events p h)
    (quiet : ∀ b ∈ RowEvent.accesses more, b.writes = true → b.place.overlaps p = false) :
    Observation origin r start initial (events ++ more) p h := by
  cases obs with
  | birth got kept =>
    refine .birth got fun a mem => ?_
    rw [RowEvent.accesses_append] at mem
    exact (List.mem_append.mp mem).elim (kept a) (quiet a)
  | edit before move write hit lt got kept =>
    refine .edit before move write hit ?_ got ?_
    · rw [RowEvent.accesses_append, List.length_append]
      omega
    · intro b mem
      rw [RowEvent.accesses_append, List.drop_append_of_le_length lt] at mem
      exact (List.mem_append.mp mem).elim (kept b) (quiet b)

/-- Every value found at a cut comes from the launch or from the last
earlier edit of the row that reaches its place. -/
theorem Observation.ofGet (birth : ∀ p h, initial.get? p = some h → origin p h)
    (path : RowPrefix r start initial row t events) :
    ∀ {p : Place} {h : Held}, t.get? p = some h → Observation origin r start initial events p h := by
  induction path with
  | entry =>
    intro p h got
    exact .birth (birth p h got) (fun _ mem => by cases mem)
  | @step row s acc a added next t path move ih =>
    intro p h got
    by_cases edits : a.writes = true ∧ a.place.overlaps p = true
    · refine .edit path move edits.1 edits.2 ?_ (.ofGet move edits.2 got) ?_
      · rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      · intro b mem
        rw [RowEvent.accesses_append, move.one_access, List.drop_eq_nil_of_le (by simp)] at mem
        cases mem
    · have apart : a.writes = true → a.place.overlaps p = false := fun write =>
        Bool.eq_false_iff.mpr fun hit => edits ⟨write, hit⟩
      have same : t.get? p = s.get? p := by
        rcases move.storeEffect with ⟨rfl, _⟩ | ⟨v, put, write, _⟩
        · rfl
        · exact StateProof.get?_put_apart put (apart (by simp [Access.writes, write]))
      refine (ih (same.symm.trans got)).extend ?_
      rw [move.one_access]
      intro b mem write
      cases List.mem_singleton.mp mem
      exact apart write

/-- A place that takes a write is a whole root, or a component of a
parent the row has seen. -/
theorem Slot.ofWritable (birth : ∀ p h, initial.get? p = some h → origin p h)
    (path : RowPrefix r start initial row t events)
    (there : t.placeExists p = true) (fit : FitsWrite t p h) :
    Slot origin r start initial events p h := by
  obtain ⟨root, l⟩ := p
  rcases List.eq_nil_or_concat l with rfl | ⟨init, i, eq⟩
  · exact .whole
  rw [List.concat_eq_append] at eq
  subst eq
  cases h with
  | owned v =>
    unfold Store.placeExists at there
    have last := (Bool.and_eq_true_iff.mp there).2
    simp only [(rel_snoc_last init i).1, (rel_snoc_last init i).2] at last
    split at last
    · rename_i parent
      exact .part (.ofGet birth path parent) (of_decide_eq_true last)
    · rename_i parent
      exact .key (.ofGet birth path parent) (by
        simpa [FitsWrite, Store.takesAt, Store.selectsEntry, parent, keyedRead] using fit)
    · cases last
  | ref => simp [FitsWrite] at fit
  | range => simp [FitsWrite] at fit

section
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {w : Witness R} {row : Row SourcePt}

/-- The origin of what a cut's store holds, at the actual launch. -/
theorem FirstCut.observed (c : FirstCut w src start received env m b y k row) {p : Place} {h : Held}
    (got : c.t.get? p = some h) :
    Observation (FromBatch (c.ms c.j) c.g c.es c.cs) c.child.reach c.initial b.store c.events p h :=
  .ofGet (fun _ _ => FromBatch.ofGet c.batch.batch) c.path got

/-- The evaluation shows that each place read or moved holds a value.
Its origin follows. -/
theorem readOrigins
    (there : ∀ row, ∀ c : FirstCut w src start received env m b y k row, ∀ p,
      ((∃ next, row = .read p next) ∨ (∃ next mark, row = .consume p next mark)) →
      ∃ h, c.t.get? (c.child.reached p) = some h) :
    ReadOrigins w src start received env m b y k := fun row c p act _ =>
  let ⟨h, got⟩ := there row c p act
  ⟨h, c.observed got⟩

/-- The evaluation shows that each destination takes its value. The
activation outside the batch and the parent seen follow. -/
theorem writeShapes
    (there : ∀ p v next, ∀ c : FirstCut w src start received env m b y k (.write p v next),
      c.t.placeExists (c.child.reached p) = true ∧ FitsWrite c.t (c.child.reached p) v) :
    WriteShapes w src start received env m b y k := by
  intro p v next c
  obtain ⟨live, fit⟩ := there p v next c
  refine ⟨?_, .ofWritable (fun _ _ => FromBatch.ofGet c.batch.batch) c.path live fit⟩
  intro a x root apart
  unfold Store.placeExists at live
  have stands := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1
  rw [rootAtCut c.path, root] at stands
  exact c.batch.batch.liveBefore stands apart

end

#print axioms FromBatch.ofGet
#print axioms Observation.ofGet
#print axioms Slot.ofWritable
#print axioms readOrigins
#print axioms writeShapes
end Kernel.MemberEntry
