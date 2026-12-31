module

public import Whitefoot.ConcurrencyProof.AttemptReplay

/-! Replay a partial row across a change of copy redirection.
The comparison is at each intermediate store. A copy root can represent
a slot, so the right side needs to admit the payload even when the left
side can store any binding. -/

@[expose] public section

namespace Kernel.AttemptReplay

open ReplayRows (onto)

variable {P : Type} {a b : StrandReach} {σ : Place → Place} {s t u : Store}
  {x : Access} {row next : Row P} {added : List RowEvent}

def original : Row P → Option Place
  | .read p _ | .consume p _ _ | .write p _ _ | .claim p _ _ => some p
  | _ => none

def payload (old : Option Held) : Row P → Option Held
  | .write _ v _ => some v
  | .claim _ update _ => old.bind update
  | _ => none

/-- Only the instruction that ran needs to select the projected target.
A plain write need not see the old value. -/
structure Projected (a b : StrandReach) (σ : Place → Place) (row : Row P)
    (s t : Store) (x : Access) : Prop where
  target : ∀ p, original row = some p → p.redirectBy b.redirect = σ (p.redirectBy a.redirect)
  live : t.placeExists (σ x.place) = true
  read : x.kind ≠ .write ∨ x.claim = true → t.get? (σ x.place) = s.get? x.place
  admitted : (onto σ x).admitted (if x.writes then b.writeHolding else b.holding) = true
  slot : ∀ v, payload (s.get? x.place) row = some v → (σ x.place).path ≠ [] →
    ∃ w, v = Held.owned w ∧ t.takesAt (σ x.place) w = true

theorem Projected.put (obs : Projected a b σ row s t x) {h : Option Held}
    (edit : payload (s.get? x.place) row = h) :
    ∃ v, t.put (σ x.place) h = some v := by
  by_cases root : (σ x.place).path = []
  · generalize σ x.place = q at root ⊢
    obtain ⟨r, path⟩ := q
    change path = [] at root
    subst path
    exact ⟨_, Store.put_root _ _ _⟩
  cases h with
  | none => exact StorePut.putDefined (x := none) obs.live (by simp)
  | some v =>
    obtain ⟨w, rfl, fits⟩ := obs.slot v edit root
    exact StorePut.putDefined (x := some w) obs.live (by intro v hv; cases hv; exact fits)

theorem Projected.valid (obs : Projected a b σ row s t x) {hs : List ObjId}
    (valid : x.defined s hs = true) :
    (onto σ x).defined t (if x.writes then b.writeHolding else b.holding) = true := by
  simp only [Access.defined, Bool.and_eq_true] at valid ⊢
  refine ⟨⟨obs.live, ?_⟩, obs.admitted⟩
  by_cases write : x.kind = .write
  · simp [onto, write]
  · simpa only [onto, Store.holds, obs.read (.inl write)] using valid.1.2

/-- A read and either outcome of a claim select the same continuation.
The access list uses the projected place, even for a reference write
which also appends a binding record. -/
theorem redirectAdvance (step : RowAdvance a row s x added next u)
    (obs : Projected a b σ row s t x) :
    ∃ events v, RowAdvance b row t (onto σ x) events next v := by
  cases step with
  | @read p _ _ _ _ ha hd hg =>
    subst x
    exact ⟨_, _, .read (by rw [obs.target p rfl]; rfl) (obs.valid hd) ((obs.read (.inl (by intro h; cases h))).trans hg)⟩
  | @consume p _ _ _ _ _ _ ha hd hg _ =>
    subst x
    obtain ⟨_, put⟩ := obs.put (h := none) rfl
    exact ⟨_, _, .consume (by rw [obs.target p rfl]; rfl) (obs.valid hd) ((obs.read (.inl (by intro h; cases h))).trans hg) put⟩
  | @write p v _ _ _ _ ha hd _ =>
    subst x
    obtain ⟨_, put⟩ := obs.put (h := some v) rfl
    exact ⟨_, _, .write (by rw [obs.target p rfl]; rfl) (obs.valid hd) put⟩
  | @claim p update k _ _ old value _ ha hd hg hu _ =>
    subst x
    cases value with
    | none => exact ⟨_, t, .claim (by rw [obs.target p rfl]; rfl) (obs.valid hd) ((obs.read (.inr rfl)).trans hg) hu rfl⟩
    | some v =>
      obtain ⟨_, put⟩ := obs.put (h := some v) (by rw [hg]; exact hu)
      exact ⟨_, _, .claim (by rw [obs.target p rfl]; rfl) (obs.valid hd) ((obs.read (.inr rfl)).trans hg) hu put⟩

/-- The two prefixes identify the same occurrence by their entire prior
access lists. No correspondence at a later instruction is consumed. -/
theorem redirectPrefix {first : Row P} {es : List RowEvent}
    (observe : ∀ r l left z more n l' right t',
      RowPrefix a first s r l left → RowAdvance a r l z more n l' →
      RowPrefix b first t r t' right →
      RowEvent.accesses right = (RowEvent.accesses left).map (onto σ) →
      Projected a b σ r l t' z)
    (path : RowPrefix a first s row u es) :
    ∃ v ds, RowPrefix b first t row v ds ∧
      RowEvent.accesses ds = (RowEvent.accesses es).map (onto σ) := by
  induction path with
  | entry => exact ⟨_, _, .entry, rfl⟩
  | step prev one ih =>
    obtain ⟨_, _, prior, eq⟩ := ih
    obtain ⟨_, _, moved⟩ := redirectAdvance one (observe _ _ _ _ _ _ _ _ _ prev one prior eq)
    refine ⟨_, _, .step prior moved, ?_⟩
    rw [RowEvent.accesses_append, RowEvent.accesses_append, eq, moved.one_access, one.one_access,
      List.map_append]
    rfl

#print axioms redirectPrefix

end Kernel.AttemptReplay
