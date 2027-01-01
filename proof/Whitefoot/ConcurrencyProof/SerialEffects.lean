module

public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.FrameSample

/-!
# The ordered effects of a strand's step, read from its control or what it owes

A row takes a shared effect for each shared access, and a control that ends no
handle adds the effect of a host call alone (`effects_added`). A release takes
the ends of the handles the released value holds (`effects_owed`). Two steps
that make the same events take the same effects (`same_effects`), so two runs of
a member that leave the same trace do (`same_rows`).
-/

@[expose] public section


namespace Kernel.SerialEffects

open StepCounts (Tally)

variable {P : Type} {env : Env} {m n u u' w w' : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {ctl : Control P} {accs : List Access} {eff e e' : List Effect} {y : StrandId}

/-! ## Rows and their controls -/

/-- The ordered effects of a row's accesses. -/
abbrev ofRow (evs : List RowEvent) : List Effect :=
  ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared

/-- What a control that ends no handle adds to them. -/
def added : Control P → List Effect
  | .host _ _ _ _ _ _ => [.host]
  | _ => []

theorem effects_added (h : applyControl env m st f fs ctl accs eff = .next n e)
    (stays : ∀ k, ctl ≠ .atomicEnd k) (keeps : ∀ a b k, ctl ≠ .close a b k)
    (goes : ∀ fn args s d, ctl ≠ .endExecution fn args s d) (inside : (st.id.isEmpty && fs.isEmpty) = false) :
    e = eff ++ added ctl := by
  cases ctl
  case atomicEnd k => exact absurd rfl (stays k)
  case close a b k => exact absurd rfl (keeps a b k)
  case endExecution a b s d => exact absurd rfl (goes a b s d)
  all_goals
    simp only [applyControl, inside, Bool.false_eq_true, ↓reduceIte] at h
    (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; exact (List.append_nil _).symm)
      | (cases h; rfl)

/-- A close ends a handle. -/
theorem close_ends {a b : Place} {k : P} (h : applyControl env m st f fs (.close a b k) accs eff = .next n e) :
    ∃ o, Effect.handleEnd o ∈ e := by
  simp only [applyControl] at h
  split at h
  · rename_i closed
    cases h
    simp only [Kernel.close] at closed
    split at closed <;> try contradiction
    rename_i got _
    rw [got]
    exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
  · cases h

/-- A control that is not stuck is applied. -/
theorem control_defined (defined : ∀ why, applyControl env m st f fs ctl accs eff ≠ .stop (.stuck why)) :
    ∃ n e, applyControl env m st f fs ctl accs eff = .next n e := by
  cases h : applyControl env m st f fs ctl accs eff
  case next n e => exact ⟨n, e, rfl⟩
  all_goals
    exfalso
    have h' := h
    cases ctl <;> simp only [applyControl] at h <;> (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; exact defined _ h')

/-! ## The steps a strand owes -/

/-- The ordered effects of a step a strand owes, from the store it takes it
in. -/
def ofOwed (s : Store) : Pending → List Effect
  | .release p walk => match s.get? p with
    | some (.owned v) => (walk v).map Effect.handleEnd
    | _ => []
  | _ => []

theorem owed_same {s t : Store} {p q : Place} {walk : Owned → List ObjId} (same : s.get? p = t.get? q) :
    ofOwed s (.release p walk) = ofOwed t (.release q walk) := by
  simp only [ofOwed, same]

theorem effects_owed {q : Pending} (h : pendingStep m st q = .next n e) : e = ofOwed m.store q := by
  cases q <;> simp only [pendingStep] at h <;> split at h <;> cases h <;> rfl

theorem owed_defined {q : Pending} (defined : ∀ why, pendingStep m st q ≠ .stop (.stuck why)) :
    ∃ n e, pendingStep m st q = .next n e := by
  cases h : pendingStep m st q
  case next n e => exact ⟨n, e, rfl⟩
  all_goals
    exfalso
    have h' := h
    cases q <;> simp only [pendingStep] at h <;> split at h <;> first
      | (cases h; done)
      | (cases h; exact defined _ h')

/-! ## Two steps that make the same events -/

theorem same_effects (left : Tally y u w e) (right : Tally y u' w' e') (before : u'.trace = u.trace)
    (after : w'.trace = w.trace) : e' = e := by
  obtain ⟨new, tr, named, _⟩ := left.events
  obtain ⟨new', tr', named', _⟩ := right.events
  have same : new' = new := by
    have eq : u.trace.toList ++ new' = u.trace.toList ++ new := by
      rw [← tr, ← after, tr', before]
    exact List.append_cancel_left eq
  rw [← named, ← named', same]

theorem row_tally {stamp : WindowStamp} {store : Store} {evs : List RowEvent} (record : u.record = true)
    (h : applyControl env (u.afterStampedRow st.id store evs stamp) st f fs ctl accs (ofRow evs) = .next w e) :
    Tally st.id u w e := by
  have row : Tally st.id u (u.afterStampedRow st.id store evs stamp) (ofRow evs) := by
    rw [Machine.afterStampedRow_eq]
    exact StepCounts.rowTally record store st.id evs stamp
  obtain ⟨more, rfl, rest⟩ := StepCounts.controls (row.record.trans record) h
  exact row.trans (ReplaySteps.stamped_strands u st.id store evs stamp) rest

/-! ## The claims a row makes -/

/-- Whether an access claims the word of object `i`. -/
def claims (i : ObjId) (a : Access) : Bool := a.claim && decide (a.place.root = .word i)

/-- How many of the accesses claim the word of object `i`. -/
def claimed (xs : List Access) (i : ObjId) : Nat := xs.countP (claims i)

/-- Whether an event is such a claim. -/
def claimEvent (i : ObjId) (e : Event) : Bool :=
  match e.kind with
  | .access a => claims i a
  | _ => false

/-- A claim is an ordered effect. -/
theorem claim_shared {i : ObjId} {e : Event} (hit : claimEvent i e = true) :
    Effect.shared ∈ StepCounts.effectsOf e.kind := by
  obtain ⟨s, k, o, b⟩ := e
  cases k with
  | access a =>
    obtain ⟨claim, root⟩ := Bool.and_eq_true_iff.mp (show (a.claim && decide (a.place.root = .word i)) = true from hit)
    have shared : a.shared = true := by
      simp [Access.shared, of_decide_eq_true root, claim]
    show Effect.shared ∈ (if a.shared = true then [Effect.shared] else [])
    rw [ite_eq_left shared]
    exact List.mem_singleton_self _
  | _ => cases hit

theorem row_count (u : Machine P) (s : StrandId) (i : ObjId) (stamp : WindowStamp) : ∀ evs : List RowEvent,
    (FrameStep.emitted u s (stamp.kinds evs)).countP (claimEvent i) = claimed (RowEvent.accesses evs) i
  | [] => by unfold WindowStamp.kinds; cases stamp.boundary <;> rfl
  | .refBind _ _ _ :: evs => by
    have rest := row_count u s i stamp evs
    exact List.countP_cons.trans (congrArg (· + 0) rest)
  | .access a _ :: evs => by
    have rest := row_count u s i stamp evs
    exact List.countP_cons.trans ((congrArg (· + if claims i a = true then 1 else 0) rest).trans
      List.countP_cons.symm)

/-- A step that is a row adds to the trace the claims of the row alone, where
its control adds only its own effect. -/
theorem row_claims {stamp : WindowStamp} {store : Store} {evs : List RowEvent} (record : u.record = true)
    (h : applyControl env (u.afterStampedRow st.id store evs stamp) st f fs ctl accs (ofRow evs) = .next w e)
    (more : e = ofRow evs ++ added ctl) (i : ObjId) :
    w.trace.toList.countP (claimEvent i) =
      u.trace.toList.countP (claimEvent i) + claimed (RowEvent.accesses evs) i := by
  have row : Tally st.id u (u.afterStampedRow st.id store evs stamp) (ofRow evs) := by
    rw [Machine.afterStampedRow_eq]
    exact StepCounts.rowTally record store st.id evs stamp
  obtain ⟨es, eq, rest⟩ := StepCounts.controls (row.record.trans record) h
  have own : es = added ctl := List.append_cancel_left (eq.symm.trans more)
  obtain ⟨new, tr, named, _⟩ := rest.events
  have none_ : new.countP (claimEvent i) = 0 := by
    refine List.countP_eq_zero.mpr fun x hx hit => ?_
    have mem : Effect.shared ∈ added ctl := by
      rw [← own, ← named]
      exact List.mem_flatMap.mpr ⟨x, hx, claim_shared hit⟩
    cases ctl <;> simp [added] at mem
  have made : (u.afterStampedRow st.id store evs stamp).trace.toList =
      u.trace.toList ++ FrameStep.emitted ({ u with store } : Machine P) st.id (stamp.kinds evs) := by
    rw [Machine.afterStampedRow_eq]
    rw [FrameSample.claims_trace, FrameStep.emit_eq _ _ _ (by exact record)]
    exact FrameStep.trace_toList_append _ _
  rw [tr, made, List.countP_append, List.countP_append, none_, row_count, Nat.add_zero]

/-- Two rows of a member that make the same events with their controls, one
ending in a control that neither waits nor ends an atomic statement: the other
ends in one of the same effects, if it ends no atomic statement either, and the
two claim each word as often. -/
theorem same_rows {leftStamp rightStamp : WindowStamp} {windows : List (ActId × List WindowExtent)}
    {s₁ s₂ : Store} {evs₁ evs₂ : List RowEvent} {ctl₁ ctl₂ : Control P} {accs₁ accs₂ : List Access}
    (left : applyControl env (u.afterStampedRow st.id s₁ evs₁ leftStamp) st f fs ctl₁ accs₁ (ofRow evs₁) = .next w e)
    (right : applyControl env (u'.afterStampedRow st.id s₂ evs₂ rightStamp)
      { st with windows } f fs ctl₂ accs₂ (ofRow evs₂) = .next w' e')
    (recordU : u.record = true) (recordV : u'.record = true) (before : u'.trace = u.trace)
    (after : w'.trace = w.trace) (member : st.member = true) (named : st.id.isEmpty = false)
    (quiet : ctl₁.waits = false) (stays₁ : ∀ k, ctl₁ ≠ .atomicEnd k) (stays₂ : ∀ k, ctl₂ ≠ .atomicEnd k) :
    (∀ a b k, ctl₂ ≠ .close a b k) ∧ (∀ fn args s d, ctl₂ ≠ .endExecution fn args s d) ∧
      ofRow evs₂ ++ added ctl₂ = ofRow evs₁ ++ added ctl₁ ∧
      ∀ i, claimed (RowEvent.accesses evs₂) i = claimed (RowEvent.accesses evs₁) i := by
  have same := same_effects (row_tally recordU left) (row_tally (st := { st with windows }) recordV right) before after
  have inside : (st.id.isEmpty && fs.isEmpty) = false := by rw [named]; rfl
  have one := effects_added left stays₁ (by rintro a b k rfl; simp [Control.waits] at quiet)
    (by rintro a b s d rfl; simp [Control.waits] at quiet) inside
  have keeps : ∀ a b k, ctl₂ ≠ .close a b k := by
    rintro a b k rfl
    obtain ⟨o, mem⟩ := close_ends right
    rw [same, one] at mem
    rcases List.mem_append.mp mem with row | more
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp row
      cases eq
    · cases ctl₁ <;> simp [added] at more
  have goes : ∀ fn args s d, ctl₂ ≠ .endExecution fn args s d := by
    rintro fn args s d rfl
    simp [applyControl, member] at right
  have two := effects_added right stays₂ keeps goes inside
  refine ⟨keeps, goes, two.symm.trans (same.trans one), fun i => ?_⟩
  have second := row_claims (st := { st with windows }) recordV right two i
  rw [after, before] at second
  exact Nat.add_left_cancel (second.symm.trans (row_claims recordU left one i))

end Kernel.SerialEffects
