import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.MemberPlaceFrame

/-!
# The store after two independent steps (#1873)

Two steps of one machine that do not depend on each other write apart, so
taken in either order they leave one store. The places each writes hold what
it put there (`FrameRepeats`). A place no write covers may still stand above
a written one, as an array does whose elements the two steps write, and there
a step keeps the place's own shape (`PlaceFrame.Progress.observes`): with the
shapes equal at every place under a root, the root holds one value
(`PlaceFrame.lookup_of_shapes`).
-/

namespace Kernel.StepSquare

variable {C P : Type} [Code C P] {c : C} {env : Env} {m ma mb mab : Machine P} {a b : StepSource}

/-- Whether an event writes or consumes a place that covers `q`. -/
def Wrote (evs : List Event) (q : Place) : Prop :=
  ∃ e ∈ evs, ∃ x, e.kind = .access x ∧ x.writes = true ∧ x.place.covers q = true

theorem Wrote.alike {l l' : List Event} {q : Place} (h : EventsAlike l l') (w : Wrote l' q) : Wrote l q := by
  obtain ⟨e', he', x, k, wr, cv⟩ := w
  obtain ⟨e, he, al⟩ := h.mem he'
  exact ⟨e, he, x, al.kind k (by simp), wr, cv⟩

theorem overlaps_self (q : Place) : q.overlaps q = true := by
  simp [Place.overlaps, ov_covers_refl]

/-- What a step shows at a place that no write of it covers stays. -/
theorem observes {m m' : Machine P} {s : StepSource} {q : Place}
    (r : Reaches c env (Machine.start c) m) (h : stepAt c env m s = some m')
    (no : ¬ Wrote (stepEvents m m') q)
    (acts : ∀ act name, q.root = .binding act name → (act ∈ m.store.acts ↔ act ∈ m'.store.acts)) :
    m.store.observe q = m'.store.observe q :=
  (PlaceFrame.step (PlaceFrame.reached r) h).observes
    (fun e he x k w => by
      cases hc : x.place.covers q with
      | false => rfl
      | true => exact (no ⟨e, he, x, k, w, hc⟩).elim) acts

/-- An activation one machine alone holds is one the step compares. -/
theorem stepActs_of_changed {m m' : Machine P} {s : StrandId} {act : ActId}
    (h : ¬ (act ∈ m.store.acts ↔ act ∈ m'.store.acts)) : act ∈ m.stepActs m' s := by
  unfold Machine.stepActs
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_append.mpr ?_, contains_bne_iff.mpr h⟩)
  by_cases hm : act ∈ m.store.acts
  · exact .inl hm
  · exact .inr (Classical.byContradiction fun hn => h ⟨fun x => absurd x hm, fun x => absurd x hn⟩)

/-- A binding of an activation `a` compares and `b` does not keeps its value
at `b`'s step after `a`'s. -/
theorem kept (reach : Reaches c env (Machine.start c) ma) (hab : stepAt c env ma b = some mab)
    (al : EventsAlike (stepEvents ma mab) (stepEvents m mb))
    (acts : ∀ act, act ∈ ma.stepActs mab b.concerns → act ∈ m.stepActs mb b.concerns)
    (spares : (stepLabelOf m mb b).Spares (stepLabelOf m ma a)) {act : ActId} {name : String}
    (hA : act ∈ m.stepActs ma a.concerns) (hB : act ∉ m.stepActs mb b.concerns) :
    mab.store.root? (.binding act name) = ma.store.root? (.binding act name) := by
  refine Classical.byContradiction fun ne => ?_
  rcases frameWrites C P c env ma mab b ⟨.binding act name, []⟩ reach hab ne with
    ⟨e', he', x, k, _, ov⟩ | ⟨act', name', eq, diff⟩
  · obtain ⟨e, he, ale⟩ := al.symm.mem he'
    refine (spares.2 e he).2.2.2.2.1 act hA name ?_
    unfold Event.names
    rw [ale.kind k (by simp)]
    have ov : (x.place.covers ⟨.binding act name, []⟩ || Place.covers ⟨.binding act name, []⟩ x.place) = true := ov
    rcases Bool.or_eq_true _ _ ▸ ov with h | h
    · exact ((ov_covers_iff.mp h).1).symm
    · exact (ov_covers_iff.mp h).1
  · cases eq
    exact hB (acts act (stepActs_of_changed diff))

/-- Two independent steps of one machine that each read alike after the other
leave one store in either order, given that each begins and ends the
activations it does alone. -/
theorem sameStore (frame : FrameRepeats) (r : Reaches c env.unordered (Machine.start c) m)
    (ha : stepAt c env.unordered m a = some ma) (hb : stepAt c env.unordered m b = some mb)
    (ind : (stepLabelOf m ma a).Independent (stepLabelOf m mb b))
    (ra : ReadsAgree env.unordered m mb ma a.concerns) (rb : ReadsAgree env.unordered m ma mb b.concerns)
    (actsA : ∀ n, stepAt c env.unordered mb a = some n → ∀ act, act ∈ mb.stepActs n a.concerns →
      act ∈ m.stepActs ma a.concerns)
    (actsB : ∀ n, stepAt c env.unordered ma b = some n → ∀ act, act ∈ ma.stepActs n b.concerns →
      act ∈ m.stepActs mb b.concerns) :
    ∃ mab mba, stepAt c env.unordered ma b = some mab ∧ stepAt c env.unordered mb a = some mba ∧
      SameStore mab.store mba.store := by
  have reachA := r.tail ha
  have reachB := r.tail hb
  obtain ⟨mba, hba, ea, _, _, _, wa, ca, _⟩ := frame C P c env m ma mb a r reachB trivial ha ra
  obtain ⟨mab, hab, eb, _, _, _, wb, cb, _⟩ := frame C P c env m mb ma b r reachA trivial hb rb
  have actsA := actsA mba hba
  have actsB := actsB mab hab
  obtain ⟨_, apart, _, spB, spA⟩ := ind
  refine ⟨mab, mba, hab, hba, fun root => ?_⟩
  by_cases hA : ∃ act name, root = .binding act name ∧ act ∈ m.stepActs ma a.concerns
  · obtain ⟨act, name, rfl, hA⟩ := hA
    rw [((ca act hA).2 name).1]
    by_cases hB : act ∈ m.stepActs mb b.concerns
    · rw [((cb act hB).2 name).1, ((ra.activations act hA).2 name).1, ((rb.activations act hB).2 name).1]
    · exact kept reachA hab eb actsB spB hA hB
  by_cases hB : ∃ act name, root = .binding act name ∧ act ∈ m.stepActs mb b.concerns
  · obtain ⟨act, name, rfl, hB⟩ := hB
    rw [((cb act hB).2 name).1]
    exact (kept reachB hba ea actsA spA hB fun h => hA ⟨act, name, rfl, h⟩).symm
  show mab.store.get? ⟨root, []⟩ = mba.store.get? ⟨root, []⟩
  refine PlaceFrame.lookup_of_shapes fun q hq => ?_
  have hr : q.root = root := (ov_covers_iff.mp hq).1
  have same : ∀ {x y : Machine P} {s : StrandId}, (∀ act name, q.root = .binding act name → act ∉ x.stepActs y s) →
      ∀ act name, q.root = .binding act name → (act ∈ x.store.acts ↔ act ∈ y.store.acts) :=
    fun no act name e => Classical.byContradiction fun d => no act name e (stepActs_of_changed d)
  have noA : ∀ act name, q.root = .binding act name → act ∉ m.stepActs ma a.concerns :=
    fun act name e h => hA ⟨act, name, hr ▸ e, h⟩
  have noB : ∀ act name, q.root = .binding act name → act ∉ m.stepActs mb b.concerns :=
    fun act name e h => hB ⟨act, name, hr ▸ e, h⟩
  have shape : ∀ {s t : Store}, s.observe q = t.observe q → (s.get? q).map Held.shape = (t.get? q).map Held.shape :=
    fun h => congrArg Prod.snd h
  have after_b : ¬ Wrote (stepEvents m mb) q → ma.store.observe q = mab.store.observe q := fun no =>
    observes reachA hab (fun w => no (w.alike eb.symm)) (same fun act name e h => noB act name e (actsB act h))
  have after_a : ¬ Wrote (stepEvents m ma) q → mb.store.observe q = mba.store.observe q := fun no =>
    observes reachB hba (fun w => no (w.alike ea.symm)) (same fun act name e h => noA act name e (actsA act h))
  by_cases wA : Wrote (stepEvents m ma) q
  · have nB : ¬ Wrote (stepEvents m mb) q := by
      rintro ⟨e', he', y, k', _, cy⟩
      obtain ⟨e, he, x, k, wx, cx⟩ := wA
      cases ov : x.place.overlaps y.place with
      | true =>
        have := (apart e he e' he' x y k k' ov).1
        rw [wx] at this
        cases this
      | false =>
        have := ov_apart_of_covers ov cx cy
        rw [overlaps_self] at this
        cases this
    rw [wa q wA]
    exact (shape (after_b nB)).symm
  by_cases wB : Wrote (stepEvents m mb) q
  · rw [wb q wB]
    exact shape (after_a wA)
  exact shape ((after_b wB).symm.trans (((observes r ha wA (same noA)).symm.trans
    (observes r hb wB (same noB))).trans (after_a wA)))

end Kernel.StepSquare
