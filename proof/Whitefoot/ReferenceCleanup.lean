import Whitefoot.ReferenceRoots

/-! # Reference roots between source rows

In the explicit runs, the only communication of reference bindings is
through preparation and hand-back. In particular, joining a strand has
no separate result destination. -/

namespace Kernel.ReferenceRoots

variable {code : SiteCode} {s t : Store} {m n : Machine SourcePt}
  {c : Started SiteCode} {env : Env} {L : Ledger}

theorem Stored.still (before : Stored code s) (quiet : FrameReach.Still s t) :
    Stored code t := by
  intro a r out h lookup p mem
  have places : h.places ≠ [] := List.ne_nil_of_mem mem
  exact before a r out h ((quiet.refs _ h lookup places).resolve_right id) p mem

theorem Stored.drops (before : Stored code s) (acts : List ActId) :
    Stored code (acts.foldl Store.dropActivation s) := by
  induction acts generalizing s with
  | nil => exact before
  | cons a rest ih => exact ih (before.drop a)

structure LocalSteps (m : Machine SourcePt) : Prop where
  objects : m.objects = []
  result : ∀ y ∈ m.strands, y.resultTo = none
  mode : ∀ y ∈ m.strands, y.mode = .run ∨ ∃ ids cells q, y.mode = .joining ids cells q

theorem LocalSteps.start (empty : c.start.objects = []) :
    LocalSteps (Machine.start c) := by
  constructor
  · have objects : (Code.entryStart c).objects = [] := empty
    simp only [Machine.start, Machine.startAt, objects]
    rfl
  · intro y mem
    cases List.mem_singleton.mp mem
    rfl
  · intro y mem
    cases List.mem_singleton.mp mem
    exact .inl rfl

theorem Stored.pending {x : Strand SourcePt} {p : Pending} {e : List Effect}
    (before : Stored code m.store) (localSteps : LocalSteps m)
    (move : pendingStep m x p = .next n e) : Stored code n.store := by
  cases p with
  | release place walk =>
    simp only [pendingStep] at move
    split at move
    · rename_i b pend released
      cases move
      exact before.still (FrameReach.Quiet.ofRelease released)
    · cases move
  | endOfLife o r =>
    simp [pendingStep, endOfLife, Machine.obj?, localSteps.objects] at move
  | drop act =>
    simp only [pendingStep] at move
    split at move
    · cases move
    · cases move
      simp only [Machine.setStrand, Machine.dropActivation_store, Machine.emit_store]
      exact before.drop act

private theorem noResults {y : StrandId} {reach : StrandReach}
    (none_ : ∀ x ∈ m.strands, x.resultTo = none) (ids : List StrandId) :
    joinResults m y reach ids = .ok m := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    rw [joinResults]
    cases get : m.strand? i with
    | none => exact ih
    | some x =>
      rw [none_ x (List.mem_of_find?_eq_some get)]
      exact ih

theorem Stored.join {x : Strand SourcePt} {e : List Effect} {ids : List StrandId}
    {cells : List Cell} {q : SourcePt} (before : Stored c.code m.store)
    (localSteps : LocalSteps m) (live : m.ended = none) (lookup : m.strand? x.id = some x)
    (active : x.completed = false) (room : m.exhausted env = false)
    (empty : x.pending = []) (mode : x.mode = .joining ids cells q)
    (move : stepStrand c env m x.id = .next n e) : Stored c.code n.store := by
  simp only [stepStrand, live, lookup, active, room, empty, mode, Bool.false_eq_true, ↓reduceIte] at move
  split at move
  · cases move
  split at move
  · rename_i reduced reducedEq
    have same := OwnStep.reduceCells_strands cells reducedEq
    rw [Machine.emit_strands] at same
    have none_ : ∀ z ∈ reduced.strands, z.resultTo = none := by
      rw [same]
      exact localSteps.result
    rw [noResults none_ ids] at move
    cases move
    have quiet := FrameReach.Quiet.ofReduces reducedEq
    rw [Machine.emit_store] at quiet
    simp only [Machine.setStrand, Machine.dropActivations, Machine.emit_store]
    exact (before.still quiet).drops _
  · cases move

#print axioms LocalSteps.start
#print axioms Stored.pending
#print axioms Stored.join

end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}

/-- The only remaining writes to check are source rows away from a
launch site. The prepared arguments are taken from the running frame. -/
theorem Stored.step {src : StepSource}
    (ok : ReferenceRun c.code) (names : sourceNames c.code = true)
    (past : Followed c env m L) (before : Stored c.code m.store)
    (prepared : StandingFrames.On (Prepared c.code) m) (localSteps : LocalSteps m)
    (move : stepAt c env m src = some n)
    (away : ∀ x f fs store evs ctl, Launch.Running c env m x f fs store evs ctl →
      stepBy c env m x.id = some n → c.code.siteAt f.point = none → Stored c.code n.store) :
    Stored c.code n.store := by
  cases src with
  | terminate =>
    simp only [stepAt] at move
    split at move
    · unfold terminateStep at move
      split at move <;> try contradiction
      split at move <;> try contradiction
      cases move
      exact before
    · cases move
  | host id =>
    simp only [stepAt] at move
    split at move
    · unfold produceStep at move
      cases lookup : m.strand? id with
      | none => simp [lookup] at move
      | some x =>
        rcases localSteps.mode x (List.mem_of_find?_eq_some lookup) with mode | ⟨_, _, _, mode⟩ <;>
          simp [lookup, mode] at move
    · cases move
  | strand id =>
    change stepBy c env m id = some n at move
    obtain ⟨u, effects, raw⟩ := stepBy_next move
    obtain ⟨live, ⟨x, lookup, active⟩, room⟩ := stepStrand_next_shape raw
    have key := strand?_id lookup
    subst id
    have mem := List.mem_of_find?_eq_some lookup
    cases owes : x.pending with
    | cons p rest =>
      rw [ReplaySteps.commitOf move raw]
      simp only [stepStrand, live, lookup, active, room, owes, Bool.false_eq_true, ↓reduceIte] at raw
      exact before.pending localSteps raw
    | nil =>
      rcases localSteps.mode x mem with mode | ⟨ids, cells, q, mode⟩
      · cases frames : x.frames with
        | nil => simp [stepStrand, live, lookup, active, room, owes, mode, rowStep, frames] at raw
        | cons f fs =>
          obtain ⟨store, evs, ctl, row, _⟩ := ReplaySteps.rowRaw raw lookup owes mode frames
          have run : Launch.Running c env m x f fs store evs ctl :=
            ⟨live, lookup, active, room, owes, mode, frames, row⟩
          cases here : c.code.siteAt f.point with
          | none => exact away x f fs store evs ctl run move here
          | some site =>
            have facing : f ∈ x.facing := by
              unfold Strand.facing
              rw [mode, frames]
              exact List.mem_cons_self
            exact (Prepared.site ok names past before (prepared x mem f facing) run move here).1
      · rw [ReplaySteps.commitOf move raw]
        exact before.join localSteps live lookup active room owes mode raw

#print axioms Stored.step

end Kernel.ReferenceRoots
