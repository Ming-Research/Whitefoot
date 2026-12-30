import Whitefoot.ReferenceRoots
import Whitefoot.OwnProofs.ExitControlSame
import Whitefoot.OwnProofs.Receivers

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

/-- Cleanup may release objects. It must not install the state of a
closed object into a reference output. -/
structure LocalStrand (x : Strand SourcePt) : Prop where
  queue : Receivers.Plain x.pending
  result : x.resultTo = none
  mode : x.mode = .run ∨ ∃ ids cells q, x.mode = .joining ids cells q

def LocalSteps (m : Machine SourcePt) : Prop := ∀ x ∈ m.strands, LocalStrand x

theorem LocalSteps.start (c : Started SiteCode) : LocalSteps (Machine.start c) := by
  intro y mem
  rw [List.mem_singleton.mp mem]
  exact ⟨Receivers.Plain.nil, rfl, .inl rfl⟩

theorem Stored.pending {x : Strand SourcePt} {p : Pending} {e : List Effect}
    (before : Stored code m.store) (plain : Receivers.Plain [p])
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
    cases r with
    | some d => exact (plain o d (List.mem_singleton_self _)).elim
    | none =>
      simp only [pendingStep] at move
      split at move
      · rename_i b pend life
        cases move
        rw [ControlSame.setStrand_store, StoreSame.endOfLife_none_store life]
        exact before
      · cases move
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
      exact fun z hz => (localSteps z hz).result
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
        rcases (localSteps x (List.mem_of_find?_eq_some lookup)).mode with mode | ⟨_, _, _, mode⟩ <;>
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
      have plain := (localSteps x mem).queue
      rw [owes] at plain
      refine before.pending ?_ raw
      intro o d bad
      exact plain o d (List.mem_cons.mpr (.inl (List.mem_singleton.mp bad)))
    | nil =>
      rcases (localSteps x mem).mode with mode | ⟨ids, cells, q, mode⟩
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

namespace Kernel.ReferenceRoots

variable {code : SiteCode} {s t : Store} {m n : Machine SourcePt}
  {c : Started SiteCode} {env : Env} {L : Ledger} {x : Strand SourcePt}
  {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store}
  {evs : List RowEvent} {ctl : Control SourcePt}

theorem Stored.plain (before : Stored code s) (writes : StackOrder.Plain s t) :
    Stored code t := by
  induction writes with
  | refl => exact before
  | put_plain _ write values ih =>
    apply ih.put write
    intro _ _ _ _ _ h eq p mem
    rw [FrameReach.value_places (values h eq)] at mem
    cases mem
  | drop _ a ih => exact ih.drop a

/-- A return writes only owned results after the row has performed
any reference hand-back. A scope exit merely queues its releases. -/
theorem Stored.finish (before : Stored c.code store)
    (run : Launch.Running c env m x f fs store evs ctl)
    (step : stepBy c env m x.id = some n)
    (kind : (∃ q, ctl = .goto q) ∨ (∃ ends rel q, ctl = .scopeExit ends rel q) ∨
      ∃ results, ctl = .ret results) : Stored c.code n.store := by
  obtain ⟨u, e, raw⟩ := stepBy_next step
  obtain ⟨_, _, _, row, control⟩ := ReplaySteps.rowRaw raw run.lookup run.empty run.mode run.frames
  cases run.row.symm.trans row
  rw [ReplaySteps.commitOf step raw]
  change Stored c.code u.store
  rcases kind with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
  · rw [ControlSame.goto_store control, ReplaySteps.rowMachine_store]
    exact before
  · rw [ControlSame.scopeExit_store control, ReplaySteps.rowMachine_store]
    exact before
  · have writes := (StackOrder.ret_filled control).plain
    rw [ReplaySteps.rowMachine_store] at writes
    exact before.plain writes

theorem Stored.returned {v : MemberAt} (ok : ReferenceRun c.code)
    (past : Followed c env m L) (before : Stored c.code m.store)
    (run : Launch.Running c env m x f fs store evs ctl)
    (step : stepBy c env m x.id = some n) (away : c.code.siteAt f.point = none)
    (role : f.point.caller = some (.member v)) (last : f.point.phase = memberReturnPhase) :
    Stored c.code n.store := by
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  have member := ((ok.running past run).1 v inside).1.hasMember ok.rows
  have row := run.row
  change execRow x.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
  have ret := own_execRow_finishes x.reach
    (v.handBack_finishes f.act (Q := fun k => k = .ret []) rfl) row
  have direct := SiteCode.noAccumulations.direct ok.direct past run.lookup v f.act
    (v.bound.filter fun r => (Place.binding f.act r).outsideCopies)
  exact (before.handBack direct row).finish run step (.inr (.inr ⟨[], ret⟩))

#print axioms Stored.finish
#print axioms Stored.returned

end Kernel.ReferenceRoots
