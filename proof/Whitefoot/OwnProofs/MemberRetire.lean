import Whitefoot.OwnProofs.MemberDispatch

/-!
# A member's empty return

The machine ends just the member activation. Its row has no events or
results. The projected strand takes two turns, one to drop that activation
and one to enter the origin of the exposed statement.
-/

namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [Code C P] [PointReading P]
  {c : C} {env : Env} {m w : Machine P} {t : Strand P} {f below : Frame P}
  {tail : List (Frame P)} {extra : Extra} {n : NodeMap P Ty}

def retireBase {Q : Type} (u : Machine Q) (s : StrandId) (a : ActId) : Machine Q :=
  (u.emit s (activationEnd u a)).dropActivation a

omit [PointReading P] in
theorem empty_return
    (running : Launch.Running c env m t f (below :: tail) m.store [] (.ret []))
    (ds : f.dests = []) (cs : f.children = []) (step : stepBy c env m t.id = some w) :
    (m.store.held f.act (t.redirect.map (·.2))).any Held.releaseWork = false ∧
    w = (retireBase m t.id f.act).setStrand
      { t with frames := below :: tail, steps := t.steps + 1 } := by
  let tick := { t with steps := t.steps + 1 }
  have frames : tick.frames = f :: below :: tail := running.frames
  have ran : execRow tick.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok m.store [] (.ret []) := running.row
  have unchanged : m.afterRow tick.id m.store [] = m := by
    unfold Machine.afterRow
    rw [List.map_nil, Machine.emit_nil]
    rfl
  rw [stepBy, running_at running.live running.lookup running.active running.room
    running.empty running.mode, row_control frames ran, unchanged] at step
  cases clean : (m.store.held f.act (t.redirect.map (·.2))).any Held.releaseWork with
  | true =>
    simp [applyControl, tick, ds, cs, clean] at step
  | false =>
    refine ⟨rfl, ?_⟩
    have eq : some ((retireBase m t.id f.act).setStrand
        { t with frames := below :: tail, steps := t.steps + 1 }) = some w := by
      simp only [applyControl, tick, ds, cs, clean] at step
      exact step
    exact (Option.some.inj eq).symm

theorem return_count
    (running : Launch.Running c env m t f (below :: tail) m.store [] (.ret []))
    (diff : f.act ≠ f.readAct) (timed : Timed c env extra m (.strand t.id) w) :
    boundary extra t.id (t.steps + 1) = boundary extra t.id t.steps + 1 + 1 := by
  have more := timed.2 t.id rfl t running.lookup
  simp only [extraSteps, running.empty, running.mode, running.frames, running.row,
    beq_eq_false_iff_ne.mpr diff, Bool.false_eq_true, ↓reduceIte] at more
  rw [boundary, more]

theorem project_retire (clock : Numbering) (n : NodeMap P Ty) (u : Machine P)
    (s : StrandId) (a : ActId) :
    project clock n (retireBase u s a) = retireBase (project clock n u) s a := by
  unfold retireBase
  rw [show activationEnd (project clock n u) a = activationEnd u a from rfl, project_emit]
  rfl

/-- At the second boundary the statement exposed by the empty return
has the destinations and children of the waiting activation. -/
theorem projected_return
    (running : Launch.Running c env m t f (below :: tail) m.store [] (.ret []))
    (exposed : Exposes n f below tail)
    (ends : MemberControl.ends n f below (Code.rowAt c f.point f.act) = true)
    (timed : Timed c env extra m (.strand t.id) w) :
    let view := project (ofExtra extra) n
    let st := strand Point.own (stack n) (boundary extra) t
    view w = (retireBase (view m) t.id f.act).setStrand
      { st with frames := stack n (below :: tail), steps := st.steps + 1 + 1 } := by
  obtain ⟨_, eq⟩ := empty_return running exposed.1 exposed.2.1 timed.1
  have count := return_count running (MemberControl.handover ends).2.2.1 timed
  dsimp only
  rw [eq, project_set, project_retire]
  simp only [strand, ofExtra, count]

end Kernel.InOrder
