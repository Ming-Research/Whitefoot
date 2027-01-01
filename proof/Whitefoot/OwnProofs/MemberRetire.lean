module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.OwnProofs.MemberDispatch

/-!
# A member's empty return

The machine ends just the member activation. Its row has no events or
results. The projected strand takes two turns, one to drop that activation
and one to enter the origin of the exposed statement.
-/

@[expose] public section


namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [Code C P] [PointReading P]
  {c : C} {env : Env} {m w : Machine P} {t : Strand P} {f below : Frame P}
  {tail : List (Frame P)} {extra : Extra} {n : NodeMap P Ty}

def retireBase {Q : Type} (u : Machine Q) (s : StrandId) (a : ActId) : Machine Q :=
  (u.emit s (activationEnd u a)).dropActivation a

theorem retire_objects {Q : Type} (u : Machine Q) (s : StrandId) (a : ActId) :
    (retireBase u s a).objects = u.objects := by
  unfold retireBase Machine.dropActivation Machine.emit
  split <;> rfl

omit [PointReading P] in
theorem empty_return
    (running : Launch.Running c env m t f (below :: tail) m.store [] (.ret []))
    (plain : RowUnapplied c m t f (below :: tail)) (ds : f.dests = []) (cs : f.children = []) (step : stepBy c env m t.id = some w) :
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
    running.empty running.mode, row_control frames (.inr plain) ran, unchanged] at step
  cases clean : (m.store.held f.act (t.redirect.map (·.2))).any Held.releaseWork with
  | true =>
    simp [applyControl, tick, ds, cs, clean] at step
  | false =>
    refine ⟨rfl, ?_⟩
    have eq : some ((retireBase m t.id f.act).setStrand
        { t with frames := below :: tail, steps := t.steps + 1 }) = some w := by
      simp only [applyControl, tick, ds, cs, clean, List.isEmpty_cons, Bool.and_false] at step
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
    (plain : RowUnapplied c m t f (below :: tail)) (exposed : Exposes n f below tail)
    (ends : MemberControl.ends n f below (Code.rowAt c f.point f.act) = true)
    (timed : Timed c env extra m (.strand t.id) w) :
    let view := project (ofExtra extra) n
    let st := strand Point.own (stack n) (boundary extra) t
    view w = (retireBase (view m) t.id f.act).setStrand
      { st with frames := stack n (below :: tail), steps := st.steps + 1 + 1 } := by
  obtain ⟨_, eq⟩ := empty_return running plain exposed.1 exposed.2.1 timed.1
  have count := return_count running (MemberControl.handover ends).2.2.1 timed
  dsimp only
  rw [eq, project_set, project_retire]
  simp only [strand, ofExtra, count]


variable (R : Realized C P Ty) (sizes : Extra)

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)

omit [Code C P] in
/-- A launch or return can change the store and the trace between
boundaries. Only its own strand changes in the strand list. -/
theorem inside_set {base : Machine (Point P)} {st : Strand (Point P)}
    {g : Frame (Point P)} {gs : List (Frame (Point P))}
    (live : m.ended = none) (found : m.strand? t.id = some t)
    (kept : base.strands = (view m).strands) (idEq : st.id = t.id)
    (active : st.completed = false) (frames : st.frames = g :: gs)
    (moves : moving R g.point = true)
    (lo : boundary sizes t.id t.steps < st.steps)
    (hi : st.steps < boundary sizes t.id (t.steps + 1)) :
    Inside R sizes m (base.setStrand st) := by
  have initial : (view m).strand? t.id = some (mapped t) := by
    unfold project
    rw [lookup, found]
    rfl
  have same (s : StrandId) : base.strand? s = (view m).strand? s := by
    unfold Machine.strand?
    rw [kept]
  refine ⟨live, t.id, st, g, gs, t.steps, ⟨_, initial, rfl⟩, ?_, active, frames, moves, lo, hi, ?_⟩
  · rw [look_setStrand, same, initial]
    simp [idEq]
  · intro s ne
    rw [look_setStrand, same]
    simp [idEq, ne]

/-- The turn between the drop and the handover is strictly internal.
It cannot become an extra execution point for another strand. -/
theorem inside_return
    (running : Launch.Running R.code R.env m t f (below :: tail) m.store [] (.ret []))
    (diff : f.act ≠ f.readAct) (timed : Timed R.code R.env sizes m (.strand t.id) w)
    (g : Frame (Point P)) (gs : List (Frame (Point P))) (q : Point P)
    (node : moving R q = true) :
    Inside R sizes m ((retireBase (view m) t.id f.act).setStrand
      { mapped t with frames := { g with point := q, origin := f.origin } :: gs,
                      pending := [], steps := (mapped t).steps + 1 }) := by
  refine inside_set R sizes (t := t) (g := { g with point := q, origin := f.origin })
    (gs := gs) running.live running.lookup ?_ rfl running.active rfl node ?_ ?_
  · unfold retireBase
    rw [Machine.dropActivation_strands, Machine.emit_strands]
  · exact Nat.lt_succ_self _
  · rw [return_count running diff timed]
    exact Nat.lt_succ_self _

end Kernel.InOrder
