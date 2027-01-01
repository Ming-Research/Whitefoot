module

public import Whitefoot.OwnProofs.MemberRetire

/-!
# The two shifts at the end of a member

Both shifts stay at the node of the next statement. The first drops the
activation. The second changes only the point, origin and turn number.
-/

@[expose] public section


namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [Code C P] [PointReading P]
  (R : Realized C P Ty) (sizes : Extra) (last : Machine P)
  (goes : Machine (Point P) → StepSource → Machine (Point P) → Prop)
  {m w : Machine P} {t : Strand P} {f below : Frame P} {tail : List (Frame P)}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "S" => run R (ofExtra sizes) (order last) goes

def returningFrame (f : Frame P) (g : Frame (Point P)) : Frame (Point P) :=
  { g with point := .returning f.point f.act (expand g), origin := f.origin }

def movingFrame (m : Machine P) (f : Frame P) (g : Frame (Point P)) (p : P) : Frame (Point P) :=
  { g with point := .moving p m (R.val m f), origin := f.origin }

def betweenStrand (m : Machine P) (t : Strand P) (f : Frame P) (g : Frame (Point P))
    (gs : List (Frame (Point P))) (p : P) : Strand (Point P) :=
  { mapped t with frames := movingFrame R m f g p :: gs, pending := [], steps := (mapped t).steps + 1 }

def betweenReturn (m : Machine P) (t : Strand P) (f : Frame P) (g : Frame (Point P))
    (gs : List (Frame (Point P))) (p : P) : Machine (Point P) :=
  (retireBase (view m) t.id f.act).setStrand (betweenStrand R sizes m t f g gs p)

theorem handover_steps
    (running : Launch.Running R.code R.env m t f (below :: tail) m.store [] (.ret []))
    (plain : RowUnapplied R.code m t f (below :: tail)) (exposed : Exposes R.nodeOf f below tail)
    (ends : MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true)
    (timed : Timed R.code R.env sizes m (.strand t.id) w)
    (node : hasNode R (.own below.point) = true)
    (g : Frame (Point P)) (gs : List (Frame (Point P)))
    (frames : stack R.nodeOf (below :: tail) = g :: gs)
    (act : g.act = below.readAct) (pointEq : nodes R.nodeOf g.point = R.nodeOf below.point)
    (drop : (S).Shifts (view m) t.id (returningFrame f g) gs f.origin
      (retireBase (view m) t.id f.act))
    (turn : let mid := betweenReturn R sizes m t f g gs below.point
            (S).Shifts mid t.id (movingFrame R m f g below.point) gs g.origin mid) :
    let mid := betweenReturn R sizes m t f g gs below.point
    (S).Steps (view m) (.strand t.id) mid ∧ Inside R sizes m mid ∧
      (S).Steps mid (.strand t.id) (view w) := by
  intro mid
  obtain ⟨old, same⟩ := returning_stack ends exposed.1 exposed.2.1 frames act pointEq
  have before : (view m).strand? t.id = some (mapped t) := by
    unfold project
    rw [lookup, running.lookup]
    rfl
  have md : (mapped t).mode = .run := by
    change mode Point.own t.mode = _
    rw [running.mode]
    rfl
  have idleAt : idle R (returningFrame f g).point = true := by
    change hasNode R (.returning f.point f.act (expand g)) = true
    unfold hasNode at node ⊢
    rw [same, pointEq]
    exact node
  refine ⟨.shift ⟨mapped t, returningFrame f g, gs, .moving below.point m (R.val m f), f.origin, _,
    running.live, before, running.active, running.empty, md, ?_, idleAt,
    (same.trans pointEq).symm, drop, rfl⟩,
    inside_return R sizes running (MemberControl.handover ends).2.2.1 timed g gs (.moving below.point m (R.val m f)) node, ?_⟩
  · exact (congrArg (stack R.nodeOf) running.frames).trans old
  let st := betweenStrand R sizes m t f g gs below.point
  have live : mid.ended = none := by
    change ((view m).emit t.id (activationEnd (view m) f.act)).ended = none
    unfold Machine.emit
    split <;> exact running.live
  have after : mid.strand? t.id = some st := by
    change ((retireBase (view m) t.id f.act).setStrand st).strand? t.id = _
    rw [look_setStrand]
    have kept : (retireBase (view m) t.id f.act).strands = (view m).strands := by
      unfold retireBase
      rw [Machine.dropActivation_strands, Machine.emit_strands]
    unfold Machine.strand? at before ⊢
    rw [kept, before]
    simp [show st.id = t.id from rfl]
  refine .shift ⟨st, movingFrame R m f g below.point, gs, g.point, g.origin, mid,
    live, after, running.active, rfl, md, rfl, node, pointEq, turn, ?_⟩
  have final := projected_return running plain exposed ends timed
  dsimp only at final
  rw [final, frames]
  unfold mid betweenReturn
  refine Eq.trans ?_ (setStrand_twice (retireBase (view m) t.id f.act) (v := betweenStrand R sizes m t f g gs below.point)
    (w := { st with frames := g :: gs, pending := [], steps := st.steps + 1 }) rfl).symm
  simp only [st, betweenStrand, strand, running.empty]

end Kernel.InOrder
