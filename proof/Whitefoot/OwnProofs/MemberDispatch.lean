module

public import Whitefoot.OwnProofs.MemberReturns
public import Whitefoot.OwnProofs.MemberLaunch
public import Whitefoot.OwnProofs.MemberBegins
public import Whitefoot.OwnProofs.NodeAcceptance

/-!
# Dispatching checked rows in the projection

Only a launch and a member's empty return need intermediate machines.
The environment's decision at the launch follows from the successor's
membership record. Its predecessor still admits either choice.
-/

@[expose] public section


namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  (R : Realized C P Ty) (sizes : Extra) (last : Machine P)
  (pieces : Machine (Point P) → StepSource → Machine (Point P) → Prop)

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)
local notation "scheduled" => schedule R sizes last pieces
local notation "S" => run R (ofExtra sizes) (order last) (scheduled)

omit [DecidableEq Ty] in
theorem no_extra {u : Machine P} {s t f rest store events ctl}
    (runs : RunningFrame R.code R.env u s t f) (frames : t.frames = f :: rest)
    (ran : R.result u t f = .ok store events ctl)
    (read : SingleControl R.nodeOf f rest ctl) :
    extraSteps R.code u t = 0 := by
  obtain ⟨_, _, _, empty, md, _⟩ := runs
  unfold Realized.result at ran
  simp only [extraSteps, empty, md, frames, ran]
  cases ctl with
  | overlap => exact False.elim read
  | ret results =>
    have eq : f.readAct = f.act := read
    cases results <;> simp [eq]
  | _ => rfl

/-- The member returning here has no result destinations or children.
The exposed frame can run the following statement. -/
def Exposes (n : NodeMap P Ty) (f below : Frame P) (tail : List (Frame P)) : Prop :=
  f.dests = [] ∧ f.children = [] ∧ speaks n below tail

omit [DecidableEq Ty] in
theorem Exposes.handover {f below : Frame P} {tail : List (Frame P)}
    (exposed : Exposes R.nodeOf f below tail)
    (ends : MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true) :
    ∃ g gs, stack R.nodeOf (below :: tail) = g :: gs ∧
      original g = below ∧ g.act = f.readAct ∧
      nodes R.nodeOf g.point = R.nodeOf below.point ∧
      stack R.nodeOf (f :: below :: tail) =
        { g with point := .returning f.point f.act (expand g), origin := f.origin } :: gs ∧
      nodes R.nodeOf (.returning f.point f.act (expand g)) = nodes R.nodeOf g.point := by
  obtain ⟨ds, cs, next⟩ := exposed
  obtain ⟨g, gs, frames, orig, act, pointEq, _⟩ := speaking_head R.code next
  have same := (MemberControl.handover ends).2.2.2.1
  exact ⟨g, gs, frames, orig, act.trans same.symm, pointEq,
    returning_stack ends ds cs frames act pointEq⟩

/-- Structural facts about points used when projecting a running row. -/
def FrameReadings (u : Machine P) : Prop :=
  ∀ s t f rest, RunningFrame R.code R.env u s t f → t.frames = f :: rest →
    (R.nodeOf f.point ≠ none → speaks R.nodeOf f rest) ∧
    (∀ below tail, rest = below :: tail →
      MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true →
      Exposes R.nodeOf f below tail) ∧
    ∀ store events ctl, R.result u t f = .ok store events ctl →
      EntryReadsOwn ctl ∧ (f.readAct = f.act → ∀ p ∈ ctl.continuations,
        ({ f with point := p } : Frame P).readAct = f.act)

/-- The two expansions of a successful row use the same source
and successor as its original machine step. -/
theorem group_turn {u v : Machine P} {s : StrandId}
    (timed : Timed R.code R.env sizes u (.strand s) v) (after : NoneTaken v)
    (checks : RowsAt R u) (readings : FrameReadings R u)
    {t : Strand P} {f : Frame P} {rest : List (Frame P)}
    (runs : RunningFrame R.code R.env u s t f) (frames : t.frames = f :: rest)
    (active : t.completed = false) (ready : u.exhausted R.env = false)
    {store events ctl} (ran : R.result u t f = .ok store events ctl)
    (direct : stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (view u)
      (.strand s) = some (view v) → Turns R sizes pieces u (.strand s) v)
    (launch : Timed R.code R.env sizes u (.strand t.id) v →
      ∀ g fs ms cells next, Launch.Running R.code R.env u t g fs u.store [] (.overlap ms cells next) →
      ∀ b fn j node, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
      MemberControl.launch u.store b fn R.nodeOf g (u.counts g.origin).started node ms next = true →
      R.env.overlap g.origin (u.counts g.origin).sites = false → Turns R sizes pieces u (.strand t.id) v)
    (retire : Timed R.code R.env sizes u (.strand t.id) v →
      ∀ g below tail, Launch.Running R.code R.env u t g (below :: tail) u.store [] (.ret []) →
      RowUnapplied R.code u t g (below :: tail) → Exposes R.nodeOf g below tail →
      MemberControl.ends R.nodeOf g below (Code.rowAt R.code g.point g.act) = true →
      Turns R sizes pieces u (.strand t.id) v) :
    Turns R sizes pieces u (.strand s) v := by
  have idEq : t.id = s := by simpa using List.find?_some runs.2.2.1
  subst s
  obtain ⟨atNode, expose, points⟩ := readings t.id t f rest runs frames
  have running : Launch.Running R.code R.env u t f rest store events ctl :=
    ⟨runs.2.1, runs.2.2.1, active, ready, runs.2.2.2.1, runs.2.2.2.2.1, frames, ran⟩
  obtain ⟨plain, checked⟩ := checks t.id t f rest runs frames
  rcases checked with
    ⟨fn, j, c, _, node, found, body, ok⟩ | ⟨below, tail, rfl, ends⟩ | lib
  · have top := atNode (by rw [found]; simp)
    rw [ran] at ok
    obtain ⟨seen, read, _⟩ := checked_control ok
    by_cases group : ∃ ms cells next, ctl = .overlap ms cells next
    · obtain ⟨ms, cells, next, rfl⟩ := group
      cases ms with
      | nil => simp [MemberControl.read] at read
      | cons pair ms =>
        obtain ⟨p, args⟩ := pair
        simp only [MemberControl.read] at read
        split at read
        · rename_i accepted
          have choice := ((launch_choice running timed.1 rfl).mp after).2
          obtain rfl := launch_silent ok accepted
          obtain rfl := same_store ran
          obtain ⟨b, inProg, _, atBody, rfl⟩ := nodeAt?_some body
          exact launch timed f rest _ cells next running
            b fn j node found inProg atBody accepted choice
        · cases read
    · have single : ∀ ms cells next, ctl ≠ .overlap ms cells next :=
        fun ms cells next eq => group ⟨ms, cells, next, eq⟩
      obtain ⟨entry, continues⟩ := points store events ctl ran
      have checked := SingleControl.of_read read single
      have one := no_extra R runs frames ran checked
      apply direct
      apply row_scheduled R.nodeOf timed runs frames plain active ready top ran one
      exact same_checked _ _ _ _ _ _ _ _ _ top checked entry continues
  · have endRow := (MemberControl.handover ends).1
    unfold Realized.result at ran
    rw [endRow] at ran
    cases ran
    exact retire timed f below tail running plain (expose below tail rfl ends) ends
  · obtain ⟨kind, one⟩ := lib.ends ran
    have top : speaks R.nodeOf f rest := .inl lib.own
    have checked : SingleControl R.nodeOf f rest ctl := SingleControl.of_supplied lib.own kind one
    obtain ⟨entry, continues⟩ := points store events ctl ran
    apply direct
    exact row_scheduled R.nodeOf timed runs frames plain active ready top ran (no_extra R runs frames ran checked)
      (same_checked _ _ _ _ _ _ _ _ _ top checked entry continues)

theorem simulateGroups (limit : NoneTaken last)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u)
    (waiting : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u →
      u.ended = none → ∀ t ∈ u.strands, t.completed = false → WaitsInFrame t)
    (readings : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → FrameReadings R u)
    (part : ∀ a src b, pieces a src b → (S).Steps a src b ∧ Position R sizes last b ∧ Follows R sizes a b)
    (launch : ∀ u (t : Strand P) v, startTo u → Timed R.code R.env sizes u (.strand t.id) v →
      Reaches R.code R.env v last → NoneTaken v →
      ∀ f rest ms cells next,
      Launch.Running R.code R.env u t f rest u.store [] (.overlap ms cells next) →
      ∀ b fn j node, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
      MemberControl.launch u.store b fn R.nodeOf f (u.counts f.origin).started node ms next = true →
      R.env.overlap f.origin (u.counts f.origin).sites = false → Turns R sizes (scheduled) u (.strand t.id) v)
    (retire : ∀ u (t : Strand P) v, startTo u → Timed R.code R.env sizes u (.strand t.id) v →
      Reaches R.code R.env v last → NoneTaken v →
      ∀ f below tail, Launch.Running R.code R.env u t f (below :: tail) u.store [] (.ret []) →
      RowUnapplied R.code u t f (below :: tail) → Exposes R.nodeOf f below tail →
      MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true →
      Turns R sizes (scheduled) u (.strand t.id) v) :
    Simulation R sizes last (scheduled) := by
  apply simulateRows R sizes last pieces limit rows waiting part
  intro u s v start timed finish after checks t f rest runs frames active ready store events ctl ran
  have before := limit.before runs.1 (.step _ _ _ _ timed.1 finish)
  exact group_turn R sizes (scheduled) timed after checks
    (readings u runs.1 (.step _ _ _ _ timed.1 finish) before) runs frames active ready ran
    (fun ok => .one (Or.inl ⟨u, v, start, timed, finish, rfl, rfl, ok⟩))
    (fun edge => launch u t v start edge finish after)
    (fun edge => retire u t v start edge finish after)

end Kernel.InOrder
