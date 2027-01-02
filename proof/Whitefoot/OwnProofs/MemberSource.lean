module

public import Whitefoot.OwnProofs.MemberReading
public import Whitefoot.OwnProofs.MemberRun

/-!
# The execution a run of the induction reads

A machine of the run whose strands all stand at points of the code is the
reading of one machine of the execution (`Ordered.boundary`). A frame the run
executes there is the frame of the execution that runs its row, read in the
activation that reached the group (`Faces`). The premises of chapter 7 pass
to the run, and its conclusions back, through these facts.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty) (sizes : Extra)
  (last : Machine P)

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)
local notation "S" => inOrder R sizes last

section
variable {P Ty : Type} [PointReading P]

/-- A member at its end does not speak for its activation. -/
theorem ends_silent {n : NodeMap P Ty} {f below : Frame P} {tail : List (Frame P)} {r : Row P} (top : speaks n f (below :: tail))
    (ends : MemberControl.ends n f below r = true) : False := by
  obtain ⟨_, absent, diff, _, p, at_, _⟩ := MemberControl.handover ends
  rcases top with same | ⟨_, _, _, none_, _⟩
  · exact diff same.symm
  · simp [NodeMap.stateNode, absent, none_] at at_

omit [PointReading P] in
/-- Only a creation is read as one. -/
theorem control_create {pt : P} {x : Option (ActId × List (Frame P))} {ctl : Control P} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {d : Place} {q : Point P} (eq : Control.create k w v d q = control pt x ctl) :
    ∃ p, ctl = .create k w v d p := by
  cases ctl with
  | create => cases eq; exact ⟨_, rfl⟩
  | overlap ms =>
    cases ms with
    | nil => cases eq
    | cons y ys => cases y; cases eq
  | _ => cases eq

omit [PointReading P] in
/-- Only a return is read as one. -/
theorem control_ret {pt : P} {x : Option (ActId × List (Frame P))} {ctl : Control P} {rs : List Owned}
    (eq : Control.ret rs = control pt x ctl) : ctl = .ret rs := by
  cases ctl with
  | ret => cases eq; rfl
  | overlap ms =>
    cases ms with
    | nil => cases eq
    | cons y ys => cases y; cases eq
  | _ => cases eq

end

/-- What the reading of an execution up to `last` rests on. The rows are those
of the machines passed on the way there. -/
structure Ordered : Prop where
  path : startTo last
  limit : NoneTaken last
  entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a
  rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u
  points : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → PointsRead R u

/-- A machine the execution passes on the way to `last`. -/
structure Passed (u : Machine P) : Prop where
  start : startTo u
  finish : Reaches R.code R.env u last

omit [DecidableEq Ty] in
theorem Passed.reach {R : Realized C P Ty} {sizes : Extra} {last u : Machine P} (h : Passed R sizes last u) :
    Reaches R.code R.env (Machine.start R.code) u := originalPath R sizes h.start

omit [DecidableEq Ty] in
/-- Such a machine is one the execution is up to `last` at. -/
theorem Passed.upTo {R : Realized C P Ty} {sizes : Extra} {last u : Machine P} (h : Passed R sizes last u) :
    UpTo R.code R.env last u := .of_path h.reach h.finish

omit [DecidableEq Ty] in
theorem Passed.within {R : Realized C P Ty} {sizes : Extra} {last u w : Machine P} (h : Passed R sizes last u)
    (at_ : UpTo R.code R.env u w) : UpTo R.code R.env last w := by
  rcases at_ with ⟨reach, v, src, step, rest⟩ | ⟨_, rfl⟩
  · exact .inl ⟨reach, v, src, step, Lineage.append rest h.finish⟩
  · exact h.upTo

omit [DecidableEq Ty] in
theorem Passed.crossed {R : Realized C P Ty} {sizes : Extra} {last u v w : Machine P} {src : StepSource}
    (h : Passed R sizes last u) (at_ : Crossed R.code R.env u v src w) : Crossed R.code R.env last v src w :=
  ⟨at_.1, at_.2.1, Lineage.append at_.2.2 h.finish⟩

/-- The frame `g` of the run's strand `t` at the machine read of `u` is frame
`f` of strand `st` there, which runs a row above `rest`. -/
structure Faces (u : Machine P) (s : StrandId) (t : Strand (Point P)) (g : Frame (Point P))
    (gs : List (Frame (Point P))) (st : Strand P) (f : Frame P) (rest : List (Frame P)) : Prop where
  running : RunningFrame R.code R.env u s st f
  same : t = mapped st
  frames : st.frames = f :: rest
  stand : Standing R.nodeOf R.prog s (f :: rest)
  shape : stack R.nodeOf (f :: rest) = g :: gs
  top : speaks R.nodeOf f rest
  orig : original g = f
  act : g.act = f.readAct
  node : nodes R.nodeOf g.point = R.nodeOf f.point
  code : Code.rowAt (Program.mk R.code) g.point g.act =
    row (control f.point (saved R.nodeOf f rest)) (Code.rowAt R.code f.point f.act)

variable {R sizes last}

theorem Ordered.here (h : Ordered R sizes last) : (S).At (view last) :=
  (group_simulation R sizes h.limit h.entry h.rows h.points).atLast h.path h.limit h.rows

theorem Ordered.passed_last (h : Ordered R sizes last) : Passed R sizes last last := ⟨h.path, .refl _⟩

theorem Ordered.untaken (h : Ordered R sizes last) {u : Machine P} (p : Passed R sizes last u) : NoneTaken u :=
  h.limit.before p.reach p.finish

theorem Ordered.stood (h : Ordered R sizes last) {u : Machine P} (p : Passed R sizes last u) :
    Stood R.nodeOf R.prog u :=
  InOrder.stood h.entry h.rows h.points p.reach p.finish (h.untaken p)

/-- A machine of the execution on the way to `last` is read as one of the run. -/
theorem Ordered.at_view (h : Ordered R sizes last) {u : Machine P} (p : Passed R sizes last u) : (S).At (view u) :=
  ⟨h.here.1, (group_simulation R sizes h.limit h.entry h.rows h.points).passes p.start p.finish⟩

omit [DecidableEq Ty] in
theorem Ordered.calm_view (u : Machine P) : (S).Calm (view u) := calm_project R _ _ _ u

/-- A machine of the run at which no strand is between two steps is read of a
machine of the execution. -/
theorem Ordered.boundary (h : Ordered R sizes last) {v : Machine (Point P)} (at_ : (S).At v) (calm : (S).Calm v) :
    ∃ u, v = view u ∧ Passed R sizes last u := by
  obtain ⟨u, eq, start, finish⟩ :=
    (group_simulation R sizes h.limit h.entry h.rows h.points).boundaryAt h.path at_.2 calm
  exact ⟨u, eq, start, finish⟩

omit [Code C P] [DecidableEq Ty] in
/-- The frame that speaks for its activation is at a point whose row the run
executes. -/
theorem speaks_busy {f : Frame P} {rest : List (Frame P)} {g : Frame (Point P)} {gs : List (Frame (Point P))}
    (top : speaks R.nodeOf f rest) (shape : stack R.nodeOf (f :: rest) = g :: gs) : idle R g.point = false := by
  change push R.nodeOf f (stack R.nodeOf rest) = _ at shape
  rcases top with same | ⟨different, ds, cs, entry, k, ks, tail, same⟩
  · rw [own_push R.nodeOf f _ same] at shape
    rw [← (List.cons.inj shape).1]
    rfl
  · rw [tail, member_push R.nodeOf f k ks different same ds cs] at shape
    rw [← (List.cons.inj shape).1]
    simp only [represent, entry, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl

omit [Code C P] [DecidableEq Ty] in
/-- The frame that has ended a member waits for the run to move it on. -/
theorem ended_idle {f below : Frame P} {tail : List (Frame P)} {k : Frame (Point P)}
    {ks : List (Frame (Point P))} (ends : MemberControl.resumes R.nodeOf f below = true)
    (known : Known R.nodeOf R.prog below.point) (diff : f.act ≠ f.readAct) (ds : f.dests = []) (cs : f.children = [])
    (tailEq : stack R.nodeOf (below :: tail) = k :: ks) (reads : f.readAct = k.act)
    {g : Frame (Point P)} {gs : List (Frame (Point P))} (shape : stack R.nodeOf (f :: below :: tail) = g :: gs) :
    idle R g.point = true := by
  obtain ⟨after, _, _⟩ := resume_node ends
  change push R.nodeOf f (stack R.nodeOf (below :: tail)) = _ at shape
  rw [tailEq, member_push R.nodeOf f k ks diff reads ds cs] at shape
  rw [← (List.cons.inj shape).1]
  have some_ : (R.nodeOf.memberEnd f.point).isSome = true := by
    rw [after]
    obtain ⟨p, at_, _⟩ := (Option.any_eq_true _ _).mp known
    rw [at_]
    rfl
  simp only [represent, some_, ↓reduceIte]
  change hasNode R (.returning f.point f.act (expand k)) = true
  unfold hasNode
  change ((R.nodeOf.memberEnd f.point).any _) = true
  rw [after]
  exact known

section
variable {u : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)}

/-- The frame of the execution that runs a node is a frame the run executes. -/
theorem Ordered.view_faces (h : Ordered R sizes last) (p : Passed R sizes last u)
    (running : RunningFrame R.code R.env u s st f) (frames : st.frames = f :: rest)
    (top : speaks R.nodeOf f rest) :
    ∃ g gs, (S).Running (view u) s (mapped st) g ∧ Faces R sizes u s (mapped st) g gs st f rest := by
  obtain ⟨g, gs, shape, orig, act, node, code⟩ := speaking_head R.code top
  have stand := (h.stood p st (List.mem_of_find?_eq_some running.2.2.1)).1
  have id : st.id = s := by simpa using List.find?_some running.2.2.1
  rw [frames, id] at stand
  refine ⟨g, gs, ⟨⟨h.at_view p, speaks_busy top shape, Ordered.calm_view u⟩, running.2.1, ?_, running.2.2.2.1, ?_, gs, ?_⟩,
    running, rfl, frames, stand, shape, top, orig, act, node, code⟩
  · unfold project
    rw [lookup, running.2.2.1]
    rfl
  · change mode Point.own st.mode = .run
    rw [running.2.2.2.2.1]
    rfl
  · change stack R.nodeOf st.frames = _
    rw [frames, shape]

/-- A frame at a node, or at any point that is no member's end, speaks. -/
theorem Ordered.speaks_at (h : Ordered R sizes last) (p : Passed R sizes last u)
    (running : RunningFrame R.code R.env u s st f) (frames : st.frames = f :: rest)
    (atNode : R.nodeOf f.point ≠ none) : speaks R.nodeOf f rest :=
  ((h.stood p).readings (h.points u p.reach p.finish (h.untaken p)) s st f rest running frames).1 atNode

end

/-- A creation reads its own activation. A member can only call or hand back control. -/
theorem Ordered.creation_own (h : Ordered R sizes last) {u : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {rest : List (Frame P)} {store : Store} {es : List RowEvent} {kind : ObjKind}
    {w : Owned → List ObjId} {x : Owned} {d : Place} {q : P}
    (p : Passed R sizes last u) (running : RunningFrame R.code R.env u s st f) (frames : st.frames = f :: rest)
    (row : execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] = .ok store es (.create kind w x d q)) :
    f.readAct = f.act := by
  rcases (h.rows u p.reach p.finish (h.untaken p) s st f rest running frames).2 with
    ⟨_, _, _, _, _, _, _, ok⟩ | ⟨_, _, _, ends⟩ | lib
  · rw [show R.result u st f = .ok store es (.create kind w x d q) from row] at ok
    obtain ⟨_, read, _⟩ := checked_control ok
    exact SingleControl.of_read read (fun _ _ _ e => by cases e)
  · rw [(MemberControl.handover ends).1] at row
    cases row
  · exact lib.own

omit [DecidableEq Ty] in
/-- Identify a running frame using only its source boundary. -/
theorem faces_at_view {u : Machine P} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    {goes : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    (reach : Reaches R.code R.env (Machine.start R.code) u)
    (stood : Stood R.nodeOf R.prog u)
    (running : (run R (ofExtra sizes) (order last) goes).Running (view u) s t g) :
    ∃ st f rest gs, Faces R sizes u s t g gs st f rest := by
  obtain ⟨⟨_, busy, _⟩, live, found, pending, md, gs, top⟩ := running
  unfold project at found
  rw [lookup] at found
  cases here : u.strand? s with
  | none =>
    rw [here] at found
    cases found
  | some st =>
    rw [here] at found
    obtain rfl := Option.some.inj found
    have run : st.mode = .run := by
      change mode Point.own st.mode = .run at md
      cases eq : st.mode <;> rw [eq] at md <;> first | rfl | cases md
    change stack R.nodeOf st.frames = g :: gs at top
    cases frames : st.frames with
    | nil =>
      rw [frames] at top
      cases top
    | cons f rest =>
      rw [frames] at top
      have running : RunningFrame R.code R.env u s st f := ⟨reach, live, here, pending, run, rest, frames⟩
      have stand := (stood st (List.mem_of_find?_eq_some here)).1
      have id : st.id = s := by simpa using List.find?_some here
      rw [frames, id] at stand
      have speaks_ : speaks R.nodeOf f rest := by
        have stands := stand
        cases stands with
        | own here => exact .inl here
        | member diff same ds cs _ _ goes known ends below _ =>
          rcases ends with none_ | ends
          · exact stand.speaks R.code none_
          · obtain ⟨k, ks, shape, _, act, _⟩ := speaking_head R.code (below.speaks R.code goes)
            have idle_ := ended_idle ends known diff ds cs shape (same.trans act.symm) top
            exact absurd (busy.symm.trans idle_) Bool.false_ne_true
      obtain ⟨g', gs', shape, orig, act, node, code⟩ := speaking_head R.code speaks_
      obtain ⟨rfl, rfl⟩ := List.cons.inj (top.symm.trans shape)
      exact ⟨st, f, rest, gs, running, rfl, frames, stand, top, speaks_, orig, act, node, code⟩

/-- Each frame the run executes is one of the execution. -/
theorem Ordered.source (h : Ordered R sizes last) {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)}
    {g : Frame (Point P)} (running : (S).Running v s t g) :
    ∃ u st f rest gs, v = view u ∧ Passed R sizes last u ∧ Faces R sizes u s t g gs st f rest := by
  obtain ⟨u, rfl, p⟩ := h.boundary running.1.1 running.1.2.2
  obtain ⟨st, f, rest, gs, k⟩ := faces_at_view (R := R) (sizes := sizes) (last := last)
    (goes := schedule R sizes last (Piece R sizes last)) p.reach (h.stood p) running
  exact ⟨u, st, f, rest, gs, rfl, p, k⟩

namespace Faces

omit [DecidableEq Ty]

variable {u : Machine P} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)} {gs : List (Frame (Point P))}
  {st : Strand P} {f : Frame P} {rest : List (Frame P)} (k : Faces R sizes u s t g gs st f rest)

include k

theorem reads : t.frames = g :: gs := by
  rw [k.same]
  change stack R.nodeOf st.frames = _
  rw [k.frames, k.shape]

/-- Projecting a speaking frame keeps the exact supplied instance and phase.
A synthetic point between steps cannot be the head of this stack. -/
theorem supplied : (nodes R.nodeOf).supplied g.point = R.nodeOf.supplied f.point := by
  have shape := k.shape
  change push R.nodeOf f (stack R.nodeOf rest) = g :: gs at shape
  rcases k.top with same | ⟨different, ds, cs, entry, b, bs, tail, same⟩
  · rw [own_push R.nodeOf f _ same] at shape
    rw [← (List.cons.inj shape).1]
    rfl
  · rw [tail, member_push R.nodeOf f b bs different same ds cs] at shape
    rw [← (List.cons.inj shape).1]
    simp only [represent, entry, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem creation_type (kind : ObjKind) :
    (nodes R.nodeOf).creationType R.prog g.point kind =
      R.nodeOf.creationType R.prog f.point kind := by
  unfold NodeMap.creationType
  rw [k.node, k.supplied]

theorem result_eq : (S).result (view u) t g =
    InOrder.result (control f.point (saved R.nodeOf f rest)) (R.result u st f) := by
  rw [k.same]
  unfold Realized.result
  change execRow st.reach (Code.rowAt (Program.mk R.code) g.point g.act) u.store [] = _
  rw [k.code, exec]

theorem before_eq : rowStoreBefore (S).code (view u) t g = rowStoreBefore R.code u st f := by
  rw [k.same]
  exact before R.code u (view u) st (mapped st) f g rfl rfl _ k.code

theorem val_eq : (S).val (view u) g = R.val u f := by
  have still := stack_still R.nodeOf (f :: rest) g (by rw [k.shape]; exact List.mem_cons_self)
  exact (valuation_project (ofExtra sizes) R.nodeOf R.val u still).trans (congrArg (R.val u) k.orig)

theorem origin_eq : g.origin = f.origin := (original_origin g).symm.trans (congrArg Frame.origin k.orig)

theorem keys : (readFrames R.nodeOf st.frames).map (key R.nodeOf) = t.frames.map (key (nodes R.nodeOf)) := by
  rw [k.same, k.frames]
  change _ = (stack R.nodeOf st.frames).map _
  rw [k.frames]
  exact standing_keys R.code k.stand

theorem types (store : Store) :
    stackRootTy R.prog (S).nodeOf t.frames store = stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) store :=
  (stackRootTy_keys (n := R.nodeOf) (n' := nodes R.nodeOf) R.prog store rfl k.keys).symm

/-- A defined row of the run is one of the execution. -/
theorem ran {store : Store} {evs : List RowEvent} {ctl : Control (Point P)}
    (res : (S).result (view u) t g = .ok store evs ctl) :
    ∃ ctl₀, R.result u st f = .ok store evs ctl₀ ∧ ctl = control f.point (saved R.nodeOf f rest) ctl₀ := by
  rw [k.result_eq] at res
  cases eq : R.result u st f with
  | stuck why =>
    rw [eq] at res
    cases res
  | ok store₀ evs₀ ctl₀ =>
    rw [eq] at res
    cases res
    exact ⟨ctl₀, rfl, rfl⟩

theorem runs {store : Store} {evs : List RowEvent} {ctl : Control P} (res : R.result u st f = .ok store evs ctl) :
    (S).result (view u) t g = .ok store evs (control f.point (saved R.nodeOf f rest) ctl) := by
  rw [k.result_eq, res]
  rfl

/-- The points of the frame's own row read its activation, but for those of a
member's call. -/
theorem own_ (same : f.readAct = f.act) : g = own f := by
  have shape := k.shape
  change push R.nodeOf f (stack R.nodeOf rest) = _ at shape
  rw [own_push R.nodeOf f _ same] at shape
  exact (List.cons.inj shape).1.symm

end Faces

end Kernel.InOrder
