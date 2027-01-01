module

public import Whitefoot.OwnProofs.MemberSource
public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.ConcurrencyProof.MemberLineage.Invariant

/-!
# The facts about shared state in an execution read in order

Chapter 7 takes the facts about the objects of an execution at each machine it
passes (`PassedFacts`). The run of the induction passes the machines of one
path of the execution, so the facts pass to the run, and those proved of the
run pass back along a path chosen for each creation they speak of.
-/

@[expose] public section


namespace Kernel

/-! ## One numbering for a path through given machines -/

namespace InOrder

open _root_.Kernel.InOrder.Numbering

section
variable {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env} {u v x y z : Machine P} {src : StepSource}

/-- What `extra` numbers from machine `x` on, `extra'` numbers so too. -/
def Keeps (c : C) (env : Env) (x : Machine P) (extra extra' : Extra) : Prop :=
  ∀ y src z, Reaches c env x y → Timed c env extra y src z → Timed c env extra' y src z

theorem Keeps.path {extra extra' : Extra} (keeps : Keeps c env x extra extra') (reach : Reaches c env x y)
    (path : StepPath (Timed c env extra) y z) : StepPath (Timed c env extra') y z := by
  induction path with
  | refl => exact .refl _
  | step a b d src first _ ih => exact .step _ _ _ src (keeps _ _ _ reach first) (ih (reach.tail first.1))

omit [PointReading P] in
/-- A strand counts no fewer steps later in an execution. -/
theorem counted_along {s : StrandId} {i : Nat} (reach : Reaches c env (Machine.start c) v) (path : Reaches c env v y)
    (past : v.ended.isSome = true ∨ ∃ st, v.strand? s = some st ∧ i < st.steps) :
    y.ended.isSome = true ∨ ∃ st, y.strand? s = some st ∧ i < st.steps := by
  induction path with
  | refl => exact past
  | step a b d src step _ ih =>
    refine ih (reach.tail step) ?_
    have now : a.ended = none := by
      cases src with
      | strand t =>
        cases eq : a.ended with
        | none => rfl
        | some status => simp [stepAt, stepBy, stepStrand, eq] at step
      | host | terminate =>
        cases eq : a.ended with
        | none => rfl
        | some status => simp [stepAt, Machine.hostMay, eq] at step
    obtain ⟨st, found, earlier⟩ := past.resolve_left (by simp [now])
    obtain ⟨st', found', le⟩ := StrandSteps.stepCount reach step found
    exact .inr ⟨st', found', Nat.lt_of_lt_of_le earlier le⟩

/-- A numbering of what follows a step can number the step too. -/
theorem timedStep (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (extra : Extra) : ∃ extra', Timed c env extra' u src v ∧ Keeps c env v extra extra' := by
  cases src with
  | host t => exact ⟨extra, ⟨step, by intro s eq; cases eq⟩, fun _ _ _ _ h => h⟩
  | terminate => exact ⟨extra, ⟨step, by intro s eq; cases eq⟩, fun _ _ _ _ h => h⟩
  | strand s =>
    cases found : u.strand? s with
    | none =>
      refine ⟨extra, ⟨step, ?_⟩, fun _ _ _ _ h => h⟩
      intro t eq st h
      cases eq
      rw [found] at h
      cases h
    | some st =>
      have past : v.ended.isSome = true ∨ ∃ x, v.strand? s = some x ∧ st.steps < x.steps := by
        rcases StrandSteps.ownCount (s := s) reach step found with done | ⟨x, look, inc⟩
        · exact .inl done
        · exact .inr ⟨x, look, by omega⟩
      refine ⟨fun t k => if t = s ∧ k = st.steps then extraSteps c u st else extra t k, ⟨step, ?_⟩, ?_⟩
      · intro t eq x look
        cases eq
        rw [found] at look
        cases look
        simp
      · intro y src' z path timed
        refine ⟨timed.1, fun t eq x look => ?_⟩
        have ne : ¬ (t = s ∧ x.steps = st.steps) := by
          rintro ⟨rfl, same⟩
          subst eq
          rcases counted_along (reach.tail step) path past with done | ⟨x', look', lt⟩
          · have taken := timed.1
            cases ended : y.ended with
            | none => rw [ended] at done; cases done
            | some status => simp [stepAt, stepBy, stepStrand, ended] at taken
          · obtain rfl := Option.some.inj (look.symm.trans look')
            omega
        simp only [ite_eq_right ne]
        exact timed.2 t eq x look

/-- So can one number the steps before a machine. -/
theorem timedBefore (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u x) (extra : Extra) :
    ∃ extra', StepPath (Timed c env extra') u x ∧ Keeps c env x extra extra' := by
  induction path with
  | refl => exact ⟨extra, .refl _, fun _ _ _ _ h => h⟩
  | step u v x src step path ih =>
    obtain ⟨mid, tail, keeps⟩ := ih (reach.tail step)
    obtain ⟨extra', first, more⟩ := timedStep reach step mid
    exact ⟨extra', .step _ _ _ src first (more.path (.refl _) tail),
      fun y src z after timed => more y src z (Lineage.append path after) (keeps y src z after timed)⟩

end

/-! ## Creations -/

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {last : Machine P}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "back" => base (ofExtra sizes)
local notation "S" => inOrder R sizes last

omit [Code C P] [DecidableEq Ty] in
theorem view_injective {u v : Machine P} (eq : view u = view v) : u = v := by
  have same := congrArg back eq
  rw [base_project, base_project] at same
  exact same

omit [DecidableEq Ty] in
/-- A step of the run reads a step of the execution, or none. -/
theorem base_goes {a b : Machine (Point P)} {src : StepSource} (goes : (S).Goes a src b) :
    Reaches R.code R.env (back a) (back b) := by
  have goes : schedule R sizes last (Piece R sizes last) a src b := goes
  rcases goes with ⟨u, v, _, timed, _, rfl, rfl, _⟩ | ⟨u, t, w, _, timed, _, _, before, after, _⟩
  · rw [base_project, base_project]
    exact .step _ _ _ _ timed.1 (.refl _)
  · have from_ : back a = u := by
      rcases before with rfl | mid
      · exact base_project _ _ _
      · exact mid.from_
    rcases after with rfl | mid
    · rw [from_, base_project]
      exact .step _ _ _ _ timed.1 (.refl _)
    · rw [from_, mid.from_]
      exact .refl _

omit [DecidableEq Ty] in
theorem base_passes {a b : Machine (Point P)} (path : (S).Passes a b) : Reaches R.code R.env (back a) (back b) := by
  replace path : StepPath (S).Goes a b := path
  induction path with
  | refl => exact .refl _
  | step _ _ _ _ first _ ih => exact Lineage.append (base_goes first) ih

omit [DecidableEq Ty] in
/-- A step of the run from a machine of the execution is taken for a step of the
strand there. -/
theorem goes_timed {u : Machine P} {b : Machine (Point P)} {s : StrandId} (goes : (S).Goes (view u) (.strand s) b) :
    ∃ w, Timed R.code R.env sizes u (.strand s) w ∧ Reaches R.code R.env w last := by
  have goes : schedule R sizes last (Piece R sizes last) (view u) (.strand s) b := goes
  rcases goes with ⟨u', v, _, timed, finish, eq, _, _⟩ | ⟨u', t, w, _, timed, finish, src, before, _⟩
  · obtain rfl := view_injective eq
    exact ⟨v, timed, finish⟩
  · obtain rfl := StepSource.strand.inj src
    rcases before with eq | mid
    · obtain rfl := view_injective eq
      exact ⟨w, timed, finish⟩
    · obtain ⟨h, gs, q, k, _, look, moves, _⟩ := mid.turn
      have calm := Ordered.calm_view (R := R) (sizes := sizes) (last := last) u _ (List.mem_of_find?_eq_some look) _ _ rfl
      exact absurd (moves.symm.trans calm) (by decide)

/-- A speaking frame with a single control takes one projected step.
Only its control and continuation matter here, independently of its source. -/
theorem Ordered.single (h : Ordered R sizes last) {u w : Machine P} (p : Passed R sizes last u) {s : StrandId}
    {st : Strand P} {f : Frame P} {rest : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (running : RunningFrame R.code R.env u s st f) (frames : st.frames = f :: rest) (top : speaks R.nodeOf f rest)
    (ran : R.result u st f = .ok store evs ctl) (checked : SingleControl R.nodeOf f rest ctl)
    (timed : Timed R.code R.env sizes u (.strand s) w) :
    stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (view u) (.strand s) = some (view w) := by
  obtain ⟨_, _, next⟩ := stepBy_next timed.1
  obtain ⟨_, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape next
  obtain rfl := Option.some.inj (look.symm.trans running.2.2.1)
  have plain := (h.rows u p.reach p.finish (h.untaken p) s x f rest running frames).1
  obtain ⟨entry, continues⟩ := h.points u p.reach p.finish (h.untaken p) s x f rest running frames store evs ctl ran
  exact row_scheduled R.nodeOf timed running frames plain active room top ran (no_extra R running frames ran checked)
    (same_checked _ _ _ _ _ _ _ _ _ top checked entry continues)

/-- A supplied row that did not launch a group takes one projected step.
Keep the continuation mark or the return arity from that same execution.
An empty overlap is ruled out by the row, not by confinement alone. -/
theorem Ordered.supplied_step (h : Ordered R sizes last) {u w : Machine P}
    (p : Passed R sizes last u) {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    {T K : Type} {prog : Prog T K} {layout : Realization T P} {name : String} {decl : Fn T K}
    (confined : SuppliedCodeConfined R.code prog layout)
    (found : prog.fn? name = some decl) (body : decl.body = none) (host : decl.host = false)
    (marked : layout.supplied f.point = some name)
    (running : RunningFrame R.code R.env u s st f) (own : f.readAct = f.act)
    (ran : R.result u st f = .ok store evs ctl) (one : ∀ ms cells next, ctl ≠ .overlap ms cells next)
    (timed : Timed R.code R.env sizes u (.strand s) w) :
    stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (view u) (.strand s) = some (view w) ∧
    ((ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧ ∀ q ∈ ctl.continuations, layout.supplied q = some name) ∨
      ∃ values, ctl = .ret values ∧ values.length = decl.boundary.results.length) := by
  obtain ⟨rest, frames⟩ := running.2.2.2.2.2
  have ends := ((confined.2 name decl found body host).2 f.point f.act marked).exec
    (show execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] = .ok store evs ctl from ran)
  refine ⟨h.single p running frames (.inl own) ran (SingleControl.of_supplied own ?_ one) timed, ends⟩
  rcases ends with ⟨kind, _⟩ | ⟨values, eq, _⟩
  · exact .inl kind
  · exact .inr ⟨values, eq⟩

/-- A creation the run made on the way to a machine is one of the execution. -/
theorem Ordered.created_of_view (h : Ordered R sizes last) {u : Machine P} {o : ObjId} {t : Ty}
    (made : (S).CreatedAs (view u) o t) : Kernel.CreatedAs R.code R.env R.prog R.nodeOf u o t := by
  rcases made with start | ⟨v, next, s, x, g, store, es, kind, w, val, d, q, running, ran,
    origin, key, goes, path⟩
  · exact .inl start
  · obtain ⟨u₁, st, f, rest, gs, rfl, p, k⟩ := h.source running
    obtain ⟨ctl, row, eq⟩ := k.ran (store := store) (evs := es) (ctl := .create kind w val d q) ran
    obtain ⟨q', rfl⟩ := control_create eq
    obtain ⟨w₁, timed, _⟩ := goes_timed goes
    have own := h.creation_own p k.running k.frames row
    have step := h.single p k.running k.frames k.top row own timed
    have honest : stepBy (S).code (S).env (view u₁) s = some next := SeqRun.At.ran running goes
    obtain rfl : next = view w₁ := Option.some.inj (honest.symm.trans step)
    have after := base_passes path
    rw [base_project, base_project] at after
    refine .inr ⟨u₁, w₁, s, st, f, store, es, kind, w, val, d, q', k.running, row,
      ?_, ?_, timed.1, after⟩
    · exact (k.creation_type kind).symm.trans origin
    rw [key, k.origin_eq]
    rfl

/-- A creation on the path the run reads is one the run made. -/
theorem Ordered.created_to_view (h : Ordered R sizes last) {before next : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {es : List RowEvent} {kind : ObjKind} {w : Owned → List ObjId} {val : Owned}
    {d : Place} {q : P} {t : Ty}
    (p : Passed R sizes last before) (running : RunningFrame R.code R.env before s st f)
    (row : R.result before st f = .ok store es (.create kind w val d q)) (origin : R.nodeOf.creationType R.prog f.point kind = some t)
    (timed : Timed R.code R.env sizes before (.strand s) next)
    (path : StepPath (Timed R.code R.env sizes) next last) :
    (S).CreatedAs (view last) (f.origin, (before.counts f.origin).creations) t := by
  obtain ⟨rest, frames⟩ := running.2.2.2.2.2
  have own := h.creation_own p running frames row
  have top : speaks R.nodeOf f rest := .inl own
  obtain ⟨g, gs, runs, k⟩ := h.view_faces p running frames top
  have ran := k.runs (last := last) row
  have single := h.single p running frames top row own timed
  have finish := originalPath R sizes path
  have sim := group_simulation R sizes h.limit h.entry h.rows h.points
  refine .inr ⟨view before, view next, s, _, g, store, es, kind, w, val, d, .own q, runs, ran,
    ?_, ?_, .inl ⟨before, next, p.start, timed, finish, rfl, rfl, single⟩,
    sim.between path (p.start.tail timed) (.refl _)⟩
  · exact (k.creation_type kind).trans origin
  rw [k.origin_eq]
  rfl

/-! ## The facts at a machine of the execution -/

omit [DecidableEq Ty] [Code C P] in
/-- The strands of a machine read hold and wait on what they do. -/
theorem live_view (u : Machine P) : (view u).statementsLive ↔ u.statementsLive := by
  have begun : ∀ (o : ObjId) (md : Mode P), (mode Point.own md).begun o = md.begun o := by
    intro o md
    cases md <;> rfl
  constructor
  · intro live st mem o holds
    exact live (mapped st) (List.mem_map.mpr ⟨st, mem, rfl⟩) o (by
      rcases holds with held | begun_
      · exact .inl held
      · exact .inr ((begun o st.mode).trans begun_))
  · intro live x mem o holds
    obtain ⟨st, there, rfl⟩ := List.mem_map.mp mem
    exact live st there o (by
      rcases holds with held | begun_
      · exact .inl held
      · exact .inr ((begun o st.mode).symm.trans begun_))

section
variable {u : Machine P} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)} {gs : List (Frame (Point P))}
  {st : Strand P} {f : Frame P} {rest : List (Frame P)}

omit [DecidableEq Ty] in
/-- What a row that begins an atomic statement asks of its strand's frames. -/
theorem Faces.outside (k : Faces R sizes u s t g gs st f rest) (at? : Option (Ctx Ty × AState Ty × Node Ty))
    (nodesAt : Nat → Nat → Option (Ctx Ty × AState Ty × Node Ty)) :
    rowOutsideState at? nodesAt (nodes R.nodeOf) u.store g.act t.frames ((S).result (view u) t g) =
      rowOutsideState at? nodesAt R.nodeOf u.store f.readAct (readFrames R.nodeOf st.frames) (R.result u st f) := by
  have callers := callersOutside_keys nodesAt u.store (n := R.nodeOf) (n' := nodes R.nodeOf)
    (fs := (readFrames R.nodeOf st.frames).drop 1) (gs := t.frames.drop 1)
    (by rw [List.map_drop, List.map_drop, k.keys])
  rw [k.result_eq, k.act]
  unfold rowOutsideState
  rw [callers]
  cases at? with
  | none => rfl
  | some x =>
    obtain ⟨c, a, node⟩ := x
    cases R.result u st f <;> rfl

omit [DecidableEq Ty] in
theorem Faces.stateFit (k : Faces R sizes u s t g gs st f rest) (at? : Option (Ctx Ty × AState Ty × Node Ty)) :
    rowStateFit at? u.store g.act ((S).result (view u) t g) = rowStateFit at? u.store f.readAct (R.result u st f) := by
  rw [k.result_eq, k.act]
  cases at? with
  | none => rfl
  | some x =>
    obtain ⟨c, a, node⟩ := x
    cases R.result u st f with
    | stuck => rfl
    | ok store evs ctl =>
      change openStateFit c u.store store f.readAct node (control _ _ ctl) = openStateFit c u.store store f.readAct node ctl
      rw [← openStateFit_shape, control_shape, openStateFit_shape]

theorem Faces.namesAlike (k : Faces R sizes u s t g gs st f rest) (at? : Option (Ctx Ty × AState Ty × Node Ty)) :
    rowNamesAlike at? u.store g.act ((S).result (view u) t g) =
      rowNamesAlike at? u.store f.readAct (R.result u st f) := by
  rw [k.result_eq, k.act]
  cases at? with
  | none => rfl
  | some x =>
    obtain ⟨c, a, node⟩ := x
    cases R.result u st f with
    | stuck => rfl
    | ok store evs ctl =>
      cases ctl with
      | overlap ms =>
        cases ms with
        | nil => rfl
        | cons y ys => cases y; rfl
      | _ => rfl

omit [Code C P] [PointReading P] [DecidableEq Ty] in
/-- A frame's statement is that of its node. -/
theorem statementAt_node {Q : Type} {n' : NodeMap Q Ty} {n : NodeMap P Ty} {g : Frame Q} {f : Frame P}
    (prog : OwnProgram Ty) (same : n' g.point = n f.point) : statementAt prog n' g = statementAt prog n f := by
  unfold statementAt
  rw [same]

theorem Faces.beginAt (k : Faces R sizes u s t g gs st f rest) (store : Store) (o : ObjId) (ty : Ty) :
    beginAtType R.tc R.prog (nodes R.nodeOf) t.frames g store o ty =
      beginAtType R.tc R.prog R.nodeOf (readFrames R.nodeOf st.frames) { f with act := f.readAct } store o ty := by
  have act : g.act = ({ f with act := f.readAct } : Frame P).act := k.act
  unfold beginAtType
  rw [statementAt_node R.prog (f := { f with act := f.readAct }) k.node, beginFrames_keys R.prog store o ty k.keys, act]

omit [Code C P] [PointReading P] [DecidableEq Ty] in
/-- Only a begin is read as one. -/
theorem control_begin {pt : P} {x : Option (ActId × List (Frame P))} {ctl : Control P} {o : ObjId} {h : Atomic}
    {q : Point P} (eq : control pt x ctl = .atomicBegin o h q) : ∃ p, ctl = .atomicBegin o h p := by
  cases ctl with
  | atomicBegin => cases eq; exact ⟨_, rfl⟩
  | overlap ms =>
    cases ms with
    | nil => cases eq
    | cons y ys => cases y; cases eq
  | _ => cases eq

omit [Code C P] [PointReading P] [DecidableEq Ty] in
/-- What a begin about to run says of its strand. -/
theorem beginCapture_some {D Q : Type} [Code D Q] {d : D} {m : Machine Q} {st : Strand Q} {f : Frame Q}
    {after : Store} {os : List ObjId} (begins : beginCapture d m st = some (f, after, os)) :
    st.pending = [] ∧ st.mode = .run ∧ (∃ rest, st.frames = f :: rest) ∧
      ∃ evs o h q, os = h.held o ∧
        execRow st.reach (Code.rowAt d f.point f.act) m.store [] = .ok after evs (.atomicBegin o h q) := by
  unfold beginCapture at begins
  split at begins
  · rename_i f' rest pending md frames
    split at begins
    · rename_i ran
      cases begins
      exact ⟨pending, md, ⟨rest, frames⟩, _, _, _, _, rfl, ran⟩
    · cases begins
  · cases begins

omit [Code C P] [PointReading P] [DecidableEq Ty] in
theorem beginCapture_of {D Q : Type} [Code D Q] {d : D} {m : Machine Q} {st : Strand Q} {f : Frame Q}
    {rest : List (Frame Q)} {after : Store} {o : ObjId} {evs : List RowEvent} {h : Atomic} {q : Q}
    (pending : st.pending = []) (md : st.mode = .run) (frames : st.frames = f :: rest)
    (ran : execRow st.reach (Code.rowAt d f.point f.act) m.store [] = .ok after evs (.atomicBegin o h q)) :
    beginCapture d m st = some (f, after, h.held o) := by
  unfold beginCapture
  simp only [pending, md, frames, ran]

end

variable {u : Machine P}

omit [Code C P] [DecidableEq Ty] in
/-- A guard reads the state its statement names. -/
theorem guard_view (stood : Stood R.nodeOf R.prog u) {st : Strand P} (mem : st ∈ u.strands) :
    guardStateFit R.tc R.prog (nodes R.nodeOf) (view u) (mapped st) = guardStateFit R.tc R.prog R.nodeOf u st := by
  have go := (stood st mem).2
  unfold guardStateFit
  rw [show (mapped st).pending = st.pending from rfl, show (mapped st).mode = mode Point.own st.mode from rfl]
  cases st.pending with
  | cons => cases st.mode <;> rfl
  | nil =>
    cases md : st.mode with
    | atomic o h seen next =>
      have head : (mapped st).frames.head?.bind (statementAt R.prog (nodes R.nodeOf)) =
          st.frames.head?.bind (statementAt R.prog R.nodeOf) := by
        change (stack R.nodeOf st.frames).head?.bind _ = _
        cases frames : st.frames with
        | nil => rfl
        | cons f rest =>
          have here := (go next (by rw [md]; rfl) f rest frames).1
          rw [show stack R.nodeOf (f :: rest) = push R.nodeOf f (stack R.nodeOf rest) from rfl,
            own_push R.nodeOf f _ here]
          exact statementAt_node (n' := nodes R.nodeOf) (n := R.nodeOf) (g := own f) (f := f) R.prog rfl
      have others : ∀ i, ((view u).strands.any fun x => x.id != (mapped st).id && x.holding.contains i) =
          u.strands.any fun x => x.id != st.id && x.holding.contains i := by
        intro i
        change (u.strands.map _).any _ = _
        rw [List.any_map]
        rfl
      have bound : ∀ x, ((mapped st).frames.head?.bind fun f => boundState (view u).store f.act x) =
          st.frames.head?.bind fun f => boundState u.store f.act x := by
        intro x
        change (stack R.nodeOf st.frames).head?.bind _ = _
        cases frames : st.frames with
        | nil => rfl
        | cons f rest =>
          have here := (go next (by rw [md]; rfl) f rest frames).1
          rw [show stack R.nodeOf (f :: rest) = push R.nodeOf f (stack R.nodeOf rest) from rfl,
            own_push R.nodeOf f _ here]
          rfl
      dsimp only [mode]
      rw [head]
      simp only [others, bound]
      rfl
    | _ => rfl

omit [DecidableEq Ty] in
/-- A lookup at the projected head also identifies the original state node,
including the continuation represented at a member end. -/
theorem receiver_node (stood : Stood R.nodeOf R.prog u) {st : Strand P} (mem : st ∈ u.strands)
    {f : Frame P} {rest : List (Frame P)} (frames : st.frames = f :: rest)
    {g : Frame (Point P)} {gs : List (Frame (Point P))} (shape : stack R.nodeOf (f :: rest) = g :: gs)
    {p : Nat × Nat} (point : nodes R.nodeOf g.point = some p) :
    R.nodeOf.stateNode f.point = some p := by
  have stand := (stood st mem).1
  have heads := standing_speakers R.code stand
  rw [frames, shape] at heads
  have orig : original g = f := by
    have first : (speakers (f :: rest)).head? = some f := by
      change (match speakers rest with
        | [] => [f]
        | g :: rest => if f.act != f.readAct && f.readAct == g.readAct then f :: rest else f :: g :: rest).head? = _
      split
      · rfl
      · split <;> rfl
    rw [heads] at first
    exact Option.some.inj first
  have real := (standing_original R.code stand g (by rw [frames, shape]; exact List.mem_cons_self)).2 p point
  rw [orig] at real
  exact real

omit [DecidableEq Ty] in
/-- The state a close receives is read at the frame that waits for it. -/
theorem delivered_view (stood : Stood R.nodeOf R.prog u) {st : Strand P} (mem : st ∈ u.strands)
    (fit : deliveredStateFit R.tc R.prog R.nodeOf.stateNode u st = true) :
    deliveredStateFit R.tc R.prog (nodes R.nodeOf) (view u) (mapped st) = true := by
  unfold deliveredStateFit at fit ⊢
  rw [show (mapped st).pending = st.pending from rfl, show (mapped st).frames = stack R.nodeOf st.frames from rfl]
  split
  · rename_i o x more g gs pending shape
    rw [pending] at fit
    cases frames : st.frames with
    | nil => rw [frames] at shape; cases shape
    | cons f rest =>
      rw [frames] at fit
      rw [frames] at shape
      cases at_ : nodes R.nodeOf g.point with
      | none => rfl
      | some p =>
        have real := receiver_node (R := R) stood mem frames shape at_
        dsimp only at fit ⊢
        rw [real] at fit
        exact fit
  · rfl

/-- The states of the objects fit at a machine of the run read of one where they
do. -/
theorem Ordered.statesFit (h : Ordered R sizes last) (p : Passed R sizes last u)
    (fit : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf u) : (S).StatesFitAt (view u) where
  guardFit live _ x mem := by
    obtain ⟨st, there, rfl⟩ := List.mem_map.mp mem
    exact (guard_view (h.stood p) there).trans (fit.guardFit live st there)
  openFit s t g fn j running at_ := by
    obtain ⟨u', st, f, rest, gs, eq, p', k⟩ := h.source running
    obtain rfl := view_injective eq
    exact (k.stateFit (last := last) _).trans (fit.openFit s st f fn j k.running (k.node.symm.trans at_))
  closeFit live _ x mem := by
    obtain ⟨st, there, rfl⟩ := List.mem_map.mp mem
    exact delivered_view (h.stood p) there (fit.closeFit live st there)

theorem Ordered.contentsFit (h : Ordered R sizes last) (p : Passed R sizes last u)
    (fit : ContentsFit R.code R.env R.tc R.pr R.prog R.nodeOf u) : (S).ContentsFit (view u) where
  toStatesFitAt := h.statesFit p fit.toStatesFit
  beginType live calm x mem g after os begins o ho := by
    obtain ⟨pending, md, ⟨gs, frames⟩, evs, o₀, hd, q, rfl, ran⟩ := beginCapture_some begins
    have at_ := h.at_view p
    have found : (view u).strand? x.id = some x :=
      strand?_of_nodup (SeqRun.machinesWellFormed _ _ _ (S) _ at_).1 mem
    have running : (S).Running (view u) x.id x g :=
      ⟨⟨at_, at_.busy_row ran, calm⟩, live, found, pending, md, gs, frames⟩
    obtain ⟨u', st, f, rest, gs', eq, _, k⟩ := h.source running
    obtain rfl := view_injective eq
    obtain ⟨ctl, row, same⟩ := k.ran (store := after) (evs := evs) (ctl := .atomicBegin o₀ hd q) ran
    obtain ⟨q', rfl⟩ := control_begin same.symm
    have real := fit.beginType live st (List.mem_of_find?_eq_some k.running.2.2.1) f after _
      (beginCapture_of k.running.2.2.2.1 k.running.2.2.2.2.1 k.frames row) o ho
    exact ⟨real.1, fun t made => (k.beginAt after o t).trans (real.2 t (h.created_of_view made))⟩

theorem Ordered.outsideState (h : Ordered R sizes last)
    (outside : OutsideState R.code R.env R.tc R.pr R.prog R.nodeOf u) : (S).outsideState (view u) := by
  intro s t g fn j running at_
  obtain ⟨u', st, f, rest, gs, eq, _, k⟩ := h.source running
  obtain rfl := view_injective eq
  exact (k.outside (last := last) _ _).trans (outside s st f fn j k.running (k.node.symm.trans at_))

/-- The types a stack gives are those its reading gives. -/
theorem Ordered.types (h : Ordered R sizes last) (p : Passed R sizes last u) {st : Strand P} (mem : st ∈ u.strands) :
    stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) =
      stackRootTy R.prog (nodes R.nodeOf) (mapped st).frames :=
  funext fun store => stackRootTy_keys (n := R.nodeOf) (n' := nodes R.nodeOf) R.prog store rfl
    (standing_keys R.code (h.stood p st mem).1)

/-- The words of the cells are there at a machine of the run where they are in
the execution. -/
theorem Ordered.wordsThere (h : Ordered R sizes last) (p : Passed R sizes last u) :
    WordsThereOn R.tc R.prog (nodes R.nodeOf) (·.frames) (view u) ↔ WordsThere R.tc R.prog R.nodeOf u := by
  constructor
  · intro there live st mem q o t get address names
    refine there live (mapped st) (List.mem_map.mpr ⟨st, mem, rfl⟩) q o t get ?_ names
    dsimp only at address ⊢
    rw [← h.types p mem]
    exact address
  · intro there live _ mem q o t get address names
    obtain ⟨st, inside, rfl⟩ := List.mem_map.mp mem
    refine there live st inside q o t get ?_ names
    dsimp only at address ⊢
    rw [h.types p inside]
    exact address

theorem Ordered.namesAlike (h : Ordered R sizes last) (facts : MachineFacts R.code R.env R.tc R.pr R.prog R.nodeOf u)
    {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)} {fn j : Nat} (running : (S).Running (view u) s t g)
    (at_ : (S).nodeOf g.point = some (fn, j)) :
    rowNamesAlike (nodeAt? R.tc R.prog R.pr fn j) u.store g.act ((S).result (view u) t g) = true := by
  obtain ⟨u', st, f, rest, gs, eq, _, k⟩ := h.source running
  obtain rfl := view_injective eq
  exact (k.namesAlike (last := last) _).trans (facts.namesAlike s st f fn j k.running (k.node.symm.trans at_))

omit [Code C P] [DecidableEq Ty] in
/-- Between two machines of the execution the strands hold and wait on what they
do at the earlier one. -/
theorem mid_live {t : Strand P} {b : Machine (Point P)} (mid : Mid R sizes u t b)
    (nd : (b.strands.map (·.id)).Nodup) (live : u.statementsLive) : b.statementsLive := by
  have there := (live_view (R := R) (sizes := sizes) u).mpr live
  have object : ∀ o, b.obj? o = (view u).obj? o := by
    intro o
    unfold Machine.obj?
    rw [mid.objects]
    rfl
  intro x mem o holds
  rw [object]
  have look := strand?_of_nodup nd mem
  by_cases eq : x.id = t.id
  · obtain ⟨_, _, _, _, _, turn, _⟩ := mid.turn
    rw [eq, turn] at look
    obtain rfl := Option.some.inj look
    exact there (mapped t) (List.mem_map.mpr ⟨t, List.mem_of_find?_eq_some mid.found, rfl⟩) o holds
  · rw [mid.others x.id eq] at look
    exact there x (List.mem_of_find?_eq_some look) o holds

omit [DecidableEq Ty] in
/-- A control translation leaves both the row's final store and the
inventory of handles against which it is checked unchanged. -/
theorem Faces.rowHandles {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    {gs : List (Frame (Point P))} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    (k : Faces R sizes u s t g gs st f rest) :
    rowHandlesHeld (S).code (view u) t g = rowHandlesHeld R.code u st f := by
  unfold rowHandlesHeld
  have eq := k.result_eq (last := last)
  unfold Realized.result at eq
  rw [eq]
  cases execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] <;> rfl

/-- Only calm boundaries need a strand projection. A running row has
a source frame and its actual cut, including when its continuation stops. -/
theorem Ordered.frozenAt (h : Ordered R sizes last)
    (fit : ∀ u, Passed R sizes last u → FrozenContentsFit R.code R.env R.tc R.prog R.nodeOf u)
    {b : Machine (Point P)} (at_ : (S).At b) : (S).FrozenFitAt b := by
  constructor
  · intro calm s t look
    obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
    unfold project at look
    rw [lookup] at look
    obtain ⟨st, found, rfl⟩ := Option.map_eq_some_iff.mp look
    have current := (fit u p).1 s st found
    rw [h.types p (List.mem_of_find?_eq_some found)] at current
    exact current
  · intro s t g running n w cut
    obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
    rw [k.before_eq (last := last)] at cut
    have current := (fit u p).2 s st f k.running n w cut
    rw [← k.types (last := last) w] at current
    exact current

theorem Ordered.frozenContents (h : Ordered R sizes last) (fit : FrozenValuesFit R) :
    (S).FrozenValuesFit :=
  fun _ at_ => h.frozenAt (fun u p => fit u ⟨p.reach, h.untaken p⟩) at_

/-- The facts about the objects of an execution hold at the machines of the
run that reads it. -/
theorem Ordered.passedFacts (h : Ordered R sizes last)
    (facts : PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf last) (v : Machine (Point P)) :
    (S).passedFacts v := by
  intro b at_ _
  have at_start : Passed R sizes last (Machine.start R.code) := ⟨.refl _, originalPath R sizes h.path⟩
  have live : b.statementsLive ∧ (b.ended = none → b.handlesLive) := by
    have of_view : ∀ {u}, Passed R sizes last u →
        (view u).statementsLive ∧ ((view u).ended = none → (view u).handlesLive) := fun p =>
      ⟨(live_view _).mpr (facts _ p.reach p.finish).statementsLive, (facts _ p.reach p.finish).handles⟩
    rcases at_.last with rfl | ⟨a, src, _, goes⟩
    · have start := of_view at_start
      rw [project_start] at start
      exact start
    · have goes : schedule R sizes last (Piece R sizes last) a src b := goes
      rcases goes with ⟨u, w, start, timed, finish, _, rfl, _⟩ | ⟨u, t, w, start, timed, finish, _, _, after, _⟩
      · exact of_view ⟨start.tail timed, finish⟩
      · rcases after with rfl | mid
        · exact of_view ⟨start.tail timed, finish⟩
        · have p : Passed R sizes last u := ⟨start, .step _ _ _ _ timed.1 finish⟩
          have prior := facts u p.reach p.finish
          refine ⟨mid_live mid (SeqRun.machinesWellFormed _ _ _ (S) _ at_).1 prior.statementsLive, ?_⟩
          intro _ z mem x has
          unfold Machine.obj?
          rw [mid.objects]
          exact prior.handles mid.live z (mid.handles z mem x has) x has
  refine ⟨live.1, fun s t g fn j running at' => ?_, ?_,
    h.frozenAt (fun u p => (facts u p.reach p.finish).frozen) at_, live.2,
    fun s t g running => ?_, fun calm => ?_, fun s t g fn j running at' => ?_⟩
  · obtain ⟨u, _, _, _, _, rfl, p, _⟩ := h.source running
    exact h.outsideState (facts u p.reach p.finish).outsideState s t g fn j running at'
  · refine ⟨⟨fun alive calm => ?_, fun s t g fn j running at' => ?_, fun alive calm => ?_⟩, fun alive calm => ?_⟩
    · obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
      exact (h.contentsFit p (facts u p.reach p.finish).contents).guardFit alive calm
    · obtain ⟨u, _, _, _, _, rfl, p, _⟩ := h.source running
      exact (h.contentsFit p (facts u p.reach p.finish).contents).openFit s t g fn j running at'
    · obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
      exact (h.contentsFit p (facts u p.reach p.finish).contents).closeFit alive calm
    · obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
      exact (h.contentsFit p (facts u p.reach p.finish).contents).beginType alive calm
  · obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
    exact (k.rowHandles (last := last)).trans ((facts u p.reach p.finish).rowHandles s st f k.running)
  · obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
    exact (h.wordsThere p).mpr (facts u p.reach p.finish).words
  · obtain ⟨u, _, _, _, _, rfl, p, _⟩ := h.source running
    exact h.namesAlike (facts u p.reach p.finish) running at'

theorem Ordered.stateContents (h : Ordered R sizes last) (fit : StateContentsFit R) :
    (S).StateContentsFit := by
  intro b at_
  have here : ∀ {u}, Passed R sizes last u → (S).StatesFitAt (view u) := fun p =>
    h.statesFit p (fit _ ⟨p.reach, h.untaken p⟩)
  refine ⟨fun alive calm => ?_, fun s t g fn j running at' => ?_, fun alive calm => ?_⟩
  · obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
    exact (here p).guardFit alive calm
  · obtain ⟨u, _, _, _, _, rfl, p, _⟩ := h.source running
    exact (here p).openFit s t g fn j running at'
  · obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
    exact (here p).closeFit alive calm

/-! ## The premises that take such facts -/

/-- A header is of the frame's own activation, which its strand waits in. -/
theorem Ordered.headers (h : Ordered R sizes last) (headers : HeadersMatchTheirStatements R) :
    (S).HeadersMatchTheirStatements := by
  intro v s x g callers o hd seen next fn j c a node at_ calm live found pending md due free frames at' inBody
  obtain ⟨u, rfl, p⟩ := h.boundary at_ calm
  unfold project at found
  rw [lookup] at found
  cases look : u.strand? s with
  | none => rw [look] at found; cases found
  | some st =>
    rw [look] at found
    obtain rfl := Option.some.inj found
    have mem := List.mem_of_find?_eq_some look
    obtain ⟨stand, go⟩ := h.stood p st mem
    change mode Point.own st.mode = _ at md
    cases md' : st.mode with
    | atomic o' hd' seen' next' =>
      rw [md'] at md
      cases md
      change stack R.nodeOf st.frames = g :: callers at frames
      cases shape : st.frames with
      | nil => rw [shape] at frames; cases frames
      | cons f rest =>
        have here := (go next' (by rw [md']; rfl) f rest shape).1
        rw [shape, show stack R.nodeOf (f :: rest) = push R.nodeOf f (stack R.nodeOf rest) from rfl,
          own_push R.nodeOf f _ here] at frames
        obtain ⟨rfl, _⟩ := List.cons.inj frames
        have others : (hd.held o).any (fun i => u.strands.any fun x => x.id != st.id && x.holding.contains i) = false := by
          rw [← free]
          refine congrArg (List.any (hd.held o)) (funext fun i => ?_)
          change _ = (u.strands.map _).any _
          rw [List.any_map]
          rfl
        have real := headers u s st f rest o hd seen next' fn j c a node ⟨p.reach, h.untaken p⟩ live look pending md'
          due others shape at' inBody
        have val : (S).val (view u) (own f) = R.val u f :=
          valuation_project (ofExtra sizes) R.nodeOf R.val u (f := own f) (fun _ _ _ e => by cases e)
        have types := funext fun store => stackRootTy_keys (n := R.nodeOf) (n' := nodes R.nodeOf) R.prog store rfl
          (standing_keys R.code stand)
        refine ⟨real.1, ?_⟩
        rw [val]
        refine (congrArg (fun g => Test.attemptsAll (hd.held o) g (hd.test (seen.map (·.1))) u.store []) ?_).trans
          real.2
        funext y acc
        have here' := congrFun types u.store
        cases y with
        | read =>
          unfold guardRealizes
          dsimp only
          (rw [here, here']) <;> rfl
        | _ => unfold guardRealizes; rw [here]; rfl
    | _ => rw [md'] at md; cases md

/-- The premises of the relation at a machine of the run. -/
theorem Ordered.runs (h : Ordered R sizes last)
    (real : RealizesOn (UpTo R.code R.env last) (Crossed R.code R.env last) R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ∀ u, UpTo R.code R.env last u → NoneTaken u → ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val u)
    (facts : PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf last) {v : Machine (Point P)}
    {t : Strand (Point P)} {g : Frame (Point P)} {fn j : Nat} (runs : (S).runs v t g fn j) :
    ∃ u s st f rest gs, v = view u ∧ Passed R sizes last u ∧ Faces R sizes u s t g gs st f rest ∧
      R.runs u st f fn j := by
  obtain ⟨⟨_, _, _, record, race, constants, _⟩, ⟨s, running⟩, at_⟩ := runs
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  exact ⟨u, s, st, f, rest, gs, rfl, p, k,
    ⟨real.mono (fun _ => p.within) (fun _ _ _ => p.crossed), fun w at_ => holds w (p.within at_), ⟨p.reach, h.untaken p⟩, record, race, constants, fun m₀ reach path =>
      facts m₀ reach (Lineage.append path p.finish)⟩, ⟨s, k.running⟩, k.node.symm.trans at_⟩

/-- A row moves on its edges what its node does. -/
theorem Ordered.edges (h : Ordered R sizes last)
    (real : RealizesOn (UpTo R.code R.env last) (Crossed R.code R.env last) R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ∀ u, UpTo R.code R.env last u → NoneTaken u → ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val u)
    (facts : PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf last) (edges : EdgeInputs R) :
    (S).EdgeInputs := by
  refine ⟨edges.1, fun v t g fn j runs b node body atBody scopes store evs ctl ran => ?_⟩
  obtain ⟨u, s, st, f, rest, gs, rfl, p, k, there⟩ := h.runs real holds facts runs
  obtain ⟨ctl, row, rfl⟩ := k.ran ran
  have fit := edges.2 u st f fn j there b node body atBody scopes store evs ctl row
  rw [← fit]
  change edgeMovesFit R.tc b g.act t.reach (Code.rowAt (Program.mk R.code) g.point g.act) g.point u.store _ _ = _
  rw [k.code, show t.reach = st.reach by rw [k.same]; rfl, k.act]
  unfold edgeMovesFit
  dsimp only
  refine congrArg (and _) (congrArg (fun q => List.all _ q) (funext fun x => ?_))
  obtain ⟨p?, a, i⟩ := x
  cases p? with
  | none => rfl
  | some p =>
    dsimp only
    split
    · have stores := cut (control f.point (saved R.nodeOf f rest)) st.reach f.point g.point i
        (Code.rowAt R.code f.point f.act) u.store []
      revert stores
      generalize execRow st.reach (Row.beforeAccess g.point i _) u.store [] = left
      generalize execRow st.reach (Row.beforeAccess f.point i _) u.store [] = right
      intro stores
      cases left <;> cases right <;> cases stores <;> rfl
    · rfl

/-! ## The facts of the run at a machine of the execution -/

/-- Facts proved of every run that reads the execution up to a machine hold at
that machine. -/
theorem facts_of_runs
    (rows : ∀ {sizes : Extra}, StepPath (Timed R.code R.env sizes) (Machine.start R.code) last → Ordered R sizes last)
    (reach : Reaches R.code R.env (Machine.start R.code) last) (limit : NoneTaken last)
    (states : StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf last)
    (frozen : FrozenContentsFit R.code R.env R.tc R.prog R.nodeOf last)
    (facts : ∀ sizes, Ordered R sizes last →
      (inOrder R sizes last).MachineFacts (project (ofExtra sizes) R.nodeOf last)) :
    MachineFacts R.code R.env R.tc R.pr R.prog R.nodeOf last := by
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  have h := rows path
  have known := facts sizes h
  refine ⟨(live_view last).mp known.statementsLive, fun s st f fn j running at_ => ?_,
    ⟨states, fun live st mem f after os begins o ho => ?_⟩,
    frozen, known.handles, fun s st f running => ?_,
    (h.wordsThere h.passed_last).mp (known.words (Ordered.calm_view last)), fun s st f fn j running at_ => ?_⟩
  · obtain ⟨rest, frames⟩ := running.2.2.2.2.2
    obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
      (h.speaks_at h.passed_last running frames (by rw [at_]; simp))
    exact (k.outside (last := last) _ _).symm.trans (known.outsideState s _ g fn j runs (k.node.trans at_))
  rotate_left
  · obtain ⟨rest, frames⟩ := running.2.2.2.2.2
    rcases (h.rows last reach (.refl _) limit s st f rest running frames).2 with
      ⟨_, _, _, _, _, at_, _⟩ | ⟨_, _, _, ends⟩ | lib
    · obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
        (h.speaks_at h.passed_last running frames (by rw [at_]; simp))
      exact (k.rowHandles (last := last)).symm.trans (known.rowHandles s _ g runs)
    · unfold rowHandlesHeld
      rw [(MemberControl.handover ends).1, execRow]
      exact List.all_eq_true.mpr fun z mem => List.all_eq_true.mpr fun x has =>
        List.any_eq_true.mpr ⟨z, mem, List.contains_iff_mem.mpr has⟩
    · obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames (.inl lib.own)
      exact (k.rowHandles (last := last)).symm.trans (known.rowHandles s _ g runs)
  · obtain ⟨rest, frames⟩ := running.2.2.2.2.2
    obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
      (h.speaks_at h.passed_last running frames (by rw [at_]; simp))
    exact (k.namesAlike (last := last) _).symm.trans (known.namesAlike s _ g fn j runs (k.node.trans at_))
  · obtain ⟨pending, md, ⟨rest, frames⟩, evs, o₀, hd, q, rfl, row⟩ := beginCapture_some begins
    have running : RunningFrame R.code R.env last st.id st f :=
      ⟨reach, live, strand?_of_nodup (distinct_of_reaches reach).strands mem, pending, md, rest, frames⟩
    have top : ∀ {sizes : Extra}, Ordered R sizes last → speaks R.nodeOf f rest := by
      intro sizes h
      rcases (h.rows last reach (.refl _) limit st.id st f rest running frames).2 with ⟨_, _, _, _, _, at_, _⟩ | ⟨_, _, _, ends⟩ | lib
      · exact h.speaks_at h.passed_last running frames (by rw [at_]; simp)
      · rw [(MemberControl.handover ends).1] at row
        cases row
      · exact .inl lib.own
    have typed : ∀ {sizes : Extra}, Ordered R sizes last → last.walks.any (·.1 == o) = true ∧
        ∀ t, (inOrder R sizes last).CreatedAs (project (ofExtra sizes) R.nodeOf last) o t →
          beginAtType R.tc R.prog R.nodeOf (readFrames R.nodeOf st.frames) { f with act := f.readAct } after o t = true := by
      intro sizes h
      obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames (top h)
      have ran := k.runs (last := last) row
      have there := (facts sizes h).contents.beginType live (Ordered.calm_view last) _
        (List.mem_of_find?_eq_some runs.2.2.1) g after _
        (beginCapture_of runs.2.2.2.1 runs.2.2.2.2.1 k.reads ran) o ho
      exact ⟨there.1, fun t made => (k.beginAt after o t).symm.trans (there.2 t made)⟩
    refine ⟨(typed h).1, fun t made => ?_⟩
    rcases made with start | ⟨before, next, s', st', f', store, es, kind, w, val, d, n, run,
      made, origin, key, step, later⟩
    · exact (typed h).2 t (.inl start)
    · have reach' := run.1
      obtain ⟨e₀, tail⟩ := timedPath (reach'.tail (s := .strand s') step) later
      obtain ⟨e₁, one, keeps₁⟩ := timedStep (src := .strand s') reach' step e₀
      obtain ⟨e₂, first, keeps₂⟩ := timedBefore (.refl _) reach' e₁
      have one := keeps₂ _ _ _ (.refl _) one
      have tail := keeps₂.path (.step _ _ _ _ one.1 (.refl _)) (keeps₁.path (.refl _) tail)
      have joined : StepPath (Timed R.code R.env e₂) (Machine.start R.code) last := by
        have join : ∀ {l r t : Machine P}, StepPath (Timed R.code R.env e₂) l r → StepPath (Timed R.code R.env e₂) r t →
            StepPath (Timed R.code R.env e₂) l t := by
          intro l r t h
          induction h with
          | refl => exact id
          | step _ _ _ _ head _ more => exact fun h => .step _ _ _ _ head (more h)
        exact join first (.step _ _ _ _ one tail)
      have h' := rows joined
      have p : Passed R e₂ last before := ⟨first, .step _ _ _ _ one.1 later⟩
      subst key
      exact (typed h').2 t (h'.created_to_view p run made origin one tail)

end InOrder

end Kernel
