module

public import Whitefoot.OwnProofs.MemberModes

/-!
# Joining ordinary contexts in the sequential run

A wait for contexts has no reduction cells. It can still deliver results
to the bindings that started those contexts and end their activations.
-/

@[expose] public section


namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n
local notation "mapped" => strand Point.own (stack n) clock.number

theorem project_waiting (m : Machine P) (ids : List StrandId) :
    waitingAtJoin (projected m) ids = waitingAtJoin m ids := by
  unfold waitingAtJoin
  apply congrArg (fun p : StrandId → Bool => ids.find? p)
  funext i
  unfold project
  rw [lookup]
  cases m.strand? i <;> rfl

theorem project_results (m : Machine P) (s : StrandId) (r : StrandReach) (ids : List StrandId) :
    joinResults (projected m) s r ids = (joinResults m s r ids).map (projected) := by
  induction ids generalizing m with
  | nil => rfl
  | cons i rest ih =>
    have look : (projected m).strand? i = (m.strand? i).map (mapped) := lookup _ _ _ _ _
    rw [joinResults, joinResults, look]
    cases m.strand? i with
    | none => exact ih m
    | some t =>
      simp only [Option.map_some, show (mapped t).resultTo = t.resultTo from rfl,
        show (mapped t).result = t.result from rfl]
      cases t.resultTo with
      | none => exact ih m
      | some d =>
        cases t.result with
        | none => rfl
        | some v =>
          simp only [project_write]
          cases lifecycleWrite m s r.writeHolding (d.redirectBy r.redirect) v with
          | error => rfl
          | ok u => exact ih u

def joinAt {Q : Type} (m : Machine Q) (s : StrandId) (t : Strand Q)
    (ids : List StrandId) (next : Q) : StrandStep Q :=
  match waitingAtJoin m ids with
  | some i => .stop (.waits (.join i))
  | none =>
    match joinResults (m.emit s (ids.map EvKind.join)) s t.reach ids with
    | .ok u =>
      let acts : List ActId := ids.map fun i => (i, 0)
      let v := u.emit s (acts.flatMap (activationEnd u))
      .next ((v.dropActivations acts).setStrand (Strand.goto { t with mode := .run } next)) []
    | .error e => .stop (.stuck e)

variable {s : StrandId} {env : Env}

theorem join_at {Q D : Type} [Code D Q] {code : D} {u : Machine Q} {t : Strand Q}
    (live : u.ended = none) (found : u.strand? s = some t) (active : t.completed = false)
    (ready : u.exhausted env = false) (empty : t.pending = [])
    {ids next} (md : t.mode = .joining ids [] next) :
    stepStrand code env u s = joinAt u s { t with steps := t.steps + 1 } ids next := by
  cases wait : waitingAtJoin u ids <;>
    simp only [stepStrand, live, found, active, ready, empty, md, Bool.false_eq_true, ↓reduceIte,
      wait, reduceCells_nil, joinAt]
  all_goals first | rfl | split <;> rfl

theorem project_join (m : Machine P) (t : Strand P) (ids : List StrandId) (next : P)
    (plain : Continues t next) :
    joinAt (projected m) s (mapped t) ids (.own next) = projectStep clock n (joinAt m s t ids next) := by
  unfold joinAt
  rw [project_waiting]
  cases waitingAtJoin m ids with
  | some => rfl
  | none =>
    simp only [project_emit, project_results, strand_reach]
    cases joinResults (m.emit s (ids.map EvKind.join)) s t.reach ids with
    | error => rfl
    | ok u =>
      have drop (v : Machine P) (acts : List ActId) :
          (projected v).dropActivations acts = projected (v.dropActivations acts) := rfl
      have ends : activationEnd (projected u) = activationEnd u := rfl
      have resume := project_goto clock n { t with mode := .run } next plain
      simp only [Except.map, projectStep, ends, project_emit, drop, project_set, resume]
      rfl

variable [Code C P] {c : C} {extra : Extra} {m w : Machine P} {st : Strand P}

local notation "view" => project (ofExtra extra) n
local notation "readSt" => strand Point.own (stack n) (boundary extra) st

theorem join_scheduled (timed : Timed c env extra m (.strand s) w)
    (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (empty : st.pending = [])
    {ids next} (md : st.mode = .joining ids [] next) (plain : Continues st next) :
    stepAt (Program.mk c) (environment (ofExtra extra) env) (view m)
      (.strand s) = some (view w) := by
  have look : (view m).strand? s = some (readSt) := by
    unfold project
    rw [lookup, found]
    rfl
  have tick := mode_tick n timed found empty (by rw [md]; intro eq; cases eq)
  have step : stepBy c env m s = some w := timed.1
  rw [stepAt, project_scheduled (ofExtra extra) n, step]
  · rfl
  · have mappedMode : (readSt).mode = .joining ids [] (.own next) := by
      change mode Point.own st.mode = _
      rw [md]; rfl
    rw [join_at live found active ready empty md,
      join_at (show (view m).ended = none from live) look
        (show (readSt).completed = false from active) ((exhausted_project _ _ _ _).trans ready)
        (show (readSt).pending = [] from empty) mappedMode, tick]
    exact project_join (ofExtra extra) n m { st with steps := st.steps + 1 } ids next plain

/-- A waiting strand stays in its activation when it resumes. A join
of ordinary contexts also has no reduction cells. -/
def WaitsInFrame (t : Strand P) : Prop :=
  match t.mode with
  | .run => True
  | .joining _ cells next => cells = [] ∧ Continues t next
  | .host _ _ _ next _ | .atomic _ _ _ next => Continues t next

/-- Only running rows can need intermediate steps. -/
theorem waiting_scheduled (timed : Timed c env extra m (.strand s) w)
    (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (empty : st.pending = [])
    (waits : st.mode ≠ .run) (plain : WaitsInFrame st) :
    stepAt (Program.mk c) (environment (ofExtra extra) env) (view m)
      (.strand s) = some (view w) := by
  unfold WaitsInFrame at plain
  cases md : st.mode with
  | run => exact False.elim (waits md)
  | joining ids cells next =>
    rw [md] at plain
    obtain ⟨rfl, same⟩ := plain
    exact join_scheduled n timed live found active ready empty md same
  | host =>
    rw [md] at plain
    exact resume_scheduled n timed live found active ready empty md plain
  | atomic =>
    rw [md] at plain
    exact atomic_scheduled n timed live found active ready empty md plain

theorem running_at {Q D : Type} [Code D Q] {code : D} {u : Machine Q} {t : Strand Q}
    (live : u.ended = none) (found : u.strand? s = some t) (active : t.completed = false)
    (ready : u.exhausted env = false) (empty : t.pending = []) (md : t.mode = .run) :
    stepStrand code env u s = rowStep code env u { t with steps := t.steps + 1 } := by
  simp [stepStrand, live, found, active, ready, empty, md]

theorem stuck_at {Q D : Type} [Code D Q] {code : D} {env : Env} {u : Machine Q}
    {t : Strand Q} {f : Frame Q} {rest : List (Frame Q)} {why : String}
    (frames : t.frames = f :: rest)
    (ran : execRow t.reach (Code.rowAt code f.point f.act) u.store [] = .stuck why) :
    rowStep code env u t = .stop (.stuck why) := by
  simp only [rowStep, frames, ran]

section Rows

variable [DecidableEq Ty] (R : Realized C P Ty) (sizes : Extra) (last : Machine P)
  (pieces : Machine (Point P) → StepSource → Machine (Point P) → Prop)

local notation "boundaryOf" => project (ofExtra sizes) R.nodeOf
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)
local notation "scheduled" => schedule R sizes last pieces
local notation "S" => run R (ofExtra sizes) (order last) (scheduled)

omit [DecidableEq Ty] in
/-- The row case at one pair of boundaries. Waiting uses just
the strand found in the source machine. -/
theorem mode_turn {u v : Machine P} {s : StrandId}
    (start : startTo u) (timed : Timed R.code R.env sizes u (.strand s) v)
    (live : u.ended = none) {t : Strand P} (found : u.strand? s = some t)
    (active : t.completed = false) (ready : u.exhausted R.env = false) (empty : t.pending = [])
    (waiting : WaitsInFrame t)
    (single : stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (boundaryOf u)
      (.strand s) = some (boundaryOf v) → Turns R sizes pieces u (.strand s) v)
    (row : ∀ f rest, RunningFrame R.code R.env u s t f → t.frames = f :: rest →
      ∀ store events ctl, R.result u t f = .ok store events ctl →
      Turns R sizes pieces u (.strand s) v) :
    Turns R sizes pieces u (.strand s) v := by
  have reach := originalPath R sizes start
  by_cases md : t.mode = .run
  · have step : stepBy R.code R.env u s = some v := timed.1
    cases frames : t.frames with
    | nil => simp [stepBy, stepStrand, live, found, active, ready, empty, md, rowStep, frames] at step
    | cons f rest =>
      have runs : RunningFrame R.code R.env u s t f := ⟨reach, live, found, empty, md, rest, frames⟩
      cases ran : R.result u t f with
      | stuck why =>
        have stopped : rowStep R.code R.env u { t with steps := t.steps + 1 } = .stop (.stuck why) :=
          stuck_at (t := { t with steps := t.steps + 1 }) (f := f) (rest := rest) frames ran
        rw [stepBy, running_at live found active ready empty md, stopped] at step
        cases step
      | ok store events ctl =>
        exact row f rest runs frames
          store events ctl ran
  · have ok := waiting_scheduled R.nodeOf timed live found active ready empty md
      waiting
    exact single ok

/-- Reduce simulation to successful rows. The original prefix supplies
the running frame and the check at its point, even when a later launch
takes a site. -/
theorem simulateRows (limit : NoneTaken last)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u)
    (waiting : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u →
      u.ended = none → ∀ t ∈ u.strands, t.completed = false → WaitsInFrame t)
    (part : ∀ a src b, pieces a src b → (S).Steps a src b ∧ Position R sizes last b ∧ Follows R sizes a b)
    (row : ∀ u s v, startTo u → Timed R.code R.env sizes u (.strand s) v →
      Reaches R.code R.env v last → NoneTaken v → RowsAt R u →
      ∀ t f rest, RunningFrame R.code R.env u s t f → t.frames = f :: rest →
      t.completed = false → u.exhausted R.env = false →
      ∀ store events ctl, R.result u t f = .ok store events ctl →
      Turns R sizes (scheduled) u (.strand s) v) :
    Simulation R sizes last (scheduled) := by
  apply simulate R sizes last pieces part
  intro u s v start timed finish live t found active ready empty
  have reach := originalPath R sizes start
  have after := limit.before (reach.tail timed.1) finish
  have before := limit.before reach (.step _ _ _ _ timed.1 finish)
  exact mode_turn R sizes (scheduled) start timed live found active ready empty
    (waiting u reach (.step _ _ _ _ timed.1 finish) before live t (List.mem_of_find?_eq_some found) active)
    (fun ok => .one (Or.inl ⟨u, v, start, timed, finish, rfl, rfl, ok⟩))
    (fun f rest runs frames => row u s v start timed finish after
      (rows u reach (.step _ _ _ _ timed.1 finish) before) t f rest runs frames active ready)

end Rows

end Kernel.InOrder
