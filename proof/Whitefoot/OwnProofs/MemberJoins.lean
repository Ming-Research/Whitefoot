import Whitefoot.OwnProofs.MemberModes

/-!
# Joining ordinary contexts in the sequential run

A wait for contexts has no reduction cells. It can still deliver results
to the bindings that started those contexts and end their activations.
-/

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

private def joinAt {Q : Type} (m : Machine Q) (s : StrandId) (t : Strand Q)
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

private theorem join_at {Q D : Type} [Code D Q] {code : D} {u : Machine Q} {t : Strand Q}
    (live : u.ended = none) (found : u.strand? s = some t) (active : t.completed = false)
    (ready : u.exhausted env = false) (empty : t.pending = [])
    {ids next} (md : t.mode = .joining ids [] next) :
    stepStrand code env u s = joinAt u s { t with steps := t.steps + 1 } ids next := by
  cases wait : waitingAtJoin u ids <;>
    simp only [stepStrand, live, found, active, ready, empty, md, Bool.false_eq_true, ↓reduceIte,
      wait, reduceCells_nil, joinAt]
  all_goals first | rfl | split <;> rfl

private theorem project_join (m : Machine P) (t : Strand P) (ids : List StrandId) (next : P)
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

end Kernel.InOrder
