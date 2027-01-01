module

public import Whitefoot.OwnProofs.MemberPaths
public import Whitefoot.OwnProofs.MemberPending
public import Whitefoot.OwnProofs.Common

/-!
# Scheduling projected steps

Steps that take one turn on both machines can use the original source.
In particular, pending work advances the strand by exactly one count
even if the row waiting behind it is a launch. Host production and
termination do not advance any strand.
-/

@[expose] public section


namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [Code C P] [PointReading P]
  {c : C} {env : Env} {m w : Machine P} {s : StrandId} {st : Strand P}

theorem project_scheduled (clock : Numbering) (n : NodeMap P Ty)
    (same : stepStrand (Program.mk c) (environment clock env) (project clock n m) s =
      projectStep clock n (stepStrand c env m s)) :
    stepBy (Program.mk c) (environment clock env) (project clock n m) s =
      (stepBy c env m s).map (project clock n) := by
  unfold stepBy
  rw [same]
  cases stepStrand c env m s with
  | next u es =>
    simp only [projectStep, project_turns]
    split <;> rfl
  | _ => rfl

variable {extra : Extra}

theorem pending_scheduled (n : NodeMap P Ty) (timed : Timed c env extra m (.strand s) w)
    (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) {p rest} (work : st.pending = p :: rest) :
    stepAt (Program.mk c) (environment (ofExtra extra) env) (project (ofExtra extra) n m)
      (.strand s) = some (project (ofExtra extra) n w) := by
  have idEq : st.id = s := by simpa using List.find?_some found
  have size := timed.2 s rfl st found
  simp only [extraSteps, work] at size
  let t := strand Point.own (stack n) (boundary extra) st
  have atT : (project (ofExtra extra) n m).strand? s = some t := by
    unfold project
    rw [lookup, found]
    rfl
  have tick : { t with steps := t.steps + 1, pending := rest } =
      strand Point.own (stack n) (ofExtra extra).number
        { st with steps := st.steps + 1, pending := rest } := by
    simp only [t, strand, ofExtra, boundary, idEq, size, Nat.add_zero]
  have step : stepBy c env m s = some w := timed.1
  rw [stepAt, project_scheduled (ofExtra extra) n, step]
  · rfl
  · rw [stepStrand_pending live found active ready work,
      stepStrand_pending (show (project (ofExtra extra) n m).ended = none from live) atT
        (show t.completed = false from active) ((exhausted_project _ _ _ _).trans ready)
        (show t.pending = p :: rest from work), tick, project_pending]

variable (R : Realized C P Ty) (sizes : Extra) (last : Machine P)

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)

/-- A step which needs no intermediate machine. Both boundaries belong
to the same timed prefix and the target can still reach the last machine. -/
def Single (a : Machine (Point P)) (src : StepSource) (b : Machine (Point P)) : Prop :=
  ∃ u v, startTo u ∧ Timed R.code R.env sizes u src v ∧ Reaches R.code R.env v last ∧
    a = view u ∧ b = view v ∧
    stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) a src = some b

variable (pieces : Machine (Point P) → StepSource → Machine (Point P) → Prop)

def schedule (a : Machine (Point P)) (src : StepSource) (b : Machine (Point P)) : Prop :=
  Single R sizes last a src b ∨ pieces a src b

local notation "scheduled" => schedule R sizes last pieces
local notation "S" => run R (ofExtra sizes) (order last) (scheduled)

/-- Project one actual step. Only the running strand case needs
a separate argument about the mode at this source. -/
theorem scheduled_turn {u v : Machine P} {src : StepSource}
    (timed : Timed R.code R.env sizes u src v)
    (single : stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (view u) src =
      some (view v) → Turns R sizes pieces u src v)
    (modeStep : ∀ s, src = .strand s → u.ended = none → ∀ t, u.strand? s = some t →
      t.completed = false → u.exhausted R.env = false → t.pending = [] →
      Turns R sizes pieces u (.strand s) v) :
    Turns R sizes pieces u src v := by
    cases src with
    | host s => apply single; rw [project_host, timed.1]; rfl
    | terminate => apply single; rw [project_terminate, timed.1]; rfl
    | strand s =>
      have step := timed.1
      cases live : u.ended with
      | some => simp [stepAt, stepBy, stepStrand, live] at step
      | none =>
        cases found : u.strand? s with
        | none => simp [stepAt, stepBy, stepStrand, live, found] at step
        | some t =>
          cases active : t.completed with
          | true => simp [stepAt, stepBy, stepStrand, live, found, active] at step
          | false =>
            cases ready : u.exhausted R.env with
            | true => simp [stepAt, stepBy, stepStrand, live, found, active, ready] at step
            | false =>
              cases work : t.pending with
              | nil => exact modeStep s rfl live t found active ready work
              | cons => exact single (pending_scheduled R.nodeOf timed live found active ready work)

/-- Only a scheduled strand with no pending work needs a simulation of
its current mode. -/
theorem simulate
    (part : ∀ a src b, pieces a src b → (S).Steps a src b ∧ Position R sizes last b ∧ Follows R sizes a b)
    (modeStep : ∀ u s v, startTo u → Timed R.code R.env sizes u (.strand s) v →
      Reaches R.code R.env v last → u.ended = none → ∀ t, u.strand? s = some t →
      t.completed = false → u.exhausted R.env = false → t.pending = [] →
      Turns R sizes (scheduled) u (.strand s) v) :
    Simulation R sizes last (scheduled) := by
  constructor
  · intro u src v start timed finish
    have single : stepAt (Program.mk R.code) (environment (ofExtra sizes) R.env) (view u) src =
        some (view v) → Turns R sizes (scheduled) u src v := by
      intro ok
      exact .one (Or.inl ⟨u, v, start, timed, finish, rfl, rfl, ok⟩)
    refine scheduled_turn R sizes (scheduled) timed single ?_
    intro s eq
    subst src
    exact modeStep u s v start timed finish
  · intro a src b h
    rcases h with ⟨u, v, start, timed, finish, _, target, ok⟩ | other
    · exact ⟨.honest ok, ⟨v, start.tail timed, finish, .inl target⟩, .inl ⟨v, target⟩⟩
    · exact part a src b other

end Kernel.InOrder
