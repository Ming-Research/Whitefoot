module

public import Whitefoot.OwnProofs.MemberTails
public import Whitefoot.OwnProofs.MemberOrder
public import Whitefoot.OwnProofs.MemberClock
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-!
# From individual simulations to a run

Fix the last machine and one numbering chosen for the path to it.
A split step remembers its starting boundary. This lets the proof recover
the other strands there even when the advancing strand has already made
several shifts.
-/

@[expose] public section


namespace Kernel.InOrder

open Numbering

variable {C P Ty : Type} [Code C P] [PointReading P]
  (R : Realized C P Ty) (extra : Extra) (last : Machine P)
  (goes : Machine (Point P) → StepSource → Machine (Point P) → Prop)

local notation "S" => run R (ofExtra extra) (order last) goes
local notation "view" => project (ofExtra extra) R.nodeOf
local notation "prefixOf" => StepPath (Timed R.code R.env extra) (Machine.start R.code)

/-- The strand at an intermediate point has a count strictly inside
one interval of the numbering. -/
def Inside (u : Machine P) (v : Machine (Point P)) : Prop :=
  u.ended = none ∧ ∃ s st f rest i,
    (∃ before, (view u).strand? s = some before ∧ before.steps = boundary extra s i) ∧
    v.strand? s = some st ∧ st.completed = false ∧ st.frames = f :: rest ∧
    moving R f.point = true ∧ boundary extra s i < st.steps ∧
    st.steps < boundary extra s (i + 1) ∧
    ∀ t, t ≠ s → v.strand? t = (view u).strand? t

def Position (v : Machine (Point P)) : Prop :=
  ∃ u, prefixOf u ∧ Reaches R.code R.env u last ∧
    (v = view u ∨ (Inside R extra u v ∧ base (ofExtra extra) v = u))

/-- A step reaches a boundary or stays after the one it left (`base`). -/
def Follows (a b : Machine (Point P)) : Prop :=
  (∃ u, b = view u) ∨ base (ofExtra extra) b = base (ofExtra extra) a

/-- Each strand has as many frames at `b` as in the reading of `u`. -/
def Level (u : Machine P) (b : Machine (Point P)) : Prop :=
  ∀ s, (b.strand? s).map (·.frames.length) = ((view u).strand? s).map (·.frames.length)

/-- The run takes the step of the execution from `u` to `w` in steps `goes` of the
same source, between which each strand is as deep as before them. -/
def Turns (u : Machine P) (src : StepSource) (w : Machine P) : Prop :=
  StepPath (fun a src' b => src' = src ∧ goes a src' b ∧ (b = view w ∨ Level R extra u b)) (view u) (view w)

variable {R extra goes} in
omit [Code C P] in
theorem Turns.one {u w : Machine P} {src : StepSource} (h : goes (view u) src (view w)) : Turns R extra goes u src w :=
  .step _ _ _ src ⟨rfl, h, .inl rfl⟩ (.refl _)

theorem path_mono {Q : Type} {some_ all : Machine Q → StepSource → Machine Q → Prop} {a b : Machine Q}
    (path : StepPath some_ a b) (h : ∀ a src b, some_ a src b → all a src b) : StepPath all a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ src first _ ih => exact .step _ _ _ src (h _ _ _ first) ih

/-- Local obligations for simulating one step and identifying each edge
of its expansion. -/
structure Simulation : Prop where
  lift : ∀ u src w, prefixOf u → Timed R.code R.env extra u src w →
    Reaches R.code R.env w last → Turns R extra goes u src w
  edge : ∀ v src w, goes v src w → (S).Steps v src w ∧ Position R extra last w ∧ Follows R extra v w

theorem originalPath {a b : Machine P} (p : StepPath (Timed R.code R.env extra) a b) :
    Reaches R.code R.env a b := by
  induction p with
  | refl => exact .refl _
  | step _ _ _ _ h _ ih => exact .step _ _ _ _ h.1 ih

variable {R extra last goes}

/-- The run follows any part of the path between two of its machines. -/
theorem Simulation.between (sim : Simulation R extra last goes) {a b : Machine P}
    (path : StepPath (Timed R.code R.env extra) a b) (start : prefixOf a) (finish : Reaches R.code R.env b last) :
    (S).Passes (view a) (view b) := by
  induction path with
  | refl => exact .refl _
  | step x y z src step tail ih =>
    have suffixPath : Reaches R.code R.env y last := by
      have append : ∀ {l r}, Reaches R.code R.env l r → Reaches R.code R.env r last →
          Reaches R.code R.env l last := by
        intro l r h
        induction h with
        | refl => exact id
        | step _ _ _ _ head _ rest => exact fun h => .step _ _ _ _ head (rest h)
      exact append (originalPath R extra tail) finish
    have first := path_mono (sim.lift x src y start step suffixPath) (fun _ _ _ h => h.2.1)
    have rest := ih (start.tail step) finish
    have join : ∀ {l r t}, StepPath goes l r → StepPath goes r t → StepPath goes l t := by
      intro l r t h
      induction h with
      | refl => exact id
      | step _ _ _ _ head _ more => exact fun h => .step _ _ _ _ head (more h)
    exact join first rest

theorem Simulation.passes (sim : Simulation R extra last goes) {u : Machine P}
    (p : prefixOf u) (endPath : Reaches R.code R.env u last) :
    (S).Passes (Machine.start (S).code) (view u) := by
  have lifted := sim.between p (.refl _) endPath
  rw [project_start] at lifted
  exact lifted

theorem Simulation.position (sim : Simulation R extra last goes) (reach : prefixOf last)
    {v : Machine (Point P)} (path : (S).Passes (Machine.start (S).code) v) :
    Position R extra last v := by
  have walk : ∀ {a b}, StepPath goes a b → Position R extra last a → Position R extra last b := by
    intro a b h
    induction h with
    | refl => exact id
    | step _ _ _ _ first _ ih => exact fun _ => ih (sim.edge _ _ _ first).2.1
  exact walk path ⟨_, .refl _, originalPath R extra reach, .inl (project_start _ _ _).symm⟩

private theorem led_of_edges {v : Machine (Point P)}
    (edge : ∀ a src b, goes a src b → Follows R extra a b)
    (path : (S).Passes (Machine.start (S).code) v) : (S).Passes (view (base (ofExtra extra) v)) v := by
  have walk : ∀ {a b}, StepPath goes a b → (S).Passes (view (base (ofExtra extra) a)) a →
      (S).Passes (view (base (ofExtra extra) b)) b := by
    intro a b h
    induction h with
    | refl => exact id
    | step _ _ _ _ first _ ih =>
      intro old
      refine ih ?_
      rcases edge _ _ _ first with ⟨u, rfl⟩ | same
      · rw [base_project]
        exact .refl _
      · rw [same]
        exact StepPath.tail old first
  have first : (S).Passes (view (base (ofExtra extra) (Machine.start (S).code))) (Machine.start (S).code) := by
    have start : Machine.start (S).code = view (Machine.start R.code) := (project_start _ _ _).symm
    rw [start, base_project]
    exact .refl _
  exact walk path first

/-- The run passes the boundary a machine of it was last at. -/
theorem Simulation.led (sim : Simulation R extra last goes) {v : Machine (Point P)}
    (path : (S).Passes (Machine.start (S).code) v) : (S).Passes (view (base (ofExtra extra) v)) v :=
  led_of_edges (R := R) (extra := extra) (last := last) (goes := goes)
    (fun a src b h => (sim.edge a src b h).2.2) path

omit [Code C P] [PointReading P] in
private theorem presentOfMem {v : Machine (Point P)} {x : Strand (Point P)}
    (mem : x ∈ v.strands) : ∃ st, v.strand? x.id = some st := by
  unfold Machine.strand?
  exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, mem, by simp⟩)

private theorem homes {u : Machine P} {v : Machine (Point P)}
    (start : prefixOf u) (finish : Reaches R.code R.env u last)
    (pos : v = view u ∨ Inside R extra u v) :
    ∀ x ∈ v.strands, (order last).home x.id = x.id := by
  intro x mem
  have present : ∃ st, (view u).strand? x.id = some st := by
    obtain ⟨y, found⟩ := presentOfMem (v := v) mem
    rcases pos with rfl | ⟨_, s, st, f, rest, i, ⟨before, atStart, _⟩, _, _, _, _, _, _, others⟩
    · exact ⟨_, found⟩
    by_cases eq : x.id = s
    · subst s
      exact ⟨_, atStart⟩
    · exact ⟨_, (others _ eq).symm.trans found⟩
  obtain ⟨st, found⟩ := present
  unfold project at found
  rw [lookup] at found
  apply home_present (StrandTrace.growth (originalPath R extra start) finish)
  cases h : u.strand? x.id with
  | none => rw [h] at found; cases found
  | some t => exact ⟨t, h⟩

/-- A calm machine is an actual boundary, including the last machine
if the next step would take a site. -/
theorem Simulation.boundaryAt (sim : Simulation R extra last goes) (reach : prefixOf last)
    {v : Machine (Point P)} (path : (S).Passes (Machine.start (S).code) v) (calm : (S).Calm v) :
    ∃ u, v = view u ∧ prefixOf u ∧ Reaches R.code R.env u last := by
  obtain ⟨u, start, finish, eq | inside⟩ := sim.position reach path
  · exact ⟨u, eq, start, finish⟩
  obtain ⟨⟨_, _, st, f, rest, _, _, found, _, top, moves, _⟩, _⟩ := inside
  exact False.elim (Bool.false_ne_true
    ((calm st (List.mem_of_find?_eq_some found) f rest top).symm.trans moves))

/-- A projection only needs the checked boundary for each position
it actually reaches, and a path through that boundary. -/
theorem sound_of_positions [DecidableEq Ty]
    (edge : ∀ a src b, goes a src b → (S).Steps a src b ∧ Follows R extra a b)
    (positions : ∀ v, (S).Passes (Machine.start (S).code) v →
      ∃ u, prefixOf u ∧ Reaches R.code R.env u last ∧ RowsAt R u ∧
        (S).Passes (Machine.start (S).code) (view u) ∧
        (v = view u ∨ (Inside R extra u v ∧ base (ofExtra extra) v = u))) :
    (S).Sound := by
  refine ⟨⟨lawful last, idles R _ _ _, tailOrigins (R := R) (ofExtra extra) (order last) goes ?_⟩, ?_⟩
  · intro v path calm
    obtain ⟨u, start, _, rows, _, eq | inside⟩ := positions v path
    · exact ⟨u, eq, originalPath R extra start, rows⟩
    obtain ⟨⟨_, _, st, f, rest, _, _, found, _, top, moves, _⟩, _⟩ := inside
    exact False.elim (Bool.false_ne_true
      ((calm st (List.mem_of_find?_eq_some found) f rest top).symm.trans moves))
  · intro v path
    obtain ⟨u, start, finish, _, passed, pos⟩ := positions v path
    refine ⟨⟨homes start finish (pos.imp_right And.left), ?_⟩, fun src w h => (edge v src w h).1⟩
    rcases pos with rfl | ⟨⟨live, s, st, f, rest, i, _, found, active, top, moves, lo, hi, others⟩, from_⟩
    · exact .inl (calm_project R _ _ _ _)
    · have led := led_of_edges (R := R) (extra := extra) (last := last) (goes := goes)
        (fun a src b h => (edge a src b h).2) path
      rw [from_] at led
      exact .inr (between_steps R _ _ extra u v passed led live s st f rest
        found active top ((idles R (ofExtra extra) (order last) goes).moves _ moves) i lo hi others)

theorem Simulation.sound [DecidableEq Ty] (sim : Simulation R extra last goes)
    (reach : prefixOf last) (limit : NoneTaken last)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u) :
    (S).Sound := by
  apply sound_of_positions (R := R) (extra := extra) (last := last) (goes := goes)
  · intro a src b h
    have step := sim.edge a src b h
    exact ⟨step.1, step.2.2⟩
  · intro v path
    obtain ⟨u, start, finish, pos⟩ := sim.position reach path
    have real := originalPath R extra start
    exact ⟨u, start, finish, rows u real finish (limit.before real finish), sim.passes start finish, pos⟩

/-- The last machine itself is included, even when its next row
would launch a group with the permission taken. -/
theorem Simulation.atLast [DecidableEq Ty] (sim : Simulation R extra last goes)
    (reach : prefixOf last) (limit : NoneTaken last)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u) :
    (S).At (view last) :=
  ⟨sim.sound reach limit rows, sim.passes reach (.refl _)⟩

end Kernel.InOrder
