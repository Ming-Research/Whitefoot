module

public import Whitefoot.SafetyProof.MemberReturnRows

/-! # Expand only the steps recorded in a particular history

Each edge retains its two adjacent machines. Intermediate machines of
a launch or retirement refer to the same pair as the whole turn. -/

@[expose] public section

namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering
open DescribeProof

variable {Ty : Type} (A : Realized (Started SiteCode) SourcePt Ty) (sizes : Extra)
  (last : Machine SourcePt) (xs : List (Machine SourcePt))

local notation "view" => project (ofExtra sizes) A.nodeOf

def HistoryEdge (a : Machine (Point SourcePt)) (src : StepSource) (b : Machine (Point SourcePt)) : Prop :=
  ∃ u v ys, v :: u :: ys <:+ last :: xs ∧
    ((Timed A.code A.env sizes u src v ∧ a = view u ∧ b = view v ∧
      stepAt (Program.mk A.code) (environment (ofExtra sizes) A.env) a src = some b) ∨
      ∃ t, PieceOf A sizes last u t v a src b)

local notation "edges" => HistoryEdge A sizes last xs
local notation "Q" => run A (ofExtra sizes) (order last) edges

variable {u v : Machine SourcePt} {ys : List (Machine SourcePt)}

private theorem history_pieces (sub : v :: u :: ys <:+ last :: xs) {t : Strand SourcePt}
    (path : StepPath (PieceOf A sizes last u t v) (view u) (view v)) :
    Turns A sizes edges u (.strand t.id) v :=
  path_mono path fun _ _ _ piece =>
    ⟨piece.2.2.2.1, ⟨u, v, ys, sub, .inr ⟨t, piece⟩⟩,
      piece.2.2.2.2.2.1.imp_right (Mid.level A sizes)⟩

variable [DecidableEq Ty]

theorem history_turn (sub : v :: u :: ys <:+ last :: xs)
    (before : MemberBoundary A sizes u) (after : MemberBoundary A sizes v)
    (finish : Reaches A.code A.env v last) {src : StepSource}
    (timed : Timed A.code A.env sizes u src v) : Turns A sizes edges u src v := by
  have direct : stepAt (Program.mk A.code) (environment (ofExtra sizes) A.env) (view u) src =
      some (view v) → Turns A sizes edges u src v :=
    fun ok => .one ⟨u, v, ys, sub, .inl ⟨timed, rfl, rfl, ok⟩⟩
  refine scheduled_turn A sizes edges timed direct ?_
  intro s eq live t found active ready empty
  subst src
  refine mode_turn A sizes edges before.path timed live found active ready empty
    (before.waits t (List.mem_of_find?_eq_some found)) direct ?_
  intro f rest runs frames store events ctl ran
  refine group_turn A sizes edges timed after.limit before.rows before.readings runs frames
    active ready ran direct ?_ ?_
  · intro edge g fs ms cells next running b fn j node _ body _ check _
    exact history_pieces A sizes last xs sub (t := t) <|
      launch_passes (fun _ _ _ h => h) before.path edge finish running body check
        after.limit before.stacks after.stacks
  · intro edge g below tail running exposed ends
    exact history_pieces A sizes last xs sub (t := t) <|
      retire_passes A sizes last (fun _ _ _ h => h) before.path edge finish running exposed ends
        (before.stacks t (List.mem_of_find?_eq_some running.lookup)).1

#print axioms history_turn

/-- Even when an earlier machine can be reached along several paths,
the projected run uses only transitions of the given list. -/
theorem history_passes (ex : Execution A.code A.env (last :: xs))
    (timed : TimedHistory A.code A.env sizes (last :: xs))
    (checked : ∀ y zs, y :: zs <:+ last :: xs → MemberBoundary A sizes y)
    (sub : v :: ys <:+ last :: xs) :
    (Q).Passes (Machine.start (Q).code) (view v) := by
  induction ys generalizing v with
  | nil =>
    have start : v = Machine.start A.code := execution_suffix _ v [] ex sub
    rw [start, project_start]
    exact .refl _
  | cons u zs ih =>
    have pair := timed.suffix sub
    rw [TimedHistory] at pair
    obtain ⟨⟨src, step⟩, _⟩ := pair
    have earlier := (List.suffix_cons v (u :: zs)).trans sub
    have turn := history_turn A sizes last xs sub (checked u zs earlier)
      (checked v _ sub) (ObjectsMade.reaches_between xs last ex sub) step
    exact (ih earlier).trans (path_mono turn (fun _ _ _ h => h.2.1))

#print axioms history_passes

omit [DecidableEq Ty] in
private theorem history_start (ex : Execution A.code A.env (last :: xs)) :
    [Machine.start A.code] <:+ last :: xs := by
  induction xs generalizing last with
  | nil =>
    have eq : last = Machine.start A.code := ex
    rw [eq]
    exact List.suffix_refl _
  | cons u ys ih =>
    exact (ih u (execution_tail ex).2).trans (List.suffix_cons last _)

omit [DecidableEq Ty] in
/-- The base of a projected position occurs on the given history.
A partial launch or retirement still belongs to the earlier boundary. -/
theorem history_position (ex : Execution A.code A.env (last :: xs))
    {b : Machine (Point SourcePt)} (path : (Q).Passes (Machine.start (Q).code) b) :
    ∃ y zs, y :: zs <:+ last :: xs ∧
      (b = view y ∨ (Inside A sizes y b ∧ base (ofExtra sizes) b = y)) := by
  let pos := fun z => ∃ y zs, y :: zs <:+ last :: xs ∧
    (z = view y ∨ (Inside A sizes y z ∧ base (ofExtra sizes) z = y))
  have walk : ∀ {a z}, StepPath edges a z → pos a → pos z := by
    intro a z h
    induction h with
    | refl => exact id
    | step _ _ _ _ first _ ih =>
      intro _
      apply ih
      obtain ⟨u, v, ys, sub, direct | ⟨t, piece⟩⟩ := first
      · exact ⟨v, _, sub, .inl direct.2.2.1⟩
      rcases piece.2.2.2.2.2.1 with eq | mid
      · exact ⟨v, _, sub, .inl eq⟩
      · exact ⟨u, ys, (List.suffix_cons v _).trans sub, .inr ⟨mid.inside A sizes, mid.from_⟩⟩
  exact walk path ⟨_, [], history_start A last xs ex, .inl (project_start _ _ _).symm⟩

theorem history_sound (ex : Execution A.code A.env (last :: xs))
    (timed : TimedHistory A.code A.env sizes (last :: xs))
    (checked : ∀ y zs, y :: zs <:+ last :: xs → MemberBoundary A sizes y) :
    (Q).Sound := by
  apply sound_of_positions (R := A) (extra := sizes) (last := last) (goes := edges)
  · intro a src b edge
    obtain ⟨u, v, _, _, direct | ⟨t, piece⟩⟩ := edge
    · exact ⟨.honest direct.2.2.2, .inl ⟨v, direct.2.2.1⟩⟩
    have h := piece_part A sizes last (goes := edges) a src b ⟨u, t, v, piece⟩
    exact ⟨h.1, h.2.2⟩
  · intro b path
    obtain ⟨y, zs, sub, pos⟩ := history_position A sizes last xs ex path
    have here := checked y zs sub
    exact ⟨y, here.path, ObjectsMade.reaches_between xs last ex sub, here.rows,
      history_passes A sizes last xs ex timed checked sub, pos⟩

#print axioms history_position
#print axioms history_sound

/-- Reuse the source checks for every numbering and endpoint.
Only the entry arguments need transport to the projected points. -/
theorem history_static (h : A.run.Static) : (Q).Static :=
  ⟨⟨⟨h.accepted, h.formed, h.names⟩, h.point, entry_read (R := A) h.arguments, h.first⟩,
    h.apart, h.calls, h.tails, h.cover, h.writes, h.refs, h.cells⟩

#print axioms history_static

/-- Even an intermediate step uses the capture evidence for the
actual pair it expands. No evidence is needed for an edge out of last. -/
theorem history_carries
    (checked : ∀ y zs, y :: zs <:+ last :: xs → MemberBoundary A sizes y)
    (kept : ∀ u v ys src, v :: u :: ys <:+ last :: xs → stepAt A.code A.env u src = some v →
      CapturesKeptOn A.code A.env A.tc A.pr A.prog A.nodeOf A.val u v src)
    (a : Machine (Point SourcePt)) (src : StepSource) (b : Machine (Point SourcePt)) :
    (Q).Carries a src b := by
  apply captures_of_turn (R := A) (sizes := sizes) (last := last) (goes := edges)
  rintro ⟨u, v, ys, sub, turn⟩
  have before := checked u ys ((List.suffix_cons v _).trans sub)
  have after := checked v _ sub
  have step : stepAt A.code A.env u src = some v := by
    rcases turn with direct | ⟨t, piece⟩
    · exact direct.1.1
    · rw [piece.2.2.2.1]
      exact piece.2.1.1
  refine ⟨u, v, originalPath A sizes before.path, step, before.stacks, after.stacks,
    after.limit, kept u v ys src sub step, ?_⟩
  exact turn.imp_left fun direct => ⟨direct.2.1, direct.2.2.1⟩

#print axioms history_carries

/-- Checks still needed on the projected path. There is no choice
of an unrelated transition relation in these obligations. -/
structure HistoryChecks : Prop where
  rows : ∀ y, (Q).StrictlyBefore (view last) y → (Q).RealizesAt y
  current : (Q).RealizesAt (view last)

theorem history_reached (ex : Execution A.code A.env (last :: xs))
    (timed : TimedHistory A.code A.env sizes (last :: xs))
    (checked : ∀ y zs, y :: zs <:+ last :: xs → MemberBoundary A sizes y)
    (checks : A.run.Static)
    (constants : constantsHeld A.tc A.prog (Machine.start A.code).store = true)
    (kept : ∀ u v ys src, v :: u :: ys <:+ last :: xs → stepAt A.code A.env u src = some v →
      CapturesKeptOn A.code A.env A.tc A.pr A.prog A.nodeOf A.val u v src)
    (h : HistoryChecks A sizes last xs) :
    (Q).ReachedWith (fun _ => True) (view last) := by
  have path := history_passes A sizes last xs ex timed checked (List.suffix_refl _)
  have sound := history_sound A sizes last xs ex timed checked
  have static := history_static A sizes last xs checks
  have arrived := SeqRun.Arrived.of_past static ⟨sound, path⟩ constants h.rows
    (fun a src b _ => history_carries A sizes last xs checked kept a src b)
  exact arrived.source h.current trivial (fun _ _ _ _ _ _ => trivial)

#print axioms history_reached

end Kernel.InOrder
