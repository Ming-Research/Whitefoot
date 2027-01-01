module

public import Whitefoot.SafetyProof.MemberReturnRows

/-! # Expand only the steps recorded in a particular history

Each edge retains its two adjacent machines. Intermediate machines of
a launch or retirement refer to the same pair as the whole turn. -/

@[expose] public section

namespace Kernel.InOrder

open Numbering DescribeProof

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
  refine project_turn A sizes edges timed direct ?_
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

/-- Checks still needed on the projected path. There is no choice
of an unrelated transition relation in these obligations. -/
structure HistoryChecks : Prop where
  sound : (Q).Sound
  checks : (Q).Static
  constants : constantsHeld (Q).tc (Q).prog (Machine.start (Q).code).store = true
  rows : ∀ y, (Q).StrictlyBefore (view last) y → (Q).RealizesAt y
  links : ∀ a src b, (Q).Crossed (view last) a src b → (Q).Carries a src b
  current : (Q).RealizesAt (view last)

theorem history_reached (ex : Execution A.code A.env (last :: xs))
    (timed : TimedHistory A.code A.env sizes (last :: xs))
    (checked : ∀ y zs, y :: zs <:+ last :: xs → MemberBoundary A sizes y)
    (h : HistoryChecks A sizes last xs) :
    (Q).ReachedWith (fun _ => True) (view last) := by
  have path := history_passes A sizes last xs ex timed checked (List.suffix_refl _)
  have arrived := SeqRun.Arrived.of_past h.checks ⟨h.sound, path⟩ h.constants h.rows h.links
  exact arrived.source h.current trivial (fun _ _ _ _ _ _ => trivial)

#print axioms history_reached

end Kernel.InOrder
