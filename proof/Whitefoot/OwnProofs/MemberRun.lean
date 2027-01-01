module

public import Whitefoot.OwnProofs.MemberEnter

/-!
# An execution in order as a run of the induction

Where the rows of an execution pass the check of the reading in order, its path
to a machine that has taken no site is a run of the induction: every step is a
step of the run, but a launch and a member's return, which are pieces.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] (R : Realized C P Ty)

/-- The run of the induction up to a machine. -/
noncomputable def inOrder (sizes : Extra) (last : Machine P) : SeqRun (Program C) (Point P) Ty :=
  run R (ofExtra sizes) (order last) (schedule R sizes last (Piece R sizes last))

theorem group_simulation (sizes : Extra) {last : Machine P} (limit : NoneTaken last)
    (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u)
    (points : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → PointsRead R u) :
    Simulation R sizes last (schedule R sizes last (Piece R sizes last)) := by
  have stands : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → Stood R.nodeOf R.prog u :=
    fun _ reach finish none_ => stood entry rows points reach finish none_
  refine simulateGroups R sizes last (Piece R sizes last) limit rows ?_ ?_ (piece_part R sizes last) ?_ ?_
  · intro u reach finish none_ _ t mem _
    exact (stands u reach finish none_).waits mem (joins_plain rows reach finish none_ t mem)
  · intro u reach finish none_
    exact (stands u reach finish none_).readings (points u reach finish none_)
  · intro u t v start timed finish after f rest ms cells next running b fn j node _ body _ check _
    have reach := (originalPath R sizes start).tail (s := .strand t.id) timed.1
    have before := after.before (originalPath R sizes start) (.step _ _ _ _ timed.1 (.refl _))
    exact pieces_turns R sizes last <| launch_passes (fun _ _ _ h => h) start timed finish running body check after
      (stands u (originalPath R sizes start) (.step _ _ _ _ timed.1 finish) before) (stands v reach finish after)
  · intro u t v start timed finish after f below tail running plain exposed ends
    have before := after.before (originalPath R sizes start) (.step _ _ _ _ timed.1 (.refl _))
    exact pieces_turns R sizes last <| retire_passes R sizes last (fun _ _ _ h => h) start timed finish running plain exposed ends
      (stands u (originalPath R sizes start) (.step _ _ _ _ timed.1 finish) before t (List.mem_of_find?_eq_some running.lookup)).1

/-- A machine of the execution that has taken no site is one of the run. -/
theorem in_order {last : Machine P} (reach : Reaches R.code R.env (Machine.start R.code) last)
    (limit : NoneTaken last) (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a)
    (rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → RowsAt R u)
    (points : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u → PointsRead R u) :
    ∃ sizes, StepPath (Timed R.code R.env sizes) (Machine.start R.code) last ∧
      (inOrder R sizes last).At (project (ofExtra sizes) R.nodeOf last) := by
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach limit
  exact ⟨sizes, path, (group_simulation R sizes limit entry rows points).atLast path limit rows⟩

end Kernel.InOrder
