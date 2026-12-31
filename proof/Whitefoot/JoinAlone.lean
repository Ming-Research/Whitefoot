module

public import Whitefoot.StatementCover
public import Whitefoot.CallProof.StrandTurns
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.SafetyProof.MemberEntry
public import Whitefoot.CalleeTrail

/-! # A member that runs alone joins no cell (#2409)

`StatementsCovered` holds the execution of a member by its own strand apart from
the others: it takes no site there (`Env.solo`). A site that is not taken gives
its members no copies, so the join after them carries no cell: the accesses that
read a member's copy of a cell, or that write the cell, are in no step of that
execution. The theorem needs no premise about how the member reached its launch.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `StatementCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

/-- The accesses of a join of cells: a read of a member's copy of a cell, and
the read and the write of the cell the copies are combined into. -/
inductive CellJoin {P : Type} (m : Machine P) (x : Strand P) : Access → Prop
  | copied {ids : List StrandId} {cells : List Cell} {next : P} (act : ActId) (i : Nat) (l : Path)
      (mode : x.mode = .joining ids cells next) (child : act ∈ ids.map fun z => (z, 0))
      (source : JoinedCopy m.store (ids.map fun z => (z, 0)) cells i l) :
      CellJoin m x { kind := .read, place := ⟨(copyPlace act i).root, l⟩ }
  | reduced {ids : List StrandId} {cells : List Cell} {next : P} {cl : CellPart} {a : Access}
      (mode : x.mode = .joining ids cells next)
      (mem : cl ∈ joinedParts m.store (ids.map fun i => (i, 0)) 0 cells) (here : a.place = x.reached cl.cell) :
      CellJoin m x a

/-- Strand `y` is at no join that carries a cell. -/
def JoinsNoCell {P : Type} (m : Machine P) (y : StrandId) : Prop :=
  ∀ x, m.strand? y = some x → ∀ ids cells next, x.mode = .joining ids cells next → cells = []

theorem JoinsNoCell.access {P : Type} {m : Machine P} {y : StrandId} (quiet : JoinsNoCell m y) {x : Strand P}
    (look : m.strand? y = some x) {a : Access} : ¬ CellJoin m x a := by
  intro join
  cases join with
  | copied _ _ _ mode _ source =>
    cases quiet x look _ _ _ mode
    cases source with
    | part _ mem => simp [joinedParts] at mem
    | family _ _ at_ _ => simp at at_
  | reduced mode mem _ =>
    cases quiet x look _ _ _ mode
    simp [joinedParts] at mem

variable {c : Started SiteCode} {env : Env} {m n start : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- A step of a strand that takes no site leaves it at no join of a cell. -/
theorem alone_step (shape : FrameReach.Struct m) (quiet : JoinsNoCell m y)
    (step : stepBy c env.solo m y = some n) : JoinsNoCell n y := by
  obtain ⟨u, es, raw⟩ := stepBy_next step
  have done := ReplaySteps.commitOf step raw
  obtain ⟨_, ⟨x, look, _⟩, _⟩ := stepStrand_next_shape raw
  intro Z found ids cells next mode
  have mem : Z ∈ u.strands := by
    have here : Z ∈ n.strands := List.mem_of_find?_eq_some found
    rw [done] at here
    exact here
  have idZ : Z.id = y := CalleeRows.found_id found
  have kept : Z ∈ m.strands → cells = [] := by
    intro before
    have old := strand?_of_nodup shape.nd before
    rw [idZ] at old
    exact quiet Z old ids cells next mode
  rcases strand_turn shape.inv look raw with same | ⟨X, idX, _, _, turn, all⟩
  · exact kept (same Z mem)
  rcases all Z mem with rfl | ⟨before, _⟩ | fresh
  · rcases turn with ⟨_, _, _, _, _, _, row⟩ | late
    · rcases row.cells ids cells next mode with none_ | ⟨took, _⟩
      · exact none_
      · exact Bool.noConfusion (show false = true from took)
    · exact quiet x look ids cells next (late.joins ids cells next mode).1
  · exact kept before
  · rw [fresh.2.1] at mode
    cases mode

/-- A step of the host, or one that ends the execution, changes no join. -/
theorem alone_host {e : Env} {src : StepSource} (shape : FrameReach.Struct m) (quiet : JoinsNoCell m y)
    (other : ∀ s, src ≠ .strand s) (step : stepAt c e m src = some n) : JoinsNoCell n y := by
  intro Z found ids cells next mode
  have mem : Z ∈ n.strands := List.mem_of_find?_eq_some found
  have idZ : Z.id = y := CalleeRows.found_id found
  have kept : Z ∈ m.strands → cells = [] := by
    intro before
    have old := strand?_of_nodup shape.nd before
    rw [idZ] at old
    exact quiet Z old ids cells next mode
  cases src with
  | strand s => exact (other s rfl).elim
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first | (cases step; done) | (cases step; exact kept mem)
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i st look
    split at step <;> try contradiction
    rename_i j d ws q was
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i made
    cases step
    obtain ⟨u, wrote, rfl⟩ := produce_writes made
    let X := {st with mode := Mode.host j d ws q (some (e.inputs.hostOutcome st.origin j))}
    have present : Z ∈ Strands.setL m.strands X := by
      change Z ∈ Strands.setL u.strands X at mem
      rw [writePairs_strands wrote, Machine.emit_strands] at mem
      exact mem
    rcases set_cases present with rfl | ⟨before, _⟩
    · cases mode
    · exact kept before

/-- A member's own execution, by its strand alone from its launch, stays at no
join of a cell. -/
theorem alone_run {X : Type} {row : Machine SourcePt → StrandId → Option X} {now at_ : StrandId → Option X}
    (shape : FrameReach.Struct start) (quiet : JoinsNoCell start y)
    (path : FollowedRuns c env.solo row (· = y) start now n at_) : FrameReach.Struct n ∧ JoinsNoCell n y := by
  induction path with
  | refl => exact ⟨shape, quiet⟩
  | @step a b _ s _ who step ih =>
    have same : s = y := who
    subst s
    have old : stepAt c env.solo a (.strand y) = some b := step
    exact ⟨CalleeRows.structural ih.1 old, alone_step ih.1 ih.2 step⟩
  | host _ _ other step ih => exact ⟨CalleeRows.structural ih.1 step, alone_host ih.1 ih.2 other step⟩

/-- In the execution `StatementsCovered.alone` speaks of, no access is one of a
join of cells. -/
theorem alone_joins_no_cell (birth : MemberStart c env m y k start) {X : Type}
    {row : Machine SourcePt → StrandId → Option X} {now at_ : StrandId → Option X}
    (path : FollowedRuns c env.solo row (· = y) start now n at_) {x : Strand SourcePt}
    (look : n.strand? y = some x) (a : Access) : ¬ CellJoin n x a := by
  obtain ⟨st, _, found, _, _, run, _⟩ := (MemberEntry.entry birth).ready
  obtain ⟨before, s, reach, step, _⟩ := birth
  have shape : FrameReach.Struct start := FrameReach.struct_reaches (reach.tail (src := .strand s) step)
  have quiet : JoinsNoCell start y := by
    intro z here ids cells next mode
    obtain rfl := Option.some.inj (found.symm.trans here)
    rw [run] at mode
    cases mode
  exact (alone_run shape quiet path).2.access look

end Kernel.CallProof

#print axioms Kernel.CallProof.alone_joins_no_cell
