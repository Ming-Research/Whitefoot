import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowBoundary

/-! # Carrying the executed reference choices through ordinary joins -/

namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

/-- An ordinary join keeps the actual incoming candidate without shortening. -/
private def FromJoin (incoming : List (Holder Ty)) (x : Holder Ty) : Prop :=
  ∃ y ∈ incoming, y.name = x.name ∧ y.invalid = none ∧ y.targets ⊆ x.targets

private theorem fromJoinPair {left right : List (Holder Ty)} {x : Holder Ty}
    (h : FromJoin (joinHolders left right) x) : FromJoin left x ∧ FromJoin right x := by
  obtain ⟨g, gm, name, valid, keeps⟩ := h
  rcases List.mem_append.mp gm with gm | gm
  · obtain ⟨a, am, eq⟩ := List.mem_map.mp gm
    cases found : right.find? (·.name == a.name) with
    | none =>
      simp only [found] at eq
      subst g
      exact (Joins.unbound_invalid a valid).elim
    | some b =>
      simp only [found] at eq
      subst g
      have bn : b.name = a.name := by simpa using List.find?_some found
      have both : a.invalid = none ∧ b.invalid = none := by
        cases av : a.invalid <;> simp [mergeHolder, av] at valid ⊢
        exact valid
      exact ⟨⟨a, am, name, both.1, fun _ mem =>
        keeps (List.mem_eraseDups.mpr (List.mem_append.mpr (.inl mem)))⟩,
        ⟨b, List.mem_of_find?_eq_some found, bn.trans name, both.2, fun _ mem =>
          keeps (List.mem_eraseDups.mpr (List.mem_append.mpr (.inr mem)))⟩⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp gm
    exact (Joins.unbound_invalid a valid).elim

theorem from_join {edges : List (List (Holder Ty))} {picked : List (Holder Ty)} {x : Holder Ty}
    (predecessor : picked ∈ edges) (mem : x ∈ joinEdges edges) (valid : x.invalid = none) :
    ∃ y ∈ picked, y.name = x.name ∧ y.invalid = none ∧ y.targets ⊆ x.targets := by
  cases edges with
  | nil => simp at predecessor
  | cons first rest =>
    have h : FromJoin (rest.foldl joinHolders first) x := ⟨x, mem, rfl, valid, fun _ m => m⟩
    have all := Joins.fold_back (FromJoin · x) (FromJoin · x) (fun _ _ => fromJoinPair) h
    exact (List.mem_cons.mp predecessor).elim (fun eq => eq.symm ▸ all.1) (all.2 picked)

/-- An alias formed after a join can use the same typed choice as its
source on the executed edge. Its history names that predecessor. -/
theorem choices_at_join {tc : TypeCells Ty} {val : Valuation} {store : Store} {rt : Root → Option Ty}
    {act : ActId} {G : TargetMap} {incoming joined : AState Ty}
    {edges : List (List (Holder Ty))} {tracks : Holder Ty → Loc Ty → Prop}
    (predecessor : incoming.holders ∈ edges) (holders : joined.holders = joinEdges edges)
    (choices : RowBinding.Choices tracks tc val store rt act G incoming) :
    RowBinding.Choices
      (fun x l => ∃ y ∈ incoming.holders, y.name = x.name ∧ y.invalid = none ∧ tracks y l)
      tc val store rt act G joined := by
  intro x mem valid
  rw [holders] at mem
  obtain ⟨y, ym, name, live, keep⟩ := from_join predecessor mem valid
  obtain ⟨l, lm, history, sel, keys, held, typed⟩ := choices y ym live
  exact ⟨l, keep lm, ⟨y, ym, name, live, history⟩, sel, keys, by simpa only [name] using held, typed⟩

/-- Carry this selection from its binding (or the row's entry) to a later
event boundary. The later accesses preserve its exact candidate and held
value, so a formation's history can stay attached to that candidate. -/
theorem selection_at_boundary {C P : Type} [Code C P] (d : RowContext C P Ty)
    {row : Row P} {store : Store} {past : List RowEvent}
    (start : RowPrefix d.st.reach d.start d.m.store row store past)
    {pre : List (Ev Ty)} {now : Store} {prior tail : List RowEvent}
    (cut : d.boundary pre now prior) {h : Holder Ty}
    (mem : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none)
    (records : prior = past ++ tail) (free : ¬ BindsRoot (.binding d.f.act h.name) tail)
    {w : RowSelection Ty} (chosen : RowSelected d.toRowRun h store past w) :
    RowSelected d.toRowRun h now prior w := by
  have low : (RowEvent.accesses past).length ≤ (RowEvent.accesses prior).length := by
    rw [records, RowEvent.accesses_append, List.length_append]
    exact Nat.le_add_right _ _
  have high : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨rest, whole⟩ := cut.1
    have more := RowShares.accesses_le d.toRowRun pre rest
    have count := (d.toRowRun.position_of_boundary _ _ _ cut).2.1
    rw [whole, (d.capturePositions d.node.evs).2.1, ← d.toRowRun.access_count, count] at more
    exact more
  obtain ⟨_, _, _, path, _⟩ := id cut
  refine RowBoundary.segment d.toRowRun (Q := fun s es => RowSelected d.toRowRun h s es w)
    start chosen path ?_ low high
  intro x lo hi selected
  obtain ⟨before, atBefore⟩ := RowPrefix.prefix_of_le d.f.point start x.path lo
  obtain ⟨after, atAfter⟩ := RowPrefix.prefix_of_le d.f.point (RowPrefix.step x.path x.advance) path
    (by rw [RowShares.added_count x]; omega)
  have split : tail = before ++ (x.added ++ after) := by
    have appended : past ++ tail = past ++ (before ++ (x.added ++ after)) := by
      rw [← records, atAfter, atBefore]
      simp only [List.append_assoc]
    exact List.append_cancel_left appended
  have freeAt : ¬ BindsRoot (.binding d.f.act h.name) x.added := by
    rintro ⟨ts, base, record⟩
    exact free ⟨ts, base, by rw [split]; simp [record]⟩
  have survives : x.SurvivesTo h := by
    refine ⟨pre, now, prior, cut, mem, valid, after, atAfter, ?_⟩
    rintro ⟨ts, base, record⟩
    exact free ⟨ts, base, by rw [split]; simp [record]⟩
  have keep := (RowInvalidation.rowInvalidationSound C P Ty d x h w x.matched survives freeAt selected).keeps
    (RowKeySets.rowSelectorsApart C P Ty d x h w x.matched survives freeAt selected)
  exact rowSelectionKept C P Ty d x h w x.matched survives freeAt selected keep

end Kernel.CaptureArrival
