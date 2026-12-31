module

public import Whitefoot.DescribeProof.CalleeEnds.Lineage
public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.OwnProofs.StepSharesBinds
public import Whitefoot.ConcurrencyProof.StepSquare

/-! # The bound launch observed at the end of a child

Extend the start calculation of PR1581 with the child's actual execution
interval. The binding and its validity belong to the launch frame.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {first launch : Machine P} {s t : StrandId}

theorem started_child_line {n : Machine P} {later earlier : List (Machine P)}
    {under : Strand P} {h : Frame P}
    {st : Strand P} {g : Frame P} {rest : List (Frame P)} {store : Store}
    {events : List RowEvent} {entry next : P} {passed : List (String × Held)} {dest : Place}
    {rel : Option (Owned → List ObjId)}
    (ex : Execution c env (n :: later)) (born : (first :: launch :: earlier) <:+ (n :: later))
    (foundEnd : n.strand? t = some under) (alone : under.frames = [h])
    (step : stepBy c env launch s = some first)
    (row : RanRow c launch s st g rest store events (.start entry passed (some dest) next rel))
    (live : first.ended = none) (absent : launch.strand? t = none) (present : (first.strand? t).isSome = true) :
    ChildLine c env t (first :: launch :: earlier) (t, 0) (n :: later) h.act ∧
    t ≠ [] ∧ ∃ f, Ready first t f ∧ f.point = entry ∧ f.act = (t, 0) ∧ Began c launch first t f ∧
      first.store = bindArgs store f.act passed ∧
      (launch.record = true → ∀ x v ts, (x, v) ∈ passed → v.targets = some ts →
        refValid first.trace (.binding f.act x) = true) := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  have eq := ReplaySteps.commitOf step raw
  subst first
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (row.found.symm.trans look)
  obtain ⟨_, y, found, _, owes, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  rw [stepStrand_row hend look active room owes mode] at raw
  unfold rowStep at raw
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [same] at raw
  simp only [row.frames, row.ran] at raw
  obtain ⟨accs, eff, raw⟩ : ∃ (accs : List Access) (eff : List Effect),
      applyControl env (launch.afterRow st.id store events) { st with steps := st.steps + 1, frames := g :: rest } g rest
        (.start entry passed (some dest) next rel) accs eff = .next m₂ e := ⟨_, _, raw⟩
  obtain ⟨stored, strands⟩ := start_grown raw
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at strands
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  obtain ⟨child, held⟩ := Option.isSome_iff_exists.1 present
  rw [ExitOthers.commit_strand?] at held
  have parent := ExitOthers.strand_id look
  rcases StepShares.started_after (m := launch) (m' := m₂) strands (s := s) parent held with
    ⟨rfl, _⟩ | ⟨_, old⟩ | ⟨rfl, rfl⟩
  · rw [absent] at look
    cases look
  · rw [absent] at old
    cases old
  have valid : launch.record = true → ∀ x v ts, (x, v) ∈ passed → v.targets = some ts →
      refValid m₂.trace (.binding (g.origin ++ [(launch.counts g.origin).started], 0) x) = true := by
    intro record x v ts mem targets
    have now := start_valid raw (afterRow_record record _ _ _) mem targets
    rwa [Machine.afterRow_counts] at now
  let id := g.origin ++ [(launch.counts g.origin).started]
  let f : Frame P := { point := entry, act := (id, 0), origin := id }
  have startFrame := child_line (f := f) ex born held rfl foundEnd alone
  refine ⟨startFrame, ?_, f, ?_, rfl, rfl, .start row stored valid, stored, valid⟩
  · change g.origin ++ [_] ≠ []
    simp
  · exact ⟨live, _, held, rfl, rfl, rfl, [], rfl⟩

end Kernel.DescribeProof.CalleeEnds
