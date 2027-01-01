module

public import Whitefoot.DescribeProof.EntrySteps
public import Whitefoot.OwnProofs.StepSharesBinds
public import Whitefoot.ConcurrencyProof.StepSquare

/-! # The frame a start leaves in its strand

The started strand has one frame, at the function's entry, with the start's
arguments bound in the store and valid there.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {first launch : Machine P} {s t : StrandId}

theorem started_child {st : Strand P} {g : Frame P} {rest : List (Frame P)} {store : Store}
    {events : List RowEvent} {entry next : P} {passed : List (String × Held)} {dest : Place}
    {rel : Option (Owned → List ObjId)}
    (step : stepBy c env launch s = some first)
    (row : RanRow c launch s st g rest store events (.start entry passed (some dest) next rel))
    (live : first.ended = none) (absent : launch.strand? t = none) (present : (first.strand? t).isSome = true) :
    ∃ f, Ready first t f ∧ f.point = entry ∧ f.act = (t, 0) ∧ Began c launch first t f ∧
      first.store = bindArgs store f.act passed ∧
      (launch.record = true → ∀ x v ts, (x, v) ∈ passed → v.targets = some ts →
        refValid first.trace (.binding f.act x) = true) ∧
      ∃ y, first.strand? t = some y ∧ y.frames = [f] := by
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
  obtain ⟨stamp, windows, raw⟩ := Machine.stamped raw
  obtain ⟨accs, eff, raw⟩ : ∃ (accs : List Access) (eff : List Effect),
      applyControl env (launch.afterStampedRow st.id store events stamp) { st with steps := st.steps + 1, frames := g :: rest, windows } g rest
        (.start entry passed (some dest) next rel) accs eff = .next m₂ e := ⟨_, _, raw⟩
  obtain ⟨stored, strands⟩ := start_grown raw
  rw [Machine.afterStampedRow_strands, Machine.afterStampedRow_counts] at strands
  rw [Machine.afterStampedRow_store, Machine.afterStampedRow_counts] at stored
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
    have now := start_valid raw ((Machine.afterStampedRow_record _ _ _ _ _).trans record) mem targets
    rwa [Machine.afterStampedRow_counts] at now
  let id := g.origin ++ [(launch.counts g.origin).started]
  let f : Frame P := { point := entry, act := (id, 0), origin := id }
  refine ⟨f, ?_, rfl, rfl, .start row stored valid, stored, valid, _, held, rfl⟩
  exact ⟨live, _, held, rfl, rfl, rfl, [], rfl⟩

end Kernel.DescribeProof.CalleeEnds
