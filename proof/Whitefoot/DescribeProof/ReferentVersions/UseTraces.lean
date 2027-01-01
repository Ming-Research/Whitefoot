module

public import Whitefoot.DescribeProof.ReferentVersions.UseEvents
public import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
public import Whitefoot.DescribeProof.Forms.Unreferred

/-! # The trace before a direct parameter use (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof OtherSteps

/-- Compare only actual consumptions to the last binding before the
operation. An update consumes its target as a write for validity. -/
def MovesSpare (trace : History) (r : Root) (own : List RowEvent) : Prop :=
  ∀ i ts b, lastBind trace r = some (i, ts, b) →
  ∀ a v, RowEvent.access a v ∈ own → a.kind = .consume →
    let ev : InvEv Place Root := if a.updateTarget then .write a.place else .consume a.place
    ts.any (invalidates machineRel ev) = false ∧ b.endedBy ev = false

/-- Disjoint store roots suffice for both kinds of consumption, including
the support of a reference whose target list is empty. -/
theorem moves_apart {trace : History} {r : Root} {own : List RowEvent}
    (apart : ∀ i ts b, lastBind trace r = some (i, ts, b) →
      ∀ a v, RowEvent.access a v ∈ own → a.kind = .consume →
        ∀ q : Place, q ∈ ts ∨ q ∈ b.places → a.place.root ≠ q.root) :
    MovesSpare trace r own := by
  intro i ts b last a v mem kind
  have off := apart i ts b last a v mem kind
  cases mark : a.updateTarget <;> simp only [Bool.false_eq_true, ↓reduceIte, RefSupport.endedBy]
  · exact ⟨List.any_eq_false.mpr fun q h =>
      Bool.eq_false_iff.mp (FormsProof.consume_apart (off q (.inl h))).1,
      List.any_eq_false.mpr fun q h =>
      Bool.eq_false_iff.mp (FormsProof.consume_apart (off q (.inr h))).2⟩
  · exact ⟨List.any_eq_false.mpr fun q h =>
      Bool.eq_false_iff.mp (FormsProof.write_apart (off q (.inl h))).1,
      List.any_eq_false.mpr fun q h =>
      Bool.eq_false_iff.mp (FormsProof.write_apart (off q (.inr h))).2⟩

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
  {s : StrandId} {f : Frame SourcePt} {r : Root}

/-- An in-place call preserves exactly the references spared by its
moves. Its operation neither rebinds the holder nor ends any scope. -/
theorem valid_in_place {callee : String} {targs : List String} {store : Store}
    {own : List RowEvent} {result : Owned}
    (row : CalledInPlace R src m s f callee targs store own result) :
    refValid (m.emit s (own.map RowEvent.toEvKind)).trace r = true ↔
      refValid m.trace r = true ∧ (m.record = true → MovesSpare m.trace r own) := by
  have takes := HeldReferences.in_place_takes row
  have immediate : ∀ a v, RowEvent.access a v ∈ own → a.deferred = [] := by
    intro a v mem
    obtain ⟨strand, _, _, _, _, _, _, _, _, _, _, _, _, walk⟩ := row
    have ends : execRow strand.reach (.finish (.call f.point [] [] f.point) : Row SourcePt) store ([] ++ own) =
        .ok store own (.call f.point [] [] f.point) := by
      simp only [execRow, List.nil_append]
    exact List.isEmpty_iff.mp (execRow_plain _
      ((walk (fun _ => .finish (.call f.point [] [] f.point)) []).trans ends)
      (fun _ no => by cases no) _ mem)
  unfold Machine.emit
  split
  · next record =>
    let event := fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)
    let added := (own.map RowEvent.toEvKind).map event
    change refValid (m.trace ++ added.toArray) r = true ↔ _
    have access : ∀ e ∈ added, ∃ a v, RowEvent.access a v ∈ own ∧ a.kind ≠ .write ∧
        e = event (.access a) := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      cases x with
      | access a v => exact ⟨a, v, hx, takes _ hx, rfl⟩
      | refBind => exact False.elim (takes _ hx)
    have quiet : ∀ e ∈ added, Unbinding e := by
      intro e he
      obtain ⟨_, _, _, _, rfl⟩ := access e he
      exact fun _ _ _ h => nomatch h
    constructor
    · intro valid
      obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
      rw [last_quiet added m.trace quiet] at last
      obtain ⟨old, all⟩ := (valid_quiet added m.trace last quiet).mp valid
      refine ⟨old, fun _ j us b found a v mem kind => ?_⟩
      cases Option.some.inj (last.symm.trans found)
      have member : event (.access a) ∈ added :=
        List.mem_map.mpr ⟨.access a, List.mem_map.mpr ⟨_, mem, rfl⟩, rfl⟩
      have keep := (all _ member).1 (if a.updateTarget then .write a.place else .consume a.place)
        (by simp [event, invEvOf, kind, immediate a v mem])
      exact ⟨keep.1, keep.2.1⟩
    · rintro ⟨old, safe⟩
      obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid old
      refine (valid_quiet added m.trace last quiet).mpr ⟨old, ?_⟩
      intro e he
      obtain ⟨a, v, mem, noWrite, rfl⟩ := access e he
      refine ⟨?_, rfl⟩
      intro ev hit
      cases kind : a.kind with
      | read => simp [event, invEvOf, kind] at hit
      | write => exact absurd kind noWrite
      | consume =>
        have keep := safe record i ts base last a v mem kind
        simp [event, invEvOf, kind, immediate a v mem] at hit
        subst ev
        refine ⟨keep.1, keep.2, ?_⟩
        cases flag : a.updateTarget <;> rfl
  · next off => simp [off]

/-- Both origins share the machine test. Only the continuation needs
the comparison with its own argument moves. -/
theorem valid_at_origin {st : State (R.setting src)}
    (live : refValid m.trace r = true)
    (moves : ∀ q before after info initial targs store own result,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after →
      R.stateAt src (SPt.of f.point) = some initial → info.refs = [] →
      st = callContinuation (R.setting src) (initial.applyAll before) info →
      CalledInPlace R src m s f info.callee targs store own result →
      m.record = true → MovesSpare m.trace r own) :
    ∀ t, OriginTrace R src m s f st t → refValid t r = true := by
  rintro t (⟨_, rfl⟩ | ⟨q, before, after, info, initial, targs, store, own, result,
    into, state, empty, same, row, rfl⟩)
  · exact live
  · exact (valid_in_place row).mpr ⟨live, moves q before after info initial targs store own result
      into state empty same row⟩

end Kernel.ReferentVersions
