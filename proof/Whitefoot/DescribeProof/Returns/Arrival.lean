import Whitefoot.DescribeProof.Returns.Parameters
import Whitefoot.DescribeProof.Returns.Restore
import Whitefoot.DescribeProof.Returns.Taken

/-!
# One arrival for every reading of a body call

Build the store once from the edits on the strand's roots. The argument
valuation can affect the list of symbolic writes. For each valuation, use
the cover of those same edits to compare the arrival to the machine.
-/

namespace Kernel.DescribeProof.Returns

open CallProof

variable {R : Reader} {src : SourceProgram} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {made atEnd : Machine SourcePt} {g h : Frame SourcePt} {store : Store}
  {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
  {dests : List Place} {rs : List Owned} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
  {a1 : ArrivalAt (R.setting src)} {args : SValuation → Prop}

/-- At a body call, the parameter entries and history both refer
to the activation that executed the last row. The arrival exists even if
no valuation covers the argument evaluation. -/
theorem arrival {under : Strand SourcePt} {D : Place → Prop}
    (ends : CalleeEnds R src prior s g.act earlier h rs atEnd)
    (strand : atEnd.strand? s = some under)
    (inside : ∀ d, D d → KeptRoot s under.holding h.act d.root)
    (mutableRoot : ∀ d, D d → ∀ x, d.root ≠ .constant x)
    (away : ∀ d, D d → ∀ x ∈ (Control.call entry passed dests resume).vacated store, x.overlaps d = false)
    (edits : KeptOutside (KeptRoot s under.holding h.act) D
      (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store)
    (listed : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
      let ws := callPlaces (R.setting src) st info v a1.store
      KeptOutside (KeptRoot s under.holding h.act) (Listed ws)
        (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store ∧
      (∀ w ∈ ws, ∀ z ∈ ws, z.2.covers w.2 = true → z.1 = w.1) ∧
      (∀ w ∈ ws, ∀ i < w.2.path.length,
        ∃ hp tag ps, a1.store.get? ⟨w.2.root, w.2.path.take i⟩ = some (.owned (.agg hp tag ps))) ∧
      ∀ w ∈ ws, KeptRoot s under.holding h.act w.2.root ∧
        ∀ d ∈ (Control.call entry passed dests resume).vacated store, d.overlaps w.2 = false) :
    ∃ a2 : ArrivalAt (R.setting src), a1.sameBut a2 ∧ a2.history = R.history src atEnd.trace ∧
      (∀ y, atEnd.strand? s = some y → StrandLocal.SameOn (KeptRoot s y.holding h.act) atEnd.store
        (a2.store.emptied ((Control.call entry passed dests resume).vacated store))) ∧
      KeptOutside (fun _ => True) D a1.store a2.store ∧
      ∀ v, args v → CoversUnder (R.setting src) st a1 v →
        TakenAfter R src prior s made earlier g store events (.call entry passed dests resume)
          (callPlaces (R.setting src) st info v a1.store) a1 a2 (parameters h.act info passed) atEnd := by
  obtain ⟨b, replayed, kept⟩ := restore (a := a1.store) away edits
  let a2 := { a1 with store := b, history := R.history src atEnd.trace }
  have same : a1.sameBut a2 := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro x ty k _
    exact (replayed.apart (q := ⟨.constant x, []⟩) trivial
      fun d hd => ov_overlaps_of_root (mutableRoot d hd x)).symm
  refine ⟨a2, same, rfl, ?_, replayed, ?_⟩
  · intro y look
    obtain rfl := Option.some.inj (look.symm.trans strand)
    exact kept
  · intro v hv covers
    obtain ⟨changes, separate, shapes, targets⟩ := listed v hv covers
    refine takenAfter same (.body entry passed dests resume h rs ends
      (at_entry (info := info) (passed := passed) h.act).1)
      (restore_cover away replayed kept inside ?_ changes) separate shapes kept targets
    rintro d ⟨x, hx⟩
    exact (targets (x, d) hx).2

end Kernel.DescribeProof.Returns
