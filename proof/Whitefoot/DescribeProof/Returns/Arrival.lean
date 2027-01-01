module

public import Whitefoot.DescribeProof.Returns.Parameters
public import Whitefoot.DescribeProof.Returns.Restore
public import Whitefoot.DescribeProof.Returns.Taken

/-!
# One arrival for every reading of a body call

Build the store once from the edits on the strand's roots. The argument
valuation can affect the list of symbolic writes. For each valuation, use
the cover of those same edits to compare the arrival to the machine.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof

variable {R : Reader} {src : SourceProgram} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {made atEnd : Machine SourcePt} {g h : Frame SourcePt} {store : Store}
  {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
  {dests : List Place} {rs : List Owned} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
  {a1 : ArrivalAt (R.setting src)} {args : SValuation → Prop}

/-- The resolved writes cover the physical edits, including those of
nested calls. -/
def ListedAt {σ : StateSetting} (D : Place → Prop) (st : State σ) (info : CallInfo σ) (a1 : ArrivalAt σ) (v : SValuation)
    : Prop :=
  let ws := callPlaces σ st info v a1.store
  ∀ d, D d → ∃ w ∈ ws, w.2.covers d = true

/-- The single arrival constructed from the machine's edits. All
valuations see this store, even if their lists of writes differ. -/
structure Restored (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) (s : StrandId)
    (made : Machine SourcePt) (earlier : List (Machine SourcePt)) (g : Frame SourcePt) (store : Store)
    (events : List RowEvent) (c : Control SourcePt) (act : ActId) (D : Place → Prop)
    (st : State (R.setting src)) (info : CallInfo (R.setting src)) (passed : List (String × Held))
    (args : SValuation → Prop) (a1 a2 : ArrivalAt (R.setting src)) (atEnd : Machine SourcePt) : Prop where
  same : a1.sameBut a2
  history : a2.history = R.history src atEnd.trace
  saved : a2.saved = a1.saved
  kept : ∀ y, atEnd.strand? s = some y → StrandLocal.SameOn (KeptRoot s y.holding act) atEnd.store
    (a2.store.emptied (c.vacated store))
  replayed : KeptOutside (fun _ => True) D a1.store a2.store
  taken : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
    TakenAfter R src prior s made earlier g store events c
      (callPlaces (R.setting src) st info v a1.store) a1 a2 (parameters (g.origin, (made.counts g.origin).acts) info passed) atEnd

/-- Replay the execution once. Each covered valuation can then use its
own list of writes to account for this same store. -/
theorem replay_arrival {σ : StateSetting} {D : Place → Prop} {Z : Root → Prop}
    {finish : Store} {st : State σ} {info : CallInfo σ} {a1 : ArrivalAt σ}
    {args : SValuation → Prop} {ps : List Place} (history : σ.History)
    (away : ∀ d, D d → ∀ x ∈ ps, x.overlaps d = false)
    (inside : ∀ d, D d → Z d.root)
    (mutableRoot : ∀ d, D d → ∀ x, d.root ≠ .constant x)
    (edits : KeptOutside Z D
      (a1.store.emptied ps) finish)
    (separate : ∀ v, args v → CoversUnder σ st a1 v →
      ∀ x ∈ callPlaces σ st info v a1.store, ∀ y ∈ callPlaces σ st info v a1.store,
        y.2.covers x.2 = true → y.1 = x.1)
    (parents : ∀ v, args v → CoversUnder σ st a1 v →
      ∀ w ∈ callPlaces σ st info v a1.store, Z w.2.root ∧
        (∀ d ∈ ps, d.overlaps w.2 = false) ∧
        ∀ i < w.2.path.length,
        ParentAt a1.store ⟨w.2.root, w.2.path.take i⟩)
    (listed : ∀ v, args v → CoversUnder σ st a1 v →
      ListedAt D st info a1 v) :
    ∃ a2 : ArrivalAt σ, a1.sameBut a2 ∧ a2.history = history ∧ a2.saved = a1.saved ∧
      StrandLocal.SameOn Z finish (a2.store.emptied ps) ∧
      KeptOutside (fun _ => True) D a1.store a2.store ∧
      ∀ v, args v → CoversUnder σ st a1 v →
        ReplayedWrites (callPlaces σ st info v a1.store) a1 a2 finish := by
  obtain ⟨b, replayed, kept⟩ := restore (a := a1.store) away edits
  let a2 := { a1 with store := b, history := history }
  have same : a1.sameBut a2 := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro x ty k _
    exact (replayed.apart (q := ⟨.constant x, []⟩) trivial
      fun d hd => ov_overlaps_of_root (mutableRoot d hd x)).symm
  refine ⟨a2, same, rfl, rfl, kept, replayed, ?_⟩
  intro v hv covers
  have changes := edits.widen (B := Listed (callPlaces σ st info v a1.store)) (by
    intro d hd _
    obtain ⟨⟨r, q⟩, hq, over⟩ := listed v hv covers d hd
    exact ⟨q, ⟨r, hq⟩, over⟩)
  refine replayed_writes same
    (restore_cover away replayed kept inside ?_ changes) (separate v hv covers)
    (fun w hw => (parents v hv covers w hw).2.2) kept
    (fun w hw => ⟨(parents v hv covers w hw).1, (parents v hv covers w hw).2.1⟩)
  rintro d ⟨x, hx⟩
  exact (parents v hv covers (x, d) hx).2.1

/-- A replacement inherits the destinations. Nothing is vacated at the
transfer. The dropped activation's logical locals outside Z keep their
argument-store contents even when their physical bindings are gone. -/
theorem tail_replay {σ : StateSetting} {D : Place → Prop} {Z : Root → Prop}
    {finish : Store} {st : State σ} {info : CallInfo σ} {a1 : ArrivalAt σ}
    {args : SValuation → Prop} (history : σ.History)
    (inside : ∀ d, D d → Z d.root)
    (mutableRoot : ∀ d, D d → ∀ x, d.root ≠ .constant x)
    (edits : KeptOutside Z D
      a1.store finish)
    (separate : ∀ v, args v → CoversUnder σ st a1 v →
      ∀ x ∈ callPlaces σ st info v a1.store, ∀ y ∈ callPlaces σ st info v a1.store,
        y.2.covers x.2 = true → y.1 = x.1)
    (parents : ∀ v, args v → CoversUnder σ st a1 v →
      ∀ w ∈ callPlaces σ st info v a1.store, Z w.2.root ∧
        ∀ i < w.2.path.length,
        ParentAt a1.store ⟨w.2.root, w.2.path.take i⟩)
    (listed : ∀ v, args v → CoversUnder σ st a1 v →
      ListedAt D st info a1 v) :
    ∃ a2 : ArrivalAt σ, a1.sameBut a2 ∧ a2.history = history ∧ a2.saved = a1.saved ∧
      StrandLocal.SameOn Z finish a2.store ∧
      (∀ q : Place, Z q.root → a2.store.get? q = finish.get? q) ∧
      (∀ q : Place, ¬ Z q.root → a2.store.get? q = a1.store.get? q) ∧
      KeptOutside (fun _ => True) D a1.store a2.store ∧
      ∀ v, args v → CoversUnder σ st a1 v →
        ReplayedWrites (callPlaces σ st info v a1.store) a1 a2 finish := by
  obtain ⟨a2, same, hist, marked, kept, replayed, each⟩ :=
    replay_arrival (a1 := a1) (st := st) (info := info) (args := args) (ps := [])
      history (by simp) inside mutableRoot edits separate
      (fun v hv cv w hw => ⟨(parents v hv cv w hw).1, by simp, (parents v hv cv w hw).2⟩) listed
  refine ⟨a2, same, hist, marked, kept, ?_, ?_, replayed, each⟩
  · intro q hz
    exact kept.get? q.path hz
  · intro q hz
    exact replayed.apart (q := q) trivial fun d hd =>
      ov_overlaps_of_root fun eq => hz (eq ▸ inside d hd)

/-- One valuation suffices to show that no edit can touch a vacated
destination. Restore once, then compare with the writes listed by each
valuation separately. Parameters name the initial activation. The physical
history and the roots removed at delivery belong to the last row. -/
theorem arrival {m : Machine SourcePt} {under : Strand SourcePt} {D : Place → Prop}
    (ends : CalleeEnds R src prior s g.act earlier h rs atEnd)
    (strand : atEnd.strand? s = some under)
    (inside : ∀ d, D d → KeptRoot s under.holding h.act d.root)
    (mutableRoot : ∀ d, D d → ∀ x, d.root ≠ .constant x)
    (value : ∃ v, args v ∧ CoversUnder (R.setting src) st a1 v)
    (edits : KeptOutside (KeptRoot s under.holding h.act) D
      (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store)
    (separate : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
      ∀ x ∈ callPlaces (R.setting src) st info v a1.store, ∀ y ∈ callPlaces (R.setting src) st info v a1.store,
        y.2.covers x.2 = true → y.1 = x.1)
    (parents : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
      ∀ w ∈ callPlaces (R.setting src) st info v a1.store, KeptRoot s under.holding h.act w.2.root ∧
        (∀ d ∈ (Control.call entry passed dests resume).vacated store, d.overlaps w.2 = false) ∧
        ∀ i < w.2.path.length,
        ParentAt a1.store ⟨w.2.root, w.2.path.take i⟩)
    (listed : ∀ v, args v → CoversUnder (R.setting src) st a1 v →
      ListedAt D st info a1 v) :
    (∀ d, D d → ∀ x ∈ (Control.call entry passed dests resume).vacated store, x.overlaps d = false) ∧
    ∃ a2, Restored R src (m :: prior) s made earlier g store events (.call entry passed dests resume)
      h.act D st info passed args a1 a2 atEnd := by
  have away : ∀ d, D d → ∀ x ∈ (Control.call entry passed dests resume).vacated store, x.overlaps d = false := by
    obtain ⟨v, hv, cov⟩ := value
    intro d hd x hx
    obtain ⟨w, hw, over⟩ := listed v hv cov d hd
    exact ov_apart_of_covers ((parents v hv cov w hw).2.1 x hx) (ov_covers_refl x) over
  obtain ⟨a2, same, hist, marked, kept, replayed, each⟩ :=
    replay_arrival (a1 := a1) (st := st) (info := info) (args := args)
      (R.history src atEnd.trace) away inside mutableRoot edits separate parents listed
  refine ⟨away, a2, same, hist, marked, ?_, replayed, ?_⟩
  · intro y look
    obtain rfl := Option.some.inj (look.symm.trans strand)
    exact kept
  · intro v hv covers
    exact ⟨each v hv covers, .body entry passed dests resume h rs ends
      (at_entry (info := info) (passed := passed) (g.origin, (made.counts g.origin).acts)).1⟩

end Kernel.DescribeProof.Returns
