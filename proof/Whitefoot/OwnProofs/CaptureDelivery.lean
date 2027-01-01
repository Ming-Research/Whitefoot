module

public import Whitefoot.OwnProofs.CaptureHistory

/-! # Selections carried between an entering row and its continuation -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
  {chosen : Holder Ty → Option (RowSelection Ty)}
  {s t : Store} {rt rt' : Root → Option Ty}

/-- Save one choice function, including its original row and all operands.
The present store is a separate argument so that edits cannot choose again. -/
structure Delivery (d : RowDone C P Ty) (entry : Holder Ty → Loc Ty → Prop)
    (G : TargetMap) (chosen : Holder Ty → Option (RowSelection Ty))
    (s : Store) (rt : Root → Option Ty) : Prop where
  good : Joins.Holders (fun _ => True) d.output.holders
  pick : ∀ h ∈ d.output.holders, h.invalid = none →
    ∃ w, chosen h = some w ∧ Tracked d G d.store d.events (history d entry d.node.evs.reverse) h w ∧
      w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s rt d.b h

theorem delivery_of_row (d : RowDone C P Ty) (shape : CaptureFresh.sourceShape d.b = true)
    (choices : RowBinding.Choices entry d.R.tc (d.R.val d.m d.f) d.m.store
      (d.R.rootTy d.st.frames d.m.store) d.f.act G d.input) :
    ∃ chosen, Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store) := by
  obtain ⟨chosen, pick⟩ := choose_output d shape choices
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have node := (List.getElem?_eq_some_iff.mp d.atNode).1
  have out := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at out
  refine ⟨chosen, (pass.outGood node out).holders, ?_⟩
  intro h mem valid
  obtain ⟨w, eq, tr⟩ := pick h mem valid
  exact ⟨w, eq, tr, tr.witness⟩

theorem Delivery.kept (saved : Delivery d entry G chosen s rt)
    (closed : RowEdit.ClosedTypes rt) (wf : rangesWellFormed s = true) (refs : SharesKept.RefsKept s t d.f.act)
    (same : ∀ h ∈ d.output.holders, h.invalid = none → ∀ r, r.isFrozen = false →
      ExitHistory.RootPoints s d.f.act h.name r → t.root? r = s.root? r)
    (types : ∀ h ∈ d.output.holders, h.invalid = none → ∀ r,
      ExitHistory.RootPoints s d.f.act h.name r → (∃ T, rt r = some T) → rt' r = rt r) :
    Delivery d entry G chosen t rt' := by
  refine ⟨saved.good, ?_⟩
  intro h mem valid
  obtain ⟨w, eq, tr, wit⟩ := saved.pick h mem valid
  exact ⟨w, eq, tr, Paths.keep_selection (a := d.output) saved.good closed wf refs same types mem valid wit⟩

theorem Delivery.put {q : Place} {x : Option Held} {T : Ty}
    (saved : Delivery d entry G chosen s rt)
    (closed : RowEdit.ClosedTypes rt) (law : LawfulCells d.R.tc) (wf : rangesWellFormed s = true)
    (write : s.put q x = some t) (fixed : ∀ c, q.root ≠ .constant c) (ordinary : q.root.isFrozen = false)
    (typed : typedAt d.R.tc s rt T q = true)
    (clear : ∀ h ∈ d.output.holders, h.invalid = none → ∀ v,
      s.root? (.binding d.f.act h.name) = some v → v.selectsInside q = false)
    (free : ∀ n v ts, s.root? (.binding d.f.act n) = some v → v.targets = some ts →
      q.root ≠ .binding d.f.act n) :
    Delivery d entry G chosen t rt := by
  refine ⟨saved.good, ?_⟩
  intro h mem valid
  obtain ⟨w, eq, tr, wit⟩ := saved.pick h mem valid
  have facts := saved.good.paths h mem w.loc wit.1.2.2.1
  exact ⟨w, eq, tr, SharesKept.witness_put closed law wit facts.known facts.suffix wf write fixed ordinary typed
    (clear h mem valid _ wit.1.1) free⟩

/-- Conversion at the actual continuation leaves the history indexed by
the row that entered the wait, even when another turn delivered the result. -/
theorem Delivery.land [PointReading P] {m n : Machine P} {st : Strand P}
    {f : Frame P} {rs : List (Nat × Nat)}
    (saved : Delivery d entry G chosen n.store (d.R.rootTy st.frames n.store))
    (free : d.R.toRealized.MemberFree)
    (after : Reaches d.R.code d.R.env (Machine.start d.R.code) n)
    (found : n.strand? d.strand = some st) (member : f ∈ st.frames) (act : f.act = d.f.act)
    (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node f.point)
    (wf : rangesWellFormed n.store = true)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf f.point = some (d.fn, k) → ∀ i z, (i, z) ∈ rs →
      CaptureFresh.freshAt d.b k i = true)
    (same : ∀ i z w, (i, z) ∈ rs → (i, w) ∈ rs → z = w) :
    ∃ k next, d.R.nodeOf f.point = some (d.fn, k) ∧
      Account d.R.toRealized n d.f.act (Arrived d k G entry next) rs next ∧
      Advances d.R.toRealized m n d.f.act (d.R.val d.m d.f) next ∧
      CaptureFresh.Renews d.b k rs (d.R.val d.m d.f) next := by
  obtain ⟨k, a, point, edge, state, _⟩ := HostSites.onward d goes
  obtain ⟨next, frame, _, _, operands, renews, out⟩ :=
    delivered_row_values d (G := G) (entry := entry) edge state shape (fresh k point) same
      wf chosen saved.pick
  rw [← act] at out
  have both := Paths.account (R := d.R) (m := m) (f := f) out free after found member point
    d.body state operands frame.update
  rw [act] at both
  exact ⟨k, next, point, both.1, both.2, renews⟩

end Kernel.CaptureArrival
