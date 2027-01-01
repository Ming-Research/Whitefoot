module

public import Whitefoot.OwnProofs.StackCalls
public import Whitefoot.OwnProofs.WriteSource

/-!
# What a row writes through its references is of no frozen value

A `writes` entry of a row selects no place of a frozen value: each frame that
waits below covers it by a write of its own, and the root frame writes nothing
(`writesNotFrozen`) [SHARE-1, EFF-5].
-/

@[expose] public section


namespace Kernel

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A root that is no constant and no frozen value is no frozen value. -/
theorem Root.unfrozen_of_mutable {r : Root} (h : r.immutableB = false) : r.isFrozen = false := by
  cases r <;> first | rfl | cases h

/-- A place under another has its root's permission. -/
theorem immutable_covers {p q : Place} (h : p.covers q = true) : q.root.immutableB = p.root.immutableB := by
  rw [(ov_covers_iff.mp h).1]

/-- Where the entry permits its row's writes, a `writes` entry of a row selects
no constant and no place of a frozen value. -/
theorem RowContext.entry_ordinary (d : RowContext C P Ty) {e : RowEntry} (mem : e ∈ d.b.row)
    (writes : e.cat = .writes) {z : Place}
    (selected : z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param)))) :
    z.root.immutableB = false := by
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have below := d.reached.stack d.running.2.1 d.running.2.2.1
  rw [stack] at below
  have all := d.history.agree.2 d.running.2.1 d.strand d.st d.running.2.2.1
  rw [d.running.2.2.2.1, stack] at all
  have place := WriteSource.entry_place mem writes selected
  have frozen := writesNotFrozen callers d.st.awaited d.f _ all.2 below d.fn d.j d.b d.point d.body z place
  have constant := writesNotConstant callers d.st.awaited d.f _ all.2 below d.fn d.j d.b d.point d.body z place
  cases root : z.root with
  | constant c => exact (constant c root).elim
  | frozen o => rw [root] at frozen; cases frozen
  | _ => rfl

theorem RowContext.entry_unfrozen (d : RowContext C P Ty) {e : RowEntry} (mem : e ∈ d.b.row)
    (writes : e.cat = .writes) {z : Place}
    (selected : z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param)))) :
    z.root.isFrozen = false :=
  Root.unfrozen_of_mutable (d.entry_ordinary mem writes selected)

/-- A reference whose slots stand in order selects in the root of its base. -/
theorem heldRowPlaces_root {path : RowPath} {v : Held} {z : Sel} {q : Place} (sel : v.sel? = some z)
    (wf : ∀ r, rangeHeldOk (r, v) = true) (mem : q ∈ heldRowPlaces path (some v)) : q.root = z.storage.root := by
  cases v with
  | owned => cases sel
  | ref x ks =>
    obtain rfl : z = .one x := (Option.some.inj sel).symm
    rw [heldRowPlaces_ref, List.mem_singleton] at mem
    rw [mem]
    rfl
  | range b es ks =>
    obtain rfl : z = .elems b es := (Option.some.inj sel).symm
    rw [heldRowPlaces_range] at mem
    split at mem
    · have ok := (Bool.and_eq_true_iff.mp (wf b.root)).1
      rw [beq_iff_eq.mp (List.all_eq_true.mp ok q mem)]
      rfl
    · cases mem

/-- Neither is a place the row's control writes later: a result goes to a
binding, and the row covers an update's target for a write. -/
theorem RowDone.pendingOrdinary (d : RowDone C P Ty) {q : Place} (hq : q ∈ d.ctl.pendingDest) :
    q.root.immutableB = false := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  rcases RowOwners.pending_shape acts.2 hq with ⟨_, y, _, _, eq⟩ | ⟨p, f, args, ws, last, _, hit⟩
  · rw [eq]
    rfl
  obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
  obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
  have all := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) (StructuralRow.split_last last)
  have under := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l hl
  have refs := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1
  rcases WriteSource.location_source d.toRowRun under (Bool.and_eq_true_iff.mp both).2 (fun name _ => refs name) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, _, root, _⟩
  · rw [immutable_covers cover]
    exact d.toRowContext.entry_ordinary mem writes hz
  · rw [root]
    rfl
  · rw [root]
    rfl

theorem RowDone.pendingUnfrozen (d : RowDone C P Ty) {q : Place} (hq : q ∈ d.ctl.pendingDest) :
    q.root.isFrozen = false :=
  Root.unfrozen_of_mutable (d.pendingOrdinary hq)

end Kernel
