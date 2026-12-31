module

public import Whitefoot.DescribeProof.Forms.BeginReads
public import Whitefoot.OwnProofs.RowReads
public import Whitefoot.OwnProofs.RowShares

/-!
# The bindings written after the handle reads (part L8, #2123)

The stack assigns no storage type to an atomic binding. In particular,
neither a read of a handle itself nor a descriptor word used to find
it can be at that root.
-/

@[expose] public section


namespace Kernel.FormsProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem read_root {d : RowRun C P Ty} {x : RowAccess d} {sa : SAccess Ty}
    {pre : List (Ev Ty)} {e : Ev Ty} (at' : x.atEvent pre e sa) (read : x.access.kind = .read)
    {p : RPlace Ty} (placed : sa.place = some p) (nf : x.access.place.root.isFrozen = false) :
    ∃ t, d.R.rootTy d.st.frames x.before x.access.place.root = some t := by
  obtain ⟨_, _, mem, fresh, edit⟩ := (x.positions.2 _ _ _ at').2.2.2 p placed
  rw [← show d.typesAfter x.before x.prior p x.access.place.root =
    d.R.rootTy d.st.frames x.before x.access.place.root from
    RowEdit.writtenTy_of nf]
  unfold RowEdit.editTyped at edit
  simp only [read, beq_self_eq_true, ↓reduceIte] at edit
  split at edit
  · rename_i i last
    obtain ⟨q, ws, _, below, address, _⟩ := RowShape.fresh_measure last fresh mem
    rw [below]
    exact (show RowEdit.Placed d.context.tc x.before (d.typesAfter x.before x.prior p) q from
      .inl ⟨_, address⟩).rooted
  · obtain ⟨_, _, selected⟩ := any_witness edit
    exact (RowEdit.placed_of_selection selected).rooted

/-- If the row read one of the statement's binders, the read would have to
be an auxiliary access of a resolution, with no written place of its own. -/
theorem begin_binding_read (d : RowRun C P Ty) {n y : String} {p : RPlace Ty} {guard : AtomicHead Ty}
    (only : d.node.evs = [.atomicBegin n p guard]) (begun : y ∈ (Ev.atomicBegin n p guard).begun) {a : Access}
    (mem : a ∈ RowEvent.accesses d.events) (read : a.kind = .read) (root : a.place.root = .binding d.f.act y) :
    ∃ (x : RowAccess d) (sa : SAccess Ty), x.access = a ∧ x.before = d.m.store ∧
      boundSoFar d.f.act x.prior = [] ∧ x.atEvent [] (.atomicBegin n p guard) sa ∧
      ∃ handle ∈ guard.named n p, sa ∈ resolveAccesses d.widths d.context d.input handle.2 ∧ sa.place = none := by
  obtain ⟨x, sa, rfl, same, refs, at', handle, inside, source⟩ := begin_read_at d only mem read
  have absent : sa.place = none := by
    cases place : sa.place with
    | none => rfl
    | some q =>
      obtain ⟨_, typed⟩ := read_root at' read place (by rw [root]; rfl)
      rw [root, RowShares.binder_untyped (d := d) (RowShares.binder_mem only begun) _] at typed
      cases typed
  refine ⟨x, sa, rfl, same, refs, at', handle, inside, ?_, absent⟩
  rcases source with res | rfl
  · exact res
  · cases absent

end Kernel.FormsProof
