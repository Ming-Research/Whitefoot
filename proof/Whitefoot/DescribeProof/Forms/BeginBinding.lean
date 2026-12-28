import Whitefoot.DescribeProof.Forms.BeginReads
import Whitefoot.OwnProofs.RowReads
import Whitefoot.OwnProofs.RowShares

/-!
# The binding written after the handle read (part L8, #2123)

The stack assigns no storage type to the atomic binding. In particular,
neither a read of the handle itself nor a descriptor word used to find
it can be at that root.
-/

namespace Kernel.FormsProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem read_root {d : RowRun C P Ty} {x : RowAccess d} {sa : SAccess Ty}
    {pre : List (Ev Ty)} {e : Ev Ty} (at' : x.atEvent pre e sa) (read : x.access.kind = .read)
    {p : RPlace Ty} (placed : sa.place = some p) :
    ∃ t, d.R.rootTy d.st.frames x.before x.access.place.root = some t := by
  obtain ⟨_, _, mem, fresh, edit⟩ := (x.positions.2 _ _ _ at').2.2.2 p placed
  unfold RowEdit.editTyped at edit
  simp only [read, beq_self_eq_true, ↓reduceIte] at edit
  split at edit
  · rename_i i last
    obtain ⟨q, ws, _, below, address, _⟩ := RowShape.fresh_measure last fresh mem
    rw [below]
    exact (show RowEdit.Placed d.context.tc x.before (d.R.rootTy d.st.frames x.before) q from
      .inl ⟨_, address⟩).rooted
  · obtain ⟨_, _, selected⟩ := any_witness edit
    exact (RowEdit.placed_of_selection selected).rooted

/-- If the prefix read the binder, the read would have to be an auxiliary
access of resolution, with no written place of its own. -/
theorem begin_binding_read (d : RowRun C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {before : List Access} {last a : Access}
    (events : RowEvent.accesses d.events = before ++ [last]) (mem : a ∈ before)
    (root : a.place.root = .binding d.f.act n) :
    ∃ (x : RowAccess d) (sa : SAccess Ty), x.access = a ∧ x.before = d.m.store ∧
      boundSoFar d.f.act x.prior = [] ∧ x.atEvent [] (.atomicBegin n p guard) sa ∧
      sa ∈ resolveAccesses d.widths d.context d.input p ∧ sa.place = none := by
  obtain ⟨kind, x, sa, rfl, same, refs, at', source⟩ := begin_read_at d only events mem
  have absent : sa.place = none := by
    cases place : sa.place with
    | none => rfl
    | some q =>
      obtain ⟨_, typed⟩ := read_root at' kind place
      rw [root, RowShares.binder_untyped (d := d) (RowShares.binder_mem only)] at typed
      cases typed
  refine ⟨x, sa, rfl, same, refs, at', ?_, absent⟩
  rcases source with res | rfl
  · exact res
  · cases absent

end Kernel.FormsProof
