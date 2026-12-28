import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowWrites

/-!
# Accesses before the atomic binding (part L8, #2123)

Match by position so that the final write of the binding is excluded
even when the same place occurs several times in the actual log.
-/

namespace Kernel.FormsProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Each access before the binder write reads either to resolve the
handle's place or to fetch the handle there. -/
theorem begin_read_at (d : RowRun C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {before : List Access} {last a : Access}
    (events : RowEvent.accesses d.events = before ++ [last]) (mem : a ∈ before) :
    a.kind = .read ∧ ∃ (x : RowAccess d) (sa : SAccess Ty), x.access = a ∧
      x.atEvent [] (.atomicBegin n p guard) sa ∧
      (sa ∈ resolveAccesses d.widths d.context d.input p ∨
        sa = ⟨.read, resolve d.input p, false, some p, none⟩) := by
  let reads : List (SAccess Ty) := resolveAccesses d.widths d.context d.input p ++
    [⟨.read, resolve d.input p, false, some p, none⟩]
  have shape : nodeAccesses d.widths d.context d.input d.node.evs =
      reads ++ [⟨.write, [bindingLoc n], false, none, none⟩] := by
    simp [only, nodeAccesses, nodeAccessesFrom, evAccesses, reads]
  have total := d.access_count
  rw [events, shape] at total
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at total
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨x, index⟩ := d.access_at i (by rw [events, List.length_append]; omega)
  have actual := x.access_get
  rw [events, index, List.getElem?_append_left lt, hi] at actual
  obtain ⟨pre, e, sa, at'⟩ := x.positions.1
  have loc := RowAccess.static_at at'
  rw [shape, index, List.getElem?_append_left (show i < reads.length by omega)] at loc
  have source : sa ∈ reads := List.mem_of_getElem? loc
  simp only [reads, List.mem_append, List.mem_singleton] at source
  have kind := (RowOwners.match_loc (x.positions.2 _ _ _ at').2.1).1
  refine ⟨?_, x, sa, (Option.some.inj actual).symm, ?_, source⟩
  · rw [Option.some.inj actual, kind]
    rcases source with res | rfl
    · exact RowBinding.resolution_reads _ _ _ res
    · rfl
  · have witness := at'
    obtain ⟨post, _, _, split, _⟩ := witness
    rw [only] at split
    have len := congrArg List.length split
    simp only [List.length_singleton, List.length_append, List.length_cons] at len
    have nil : pre = [] := List.length_eq_zero_iff.mp (by omega)
    subst pre
    rw [List.nil_append] at split
    have eq := (List.cons.inj split).1
    rwa [eq]

end Kernel.FormsProof
