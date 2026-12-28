import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowPrefixWindows
import Whitefoot.OwnProofs.RowWrites
import Whitefoot.OwnProofs.StackLocal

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
    a.kind = .read ∧ ∃ (x : RowAccess d) (sa : SAccess Ty), x.access = a ∧ x.before = d.m.store ∧
      boundSoFar d.f.act x.prior = [] ∧ x.atEvent [] (.atomicBegin n p guard) sa ∧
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
  have allRead : ∀ j < i, ∃ sa,
      (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses []).length + j]? = some sa ∧
      sa.kind = .read := by
    intro j hj
    have bound : j < reads.length := by omega
    rw [shape, show (RowEvent.accesses []).length = 0 from rfl, Nat.zero_add,
      List.getElem?_append_left bound, List.getElem?_eq_getElem bound]
    refine ⟨_, rfl, ?_⟩
    have part : reads[j] ∈ reads := List.getElem_mem bound
    simp only [reads, List.mem_append, List.mem_singleton] at part
    rcases part with res | one
    · exact RowBinding.resolution_reads _ _ _ res
    · rw [one]
  obtain ⟨_, records, path, count, refs⟩ := read_prefix d .entry i allRead i (Nat.le_refl _)
  rw [show (RowEvent.accesses []).length = 0 from rfl, Nat.zero_add] at count
  obtain ⟨unchanged, prior⟩ := x.path.same_cut d.f.point path (index.trans count.symm)
  have actual := x.access_get
  rw [events, index, List.getElem?_append_left lt, hi] at actual
  obtain ⟨pre, e, sa, at'⟩ := x.positions.1
  have loc := RowAccess.static_at at'
  rw [shape, index, List.getElem?_append_left (show i < reads.length by omega)] at loc
  have source : sa ∈ reads := List.mem_of_getElem? loc
  simp only [reads, List.mem_append, List.mem_singleton] at source
  have kind := (RowOwners.match_loc (x.positions.2 _ _ _ at').2.1).1
  refine ⟨?_, x, sa, (Option.some.inj actual).symm, unchanged, by rw [prior]; exact refs, ?_, source⟩
  · rw [Option.some.inj actual, kind]
    rcases source with res | rfl
    · exact RowBinding.resolution_reads _ _ _ res
    · rfl
  · have witness := at'
    obtain ⟨post, _, _, split, _⟩ := witness
    rw [only] at split
    have nil : pre = [] := by
      cases pre with
      | nil => rfl
      | cons _ _ => simp at split
    subst pre
    rw [List.nil_append] at split
    have eq := (List.cons.inj split).1
    rwa [eq]

private theorem read_admitted {r : StrandReach} {u v : Store} {row next : Row P}
    {a : Access} {added : List RowEvent} (step : RowAdvance r row u a added next v)
    (read : a.kind = .read) : a.admitted r.holding = true := by
  cases step with
  | read _ defined _ => exact (Bool.and_eq_true_iff.mp defined).2
  | consume eq _ _ _ | write eq _ _ | claim eq _ _ _ _ => rw [eq] at read; cases read

/-- A handle walk outside any atomic block reads only local bindings
and constants, including when it follows a parameter's reference. -/
theorem begin_readable (d : RowRun C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {before : List Access} {last a : Access}
    (events : RowEvent.accesses d.events = before ++ [last]) (mem : a ∈ before)
    (unheld : d.st.reach.holding = []) :
    a.kind = .read ∧ StrandLocal.Readable d.f.act.1 [] a.place.root := by
  obtain ⟨kind, x, sa, rfl, same, _, at', _⟩ := begin_read_at d only events mem
  have matched := (x.positions.2 _ _ _ at').2.1
  rw [same] at matched
  obtain ⟨_, l, _, hit⟩ := RowOwners.match_loc matched
  refine ⟨kind, StrandLocal.readable_of_accessible (act := d.f.act) rfl _
    (StackOrder.entry_accessible d.runs hit) ?_⟩
  have admitted := read_admitted x.advance kind
  rw [Access.admitted, unheld] at admitted
  cases eq : x.access.place.root with
  | state o => rw [eq] at admitted; cases admitted
  | _ => trivial

end Kernel.FormsProof
