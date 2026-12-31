module

public import Whitefoot.OwnProofs.RowPrefixWindows
public import Whitefoot.OwnProofs.RowSelection
public import Whitefoot.OwnProofs.RowWrites
public import Whitefoot.OwnProofs.StackLocal

/-!
# Accesses before the atomic bindings (part L8, #2123)

A begin reads each of its handles in turn and then writes the bindings.
Match by position so that the writes are excluded even when the same
place occurs several times in the actual log.
-/

@[expose] public section


namespace Kernel.FormsProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {n : String} {p : RPlace Ty} {guard : AtomicHead Ty}

/-- An atomic begin takes no value out of its place. -/
theorem begin_kinds (d : RowRun C P Ty) (only : d.node.evs = [.atomicBegin n p guard]) {a : Access}
    (mem : a ∈ RowEvent.accesses d.events) : a.kind = .read ∨ a.kind = .write := by
  obtain ⟨x, rfl⟩ := SelectionKept.access_of d mem
  obtain ⟨lead, shape, reads⟩ := RowBegins.begin_shape (kw := d.widths) d.context d.input 0 n p guard
  have whole : nodeAccesses d.widths d.context d.input d.node.evs =
      lead ++ (Ev.atomicBegin n p guard).begun.map (fun y => ⟨.write, [bindingLoc y], false, none, none⟩) := by
    rw [only]
    simp only [nodeAccesses, nodeAccessesFrom, List.append_nil]
    exact shape
  obtain ⟨_, _, sa, at'⟩ := x.positions.1
  have inside := List.mem_of_getElem? (RowAccess.static_at at')
  rw [(matched_kind (x.positions.2 _ _ _ at').2.1).1]
  rw [whole] at inside
  rcases List.mem_append.mp inside with early | late
  · exact .inl (reads sa early)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp late
    exact .inr rfl

/-- Each read of the row either resolves the place of one of the
statement's handles or fetches the handle there. -/
theorem begin_read_at (d : RowRun C P Ty) (only : d.node.evs = [.atomicBegin n p guard]) {a : Access}
    (mem : a ∈ RowEvent.accesses d.events) (read : a.kind = .read) :
    ∃ (x : RowAccess d) (sa : SAccess Ty), x.access = a ∧ x.before = d.m.store ∧
      boundSoFar d.f.act x.prior = [] ∧ x.atEvent [] (.atomicBegin n p guard) sa ∧
      ∃ handle ∈ guard.named n p, sa ∈ resolveAccesses d.widths d.context d.input handle.2 ∨
        sa = ⟨.read, resolve d.input handle.2, false, some handle.2, none⟩ := by
  obtain ⟨x, rfl⟩ := SelectionKept.access_of d mem
  let reads : List (SAccess Ty) := (guard.named n p).flatMap fun y =>
    resolveAccesses d.widths d.context d.input y.2 ++ [⟨.read, resolve d.input y.2, false, some y.2, none⟩]
  have quiet : ∀ sa ∈ reads, sa.kind = .read := by
    intro sa part
    obtain ⟨y, _, part⟩ := List.mem_flatMap.mp part
    rcases List.mem_append.mp part with res | one
    · exact resolveAccesses_read res
    · rw [List.mem_singleton.mp one]
  have shape : nodeAccesses d.widths d.context d.input d.node.evs =
      reads ++ (guard.named n p).map fun y => ⟨.write, [bindingLoc y.1], false, none, none⟩ := by
    rw [only]
    simp only [nodeAccesses, nodeAccessesFrom, List.append_nil]
    rfl
  obtain ⟨pre, e, sa, at'⟩ := x.positions.1
  have loc := RowAccess.static_at at'
  have kind : sa.kind = .read := (matched_kind (x.positions.2 _ _ _ at').2.1).1.symm.trans read
  have lt : (RowEvent.accesses x.prior).length < reads.length := by
    refine Nat.lt_of_not_ge fun le => ?_
    rw [shape, List.getElem?_append_right le, List.getElem?_map] at loc
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp loc
    rw [← eq] at kind
    exact absurd kind (by intro h; cases h)
  have source : sa ∈ reads := by
    rw [shape, List.getElem?_append_left lt] at loc
    exact List.mem_of_getElem? loc
  have lead : ∀ i < (RowEvent.accesses x.prior).length, ∃ sa,
      (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses []).length + i]? = some sa ∧
      sa.kind = .read := by
    intro i hi
    have bound : i < reads.length := Nat.lt_trans hi lt
    rw [shape, show (RowEvent.accesses []).length = 0 from rfl, Nat.zero_add,
      List.getElem?_append_left bound, List.getElem?_eq_getElem bound]
    exact ⟨_, rfl, quiet _ (List.getElem_mem bound)⟩
  obtain ⟨_, records, path, count, refs⟩ := read_prefix d .entry _ lead _ (Nat.le_refl _)
  rw [show (RowEvent.accesses []).length = 0 from rfl, Nat.zero_add] at count
  obtain ⟨unchanged, prior⟩ := x.path.same_cut d.f.point path count.symm
  refine ⟨x, sa, rfl, unchanged, by rw [prior]; exact refs.1, ?_, ?_⟩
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
  · obtain ⟨y, hy, part⟩ := List.mem_flatMap.mp source
    exact ⟨y, hy, (List.mem_append.mp part).imp_right List.mem_singleton.mp⟩

private theorem read_admitted {r : StrandReach} {u v : Store} {row next : Row P}
    {a : Access} {added : List RowEvent} (step : RowAdvance r row u a added next v)
    (read : a.kind = .read) : a.admitted r.holding = true := by
  cases step with
  | read _ defined _ => exact (Bool.and_eq_true_iff.mp defined).2
  | consume eq _ _ _ | write eq _ _ | claim eq _ _ _ _ => rw [eq] at read; cases read

/-- A handle walk outside any atomic block reads only local bindings
and constants, including when it follows a parameter's reference. -/
theorem begin_readable (d : RowRun C P Ty) (only : d.node.evs = [.atomicBegin n p guard]) {a : Access}
    (mem : a ∈ RowEvent.accesses d.events) (read : a.kind = .read) (unheld : d.st.reach.holding = [])
    (ordinary : a.place.root.isFrozen = false) :
    StrandLocal.Readable d.R.order.home (d.R.order.home d.f.act.1) [] a.place.root := by
  obtain ⟨x, sa, rfl, same, _, at', handle, _, source⟩ := begin_read_at d only mem read
  have storage : sa.isWord = false := by
    rcases source with res | rfl
    · exact OffWord.resolve sa res
    · rfl
  have matched := (x.positions.2 _ _ _ at').2.1
  rw [same] at matched
  obtain ⟨_, l, _, hit⟩ := RowOwners.match_loc matched storage
  refine StrandLocal.readable_of_accessible (act := d.f.act) rfl _ ordinary
    (StackOrder.entry_accessible d.runs hit) ?_
  have admitted := read_admitted x.advance read
  rw [Access.admitted, unheld] at admitted
  cases eq : x.access.place.root with
  | state o => rw [eq] at admitted; cases admitted
  | _ => trivial

end Kernel.FormsProof
