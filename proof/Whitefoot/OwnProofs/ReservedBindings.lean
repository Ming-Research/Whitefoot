module

public import Whitefoot.OwnProofs.CutRow
public import Whitefoot.OwnProofs.EventCut
public import Whitefoot.OwnProofs.ReleaseOwners

/-!
# The bindings a row never has (part L4, #2416)

`noPercent` says of the store before a row and of the one it leaves that the
running activation has no binding whose name begins with `%`, as those of an
unbound result and of the outcome a branch reads do. `reserved_empty` says it of
the store at each cut of the row: an event's write names none
(`ReleaseOwners.written_unreserved`), and a consumption leaves no value where there
was none.
-/

@[expose] public section


namespace Kernel.RowPart

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- An access made at a cut of the row writes no such binding. -/
theorem reserved_unwritten (d : RowPart C P Ty) {row next : Row P} {s t : Store} {acc added : List RowEvent} {a : Access}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    (move : RowAdvance d.st.reach row s a added next t) (write : a.kind = .write) {x : String}
    (is : x.startsWith "%" = true) : a.place.root ≠ .binding d.f.act x := by
  intro root
  obtain ⟨sa, _, index, matched, _, kind, _⟩ := CutRow.access_at d path move
  have mem := List.mem_of_getElem? index
  obtain ⟨l, loc, holds⟩ := List.any_eq_true.mp (matched_storage matched (matched_off matched (Access.off_binding root)))
  have under := List.all_eq_true.mp
    (List.all_eq_true.mp (nodeAccessesUnderRow (kw := d.widths) d.nodeAtRow d.reached.1.2.2.2.2.2.1) sa mem) l loc
  have known := EventCut.matched_root (d := d) under (Bool.and_eq_true_iff.mp holds).1 root
  rw [Joins.known_root] at known
  have free := ReleaseOwners.written_unreserved (kw := d.widths) d.reached d.body d.atNode d.state mem
    (kind.symm.trans write) loc known
  rw [is] at free
  cases free

/-- At a cut of a row the running activation has no binding whose name begins with
`%`. -/
theorem reserved_empty (d : RowPart C P Ty) (row : RowEventsAgree) (frames : d.R.ReachableFrames) {x : String}
    (is : x.startsWith "%" = true) : d.store.root? (.binding d.f.act x) = none := by
  have start : d.m.store.root? (.binding d.f.act x) = none := by
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    exact noPercentHeld row frames d.reached d.running.2.1 (List.mem_of_find?_eq_some d.running.2.2.1)
      (by rw [stack]; exact List.mem_cons_self) is
  have all : ∀ {row : Row P} {s : Store} {acc : List RowEvent},
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc →
        s.root? (.binding d.f.act x) = none := by
    intro row s acc path
    induction path with
    | entry => exact start
    | @step row s acc a added next t path move ih =>
      refine (RowOperands.advance_root move _ fun changes root => ?_).trans ih
      by_cases write : a.kind = .write
      · exact d.reserved_unwritten path move write is root
      · cases move with
        | read ha hd hg => exact changes (by rw [ha])
        | consume ha hd hg hp =>
          have empty : s.get? a.place = none := by
            unfold Store.get?
            rw [root, ih]
            cases a.place.path <;> rfl
          rw [hg] at empty
          cases empty
        | write ha hd hp => exact write (by rw [ha])
        | claim ha hd hg hu hp => exact write (by rw [ha])
  exact all d.path

end Kernel.RowPart
