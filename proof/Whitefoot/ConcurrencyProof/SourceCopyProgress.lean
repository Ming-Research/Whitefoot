import Whitefoot.ConcurrencyProof.CopyProgress
import Whitefoot.ConcurrencyProof.CopyRedirect
import Whitefoot.ConcurrencyProof.CopyWriteback
import Whitefoot.ConcurrencyProof.OneCell
import Whitefoot.SourceLaunches

/-! # Copy progress for the sites selected by a reader [WAIT-2] -/

namespace Kernel.JoinCopies

variable {c : Started SiteCode} {env : Env} {last : Machine SourcePt}

/-- Only the current source representation uses one binding per cell.
The history and reduction arguments allow keyed families as well. -/
theorem sourceInitial (names : CopiesUnnamedIn c env last)
    (b : MemberSite SourcePt) (occ : b.Occurs c env last) (z : StrandId) (k : MemberKey)
    (starts : b.Starts z k) (x : CellPart) (part : x.In b.cells) :
    b.start.store.get? (x.copy (z, 0)) = x.family.initialCopy := by
  obtain ⟨_, row⟩ := occ.2.2.2.2.2.1
  obtain ⟨site, _, _, cells, _⟩ := SiteCode.launch_row (c := c.code) row
  have one : OnePlaceCells b.cells := by
    rw [cells]
    intro cl mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  obtain ⟨i, cl, at_, rfl⟩ := (CellPart.in_one one).mp part
  have root := JoinProtection.copyRoot names occ starts at_
  rw [OneCell.initialCopy (one cl (List.mem_of_getElem? at_))] at root
  exact root

/-- The initial machine cannot be joining. Every other candidate for
failure only needs faithfulness at the successor of a race-free prefix. -/
theorem sourceProgress {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {den : Machine SourcePt → Denotes Q} {G : SourcePt → Prop}
    (rows : RowsSettle c G)
    (choice : PermittedLaunches c env J views (Machine.start c))
    (faith : AfterRaceFree c env fun m => StepsFaithful c env J (viewsAt c views m) (den m) m)
    (classify : AfterRaceFree c env fun last =>
      ∀ b z k m n src, IntervalStep c env last b z k m n src →
      Lineage.Active m z → z <+: src.concerns → ∀ x : CellPart, x.In b.cells →
      ∀ e f, x.family = .op e f → Writes m n (x.copy (z, 0))) :
    NoneStuckFor c env ["a member's copy holds no value"] := by
  intro free m s why reach stuck mem
  obtain rfl := List.mem_singleton.mp mem
  rcases reach.last with rfl | ⟨u, src, before, step⟩
  · obtain ⟨_, _, _, _, look, mode, _⟩ := SourceStops.missingCopy rows reach stuck
    cases (SerialJoins.start_strand look).1.symm.trans mode
  have faithful := faith u m src before (free u before) step
  exact progress reach (Stops.stuck_at stuck).1 faithful
    (LaunchViews.permittedChoice_viewsAt choice reach) (sourceInitial faithful.names)
    (classify u m src before (free u before) step) rows stuck

#print axioms sourceProgress

end Kernel.JoinCopies
