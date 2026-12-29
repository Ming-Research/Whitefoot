import Fixtures.MemberEntry
import Whitefoot.OwnProofs.CutRow
import Whitefoot.ConcurrencyProof.SerialMemberCalls

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

/-- The first access cannot be justified by a later successful event. -/
theorem outsideAtEntry :
    ¬ MemberEntry.RowReady {} (.outside "no value" : Row Pt) (born false).store := by
  intro ready
  exact ready _ _ _ .entry

/-- A claim always returns the old word, even when it installs a new one. -/
def claimRow (change : Bool) : Row Pt :=
  .claim x (fun _ => if change then some (.owned (u8 9)) else none) fun old =>
    if old = .owned (u8 0) then .finish (.goto (3, 1)) else .outside "wrong old word"

theorem claimProgress (change : Bool)
    (ready : MemberEntry.RowReady {} (claimRow change) (born false).store) :
    ∃ t evs ctl, RowPrefix {} (claimRow change) (born false).store (.finish ctl) t evs ∧
      execRow {} (claimRow change) (born false).store [] = .ok t evs ctl :=
  MemberEntry.runReady ready

open SerialMemberCalls in
theorem secondWrite {s t : Store}
    (h : Puts s [(x, .owned (u8 1)), (x, .owned (u8 9))] t) :
    ∃ u v, Puts s [(x, .owned (u8 1))] u ∧ u.placeExists x = true ∧
      u.put x (some (.owned (u8 9))) = some v ∧ Puts v [] t :=
  Puts.atIndex h (i := 1) (x := (x, .owned (u8 9))) rfl

theorem soloCovers :
    EnclosingCover sites.view sites.denotes (aloneWrite false) b writeX ∧
    EnclosingCover sites.view sites.denotes (aloneWrite true) child writeX := by
  constructor
  · exact (outerPrefixes false).2 _ early.2.2.2.2.1 |>.atMember.cover
      ((aloneWrite false).trace.size - 1) { strand := b, origin := b, kind := .access writeX }
      writeX (by decide +kernel) (by exact ⟨[], by simp⟩) rfl (by decide +kernel)
  · exact (innerPrefixes.2 _ nestedWrite.2.2.2.1).atMember.cover
      ((aloneWrite true).trace.size - 1) { strand := child, origin := child, kind := .access writeX }
      writeX (by decide +kernel) (by exact ⟨[], by simp⟩) rfl (by decide +kernel)

end Probe.MemberEntryCase
