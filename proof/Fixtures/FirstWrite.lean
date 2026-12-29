import Fixtures.MemberFirst
import Whitefoot.SafetyProof.FirstLaunch

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

private def startAt (i : Bool) := if i then innerBirth else born false
private def writer (i : Bool) := if i then child else b

private theorem putCuts {a : ActId} {s t : Store} {row : Row Pt} {events : List RowEvent}
    (ref : s.get? (v a "r") = some (.ref x))
    (path : RowPrefix {} (put a) s row t events) :
    (row = put a ∧ t = s) ∨
    (row = .write x (.owned (u8 9)) (.finish (.goto (3, 1))) ∧ t = s) ∨
    row = .finish (.goto (3, 1)) := by
  induction path with
  | entry => exact .inl ⟨rfl, rfl⟩
  | step _ move ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · unfold put writeThrough at move
      cases move with
      | read ha _ got =>
        subst ha
        have eq := Option.some.inj (ref.symm.trans got)
        rw [← eq]
        exact .inr (.inl ⟨rfl, rfl⟩)
    · cases move
      exact .inr (.inr rfl)
    · cases move

/-- Identify the writer's last event in the same committed machine used
by soloCovers, even when its parent has also taken an overlap. -/
theorem soloWriteCause (i : Bool) :
    ∃ st f, MemberEntry.FirstRun (program i) takeAll (startAt i) (aloneWrite i) (writer i) st f ∧
      MemberEntry.Occurrence (program i) takeAll (startAt i) (aloneWrite i) st f
        ((aloneWrite i).trace.size - 1) writeX := by
  let y := writer i
  let m := startAt i
  let st := (m.strand? y).getD { id := y, frames := [] }
  let f : Frame Pt := { point := (3, 0), act := (y, 0), origin := y }
  have ref : m.store.get? (v (y, 0) "r") = some (.ref x) := by cases i <;> decide +kernel
  have prep : MemberEntry.Prepared (program i) takeAll m y st f := by
    constructor
    all_goals try (cases i <;> rfl)
    · change MemberEntry.RowReady {} (put (y, 0)) m.store
      intro row t events path
      rcases putCuts ref path with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · unfold put writeThrough
        exact MemberEntry.ReadyAt.read (by cases i <;> decide +kernel)
      · apply MemberEntry.ReadyAt.write
        · cases i <;> decide +kernel
        · change m.store.takesAt x (u8 9) = true
          cases i <;> decide +kernel
      · trivial
    · intro t events ctl path
      change RowPrefix {} (put (y, 0)) m.store (.finish ctl) t events at path
      rcases putCuts ref path with ⟨bad, _⟩ | ⟨bad, _⟩ | eq
      · cases bad
      · cases bad
      · cases eq
        trivial
  obtain ⟨n, run⟩ := MemberEntry.firstRun prep
  have step : stepBy (program i) takeAll.solo m y = some (aloneWrite i) := by
    cases i
    · exact early.2.2.2.1
    · exact nestedWrite.2.2.1
  have same := Option.some.inj (run.committed.symm.trans step)
  subst n
  exact ⟨st, f, run, (run.occurrences ((aloneWrite i).trace.size - 1)
    { strand := y, origin := y, kind := .access writeX } writeX
    (by cases i <;> decide +kernel) (by cases i <;> decide +kernel) rfl).2.2⟩

end Probe.MemberEntryCase

#print axioms Probe.MemberEntryCase.soloWriteCause
