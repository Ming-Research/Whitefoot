import Fixtures.MemberFirst
import Whitefoot.SafetyProof.FirstLaunch

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

def startAt (i : Bool) := if i then innerBirth else born false
def writer (i : Bool) := if i then child else b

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

private theorem putReady {a : ActId} {s : Store}
    (ref : s.get? (v a "r") = some (.ref x))
    (read : ({kind := .read, place := v a "r"} : Access).defined s [] = true)
    (write : writeX.defined s [] = true) (fit : s.takesAt x (u8 9) = true) :
    MemberEntry.RowReady {} (put a) s := by
  intro row t events path
  rcases putCuts ref path with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · unfold put writeThrough
    exact MemberEntry.ReadyAt.read read
  · exact MemberEntry.ReadyAt.write write fit
  · trivial

private def top (y : StrandId) : Frame Pt := { point := (3, 0), act := (y, 0), origin := y }
private def installed (i : Bool) : Strand Pt :=
  { id := writer i, frames := [top (writer i)], member := true, starter := if i then b else [] }

private theorem lookupWriter (i : Bool) :
    (startAt i).strand? (writer i) = some (installed i) := by
  cases i <;> rfl

private theorem preparedWriter (i : Bool) :
    MemberEntry.Prepared (program i) takeAll (startAt i) (writer i) (installed i) (top (writer i)) := by
  have ref : (startAt i).store.get? (v (writer i, 0) "r") = some (.ref x) := by
    cases i <;> decide +kernel
  refine ⟨by cases i <;> decide +kernel, by cases i <;> rfl, lookupWriter i,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change MemberEntry.RowReady {} (put (writer i, 0)) (startAt i).store
    exact putReady ref (by cases i <;> decide +kernel) (by cases i <;> decide +kernel)
      (by cases i <;> decide +kernel)
  · intro t events ctl path
    change RowPrefix {} (put (writer i, 0)) (startAt i).store (.finish ctl) t events at path
    rcases putCuts ref path with ⟨bad, _⟩ | ⟨bad, _⟩ | eq
    · cases bad
    · cases bad
    · cases eq
      trivial

/-- Identify the writer's last event in the same committed machine used
by soloCovers, even when its parent has also taken an overlap. -/
theorem soloWriteCause (i : Bool) :
    ∃ st f, MemberEntry.FirstRun (program i) takeAll (startAt i) (aloneWrite i) (writer i) st f ∧
      MemberEntry.Occurrence (program i) takeAll (startAt i) (aloneWrite i) st f
        ((aloneWrite i).trace.size - 1) writeX := by
  obtain ⟨n, run⟩ := MemberEntry.firstRun (preparedWriter i)
  have step : stepBy (program i) takeAll.solo (startAt i) (writer i) = some (aloneWrite i) := by
    cases i
    · exact early.2.2.2.1
    · exact nestedWrite.2.2.1
  have same := Option.some.inj (run.committed.symm.trans step)
  subst n
  exact ⟨_, _, run, (run.occurrences ((aloneWrite i).trace.size - 1)
    { strand := writer i, origin := writer i, kind := .access writeX } writeX
    (by cases i <;> decide +kernel) (by cases i <;> decide +kernel) rfl).2.2⟩

end Probe.MemberEntryCase

#print axioms Probe.MemberEntryCase.soloWriteCause
