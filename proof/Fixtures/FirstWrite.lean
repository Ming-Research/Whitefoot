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

/-- Inspect only the fields used by Prepared. The remaining strand data
includes release walks and need not be compared for equality. -/
private def atPut (m : M) (y : StrandId) : Bool :=
  match m.strand? y with
  | none => false
  | some st =>
    match st.mode, st.frames with
    | .run, [f] =>
      decide (st.id = y ∧ f.origin = y ∧ f.act = (y, 0) ∧ f.point = (3, 0) ∧
        st.completed = false ∧ st.reach.readOnly = false) &&
        st.pending.isEmpty && st.reach.holding.isEmpty && st.reach.redirect.isEmpty
    | _, _ => false

private theorem preparePut (i : Bool) (m : M) (y : StrandId)
    (record : m.record = true) (running : m.ended.isNone = true) (here : atPut m y = true)
    (ref : m.store.get? (v (y, 0) "r") = some (.ref x))
    (read : ({kind := .read, place := v (y, 0) "r"} : Access).defined m.store [] = true)
    (write : writeX.defined m.store [] = true) (fit : m.store.takesAt x (u8 9) = true) :
    ∃ st f, MemberEntry.Prepared (program i) takeAll m y st f := by
  unfold atPut at here
  split at here
  · cases here
  next st lookup =>
    split at here
    · rename_i f mode frames
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at here
      obtain ⟨⟨⟨⟨id, origin, act, point, active, ro⟩, free⟩, held⟩, redirects⟩ := here
      have reach : st.reach = {} := by
        generalize st.reach = r at held ro redirects ⊢
        cases r with
        | mk h b d =>
          change h = [] at held
          change b = false at ro
          change d = [] at redirects
          rw [held, ro, redirects]
      have row : Code.rowAt (program i) f.point f.act = put (y, 0) := by
        rw [point, act]
        rfl
      refine ⟨st, f, record, Option.isNone_iff_eq_none.mp running, lookup, id, origin,
        by rw [id, act], active, free, mode, frames, ?_, ?_⟩
      · rw [row, reach]
        exact putReady ref read write fit
      · intro t events ctl path
        rw [row, reach] at path
        rcases putCuts ref path with ⟨bad, _⟩ | ⟨bad, _⟩ | eq
        · cases bad
        · cases bad
        · cases eq
          trivial
    · cases here

/-- Identify the writer's last event in the same committed machine used
by soloCovers, even when its parent has also taken an overlap. -/
theorem soloWriteCause (i : Bool) :
    ∃ st f, MemberEntry.FirstRun (program i) takeAll (startAt i) (aloneWrite i) (writer i) st f ∧
      MemberEntry.Occurrence (program i) takeAll (startAt i) (aloneWrite i) st f
        ((aloneWrite i).trace.size - 1) writeX := by
  obtain ⟨st, f, prep⟩ := preparePut i (startAt i) (writer i)
    (by cases i <;> decide +kernel) (by cases i <;> decide +kernel)
    (by cases i <;> decide +kernel) (by cases i <;> decide +kernel)
    (by cases i <;> decide +kernel) (by cases i <;> decide +kernel)
    (by cases i <;> decide +kernel)
  obtain ⟨n, run⟩ := MemberEntry.firstRun prep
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
