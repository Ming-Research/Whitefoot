import Fixtures.FirstWrite

namespace Probe.Review2358Mixed
open Kernel Kernel.MemberEntry Probe.MemberEntryCase

def f : Frame Pt := {point := (0,0), act := (b,0), origin := b}
def dst := copyPlace (b,0) 0
def later := copyPlace (b,0) 1
def st : Strand Pt := {
  id := b, frames := [f], member := true,
  redirect := [({toPlace := x},dst),({toPlace := x},later),({toPlace := w},dst)]}
def m : M := {
  strands := [st], store := {acts := [(b,0)]},
  trace := #[{strand := [], origin := [], kind := .access writeX}]}
def ctl : Control Pt := .host "fill" [] false w [x,w,x] (0,1)
def row : Row Pt := .write x (.ref w) (.finish ctl)
def c : Script := ⟨[[fun _ => row]]⟩
def n := go c supplies.solo b m
def a := SerialMemberCalls.writeAt dst

private theorem cuts {r t es} (h : RowPrefix st.reach row m.store r t es) :
    (r = row ∧ t = m.store) ∨ (r = .finish ctl ∧ t = m.store.setRoot dst.root (some (.ref w))) := by
  induction h with
  | entry => exact .inl ⟨rfl,rfl⟩
  | step _ move ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · unfold row at move
      cases move with
      | write eq _ put =>
        subst eq
        exact .inr ⟨rfl,(Option.some.inj put).symm⟩
    · cases move

theorem run : FirstRun c supplies m n b st f := by
  have prep : Prepared c supplies m b st f := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · intro r t es h
      rcases cuts h with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
      · exact ReadyAt.write rfl rfl
      · trivial
    · intro t es k h
      rcases cuts h with ⟨bad,_⟩ | ⟨eq,rfl⟩
      · cases bad
      cases eq
      simp only [ControlReady, Machine.afterRow_counts, Machine.afterRow_store]
      change Destinations [] dst (.owned (u8 9)) [(dst,.ref w),(dst,.owned (u8 1))]
        (m.store.setRoot dst.root (some (.ref w)))
      simp only [Destinations, Writable, FitsWrite, Store.put, dst, copyPlace, Place.binding,
        Option.some.injEq, forall_eq']
      decide +kernel
  obtain ⟨z,ok⟩ := firstRun prep
  have same : n = z := by unfold n go; rw [ok.committed]; rfl
  rw [same]
  exact ok

/-- Four indistinguishable writes, two binding events, a host marker,
    three requested arguments, only two answers and a final result. -/
theorem order :
    (stepEvents m n).map (fun e => CallProof.access? e.kind) =
      [some a,none,none,some a,none,some a,some a] ∧
    [1,4,6,7].map (ordinal m n) = [0,1,2,3] ∧
    n.store.get? later = none ∧ n.store.get? dst = some (.owned (u8 9)) ∧
    (SerialRowStore.writes supplies.solo id b {} ctl).map Prod.fst = [x,w,w] := by
  decide +kernel

theorem causes : ∀ i ∈ [1,4,6,7], Occurrence c supplies m n st f i a := by
  intro i hi
  apply (run.occurrences i {strand := b, origin := b, kind := .access a} a _ _ rfl).2.2
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
            rcases hi with rfl|rfl|rfl|rfl <;> decide +kernel

/-- The absolute-index guard and the kind test are essential. -/
example : Occurrence c supplies m n st f 0 a ∧ Occurrence c supplies m n st f 2 a ∧
    (n.trace[0]?.map (·.kind)) ≠ some (.access a) ∧
    (n.trace[2]?.map (·.kind)) ≠ some (.access a) := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · have g := causes 1 (by decide)
    unfold MemberEntry.Occurrence at g ⊢
    rw [show ordinal m n 0 = ordinal m n 1 by decide +kernel]
    exact g
  · have g := causes 4 (by decide)
    unfold MemberEntry.Occurrence at g ⊢
    rw [show ordinal m n 2 = ordinal m n 4 by decide +kernel]
    exact g

end Probe.Review2358Mixed

namespace Probe.Review2358Mixed
open Kernel Kernel.MemberEntry Probe.MemberEntryCase

/-- All four causes use one row result and one host transition. -/
theorem sameExecution :
    ∃ t evs k raw effects, Executed c supplies m n st f t evs k raw effects ∧
      ∀ i ∈ [1,4,6,7],
        (CallProof.accessesOf (stepEvents m n))[ordinal m n i]? = some a ∧
        (RowCause st.reach (Code.rowAt c f.point f.act) m.store evs (ordinal m n i) a ∨
          ((RowEvent.accesses evs).length ≤ ordinal m n i ∧
            ControlCause supplies.solo (m.afterRow st.id t evs) raw (tick st) f k
              (ordinal m n i - (RowEvent.accesses evs).length) a)) := by
  obtain ⟨t,evs,k,raw,effects,exec,_⟩ := run.executed
  refine ⟨t,evs,k,raw,effects,exec,?_⟩
  intro i hi
  have fresh : m.trace.size ≤ i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide +kernel
  have seen : n.trace[i]? = some {strand := b, origin := b, kind := .access a} := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide +kernel
  exact (run.originAt exec fresh seen (a := a) rfl).2.2

end Probe.Review2358Mixed
