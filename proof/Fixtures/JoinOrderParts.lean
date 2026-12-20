import Whitefoot.ConcurrencyProof.JoinOrder
import Whitefoot.ConcurrencyProof.JoinPaths
import Whitefoot.ConcurrencyProof.JoinStart
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.MemberJoin

/-! # The six parts of the ordered replay feed the join transfer (#1131)

`memberJoinOrder_of` takes exactly the six statements, and the two that the
storage comparison reads (#1595, #1598), and gives `MemberJoinOrder`, which
`memberJoinTransfers_of` takes with the other four join statements. At one ready join we supply the launch proof (#1159),
the effect of a step on each path (#1160) and the replay in entry order
(#1163), and require the composition to give one sequence of segment
boundaries for every cell, the resumed control, the counts beneath the
starter and the protected comparison under the indexed target equalities.
-/

namespace Probe.JoinOrderParts

open Kernel

theorem joinTransfers (launch : MemberJoinLaunch) (available : MemberJoinAvailable)
    (reduce : MemberJoinReduce) (replay : MemberJoinReplay) (begun : MemberJoinStart)
    (paths : MemberJoinPaths) (inputs : MemberJoinInputs) (objects : MemberJoinObjects)
    (segments : MemberJoinSegments) (storage : MemberJoinStorage) (sources : MemberChildSources)
    (apart : MemberJoinSiblingsApart) : MemberJoinTransfers :=
  memberJoinTransfers_of launch available reduce replay
    (memberJoinOrder_of begun paths inputs objects segments storage sources apart)

theorem atOneJoin {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey}
    {st : Strand P} {b : MemberSite P} {ids : List StrandId} {n start after next : Machine P}
    {t : Strand P} (replay : MemberJoinReplay)
    (inputs : MemberJoinInputs) (objects : MemberJoinObjects) (storage : MemberJoinStorage)
    (sources : MemberChildSources) (apart : MemberJoinSiblingsApart)
    (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t) :
    ∃ u s, (∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
        cl.family.CopyChain (T cl.cell) (returnedCopies m.store ids i)
          (m.store.get? (st.reached cl.cell)) (u.store.get? (st.reached cl.cell))) ∧
      (∀ o, y <+: o → m.counts o = u.counts o) ∧ u.strand? y = some s ∧ MemberControl next u t s ∧
      ((∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
        next.store.get? (st.reached cl.cell) = u.store.get? (st.reached cl.cell)) →
      ∀ p, MemberRetained next u s p → OutsidePreserves c env start next y p →
        PlaceAgrees next.store u.store p) := by
  obtain ⟨u, ordered⟩ := memberJoinOrder_of memberJoinStart memberJoinPaths inputs objects
    memberJoinSegments storage sources apart replay
    C P Q c env J V den T m ctx.facts y k st b ids n start after next t ctx.ready ctx.paused
    ctx.launch ctx.launched ctx.available ctx.step ctx.reduced
  obtain ⟨s, present, control, held⟩ := ordered.control
  refine ⟨u, s, fun i cl hi => ?_, ordered.counts, present, control, held⟩
  rw [ordered.initial i cl hi]
  exact ordered.segments.chain i cl hi

#print axioms joinTransfers
#print axioms atOneJoin

end Probe.JoinOrderParts
