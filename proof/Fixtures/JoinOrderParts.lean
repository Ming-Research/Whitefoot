import Whitefoot.ConcurrencyProof.JoinOrder
import Whitefoot.ConcurrencyProof.JoinPaths
import Whitefoot.ConcurrencyProof.JoinStart
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.MemberJoin

/-! # The six parts of the ordered replay feed the join transfer (#1131)

`memberJoinOrder_of` takes exactly the six statements, and the one that the
storage comparison reads (#1595), and gives `MemberJoinOrder`, which
`memberJoinTransfers_of` takes with the other four join statements. At one
ready join we supply the launch proof (#1159), the effect of a step on each
path (#1160) and the replay in entry order (#1163), and require the
composition to give one sequence of segment boundaries for every cell, the
resumed control, the counts beneath the starter and the protected comparison
under the indexed target equalities.
-/

namespace Probe.JoinOrderParts

open Kernel

theorem joinTransfers (launch : MemberJoinLaunch) (available : MemberJoinAvailable)
    (reduce : MemberJoinReduce) (replay : MemberJoinReplay) (begun : MemberJoinStart)
    (paths : MemberJoinPaths) (inputs : MemberJoinInputs) (objects : MemberJoinObjects)
    (segments : MemberJoinSegments) (storage : MemberJoinStorage) (sources : MemberChildSources) :
    MemberJoinTransfers :=
  memberJoinTransfers_of launch available reduce replay
    (memberJoinOrder_of begun paths inputs objects segments storage sources)

theorem atOneJoin {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey}
    {st : Strand P} {b : MemberSite P} {ids : List StrandId} {n start after next : Machine P}
    {t : Strand P} (replay : MemberJoinReplay)
    (inputs : MemberJoinInputs) (objects : MemberJoinObjects) (storage : MemberJoinStorage)
    (sources : MemberChildSources)
    (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t) :
    ∃ u s, (∀ x : CellPart, b.Uses c env x →
        x.family.CopyChain (T x.cell) (returnedCopies m.store ids x)
          (m.store.get? (st.reached x.cell)) (u.store.get? (st.reached x.cell))) ∧
      (∀ o, y <+: o → m.counts o = u.counts o) ∧ u.strand? y = some s ∧ MemberControl next u t s ∧
      ((∀ x : CellPart, b.Uses c env x →
        next.store.get? (st.reached x.cell) = u.store.get? (st.reached x.cell)) →
      ∀ p, MemberRetained next u s p → OutsidePreserves c env start next y p →
        PlaceAgrees next.store u.store p) := by
  obtain ⟨u, ordered⟩ := memberJoinOrder_of memberJoinStart memberJoinPaths inputs objects
    memberJoinSegments storage sources replay
    C P Q c env J V den T m ctx.facts y k st b ids n start after next t ctx.ready ctx.paused
    ctx.launch ctx.launched ctx.available ctx.step ctx.reduced
  obtain ⟨s, present, control, held⟩ := ordered.control
  refine ⟨u, s, fun x used => ?_, ordered.counts, present, control, held⟩
  rw [ordered.initial x used]
  exact ordered.segments.chain x used

#print axioms joinTransfers
#print axioms atOneJoin

end Probe.JoinOrderParts
