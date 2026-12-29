import Whitefoot.DescribeProof.Returns.ObservationCalls
import Whitefoot.DescribeProof.Returns.ObservationEdges
import Whitefoot.DescribeProof.ReferentVersions.RunCases

/-!
# Read cuts along an activation

A settlement preserves each capture. For completed calls the table
operand fact is required only on the earlier trace under consideration.
-/

namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade

theorem observations_untouched {cuts : CutFamily} {σ : StateSetting} {st : State σ} {v : SValuation}
    {row : List RowEntry} {a b : ArrivalAt σ}
    (before : AtFormals st v (Observing cuts row a)) (kept : Untouched σ st v a b) :
    AtFormals st v (Observing cuts row b) := by
  intro r d formal
  obtain ⟨ver, ty, h, root, entry, cap, value⟩ := before r d formal
  refine ⟨ver, ty, h, root, entry, cap, ?_⟩
  have same : captureContents a.store h = captureContents b.store h := by
    refine captureContents_agree h fun z mem => sameHeld_eq (List.all_eq_true.mp kept.1 z ?_)
    unfold coverPlaces
    exact List.mem_flatMap.mpr ⟨(r, ver), mem_of_lookup _ root, by simp [formal, cap, mem]⟩
  intro tracked e member param
  obtain ⟨agree, shapes⟩ := value tracked e member param
  constructor
  · intro q z cut
    rw [← agrees_entry b.store e h q z cut, ← same, agrees_entry a.store e h q z cut]
    exact agree q z cut
  · rintro base ks rfl y pre ne
    change ownedAt a.store base = ownedAt b.store base at same
    rw [← same]
    exact shapes base ks rfl y pre ne

def EarlierTargets (R : Reader) (src : SourceProgram) (s : StrandId) (act : ActId)
    (g : SourceFn) (body : Body R.BodyTy) (ms : List (Machine SourcePt)) : Prop :=
  ∀ history point arrival earlier, history <:+ ms →
      R.Traced src s act history point arrival earlier → point.fn = g.name → ∀ q a1 args a2,
      R.CallEnded src s act history point q arrival a1 args a2 →
      ∀ pre post info st, SymCode.into (R.symbolic src) q = .continuation point pre info post →
      R.stateAt src point = some st → ActsTaken (R.setting src) st pre arrival a1 earlier args →
      ∀ params result v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result →
      ReturnArgs (R.setting src) (st.applyAll pre) info v params →
      TargetsBelow body.row (st.applyAll pre) info v a1

end Kernel.ReferentVersions
