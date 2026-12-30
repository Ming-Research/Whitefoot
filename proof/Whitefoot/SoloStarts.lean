import Whitefoot.SiteWithdrawal
import Whitefoot.DescribeProof.CallEdges
import Whitefoot.DescribeProof.StartEdges
import Whitefoot.DescribeProof.Forms.Coded
import Whitefoot.StateProof.Call
import Whitefoot.StateProof.CallWrites
import Whitefoot.StateProof.Extend
import Whitefoot.StateProof.ReadMap

/-! # Started calls in a solo member [WAIT-3, PAR-1]

A start's argument list survives withholding unchanged. Recover the
source edge that produced it to rule out a row in that list. -/

namespace Kernel.SiteWithdrawal

open DescribeProof.Formed

private theorem built {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (f : SourceFn) (settled : List (SPt × HeaderInfo))
    {p : SPt} {acts : List (Act σ)} {info : CallInfo σ}
    (listed : (p, acts, info) ∈ (buildFn prm sp src f settled).starts) :
    ArgumentActs acts := by
  obtain ⟨e, live, _, started⟩ := DescribeProof.CallEdges.starts_edge listed
  obtain ⟨caller, rd, fuel, t, launch, result, site, h⟩ :=
    (start_edge (live_at prm sp src f live).1 started).read
  unfold startCall at h
  obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨decl, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨before, call⟩, made, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold callInfoOf at made
  exact (call_evaluates (atoms_evaluate rd fuel) made).1

theorem atomic_site (prm : RowParams) (src : Source) (f : SourceFn) :
    AtomicStarts (siteSym prm src f) := by
  let sp := siteStateParams src prm
  have same : ∃ hs, (siteSym prm src f).starts = (buildFn prm sp src f hs).starts := by
    change ∃ hs, (settledFn prm sp src (stepBound f) f).starts = (buildFn prm sp src f hs).starts
    unfold settledFn
    dsimp only
    split
    · exact ⟨[], rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨[], rfl⟩
  obtain ⟨hs, eq⟩ := same
  intro p acts info listed n r args ty mem
  rw [eq] at listed
  have impossible : false = true := built prm sp src f hs listed (.row n r args ty) mem
  cases impossible

private theorem enter_starts {src : Source} (fn : String) (c : SrcCode (siteStateSetting src))
    (m : SoloMember) : (enterAlone src fn c m).starts = c.starts := by
  have original : (m.code fn c).starts = c.starts := by
    cases m with
    | iteration => rfl
    | statement => unfold SoloMember.code; split <;> rfl
  unfold enterAlone
  split
  · exact original
  · unfold SrcCode.without
    split <;> exact original

theorem atomic_solo (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) :
    AtomicStarts (soloCode prm src f path) := by
  have keep (ms : List SoloMember) (c : SrcCode (siteStateSetting src)) :
      (ms.foldl (enterAlone src f.name) c).starts = c.starts := by
    induction ms generalizing c with
    | nil => rfl
    | cons m rest ih => rw [List.foldl_cons, ih, enter_starts]
  unfold AtomicStarts soloCode
  rw [keep]
  exact atomic_site prm src f

theorem stable_solo (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (m : SoloMember) :
    let c := soloCode prm src f path
    let more := m.refuses src f.name c (m.withheld src f.name c)
    more.rows = [] ∧ more.calls = [] :=
  stable_of_atoms m f.name _ (atomic_solo prm src f path)

#print axioms stable_solo

private theorem projected_formed {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    (formed : info.formedIn st = true) : info.withoutPosts.formedIn st = true := by
  simp only [CallInfo.formedIn, Bool.and_eq_true] at formed ⊢
  refine ⟨?_, ?_, formed.2.2⟩
  · have args := formed.1
    simp only [CallInfo.withoutPosts, CallInfo.argumentsFormed, Bool.and_eq_true] at args ⊢
    obtain ⟨⟨⟨⟨⟨⟨before, _⟩, site⟩, fresh⟩, own⟩, aliases⟩, nodes⟩ := args
    exact ⟨⟨⟨⟨⟨⟨before, rfl⟩, site⟩, fresh⟩, own⟩, aliases⟩, nodes⟩
  · unfold CallInfo.clausesFormed
    rw [Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.mpr ?_⟩
    rintro ⟨x, c, k⟩ member
    have none := info.withoutPosts_carried
    unfold CallInfo.carriedPosts at none
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at none
    have absent : ¬ (k == PlaceKind.postcondition) = true := none _ member
    simp only [bne, Bool.eq_false_iff.mpr absent, Bool.not_false, Bool.true_or]

/-- Compare the arguments in the projected signature. The row, operands
and writes are unchanged. No read of a dropped clause is needed. -/
theorem return_without_posts {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {a b : ArrivalAt σ} {v : SValuation} {args : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b args result)
    (apart : callCompared σ st info.withoutPosts v a.store args = true)
    (passed : ReturnArgs σ st info v args) (typed : ResultEntry σ info result) :
    ∃ w, CoversUnder σ (callContinuation σ st info.withoutPosts) b w ∧ KeepsInputs st v w ∧
      contentIn (evalAll σ w (callContinuation σ st info.withoutPosts)) info.result = some result.held ∧
      CallInputs st info b w := by
  obtain ⟨same, _, untouched, targets, shown, kept, _, store, constants, ran, agrees⟩ := returned
  have projected : CallReturned σ st info.withoutPosts v a b args result := by
    refine ⟨same, apart, untouched, targets, shown, kept, ?_, store, constants, ran, agrees⟩
    intro s tag clause
    rw [info.withoutPosts_clauses] at clause
    cases clause
  refine StateProof.callContinuationCovered_of readMapMeans callWritesCovered
    (StateProof.callReadMapAgrees_of transfersExtend tableReads)
    σ st info.withoutPosts a b v args result laws wf (projected_formed formed) cover projected
    passed typed ?_ ?_
  · intro e member
    change e ∈ ([] : List Ensures) at member
    cases member
  · intro s member
    rw [info.withoutPosts_carried] at member
    cases member

#print axioms return_without_posts

end Kernel.SiteWithdrawal
