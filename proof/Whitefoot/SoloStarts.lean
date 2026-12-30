import Whitefoot.SiteWithdrawal
import Whitefoot.DescribeProof.CallEdges
import Whitefoot.DescribeProof.StartEdges
import Whitefoot.DescribeProof.Forms.Coded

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

end Kernel.SiteWithdrawal
