import Whitefoot.SafetyProof.SourceFirst

namespace Probe.FirstHostOperands
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The original input list does not constrain the ownership node map.
Only BirthValues mentions the witness. The same run, cut, declarations
and other premises can therefore accompany this empty node map. -/
theorem emptyNode {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    (w : Witness R) (_accepted : R.Accepts src) (_base : R.TrustedBase permits src env start)
    (_names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (_past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (_formed : SitesFormed (R.code src))
    (_members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (_decls : DeclarationsAgree R src) (_agree : HostArgumentsAgree R src env start)
    {ms : Nat → Machine SourcePt} {p j : Nat} (run : RunTo (R.started src start received) env ms p)
    (_last : ms p = m) (_post : ms (j+1) = b)
    {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (_batch : SourceBatch (R.started src start received) (ms j) b st g es cs q)
    (_layers : Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y)
    (_edge : Edge (R.started src start received) env (R.judges src) (R.views src) m (ms j) b st.id y k)
    (birth : BirthValues w src start received run L)
    (_proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved)
    (_lookup : b.strand? y = some child) (_frames : child.frames = [f])
    {fn args dest ps next t events}
    (_path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps next)) t events) :
    ∃ w' : Witness R, BirthValues w' src start received run L ∧
      ∀ pt i j, w'.nodeOf pt ≠ some (i,j) := by
  let erased : Witness R := { w with nodeOf := { w.nodeOf with node := fun _ => none } }
  refine ⟨erased, ?_, fun _ _ _ eq => by cases eq⟩
  refine ⟨birth.accepted, birth.permitted, birth.installed, birth.child, birth.source,
    birth.statement, birth.iteration, ?_⟩
  intro x v prior rest _ _ c a place used
  obtain ⟨_, _, _, _, _, node, _⟩ := used.1
  cases node

#print axioms emptyNode

end Probe.FirstHostOperands
