import Whitefoot.SafetyProof.SourceFirst

namespace Probe.FirstHostOperands
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The nonwaiting branch of FirstInputs at its actual launch and row cut. -/
theorem fromSource {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u => ¬ Race u.trace ∧ Prior u) m)
    (formed : SitesFormed (R.code src))
    (members : ViewsHaveTheirMembers (R.code src) (R.judges src) (R.views src))
    (decls : DeclarationsAgree R src) (agree : HostArgumentsAgree R src env start)
    {ms : Nat → Machine SourcePt} {p j : Nat} (run : RunTo (R.started src start received) env ms p)
    (last : ms p = m) (post : ms (j+1) = b)
    {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) b st g es cs q)
    (layers : Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y)
    (edge : Edge (R.started src start received) env (R.judges src) (R.views src) m (ms j) b st.id y k)
    (birth : BirthValues w src start received run L)
    (proved : (R.judges src).obligations
      ((viewsAt (R.started src start received) (R.views src) m k.origin k.site).member k.index) = .proved)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args dest ps next t events}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act) b.store
      (.finish (.host fn args false dest ps next)) t events) :
    SourceOperands R src (ms j).store g child f t (.finish (.host fn args false dest ps next)) :=
  Kernel.MemberEntry.sourceHostOperands w accepted base names past formed members decls agree
    run last post L batch layers edge birth proved lookup frames path

#print axioms fromSource

end Probe.FirstHostOperands
