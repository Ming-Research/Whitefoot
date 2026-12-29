import Whitefoot.SafetyProof.SourceValues
import Whitefoot.SafetyProof.MemberFirstRow
import Whitefoot.SafetyProof.MemberBinder

namespace Probe.MemberOperands
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- Both cuts use the same indexed launch. The counter is read from the
qualified root at the current cut, even if another root changed. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {permits : HostPermits} (w : Witness R) (accepts : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u =>
      ¬ Race u.trace ∧ StorePlain u.store ∧ StoredHandlesLive u ∧ HandlesCountedIn u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (inputs : ∀ ms p j, ∀ run : RunTo (R.started src start received) env ms p,
      ms p = m → ms (j+1) = b → ∀ st g es cs q,
      ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
      LaunchInputs w src start received run L) :
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        BirthValues w src start received run L ∧
        ∃ child : Strand SourcePt, ∃ f : Frame SourcePt,
          b.strand? y = some child ∧ child.frames.head? = some f ∧
          f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧
          child.reach.holding = st.reach.holding ∧ child.writes = st.reach.writeHolding ∧
          ∀ site, (R.code src).siteAt g.point = some site → site.form ≠ .run →
            ∃ fn pi lo hi refs inside,
              (R.code src).base.source.fn? site.fn = some fn ∧ posInfo fn site.first = some pi ∧
              g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
              lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2^64 ∧
              ∀ h counter, DescribeProof.RootTypes.Counts fn site.first h → h.counted = some counter →
                let root := Root.binding f.act counter.root
                b.store.root? root = some (.owned (.int 64 false (lo + k.index))) ∧
                ∀ row s events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
                  b.store row s events →
                  (∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) →
                  ∀ z, s.root? root = some (.owned (.int 64 false z)) ↔ z = lo + k.index := by
  obtain ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,values,copies⟩ :=
    sourceValues w accepts base names (received := received) past birth inputs
  subst b
  obtain ⟨child,f,look,top,point,act,holding,writes,iterations⟩ := firstIteration values batch
  refine ⟨ms,p,j,run,last,rfl,layers,st,g,es,cs,q,L,values,child,f,look,top,point,act,holding,writes,?_⟩
  intro site atSite loop
  obtain ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,low,high,zero,bound,get⟩ :=
    iterations site atSite loop
  refine ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,low,high,zero,bound,?_⟩
  intro h counter counts counted
  have read := get h counter counts counted
  exact ⟨(read _ _ _ .entry (by simp [RowEvent.accesses]) _).mpr rfl, read⟩

end Probe.MemberOperands
