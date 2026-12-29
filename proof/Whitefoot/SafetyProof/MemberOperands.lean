import Whitefoot.SafetyProof.SourceValues
import Whitefoot.SafetyProof.MemberFirstRow
import Whitefoot.SafetyProof.MemberBinder

namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
  {g : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  {w : Witness R} {run : RunTo (R.started src start received) env ms p}
  {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}

/-- Recover the selected child and its inherited rights before specializing
to a counted launch. The saved endpoints determine the only possible counter
at every cut where that binding has not been replaced or consumed. -/
theorem firstIteration (values : BirthValues w src start received run L)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q) :
    ∃ child : Strand SourcePt, ∃ f : Frame SourcePt,
      (ms (j+1)).strand? y = some child ∧ child.frames.head? = some f ∧
      f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧
      child.reach.holding = st.reach.holding ∧ child.writes = st.reach.writeHolding ∧
      ∀ site, (R.code src).siteAt g.point = some site → site.form ≠ .run →
        ∃ fn pi lo hi refs inside,
          (R.code src).base.source.fn? site.fn = some fn ∧ posInfo fn site.first = some pi ∧
          g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
          lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2^64 ∧
          ∀ h counter, DescribeProof.RootTypes.Counts fn site.first h → h.counted = some counter →
            let root := Root.binding f.act counter.root
            ∀ row s events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
              (ms (j+1)).store row s events →
              (∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) →
              ∀ z, s.root? root = some (.owned (.int 64 false z)) ↔ z = lo + k.index := by
  obtain ⟨child, look, _, holding, writes, _, _⟩ := childAccess L
  have eq := Option.some.inj (look.symm.trans values.child)
  subst child
  let f := Launch.childFrame g.origin (((ms j).counts g.origin).started + k.index) (es[k.index]'L.index)
  obtain ⟨point, act⟩ := firstFrame (f := f) L batch values.child rfl
  refine ⟨_, f, values.child, rfl, point, act, holding, writes, ?_⟩
  intro site atSite loop
  obtain ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,get,bounds⟩ := values.iteration site atSite loop
  refine ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,?_⟩
  intro h counter counts counted
  dsimp only
  intro row s events path kept z
  rw [untouchedRoot path kept]
  change (ms (j+1)).store.root? (.binding f.act counter.root) = _ ↔ _
  rw [act, countedRoot counts counted pos, get]
  simp [eq_comm]

#print axioms firstIteration

end Kernel.MemberEntry
