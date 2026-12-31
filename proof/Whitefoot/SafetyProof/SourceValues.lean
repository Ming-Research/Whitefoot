module

public import Whitefoot.SafetyProof.SourceBirth
public import Whitefoot.SafetyProof.LaunchCopies
public import Whitefoot.SafetyProof.LaunchCapture

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {permits : HostPermits} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}

/-- Keep the prefix, every enclosing launch, and the suffix to the
endpoint of this MemberStart. The local input obligations refer to the
starter and its history, before the selected batch was installed. -/
theorem sourceValues (w : Witness R) (accepted : R.Accepts src)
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
        SourceBatch (R.started src start received) (ms j) b st g es cs q ∧
        BirthValues w src start received run L ∧
        ∀ i cl, cs[i]? = some cl → b.store.root? (copyPlace (y,0) i).root = cl.family.initialCopy := by
  have prior : PrefixInduction.Before (R.started src start received) env
      (fun u => ¬ Race u.trace ∧ Prior u) m := by
    intro u v choice reach step rest
    obtain ⟨free, plain, live, counted⟩ := past u v choice reach step rest
    exact ⟨free, plain, live, counted⟩
  obtain ⟨u,s,edge⟩ := (sourceBirth w accepted base names prior birth).2.launch
  obtain ⟨ms,p,j,run,last,lt,cut,post⟩ := edge.history
  obtain ⟨layers,st,g,es,cs,q,_,L,batch⟩ := edge.indexed ms p j run last lt cut post
  subst u
  refine ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,
    launchValues w accepted base run L (inputs ms p j run last post st g es cs q L), ?_⟩
  intro i cl lookup
  have copy := batch.batch.copies k.index _ (List.getElem?_eq_getElem L.index) i cl lookup
  rw [L.id]
  exact copy.trans (batch.initial cl (List.mem_of_getElem? lookup))

#print axioms sourceValues

end Kernel.MemberEntry
