module

public import Whitefoot.DescribeProof.Expressions.ExchangeTemporary
public import Whitefoot.DescribeProof.Expressions.ExchangeHistory

/-! # A temporary reference at the first write [REF-2, OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p : Place} {y : Owned} {g : Held} {ref right ver : String} {op : Act σ} {l : PlaceAt}

private theorem all_added {test : SNode σ → Bool} {name : String} {kind : NodeKind} {ty : σ.Ty}
    (ok : test ⟨name,kind,ty⟩ = true) (old : S.nodes.all test = true) :
    (S.addNode name kind ty).nodes.all test = true := by
  unfold State.addNode
  split
  · exact old
  · simp [ok,old]

private theorem unbound_write (made : l.writing right ver = some op)
    (different : S.canon right ≠ S.canon ref)
    (temp : S.temporaryReference (S.canon ref) = true)
    (same : (S.perform op).node? (S.canon ref) = S.node? (S.canon ref)) :
    (S.perform op).temporaryReference (S.canon ref) = true := by
  unfold State.temporaryReference at temp ⊢
  rw [Bool.and_eq_true] at temp ⊢
  refine ⟨by rw [same]; exact temp.1, ?_⟩
  have old := temp.2
  have ne : (S.canon right != S.canon ref) = true := by simp [different]
  unfold PlaceAt.writing at made
  split at made
  · cases made
    simp only [State.perform, State.canonWrite, State.writeThrough]
    generalize List.zipIdx _ = pairs
    generalize S.canon ref = target at old ⊢ ne
    generalize S.canon right = val at ne ⊢
    generalize l.path.canonical S.canon = steps
    generalize S.locationsOf = locs
    generalize S = U at old ⊢
    induction pairs generalizing U with
    | nil => exact old
    | cons head tail ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · split
        · simp only [State.setRoot]
          refine all_added rfl (all_added ?_ old)
          cases h : U.projectionOf head.1.root <;>
            cases (head.1.capture == Capture.plain) <;> simp [State.writeVersion,h] <;> simpa using ne
        · exact old
      · exact old
  · obtain ⟨root,_,rfl⟩ := Option.map_eq_some_iff.1 made
    simp only [State.perform, State.canonWrite, State.write]
    split
    · split
      · simp only [State.setRoot,State.addNode]
        split
        · exact old
        rw [List.all_cons,Bool.and_eq_true]
        refine ⟨?_,old⟩
        cases l.path.canonical S.canon <;> cases h : S.projectionOf root <;> simp only [State.writeVersion,h,ne]
      · exact old
    · exact old

/-- A first write stores an owned value, so it cannot bind the reference. -/
theorem exchange_temporary_write (wf : S.WellFormed = true)
    (made : l.writing right ver = some op)
    (saved : contentIn (evalAll σ v S) (S.canon right) = some (.owned y))
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (refers : g.targets.isNone = false)
    (temp : S.temporaryReference (S.canon ref) = true)
    {root old : String} {ty : σ.Ty} {base : Place} {steps : Path}
    (write : Writes.Wrote S (S.perform op) a w root old ty base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) :
    (S.perform op).holdersOf ref = [] ∧ referenceValid (S.perform op) b w ref = true := by
  have ne : S.canon right ≠ S.canon ref := by
    intro eq
    rw [eq,content] at saved
    cases Option.some.inj saved
    cases refers
  have has_ := Iterations.has_of_content content
  have now : (S.perform op).temporaryReference ((S.perform op).canon ref) = true := by
    rw [write.rooted.canon]
    exact unbound_write made ne temp (node?_cases wf write.wf.wellFormed write.rooted.adds.nodes (.inl has_))
  refine ⟨holder_kept now,Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨now,?_⟩))⟩
  rw [write.rooted.canon,write.same.content _ has_,memo,content]
  rfl

end Kernel.DescribeProof
