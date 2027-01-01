module

public import Whitefoot.DescribeProof.CalleeEnds.Arguments
public import Whitefoot.DescribeProof.CalleeEnds.Produced

/-!
# The end a caller relies on (part L8) [CALL-6]

A self transfer ends its activation, and the call goes on in another. The
symbolic code gives the replaced activation an end of its own: the transfer's
call returns there, though no row of that activation runs again. `LogicalEnd`
says of either kind of end what the guarantee of the callee takes.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof

/-- The activation `act` of the function `fn`, whose frame read `own`, is at an
end of the symbolic code that names the returned values. It reads its reference
parameters in `finish` and `view`, and those its owed clauses read are valid
there. -/
structure LogicalEnd (R : Reader) (src : SourceProgram) (act : ActId) (fn : String)
    (own : ArrivalAt (R.setting src)) (rs : List Owned) (finish : Store) (view : (R.setting src).History) : Prop where
  exit : ∃ x ∈ (R.symbolic src).exits, x.point.fn = fn ∧ ∃ last to_, R.Run src x.point last to_ ∧
    R.EndReadsIn src act fn last own finish view ∧
    (∀ T, R.stateAt src x.point = some T → ∀ ty,
      ((R.stateParams src).declared fn).map (·.resultTy) = some ty → ExitValue T to_ ⟨x.value, x.info⟩ ty) ∧
    ∀ T, R.stateAt src x.point = some T → ∀ v, to_ v → CoversUnder (R.setting src) T last v →
      contentIn (evalAll (R.setting src) v T) (T.canon x.value) = some (.owned (packResults rs))
  valid : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = fn →
    ∀ o, R.OwedAtEnd src sig o → ∀ t ∈ o.rootReads, ∀ x atEntry, t.throughParameter? = some (x, atEntry) →
    x ∈ sig.params.map (·.1) →
    (∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x) →
    R.TargetAtEnd src sig x →
    ∀ p held, own.place x = some p → own.entry.get? p = some held → (∀ w, held ≠ .owned w) →
      (R.setting src).refValid view (.binding act (entryName x)) = true ∧
        ∀ q formed, held = .ref q formed → ((if atEntry then own.entry else finish).get? q).isSome = true

end Kernel.DescribeProof.CalleeEnds
