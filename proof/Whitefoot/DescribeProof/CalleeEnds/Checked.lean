module

public import Whitefoot.DescribeProof.CalleeEnds.Derived
public import Whitefoot.DescribeProof.ClauseReads.Declared
public import Whitefoot.DescribeProof.EntryArrivals
public import Whitefoot.DescribeProof.Operations
public import Whitefoot.DescribeProof.PointEdges

/-!
# What acceptance derived at a callee's exit (part L8, #2189)

The continuation and the exit judgment use the same declaration, including
at the join of a started call. This identifies both the numbering of the
variants and the type invariants among the obligations of this exit.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open ClauseReads StateProof

variable {σ : StateSetting}

private theorem all_derived {sig : EntrySig σ} {derives : State σ → Obligation → Bool}
    {asked : Obligation → State σ} {os : List Obligation} (ok : firstExitRefused sig derives asked os = []) :
    ExitDerived sig derives asked os := by
  unfold firstExitRefused at ok
  cases found : (ExitOccurrence.ofList os).find? (fun o => !o.derived sig derives asked) with
  | some o => rw [found] at ok; cases ok
  | none =>
    intro o ho
    simpa using List.find?_eq_none.1 found o ho

variable {R : Reader} {src : SourceProgram} {f : SourceFn} {sig : EntrySig (R.setting src)}
  {info : CallInfo (R.setting src)}

theorem checked_signature (accepts : R.Accepts src) (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (entry : (R.stateParams src).entry f = some sig)
    (given : DeclaredInfo (R.stateParams src) info) (callee : info.callee = f.name) :
    info.callee = sig.fn ∧ EntryFrame.Entered sig info ∧
      info.contract = sig.contract ∧ RouteNamesApart (R.setting src) info.contract := by
  obtain ⟨d, declared, contract, ctx, -⟩ := given
  rw [callee] at declared
  obtain ⟨_, he, name, -⟩ := reads.entry f hf
  rw [entry] at he
  cases he
  obtain ⟨_, he, -, hc, params, -⟩ := reads.declared f hf d declared
  rw [entry] at he
  cases he
  have same := contract.trans hc
  refine ⟨callee.trans name.symm, ⟨EntryRows.entry_formed accepts reads hf entry, ?_,
    congrArg Contract.params same, congrArg Contract.requires same, ?_⟩, same, ?_⟩
  · rw [ctx, params]
  · rw [ctx]
    exact reads.required f hf sig d entry declared
  · rw [contract]
    exact reads.routeNames _ _ declared

theorem checked_exit (accepts : R.Accepts src) (reads : R.Reads src) (hf : f ∈ (R.source src).fns)
    (entry : (R.stateParams src).entry f = some sig)
    (given : DeclaredInfo (R.stateParams src) info) (callee : info.callee = f.name)
    (contract : info.contract = sig.contract)
    {x : ExitPoint (R.setting src)} (hx : x ∈ (R.symbolic src).exits) (fn : x.point.fn = f.name)
    {st : State (R.setting src)} (hs : R.stateAt src x.point = some st) (wf : st.WellFormed = true) :
    st.readsVal (st.canon x.value) = true ∧
      ExitDerived sig (R.derives src) (exitState sig st (st.canon x.value))
        (owedAtExit sig.contract x.info false (fun rt => ((R.setting src).variants info.resultTy).bind
          (indexIn rt.variant)) ++ invariantsOwedAtExit info) := by
  obtain ⟨d, declared, -, ctx, ty⟩ := given
  rw [callee] at declared
  have judged := accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  have exits := judged.1.1.1.1.2
  unfold exitRejections at exits
  have ok := refusedAt_nil (List.flatMap_eq_nil_iff.1 exits x hx)
  dsimp only at ok
  unfold Reader.stateAt at hs
  rw [hs, fn, Formed.found_fn reads hf, Option.bind_some, entry, declared] at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next h =>
    have read : st.readsVal x.value = true := by simpa using h
    have canon := Growing.canon_of_has wf (has_of_isVal (x := st.canon x.value) read)
    constructor
    · unfold State.readsVal
      rw [canon]
      exact read
    · unfold invariantsOwedAtExit CallInfo.carriedPosts
      rw [ty, ctx, contract]
      exact all_derived ok

end Kernel.DescribeProof.CalleeEnds
