import Whitefoot.DescribeProof.CallWriteApart

/-!
# The parameter contributing a continuation write
-/

namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {st : State σ}

/-- Keep the parameter of the selected target even if several formal
parameters happen to select the same physical place. This is the node's
own contribution, separate from any effects of the callee. -/
theorem continuation_contribution {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
    {o : OverlapAt R.BodyTy} {q : SPt} {before after first rest : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {initial state : State (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args)
    {ref path kind ver} (cut : after = first ++ .through ref path kind ver :: rest)
    (atCut : state = (callContinuation (R.setting src) (initial.applyAll before) info).applyAll first)
    {u : SValuation} {t : RefTarget} {d : FormalReads}
    (only : (state.targetsOf state.nodes.length ref).filter
      (RefTarget.selected u (evalAll (R.setting src) u state)) = [t])
    (formal : state.formal? t.root = some d) :
    ∃ p ∈ view.written n, p.root = .refParam d.parameter ∧
      ∃ pair ∈ state.targetSteps t path, p.isAt pair.1 pair.2 = true := by
  subst state
  have transfer := continuation_transfer at_
  obtain ⟨_, _, _, _, listed⟩ := h.writes _ _ _ transfer g.point rfl i j node.node
  unfold writtenPaths at listed
  rw [node.view, cut] at listed
  have one := listed_at_cut first listed
  rw [Act.writeListed, Bool.and_eq_true] at one
  exact selected_contribution one.2 only formal

end Kernel.DescribeProof.Returns
