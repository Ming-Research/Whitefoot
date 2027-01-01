module

public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.OwnWriteApart
public import Whitefoot.DescribeProof.ReferentVersions.SourceRows
public import Whitefoot.OwnProofs.StackCalls

/-!
# The ownership row of a running frame (#2199)

The source node gives the entries for the state's written regions. The
machine gives their separation and the saved arguments they are read from.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.OwnWriteApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat}
  {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}

/-- The two source views have the same row at the node of a ready frame, and
the frame keeps the places of different parameters' entries apart, and the elements of
a parameter's range from being replaced by a write above them. -/
theorem frame_rows (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (node : NodeRow R w src m f i j body fn b n o) :
    (∃ a, body.nodes[j]? = some a) ∧
      (ParameterWritesApart m.store body f.act ∧ ElementsKept m.store body f.act) ∧
      (letI := R.bodyTypes src; o.sameRow fn.boundary.row body.row = true) := by
  letI := R.bodyTypes src
  obtain ⟨live, st, found, _, pend, mode, rest, frames⟩ := ready
  have running : (w.realized src env start received).run.Running m s st f :=
    Realized.run_running.mpr ⟨reach, live, found, pend, mode, rest, frames⟩
  obtain ⟨i', j', body', a, _, point, code, state, inBody⟩ :=
    stateAt_running (h.runsAt free reach).source.1 running
      (fun _ => .inr ⟨trivial, rfl⟩)
  have atNode : w.nodeOf f.point = some (i', j') := point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node.node.symm.trans atNode))
  have atBody : (R.bodies src)[i]? = some body' := code
  obtain rfl := Option.some.inj (node.code.symm.trans atBody)
  refine ⟨⟨_, inBody⟩, ?_, ?_⟩
  · have reached := (h.runsAt free reach).owned.1
    have agree := (h.runsAt free reach).owned.2.agree
    have below := reached.stack running.2.1 running.2.2.1
    rw [frames] at below
    have all := agree.2 running.2.1 s st running.2.2.1
    rw [running.2.2.2.1, frames] at all
    have agrees := (SharesKept.agrees_top agree running frames point code state).1
    have unfrozen := writesNotFrozen rest st.awaited f _ all.2 below _ _ _ point code
    exact ⟨.of_frame agrees unfrozen, .of_frame agrees unfrozen⟩
  · obtain ⟨atFn, _, rfl, rfl⟩ := ViewsProof.viewAt_some node.view
    have here := (Bool.and_eq_true_iff.mp (ViewsProof.functionsAll_at (ViewsProof.clauses h.ownership.views.agree.program).rows node.code atFn)).1
    exact List.all_eq_true.mp here j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp inBody).1)

end Kernel.ReferentVersions
