module

public import Whitefoot.DescribeProof.HeldReferences.Runs
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.RootKeys.AtRead

/-!
# Key sets through the execution of an activation (part L8)

The function of the current point supplies the source fixing relation.
At a step or return the point changes, and at settlement only the arrival
changes. The same induction thus covers a new iteration of a loop, a
waiting frame and a call completed in the current row.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open KnownReferents HeldReferences

variable {R : Reader} {src : SourceProgram} {G : SourceFn → KnownReferents.Fixes}

theorem Paths.runKeeps (D : Paths R src G) (covered : StepStaysCovered)
    (sound : DerivesSound (R.setting src) (R.derives src))
    (s : StrandId) (act : ActId) (ms : List (Machine SourcePt)) :
    RunKeeps R src s act ms (ByFunction R src G) where
  entry := fun _ _ _ into arrival _ => here_iff.mp (D.first into arrival)
  along := fun _ _ _ _ _ _ _ move _ ih => here_iff.mp (D.step (here_iff.mpr ih) move)
  returned := fun _ _ _ _ _ _ _ _ _ _ back _ ih => here_iff.mp (D.returned (here_iff.mpr ih) back)
  settles := fun _ _ _ _ trace settled _ took _ ih =>
    here_iff.mp (D.settled covered sound (here_iff.mpr ih) (traced_run trace) settled took)

/-- The function walks are the source part of #2193. They distinguish a
declaration of a fixed binding from any act that leaves its version alone. -/
theorem rootKeysKept_of_walks
    (walks : ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src → StateLaws (R.setting src) →
      ∀ f ∈ (R.source src).fns, FnWalks (sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src) f)
        (R.params src) (R.stateParams src) (R.source src) f) : RootKeysKept := by
  intro covered _ _ _ _ _ R w permits src env start received h _ m prior _
  have D := source_paths h.accepts h.reads h.laws (walks R src h.accepts h.reads h.laws)
  exact D.keeps fun s act _ _ _ standing =>
    standing_keeps (D.runKeeps covered h.sound s act (m :: prior)) standing

/-- The source supplies the walks at both ordinary and post-call reads. -/
theorem rootKeysKept : RootKeysKept := rootKeysKept_of_walks source_walks

end Kernel.DescribeProof.RootKeys
