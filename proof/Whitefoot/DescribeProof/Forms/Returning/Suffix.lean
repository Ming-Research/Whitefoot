module

public import Whitefoot.DescribeProof.Forms.ArmEdges
public import Whitefoot.DescribeProof.Forms.Returning.Direct

/-!
# Stops after the arguments or results have been computed (#2124)

An operation stop cannot come from passing completed arguments to a
target, writing completed results or choosing the return control. These
claims allow arbitrary stores and records left by operand evaluation.
-/

@[expose] public section


namespace Kernel.FormsProof.ReturnSuffix

variable {P : Type} {r : StrandReach} {u : Store} {acc : List RowEvent}

abbrev Quiet (r : StrandReach) (row : Row P) (u : Store) (acc : List RowEvent) : Prop :=
  Does r (fun _ _ _ => True) False row u acc

private theorem passing : ∀ {ps : List (String × PassMode)} {hs : List Held} {why : String},
    passArgs ps hs = .error why → stuckOwner why ≠ some .operations
  | [], [], _, h => by cases h
  | [], _ :: _, _, h => by cases h; decide +kernel
  | _ :: _, [], _, h => by cases h; decide +kernel
  | (_, mode) :: ps, v :: hs, _, h => by
    rw [passArgs] at h
    split at h
    · rename_i rest
      cases h
      exact passing rest
    · split at h <;> cases h <;> decide +kernel

theorem target (mk : SourcePt → List Passed → P) (t : CallTarget) (hs : List Held)
    (dest : Place) (resume : Option P) : Quiet r (enterTarget mk t hs dest resume) u acc := by
  unfold enterTarget withPassed
  split
  · cases resume with
    | none => exact does_outside normalExit_apart
    | some next =>
      dsimp only
      split
      · exact does_finish trivial
      · split
        · split
          · exact does_finish trivial
          · exact does_outside (by decide +kernel)
        · exact does_finish trivial
  · exact does_outside (passing (by assumption))

theorem leaving (mk : SourcePt → List Passed → P) (prm : RowParams) (fn : SourceFn)
    (a : ActId) (pos : SPos) (ph : Nat) (names : List String) (dst : Option Arrival) :
    Quiet r (edge mk prm posInfo fn a pos ph names dst) u acc := by
  unfold edge
  split
  · exact does_outside normalExit_apart
  · dsimp only
    split <;> exact does_finish trivial

theorem written {next : Row P} (rest : ∀ t events, Quiet r next t events)
    (p : Place) (h : Held) : Quiet r (.write p h next) u acc :=
  does_writes_nowhere rest [(p, h)] u acc

theorem returning (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (a : ActId) (s : Tree) (hs : List Held) :
    Quiet r (returningRow prm src fn pt a s hs) u acc := by
  unfold returningRow
  split
  · exact does_outside count_apart
  split
  · apply does_writes_nowhere
    intro t records
    split <;> exact leaving _ _ _ _ _ _ _ _
  split
  · exact does_writes_nowhere (fun _ _ => does_finish trivial) _ _ _
  split
  · split
    · exact does_finish trivial
    · exact does_outside reference_apart
  · exact does_writes_nowhere (fun _ _ => does_finish trivial) _ _ _

end Kernel.FormsProof.ReturnSuffix
