module

public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.HeldReferences.QuietArrival
public import Whitefoot.DescribeProof.SavedPlaces.EntriesRead
public import Whitefoot.DescribeProof.SavedPlaces.LocatedTransfers

/-! # Earlier entry selections during argument evaluation [PRE-1, STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Growing StateProof.Extend SavedPlaces HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {x : String} {g : Held}

/-- Keep the actual captured range, including its selectors, together with
the unique target chosen under the argument valuation. -/
def SelectedOperand (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) (g : Held) : Prop :=
  ∃ t, (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S)) = [t] ∧
    LocatedSelection S v a x t g

theorem SelectedOperand.within {r ver : String} {t : RefTarget}
    (n : SelectedOperand S v a (S.canon r) g) (laws : StateLaws σ) (wf : S.WellFormed = true)
    (cover : CoversUnder σ S a v)
    (one : (S.targetsOf S.nodes.length (S.canon r)).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    (version : S.rootVer t.root = some ver) :
    SourceWithin S v (S.writeSource (S.locationsOf t) t.root (S.canon r)) ver := by
  obtain ⟨_, chosen, loc⟩ := n
  exact located_argument laws wf cover loc chosen one version

theorem SelectedOperand.quiet (n : SelectedOperand S v a x g)
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (q : Extend.Quiet S T) (keeps : KeepsInputs S v w)
    (took : w.took = v.took) (place : w.place = v.place) :
    SelectedOperand T w a x g := by
  obtain ⟨t, chosen, loc⟩ := n
  refine ⟨t, ?_, loc.quiet wf wt q keeps place⟩
  rw [ClauseReads.targets_in wf wt q.adds.nodes (Iterations.has_of_content loc.1)]
  exact (List.filter_congr fun y hy => ClauseReads.selected_alike wf wf wt (fun _ h => h)
    q.adds.nodes keeps took (targetsOf_ok (wellFormed_iff.1 wf) _ _ y hy)).trans chosen

/-- Each later operand can supply fresh inputs and make a selection of its own.
Follow the earlier selection through the particular witnesses of this run. -/
theorem SelectedOperand.after_quiet (laws : StateLaws σ) {acts : List (Act σ)}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out)
    (wf : S.WellFormed = true) (formed : S.actsFormed acts = true)
    (quiet : ∀ z ∈ acts, z.quiet = true)
    (here : ∀ u, prior u → CoversUnder σ S a u → SelectedOperand S u a x g) :
    ∀ u, out u → CoversUnder σ (S.applyAll acts) b u → SelectedOperand (S.applyAll acts) u b x g := by
  induction acts generalizing S a prior with
  | nil => cases taken; exact here
  | cons z zs ih =>
    obtain ⟨c, _, origin, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp (show (z.formedIn S &&
      (S.perform z).actsFormed zs) = true from formed)
    have still := quiet z List.mem_cons_self
    obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) z first still
    refine ih rest well.wellFormed later (fun y h => quiet y (List.mem_cons_of_mem _ h)) ?_
    intro u hu after
    obtain ⟨v, batch, hv, cover, fresh, act, output⟩ := origin u hu
    have same := quiet_same still act
    subst c
    have keeps : KeepsInputs S v u := by
      intro node mem
      rw [← output.1 node mem, evalAll_supply v S batch fresh]
    exact (here v hv cover).quiet wf well.wellFormed q keeps (after.1.trans cover.1.symm)
      (after.2.1.trans cover.2.1.symm)

end Kernel.DescribeProof.Returns
