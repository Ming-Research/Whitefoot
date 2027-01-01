module

public import Whitefoot.DescribeProof.HeldReferences.JoinInputs
public import Whitefoot.DescribeProof.SavedPlaces.CarriedNames
public import Whitefoot.StateProof.Header.TargetLocations
public import Whitefoot.StateProof.Identities

/-! # The locations and versions a join takes from its input [REF-1, STATE-3] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.JoinCovered StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {j : String} {fork : State σ} {inputs : List (State σ)}
  {i k : Nat} {S first J : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- More conditions on a path leave the locations of the other. -/
theorem locations_more (wf : S.WellFormed = true) {t t' : RefTarget} {y : String} (has : S.has y = true)
    (choice : t'.choice = t.choice) (cond : ∀ l ∈ t.cond, l ∈ t'.cond) :
    S.locationsOf t y ⊆ S.locationsOf t' y := by
  apply Locations.filtered_mono (f := State.onTargetPath t) (g := State.onTargetPath t') wf has
  intro u ok
  simp only [State.onTargetPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok ⊢
  exact ⟨ok.1.trans choice.symm, fun l h => cond l (ok.2 l h)⟩

/-- Another target of the same root and the same source: one below it, one a
join gives a further condition, or one with no source, as a header saves. -/
theorem Sourced.target (wf : S.WellFormed = true) {t t' : RefTarget} {g : Held} (n : Sourced S v a t g)
    (root : t'.root = t.root)
    (cap : ∀ y below, t'.capture = .element y below → (∃ way, t.capture = .element y way) ∧
      t'.choice = t.choice ∧ ∀ l ∈ t.cond, l ∈ t'.cond) : Sourced S v a t' g := by
  refine ⟨by rw [root]; exact n.1, fun y below eq => ?_⟩
  obtain ⟨⟨way, old⟩, choice, cond⟩ := cap y below eq
  obtain ⟨h, has, value, some_, under, ev, ver, names⟩ := n.2 y way old
  rw [root]
  exact ⟨h, has, value, some_, under, ev, ver, names.weaken (locations_more wf has choice cond) (fun _ h => h)⟩

/-- Reading the version of the referent in the joined state gives the
value of the old node in that state, whether or not it got a new name. -/
theorem joined_version (take : Take j fork inputs i k S first J v)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (root ev : String) (old : S.rootVer root = some ev) :
    ∃ y, J.rootVer root = some y ∧ J.tyOf y = J.tyOf ev ∧
      contentIn (evalAll σ v J) y = contentIn (evalAll σ v J) ev := by
  obtain ⟨y, ver⟩ := join_retains take common root ev (mem_of_lookup _ old)
  obtain ⟨z, found, type, which⟩ := join_input take (rv := (root, y)) (mem_of_lookup _ ver)
  obtain rfl := Option.some.inj (old.symm.trans found)
  refine ⟨y, ver, type, ?_⟩
  rcases which with same | ⟨_, ins, ty, input, node⟩
  · exact congrArg (contentIn (evalAll σ v J)) same
  · exact (node_content take.jwf v node).trans (joined_content J v (evalAll σ v J) y ty take.took input)

end Kernel.DescribeProof.SavedPlaces
