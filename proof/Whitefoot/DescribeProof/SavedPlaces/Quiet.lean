import Whitefoot.DescribeProof.SavedPlaces.Entering
import Whitefoot.DescribeProof.HeldReferences.Known
import Whitefoot.StateProof.Header.Locations

/-!
# Keeping the names of places when only reads and facts are added

The choices of targets and the contents used by each location read
only the older nodes. The capture of a formal root is one such node.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderArrived

variable {σ : StateSetting} {S T : State σ} {u w : SValuation} {a : ArrivalAt σ}

theorem incoming_eq {r x : String} (hx : S.rootVer r = some x) :
    incomingTargets S u r = (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u S)) := by
  unfold incomingTargets
  rw [hx, show (some x).toList.flatMap (S.targetsVia u.holds S.nodes.length) =
    S.targetsVia u.holds S.nodes.length x from List.append_nil _]
  exact via_selected S u _ _ x

/-- A shared version selects the same targets even if the two bindings differ. -/
theorem incoming_shared (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S u w) (took : w.took = u.took)
    {r s x : String} (old : S.rootVer r = some x) (now : T.rootVer s = some x) :
    incomingTargets T w s = incomingTargets S u r := by
  have hx : S.has x = true := has_of_isVer (wf_rootVer wf (r, x) (mem_of_lookup _ old))
  rw [incoming_eq old, incoming_eq now, ClauseReads.targets_in wf wt sub hx]
  exact List.filter_congr fun t ht => ClauseReads.selected_alike wf wf wt (fun _ h => h) sub keeps took
    (Extend.targetsOf_ok (Extend.wellFormed_iff.1 wf) _ _ t ht)

theorem NamedReference.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S u w) (place : w.place = u.place)
    {x root : String} {g : Held} (hx : S.has x = true) (n : NamedReference S u a x root g) :
    NamedReference T w a x root g := by
  obtain ⟨ev, ver, names⟩ := n
  have he : S.has ev = true := has_of_isVer (wf_rootVer wf (root, ev) (mem_of_lookup _ ver))
  have sub := quiet.adds.nodes
  have content : ∀ {y}, S.has y = true → contentIn (evalAll σ w T) y = contentIn (evalAll σ u S) y :=
    fun h => ClauseReads.content_shared wf wf wt (fun _ h => h) sub keeps h
  have parent : (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ u S)) := by
    cases hp : S.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, formal, _, rfl⟩ := projection_formal hp
      exact content (has_of_isVal (wf_known wf (root, d) (known_of_formal formal)).2)
  refine ⟨ev, (quiet.rootVer root).trans ver, ?_⟩
  rw [Locations.locations_in wf wt sub hx, quiet.projectionOf, place, parent,
    tyOf_cases wf wt sub (.inl he), tyOf_cases wf wt sub (.inl hx)]
  unfold contentValue rootContent
  rw [content he, quiet.formal?]
  exact names

theorem PlacesNamed.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : w.place = u.place) (n : PlacesNamed S u a) : PlacesNamed T w a := by
  intro r x now known ref p at_ live t one g held
  have old := (quiet.rootVer r).symm.trans now
  have hx : S.has x = true := has_of_isVer (wf_rootVer wf (r, x) (mem_of_lookup _ old))
  rw [HeldReferences.known_in wf wt quiet.adds.nodes hx] at known
  rw [tyOf_cases wf wt quiet.adds.nodes (.inl hx)] at ref
  rw [incoming_shared wf wt quiet.adds.nodes keeps took old now] at one
  exact (n r x old known ref p at_ live t one g held).quiet wf wt quiet keeps place hx

end Kernel.DescribeProof.SavedPlaces
