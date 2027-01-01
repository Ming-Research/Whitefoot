module

public import Whitefoot.DescribeProof.SavedPlaces.CarriedSelection
public import Whitefoot.DescribeProof.SavedPlaces.Entering
public import Whitefoot.DescribeProof.HeldReferences.Known
public import Whitefoot.DescribeProof.HeldReferences.Next
public import Whitefoot.StateProof.Header.Locations
public import Whitefoot.DescribeProof.ClauseReads.Selected

/-!
# Keeping the names of places when only reads and facts are added

The choices of targets and the contents used by each location read
only the older nodes. The capture of a formal root is one such node.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.HeaderArrived StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {u v w : SValuation} {a b : ArrivalAt σ}

/-- The same node selects the same targets throughout a quiet extension. -/
theorem selected_shared (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S u w) (took : w.took = u.took)
    {x : String} (hx : S.has x = true) :
    (T.targetsOf T.nodes.length x).filter (RefTarget.selected w (evalAll σ w T)) =
      (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u S)) := by
  rw [ClauseReads.targets_in wf wt sub hx]
  exact List.filter_congr fun t ht => ClauseReads.selected_alike wf wf wt (fun _ h => h) sub keeps took
    (Extend.targetsOf_ok (Extend.wellFormed_iff.1 wf) _ _ t ht)

/-- Renaming the holder needs only inclusion of its locations. Each
place keeps its own witness even if the new name has other targets. -/
theorem NamedReference.rename {t t' : RefTarget} {x y root : String} {g : Held}
    (type : S.tyOf y = S.tyOf x) (locs : S.locationsOf t x ⊆ S.locationsOf t' y)
    (n : NamedReference S u a x root g (S.locationsOf t x)) : NamedReference S u a y root g (S.locationsOf t' y) := by
  obtain ⟨ev, ver, names⟩ := n
  refine ⟨ev, ver, ?_⟩
  rw [type]
  exact names.weaken locs (fun _ h => h)

theorem NamedReference.copied {t : RefTarget} (wf : S.WellFormed = true) {x y root : String} {g : Held}
    (hx : S.has x = true) (hy : S.has y = true) (type : S.tyOf y = S.tyOf x)
    (copy : S.targetsOf S.nodes.length y = S.targetsOf S.nodes.length x)
    (n : NamedReference S u a x root g (S.locationsOf t x)) : NamedReference S u a y root g (S.locationsOf t y) := by
  apply n.rename type
  intro l hl
  rw [Locations.locations_copy t wf hy hx type copy]
  exact hl

theorem NamedReference.joined {t : RefTarget} (wf : S.WellFormed = true) {x y root j : String} {g : Held}
    {ins : List String} {ty : σ.Ty} {i : Nat} (hx : S.has x = true) (type : S.tyOf y = S.tyOf x)
    (node : (⟨y, .ver (.joined j ins), ty⟩ : SNode σ) ∈ S.nodes) (input : ins[i]? = some x)
    (n : NamedReference S u a x root g (S.locationsOf t x)) : NamedReference S u a y root g (S.locationsOf { t with cond := ⟨j, i⟩ :: t.cond } y) :=
  n.rename type (Locations.target_joined wf node hx type input t)

theorem NamedTarget.carried {t : RefTarget} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S u w)
    {x : String} {g : Held} {b : ArrivalAt σ} (hx : S.has x = true)
    (place : w.place t.root = u.place t.root) (formal : T.formal? t.root = S.formal? t.root)
    (store : rootContent T b t.root = rootContent S a t.root)
    (version : ∀ ev, S.rootVer t.root = some ev → ∃ y, T.rootVer t.root = some y ∧
      T.tyOf y = T.tyOf ev ∧ contentIn (evalAll σ w T) y = contentIn (evalAll σ w T) ev)
    (n : NamedTarget S u a x t g) : NamedTarget T w b x t g :=
  ⟨n.1.carried wf wt sub keeps hx place formal store version, n.2.carried wf wt sub keeps place formal store version⟩

theorem NamedTarget.quiet {t : RefTarget} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S u w) (place : w.place = u.place)
    {x : String} {g : Held} (hx : S.has x = true) (n : NamedTarget S u a x t g) : NamedTarget T w a x t g :=
  ⟨n.1.quiet wf wt quiet keeps place hx, n.2.quiet wf wt quiet keeps place⟩

theorem NamedTarget.copied {t : RefTarget} (wf : S.WellFormed = true) {x y : String} {g : Held}
    (hx : S.has x = true) (hy : S.has y = true) (type : S.tyOf y = S.tyOf x)
    (copy : S.targetsOf S.nodes.length y = S.targetsOf S.nodes.length x)
    (n : NamedTarget S u a x t g) : NamedTarget S u a y t g :=
  ⟨n.1.copied wf hx hy type copy, n.2⟩

theorem PlacesNamed.quiet (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : w.place = u.place) (n : PlacesNamed S u a) : PlacesNamed T w a := by
  intro r x now known ref p at_ live t one g held
  rw [quiet.roots] at now
  have hx : S.has x = true := has_of_isVer (wf_rootVer wf (r, x) now)
  rw [HeldReferences.known_in wf wt quiet.adds.nodes hx] at known
  rw [tyOf_cases wf wt quiet.adds.nodes (.inl hx)] at ref
  rw [selected_shared wf wt quiet.adds.nodes keeps took hx] at one
  exact (n r x now known ref p at_ live t one g held).map (tyOf_cases wf wt quiet.adds.nodes (.inl hx)) fun h => h.quiet wf wt quiet keeps place hx

end Kernel.DescribeProof.SavedPlaces
