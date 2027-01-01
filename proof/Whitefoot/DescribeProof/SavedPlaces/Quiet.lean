module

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

/-- The current version can get a new name at a join even when the
binding of the reference itself does not. Use the content of the chosen
input, and keep the entry capture of a projected root. -/
theorem NamedReference.carried {t : RefTarget} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S u w)
    {x root : String} {g : Held} {b : ArrivalAt σ} (hx : S.has x = true)
    (place : w.place root = u.place root) (formal : T.formal? root = S.formal? root)
    (store : rootContent T b root = rootContent S a root)
    (version : ∀ ev, S.rootVer root = some ev → ∃ y, T.rootVer root = some y ∧
      T.tyOf y = T.tyOf ev ∧ contentIn (evalAll σ w T) y = contentIn (evalAll σ w T) ev)
    (n : NamedReference S u a x root g (S.locationsOf t x)) : NamedReference T w b x root g (T.locationsOf t x) := by
  obtain ⟨ev, ver, names⟩ := n
  obtain ⟨y, now, type, same⟩ := version ev ver
  have he : S.has ev = true := has_of_isVer (wf_rootVer wf (root, ev) (mem_of_lookup _ ver))
  have content : ∀ {z}, S.has z = true → contentIn (evalAll σ w T) z = contentIn (evalAll σ u S) z :=
    fun h => ClauseReads.content_shared wf wf wt (fun _ h => h) sub keeps h
  have proj : T.projectionOf root = S.projectionOf root := by
    unfold State.projectionOf
    rw [formal]
  have parent : (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ u S)) := by
    cases hp : S.projectionOf root with
    | none => rfl
    | some c =>
      obtain ⟨d, found, _, rfl⟩ := projection_formal hp
      exact content (has_of_isVal (wf_known wf (root, d) (known_of_formal found)).2)
  refine ⟨y, now, ?_⟩
  rw [Locations.locations_in t wf wt sub hx, proj, place, parent, type,
    tyOf_cases wf wt sub (.inl he), tyOf_cases wf wt sub (.inl hx), store]
  unfold contentValue
  rw [same, content he]
  exact names

theorem NamedReference.quiet {t : RefTarget} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S u w) (place : w.place = u.place)
    {x root : String} {g : Held} (hx : S.has x = true) (n : NamedReference S u a x root g (S.locationsOf t x)) :
    NamedReference T w a x root g (T.locationsOf t x) := by
  refine n.carried wf wt quiet.adds.nodes keeps hx (congrFun place root) (quiet.formal? root) ?_
    (fun ev ver => ⟨ev, (quiet.rootVer root).trans ver, rfl, rfl⟩)
  unfold rootContent
  rw [quiet.formal?]

/-- The capture of a formal root is a value of the older state. -/
theorem capture_kept (wf : S.WellFormed = true) (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (keeps : KeepsInputs S v w) (root : String) :
    (S.projectionOf root).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf root).bind (contentIn (evalAll σ v S)) := by
  cases hp : S.projectionOf root with
  | none => rfl
  | some c =>
    obtain ⟨d, found, _, rfl⟩ := projection_formal hp
    exact content_kept wf wt sub keeps (has_of_isVal (wf_known wf (root, d) (known_of_formal found)).2)

theorem projection_same {root : String} (formal : T.formal? root = S.formal? root) :
    T.projectionOf root = S.projectionOf root := by
  unfold State.projectionOf
  rw [formal]

theorem SourceUnder.kept {root : String} {h g : Held} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (place : w.place root = v.place root)
    (formal : T.formal? root = S.formal? root) (under : SourceUnder S v root h g) : SourceUnder T w root h g := by
  unfold SourceUnder
  rw [projection_same formal, place, capture_kept wf wt sub keeps root]
  exact under

/-- An extension of the state that leaves the root's place, capture and content. -/
theorem Sourced.carried {t : RefTarget} {g : Held} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (place : w.place t.root = v.place t.root)
    (formal : T.formal? t.root = S.formal? t.root) (store : rootContent T b t.root = rootContent S a t.root)
    (version : ∀ ev, S.rootVer t.root = some ev → ∃ y, T.rootVer t.root = some y ∧
      T.tyOf y = T.tyOf ev ∧ contentIn (evalAll σ w T) y = contentIn (evalAll σ w T) ev)
    (n : Sourced S v a t g) : Sourced T w b t g := by
  refine ⟨n.1.kept wf wt sub keeps place formal, fun y below cap => ?_⟩
  obtain ⟨h, has, value, some_, under, names⟩ := n.2 y below cap
  exact ⟨h, has_of_sub sub has, (content_kept wf wt sub keeps has).trans value, some_,
    under.kept wf wt sub keeps place formal, names.carried wf wt sub keeps has place formal store version⟩

theorem Sourced.quiet {t : RefTarget} {g : Held} (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S v w) (place : w.place = v.place)
    (n : Sourced S v a t g) : Sourced T w a t g := by
  refine n.carried wf wt quiet.adds.nodes keeps (congrFun place t.root) (quiet.formal? t.root) ?_
    (fun ev ver => ⟨ev, (quiet.rootVer t.root).trans ver, rfl, rfl⟩)
  unfold rootContent
  rw [quiet.formal?]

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
