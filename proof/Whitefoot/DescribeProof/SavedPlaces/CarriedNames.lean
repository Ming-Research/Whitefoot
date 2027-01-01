module

public import Whitefoot.DescribeProof.HeldReferences.KeptContent
public import Whitefoot.DescribeProof.SavedPlaces.ReferenceNames
public import Whitefoot.StateProof.Header.Locations

/-! # The names of a reference in a later state [REF-1]

A later state keeps the older nodes, and the root's version can get another name there. -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {u v w : SValuation} {a b : ArrivalAt σ}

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
    fun h => content_kept wf wt sub keeps h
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

end Kernel.DescribeProof.SavedPlaces
