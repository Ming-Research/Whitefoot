module

public import Whitefoot.DescribeProof.HeldReferences.Join
public import Whitefoot.DescribeProof.SavedPlaces.Sources

/-!
# Locations on the input a join took [REF-1, STATE-3]

The root that holds the reference and the root it selects can each
get a joined version. The former inherits the input's locations, the
latter its content. Both use the same input number.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.JoinCovered HeldReferences

variable {σ : StateSetting} {j : String} {fork : State σ} {inputs : List (State σ)}
  {i k : Nat} {S first J : State σ} {v : SValuation} {a : ArrivalAt σ}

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

theorem PlacesNamed.joinWhole (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (was : PlacesNamed S v a) :
    PlacesNamed J (v.atJoin S a j i) { a with took := fun z => if z == j then some i else a.took z } := by
  intro r x ver known ref p here live t one g held
  let b := { a with took := fun z => if z == j then some i else a.took z }
  let w := v.atJoin S a j i
  have wf := take.wf S take.mem
  have formal := formal_same wf take.jwf take.known
  obtain ⟨y, old, type, which⟩ := join_input take (rv := (r, x)) ver
  change S.rootVer r = some y at old
  change J.tyOf x = J.tyOf y at type
  have hy : S.has y = true := has_of_isVer (wf_rootVer wf (r, y) (mem_of_lookup _ old))
  have present : J.has y = true := by
    obtain ⟨n, hn, eq⟩ := node_of_has hy
    rw [← eq]
    exact has_of_mem (take.sub n hn)
  rw [type, tyOf_cases wf take.jwf take.sub (.inl hy)] at ref
  have carry : ∀ u, J.placesKnown y = true →
      (J.targetsOf J.nodes.length y).filter (RefTarget.selected w (evalAll σ w J)) = [u] →
      NamedCase J w b y u g := by
    intro u ok selected
    rw [known_in wf take.jwf take.sub hy] at ok
    have incoming : (S.targetsOf S.nodes.length y).filter (RefTarget.selected v (evalAll σ v S)) = [u] := by
      rw [← selected_atJoin wf take.jwf take.sub fresh i v a hy]
      exact selected
    have n := was r y (mem_of_lookup _ old) ok ref p here live u incoming g held
    refine n.map (tyOf_cases wf take.jwf take.sub (.inl hy)) fun z => z.carried wf take.jwf take.sub (Identities.keeps_atJoin fresh v a i) hy rfl (formal _) ?_
      (joined_version take common _)
    simp only [rootContent, formal, b, ArrivalAt.capture]
  rcases which with same | ⟨_, ins, ty, input, node⟩
  · change x = y at same
    subst x
    exact carry t known one
  · obtain ⟨ok, selected⟩ := joined_selected take.jwf node input take.took (evalAll σ w J) known
    rw [selected] at one
    obtain ⟨u, oldOne, rfl⟩ := List.map_eq_singleton_iff.mp one
    refine Or.imp (fun n => n.joined take.jwf present type node input) (fun scalar => ?_) (carry u ok oldOne)
    rw [type]
    exact scalar

/-- The parts and measures added after joining versions change no
binding, root content or selected alternative. -/
theorem PlacesNamed.joined (laws : StateLaws σ) (formed : joinFormed j fork inputs = true)
    (wfs : ∀ s ∈ inputs, s.WellFormed = true) (input : inputs[i]? = some S)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    (was : PlacesNamed S v a)
    (after : CoversUnder σ (join σ j fork inputs).readMeasures
      { a with took := fun z => if z == j then some i else a.took z } (v.atJoin S a j i)) :
    PlacesNamed (join σ j fork inputs).readMeasures (v.atJoin S a j i)
      { a with took := fun z => if z == j then some i else a.took z } := by
  have fresh : S.namesJoin j = false := by
    simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := formed
    simpa using (names _ (List.mem_of_getElem? input)).1
  obtain ⟨_, _, take, _⟩ := FormsProof.join_taken laws formed wfs input (by rw [after.1]; simp) after.2.2.1
  have parts := Extend.join_parts_wf laws (j := j) (fork := fork) (inputs := inputs)
    (Extend.wellFormed_iff.1 take.jwf)
  have more := Extend.readMeasures_more laws parts.2
  exact PlacesNamed.quiet take.jwf more.wf.wellFormed (parts.1.trans more.quiet)
    (fun _ _ => rfl) rfl rfl (was.joinWhole take fresh common)

end Kernel.DescribeProof.SavedPlaces
