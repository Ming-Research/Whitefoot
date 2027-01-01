module

public import Whitefoot.DescribeProof.HeldReferences.JoinInputs
public import Whitefoot.DescribeProof.SavedPlaces.CarriedSelection
public import Whitefoot.StateProof.Header.TargetLocations
public import Whitefoot.StateProof.Identities

/-! # The map and holder of a saved selection at a join [REF-1, STATE-3] -/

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

/-- The holder acquires an input condition. The original map operand
retains its name and every location admitted by the input target. -/
theorem SelectedNames.joined {x y : String} {g : Held} {t : RefTarget}
    {ins : List String} {ty : σ.Ty} (named : SelectedNames S v a x t g)
    (wf : S.WellFormed = true) (type : S.tyOf y = S.tyOf x)
    (node : (⟨y, .ver (.joined j ins), ty⟩ : SNode σ) ∈ S.nodes) (input : ins[i]? = some x) :
    SelectedNames S v a y { t with cond := ⟨j, i⟩ :: t.cond } g := by
  obtain ⟨p, keys, selectors, el, view, ev, eq, ref, viewed, elem, source, root, proj,
    present, _, mem, map, set, ks, u, cap, href, entry, names⟩ := named
  obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.1 href
  refine ⟨p, keys, selectors, el, view, ev, eq, ?_, viewed, elem, ?_, root, proj, present,
    has_of_mem node, ?_, map, set, ks, u, cap, href, entry, ?_⟩
  · rw [type]
    exact ref
  · exact source.target wf rfl fun _ below e => ⟨⟨below, e⟩, rfl, fun _ h => List.mem_cons_of_mem _ h⟩
  · rw [ReadKey.targetsOf_node wf node]
    exact List.mem_flatMap.2 ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.2 input, List.mem_map.2 ⟨t, mem, rfl⟩⟩
  · exact names.weaken (locations_more wf (has_of_tyOf typed) rfl (fun _ h => List.mem_cons_of_mem _ h))
      (fun _ h => h)

/-- Read the map version and the holder from the same input number.
Either root can retain its name even if the other receives a new one. -/
theorem SelectedNames.atJoin {x : String} {g : Held} {t : RefTarget}
    (named : SelectedNames S v a x t g)
    (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    {r y : String} (old : S.rootVer r = some x) (now : (r, y) ∈ J.roots) :
    let b := { a with took := fun z => if z == j then some i else a.took z }
    let w := v.atJoin S a j i
    (y = x ∧ SelectedNames J w b y t g) ∨
      (y = joinedVer j r ∧ SelectedNames J w b y { t with cond := ⟨j, i⟩ :: t.cond } g) := by
  let b := { a with took := fun z => if z == j then some i else a.took z }
  have wf := take.wf S take.mem
  have formal := formal_same wf take.jwf take.known
  have keeps := Identities.keeps_atJoin fresh v a i
  have store : rootContent J b t.root = rootContent S a t.root := by
    simp only [rootContent, formal, b, ArrivalAt.capture]
  have carried : SelectedNames J (v.atJoin S a j i) b x t g := by
    obtain ⟨p, keys, selectors, el, view, ev, eq, ref, viewed, elem, source, origin⟩ := named
    obtain ⟨ver, moved⟩ := origin.carried wf take.jwf take.sub keeps rfl (formal _) store
      (joined_version take common _) origin.2.2.1
    refine ⟨p, keys, selectors, el, view, ver, eq, ?_, viewed, elem,
      source.carried wf take.jwf take.sub keeps rfl (formal _) store (joined_version take common _), moved⟩
    rw [tyOf_cases wf take.jwf take.sub (.inl origin.2.2.2.1)]
    exact ref
  obtain ⟨z, found, type, which⟩ := join_input take (rv := (r, y)) now
  change S.rootVer r = some z at found
  have eq := Option.some.inj (found.symm.trans old)
  subst z
  rcases which with same | ⟨name, ins, ty, input, node⟩
  · change y = x at same
    subst y
    exact .inl ⟨rfl, carried⟩
  · exact .inr ⟨name, carried.joined take.jwf type node input⟩

end Kernel.DescribeProof.SavedPlaces
