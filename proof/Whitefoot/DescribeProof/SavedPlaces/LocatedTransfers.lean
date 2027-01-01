module

public import Whitefoot.DescribeProof.SavedPlaces.LocatedSelection
public import Whitefoot.DescribeProof.SavedPlaces.JoinedSelection

/-! # Passing a saved map selection through operands and joins [STATE-3, STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.JoinCovered HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {x y : String} {t u : RefTarget} {g : Held}

theorem LocatedSelection.carried (n : LocatedSelection S v a x t g)
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (sub : ∀ node ∈ S.nodes, node ∈ T.nodes) (keeps : KeepsInputs S v w)
    (place : w.place t.root = v.place t.root) (formal : T.formal? t.root = S.formal? t.root)
    (store : rootContent T b t.root = rootContent S a t.root)
    (version : ∀ old, S.rootVer t.root = some old → ∃ z, T.rootVer t.root = some z ∧
      T.tyOf z = T.tyOf old ∧ contentIn (evalAll σ w T) z = contentIn (evalAll σ w T) old) :
    LocatedSelection T w b x t g := by
  obtain ⟨read, p, keys, selectors, el, view, eq, ref, entry, elem, loc⟩ := n
  have has := Iterations.has_of_content read
  exact ⟨(content_kept wf wt sub keeps has).trans read, p, keys, selectors, el, view, eq,
    by rw [tyOf_cases wf wt sub (.inl has)]; exact ref, entry, elem,
    loc.carried wf wt sub keeps has place formal store version⟩

theorem LocatedSelection.quiet (n : LocatedSelection S v a x t g)
    (wf : S.WellFormed = true) (wt : T.WellFormed = true)
    (quiet : Extend.Quiet S T) (keeps : KeepsInputs S v w) (place : w.place = v.place) :
    LocatedSelection T w a x t g := by
  refine n.carried wf wt quiet.adds.nodes keeps (congrFun place t.root) (quiet.formal? t.root) ?_
    (fun ev ver => ⟨ev, (quiet.rootVer t.root).trans ver, rfl, rfl⟩)
  unfold rootContent
  rw [quiet.formal?]

/-- A copy or a joined version gives the holder a new name. The map
witness moves to a location admitted by the new target. -/
theorem LocatedSelection.renamed (n : LocatedSelection S v a x t g)
    (read : contentIn (evalAll σ v S) y = contentIn (evalAll σ v S) x)
    (type : S.tyOf y = S.tyOf x) (root : u.root = t.root) (proj : u.projection = t.projection)
    (more : S.locationsOf t x ⊆ S.locationsOf u y) :
    LocatedSelection S v a y u g := by
  obtain ⟨old, p, keys, selectors, el, view, eq, ref, entry, elem, projection, ev, ver,
    d, mem, same, rest⟩ := n
  refine ⟨read.trans old, p, keys, selectors, el, view, eq, ?_, entry, elem, ?_, ev, ?_,
    d, more mem, same.trans root.symm, ?_⟩
  · rw [type]
    exact ref
  · rw [root, proj]
    exact projection
  · rw [root]
    exact ver
  · rw [root, proj]
    exact rest

theorem LocatedSelection.copied (n : LocatedSelection S v a x t g)
    (wf : S.WellFormed = true) (read : contentIn (evalAll σ v S) y = contentIn (evalAll σ v S) x)
    (type : S.tyOf y = S.tyOf x) (targets : S.targetsOf S.nodes.length y = S.targetsOf S.nodes.length x) :
    LocatedSelection S v a y t g := by
  have old := Iterations.has_of_content n.1
  have new := Iterations.has_of_content (read.trans n.1)
  refine n.renamed read type rfl rfl ?_
  rw [Locations.locations_copy t wf new old type targets]
  exact fun _ mem => mem

/-- Use the same branch number to recover both the captured range and
its current map version, even if only one root is renamed. -/
theorem LocatedSelection.atJoin {j : String} {fork first J : State σ} {inputs : List (State σ)}
    {i k : Nat} (n : LocatedSelection S v a x t g)
    (take : Take j fork inputs i k S first J (v.atJoin S a j i))
    (fresh : S.namesJoin j = false)
    (common : ∀ r ver, (r, ver) ∈ S.roots → ∀ q ∈ liveInputs σ inputs, (q.2.rootVer r).isSome = true)
    {r : String} (old : S.rootVer r = some x) (now : (r, y) ∈ J.roots) :
    let b := { a with took := fun z => if z == j then some i else a.took z }
    let w := v.atJoin S a j i
    (y = x ∧ LocatedSelection J w b y t g) ∨
      (y = joinedVer j r ∧ LocatedSelection J w b y { t with cond := ⟨j, i⟩ :: t.cond } g) := by
  let b := { a with took := fun z => if z == j then some i else a.took z }
  let w := v.atJoin S a j i
  have wf := take.wf S take.mem
  have formal := formal_same wf take.jwf take.known
  have store : rootContent J b t.root = rootContent S a t.root := by
    simp only [rootContent, formal, b, ArrivalAt.capture]
  have moved : LocatedSelection J w b x t g :=
    n.carried wf take.jwf take.sub (Identities.keeps_atJoin fresh v a i) rfl (formal _) store
      (joined_version take common _)
  obtain ⟨z, found, type, which⟩ := join_input take (rv := (r, y)) now
  change S.rootVer r = some z at found
  have eq := Option.some.inj (found.symm.trans old)
  subst z
  rcases which with same | ⟨name, ins, ty, input, node⟩
  · change y = x at same
    subst y
    exact .inl ⟨rfl, moved⟩
  · have read := (node_content take.jwf w node).trans (joined_content J w (evalAll σ w J) y ty take.took input)
    exact .inr ⟨name, moved.renamed read type rfl rfl
      (Locations.target_joined take.jwf node (Iterations.has_of_content moved.1) type input t)⟩

end Kernel.DescribeProof.SavedPlaces
