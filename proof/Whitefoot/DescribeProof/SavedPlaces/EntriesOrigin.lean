module

public import Whitefoot.DescribeProof.HeldReferences.EntryParts
public import Whitefoot.DescribeProof.RootTypes.Evaluated
public import Whitefoot.DescribeProof.SavedPlaces.JoinedSelection

/-! # The map behind a newly evaluated entry range [PRE-1, STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}

/-- Use the map operand's locations before the two new nodes are added.
The selecting set contributes the captured order and dependencies, but
the path to the map comes from the map operand even for an empty set. -/
theorem entries_origin (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len map set : String} {ty : σ.Ty} {e : Term} {t : RefTarget}
    (formed : (Act.entries name len map set ty e : Act σ).formedIn S = true)
    (taken : ActTaken σ S v a b (.entries name len map set ty e))
    (output : ActOutput S (.entries name len map set ty e) v w)
    (place : w.place = v.place)
    (member : t ∈ S.targetsOf S.nodes.length map)
    (named : ∀ p ms, contentIn (evalAll σ v S) (S.canon map) = some (.ref p ms) →
      NamedReference S v a (S.canon map) t.root (.ref p ms) (S.locationsOf t (S.canon map))) :
    let T := S.perform (.entries name len map set ty e)
    ∃ target ev p keys selectors el view,
      S.entriesTarget (S.canon map) (S.canon set) t = some target ∧
      v.own name = some ((Sel.entries p keys).capture selectors) ∧
      (T.tyOf name).bind σ.referent = some view ∧ σ.entryElement view = some el ∧
      σ.element view = some el ∧ SelectionOrigin T w b name target p el ev := by
  let T := S.perform (.entries name len map set ty e)
  obtain ⟨tr, m, view, el, p, ms, q, ss, keys, typed, ref, href, _, elem, _, read, own, _, entry, viewed⟩ :=
    entries_parts laws formed taken
  have present := mapEntriesAt_there taken.2.2 read
  have same : b = a := taken.1
  subst b
  obtain ⟨quiet, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have wt : T.WellFormed = true := well.wellFormed
  have has := has_of_tyOf typed
  have old := named p ms read
  obtain ⟨ev, version, names⟩ := old.quiet wf wt quiet output.1 place has
  have initial := (quiet.rootVer t.root).symm.trans version
  let target := { t with
    ver := ev
    capture := .entries (S.canon map) (S.canon set)
    projection := S.projectionOf t.root }
  have made : S.entriesTarget (S.canon map) (S.canon set) t = some target := by
    unfold State.entriesTarget
    rw [initial]
    rfl
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  have node : T.node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), ty⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have listed := (node?_mem node).1
  have proj : T.projectionOf t.root = S.projectionOf t.root := projection_same (quiet.formal? _)
  have inc : T.locationsOf t (S.canon map) ⊆ T.locationsOf target (S.canon map) :=
    locations_more (t := t) (t' := target) wt (has_of_sub quiet.adds.nodes has) rfl (fun _ h => h)
  refine ⟨target, ev, p, keys, ms ++ ss ++ [q], el, view, made, own, ?_, viewed, elem,
    version, proj, present, has_of_mem listed, ?_, S.canon map, S.canon set, ms, m, rfl, ?_, entry, ?_⟩
  · rw [tyOf_of_node? node]
    exact href
  · rw [ReadKey.targetsOf_node wt listed]
    exact List.mem_filterMap.2 ⟨t, member, made⟩
  · rw [tyOf_cases wf wt quiet.adds.nodes (.inl has), typed]
    exact ref
  · rw [proj] at names
    exact names.weaken inc (fun _ h => h)

end Kernel.DescribeProof.SavedPlaces
