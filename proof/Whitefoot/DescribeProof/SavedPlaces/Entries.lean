module

public import Whitefoot.DescribeProof.SavedPlaces.Slice

/-! # The entries of a map a key set selects [PRE-1, REF-1]

Each entry is the map's slot sequence and the key's slot below the place the map's reference
names. The step to a key asks nothing of the table, so an entry whose key is not stored is
named as well as one that is, and an empty selection needs no name. -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
open StateProof.NamedPlaces StateProof.SavedInput HeldReferences ClauseReads ReferencesSelect

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {made : List String}

theorem NamedWith.entries (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len map set : String} {ty : σ.Ty} {e : Term}
    (formed : (Act.entries name len map set ty e : Act σ).formedIn S = true)
    (kept : ActKept S made (.entries name len map set ty e))
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b (.entries name len map set ty e))
    (output : ActOutput S (.entries name len map set ty e) v w)
    (after : CoversUnder σ (S.perform (.entries name len map set ty e)) b w)
    {t : RefTarget} (member : t ∈ (S.perform (.entries name len map set ty e)).targetsOf
      (S.perform (.entries name len map set ty e)).nodes.length name)
    (sel : t.selected v (evalAll σ v S) = true) {g : Held}
    (given : t.given σ v (evalAll σ v S) S.tyOf name = some g) :
    NamedTarget (S.perform (.entries name len map set ty e)) w a name t g := by
  have same := quiet_same (by rfl) taken
  subst b
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isMap⟩, _⟩, _⟩, _⟩, known⟩, _⟩, _⟩ := parts
  obtain ⟨_, u, targetTy, el, p, ms, r, ss, keys, typed, refers, view, entry, elem, layout, content, own, _, _, _⟩ :=
    entries_parts laws formed taken
  have node : (S.perform (.entries name len map set ty e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), ty⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  obtain ⟨quiet, wt⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have listed := member
  rw [ReadKey.targetsOf_node wt.wellFormed (node?_mem node).1] at listed
  obtain ⟨tg, mem, madeT⟩ := List.mem_filterMap.1 listed
  unfold State.entriesTarget at madeT
  obtain ⟨ver, _, rfl⟩ := Option.map_eq_some_iff.1 madeT
  obtain rfl := given_run rfl own given
  obtain ⟨_, _, _, _, _, _, _, _, _, _, valid, _⟩ := mapEntriesAt_parts taken.2.2
  have source := was.divided laws wf kept lasts (ref := map) List.mem_cons_self valid
  obtain ⟨_, al, follows⟩ := lasts
  have track := number_map laws typed refers entry (numbers_divided laws wf kept cover al
    (fun x hx => (follows x hx).2) (ref := map) List.mem_cons_self (referenceValid_held valid))
  obtain ⟨target, _, chosen, _⟩ := tracked_target wf isMap known track content typed refers
  have hit : tg ∈ (S.targetsOf S.nodes.length map).filter (RefTarget.selected v (evalAll σ v S)) :=
    List.mem_filter.2 ⟨mem, sel⟩
  rw [chosen] at hit
  obtain rfl := List.mem_singleton.1 hit
  have has := has_of_tyOf typed
  have canon := canon_of_has wf has
  have base : (S.tyOf (S.canon map)).bind σ.referent = some u := by rw [typed]; exact refers
  have known' : S.placesKnown (S.canon map) = true := by
    unfold State.placesKnown
    rw [known_canon S _ canon]
    exact known
  rw [← targetsOf_canon _ canon] at chosen
  have parent := source known' (by rw [base]; rfl) _ chosen _ content |>.whole fun number => by
    rw [Option.some.inj (base.symm.trans number), laws.int_no_entry] at entry
    cases entry
  obtain ⟨⟨ev, root, names⟩, _⟩ := parent.quiet wf wt.wellFormed quiet output.1
    (after.2.1.trans cover.2.1.symm) has
  have slots : ∀ z ∈ keys.keys.map p.entry, ∃ k, z = p.below (σ.slotsPath u ++ [k]) := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
    exact ⟨Sparse.index k, by rw [layout]; rfl⟩
  have wild : σ.wildElement u = some el := by
    rw [StateSetting.wildElement, (laws.entry_alone u el entry).1]
    exact entry
  refine ⟨⟨ev, root, NamesHeld.selected (steps := [.entries]) (mode := .run) names ?_
    (capture_apart laws after root) ?_ wild ?_ slots⟩, sourced_run rfl (under_slots slots)⟩
  · intro d hd hr
    exact Locations.locations_entries wt.wellFormed (has_of_mem (node?_mem node).1) member rfl hd hr
  · rw [tyOf_cases wf wt.wellFormed quiet.adds.nodes (.inl has)]
    exact base
  · rw [tyOf_of_mem (wf_parts wt.wellFormed).1 (node?_mem node).1, Option.bind_some, view]
    exact elem

/-- A borrow of the entries of a map keeps the places named, those of absent keys included. -/
theorem entries_names (laws : StateLaws σ) (name len map set : String) (ty : σ.Ty) (e : Term) :
    NamesAct S (.entries name len map set ty e) := by
  intro made wf formed _ kept a b v w cover lasts was taken output after _ _
  have same := quiet_same (by rfl) taken
  subst b
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isMap⟩, isSet⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
  have node : (S.perform (.entries name len map set ty e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), ty⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine was.named.formed laws wf formed rfl cover lasts taken output after (name := name) rfl node
    (entriesTarget_ok (wellFormed_iff.1 wf) isMap isSet) ?_
  intro t ht sel g given
  refine was.named.entries laws wf formed kept cover lasts taken output after ?_ sel given
  rw [ReadKey.targetsOf_node (perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl).2.wellFormed (node?_mem node).1]
  exact ht

end Kernel.DescribeProof.SavedPlaces
