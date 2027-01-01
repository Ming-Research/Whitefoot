module

public import Whitefoot.DescribeProof.Returns.PassedLocations
public import Whitefoot.DescribeProof.SavedPlaces.Slice
public import Whitefoot.StateProof.Header.SavedEntries

/-! # The location inherited by a key-set selection [PRE-1, REF-1]

Keep the map path even when the selection is empty. The physical slot
sequence must be present in each content used for the placement check.
-/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
open StateProof.NamedPlaces StateProof.SavedInput HeldReferences ClauseReads ReferencesSelect

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {made : List String}

/-- The captured selection and its map in the version and in the store.
The path to the map is independent of the key list. -/
def SelectedNames (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (name : String) (t : RefTarget) (g : Held) : Prop :=
  let memo := evalAll σ v S
  let parent := t.projection.bind (contentIn memo)
  ∃ (p : Place) (keys : Prelude.KeySet) (selectors : List Place) (el view : σ.Ty) (ev : String),
    g = .range p.keyedBase (keys.keys.map p.entry) selectors ∧
    (S.tyOf name).bind σ.referent = some view ∧ σ.entryElement view = some el ∧ σ.element view = some el ∧
    S.rootVer t.root = some ev ∧ Sourced S v a t g ∧
    let cs := [contentValue memo ev, ownedOf (rootContent S a t.root)]
    (∀ q, LandsFrom t.projection (v.place t.root) parent p q →
      ∀ u, some u ∈ cs → ∃ s, u.at? (q ++ [Layout.slots]) = some (.keyed s)) →
    NamesSelection S t name (v.place t.root) parent (S.tyOf ev) p el cs

/-- Use the selected map at the argument cut, including the capture of
an empty key set. The location must be checked in both root contents. -/
theorem SelectedNames.argument (laws : StateLaws σ) {r ver : String} {t : RefTarget} {g : Held}
    (names : SelectedNames S v a (S.canon r) t g) (cover : CoversUnder σ S a v)
    (version : S.rootVer t.root = some ver) (projection : S.projectionOf t.root = t.projection)
    (read : contentIn (evalAll σ v S) (S.canon r) = some g)
    (slots : ∀ p (keys : Prelude.KeySet) selectors,
      g = (Sel.entries p keys).capture selectors →
      ∀ q, LandsFrom t.projection (v.place t.root) (t.projection.bind (contentIn (evalAll σ v S))) p q →
        ∀ w, some w ∈ [contentValue (evalAll σ v S) ver, ownedOf (rootContent S a t.root)] →
          ∃ s, w.at? (q ++ [Layout.slots]) = some (.keyed s)) :
    Returns.ArgumentLocation S v r t ver := by
  obtain ⟨p, keys, selectors, el, view, ev, actual, href, viewed, elem, root, _, select⟩ := names
  obtain rfl : ev = ver := Option.some.inj (root.symm.trans version)
  exact Returns.ArgumentLocation.of_selection (p := p) (keys := keys) (selectors := selectors)
    laws cover version (read.trans (congrArg some actual)) (select (slots p keys selectors actual))
    projection href viewed elem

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
    SelectedNames (S.perform (.entries name len map set ty e)) w a name t g := by
  have same := quiet_same (by rfl) taken
  subst b
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isMap⟩, _⟩, _⟩, _⟩, known⟩, _⟩, _⟩ := parts
  obtain ⟨_, u, targetTy, el, p, ms, r, ss, keys, typed, refers, view, entry, elem, _, content, own, _, keyType, viewed⟩ :=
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
  rw [projection_same (quiet.formal? _)] at names
  refine ⟨p, keys, ms ++ ss ++ [r], el, targetTy, ev, rfl, ?_, viewed, elem, root, sourced_run rfl ?_, ?_⟩
  · rw [tyOf_of_mem (wf_parts wt.wellFormed).1 (node?_mem node).1]
    exact view
  · refine under_slots (b := p) (way := [Layout.slots]) ?_
    intro z hz
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 (show z ∈ keys.keys.map p.entry from hz)
    exact ⟨Sparse.index k, rfl⟩
  · intro cs slots
    refine NamesHeld.selected wt.wellFormed (has_of_mem (node?_mem node).1) member rfl names ?_ keyType slots
    rw [tyOf_cases wf wt.wellFormed quiet.adds.nodes (.inl has)]
    exact base

end Kernel.DescribeProof.SavedPlaces
