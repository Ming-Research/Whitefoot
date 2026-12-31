module

public import Whitefoot.DescribeProof.SavedPlaces.Read
public import Whitefoot.DescribeProof.SavedPlaces.Sources

/-!
# Locations of a slice of a run [REF-4]

The new node inherits the condition and choice of its source. Its
elements come from the captured list, including when that list is
projected from a parameter. No current binding of the original run is
needed after formation.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
open StateProof.NamedPlaces StateProof.SavedInput HeldReferences ClauseReads ReferencesSelect

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {made : List String}

/-- Read the target of a fresh reference node in the original state.
The location witness is requested in the extended state, where the
name of the new reference already exists. -/
theorem NamedWith.formed (laws : StateLaws σ) (wf : S.WellFormed = true)
    {act : Act σ} (formed : act.formedIn S = true) (quiet : act.quiet = true)
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (after : CoversUnder σ (S.perform act) b w) {name : String} (makes : act.makesReference? = some name)
    {ts : List RefTarget} {ty : σ.Ty} (node : (S.perform act).node? name = some ⟨name, .val (.ref ts), ty⟩)
    (ok : ∀ t ∈ ts, TargetOk S t)
    (give : ∀ t ∈ ts, t.selected v (evalAll σ v S) = true → ∀ g,
      t.given σ v (evalAll σ v S) S.tyOf name = some g →
      NamedTarget (S.perform act) w a name t g) :
    NamedWith (S.perform act) w b (madeNext S made act) := by
  have same := quiet_same quiet taken
  subst b
  refine was.quiet laws wf formed quiet cover lasts taken output after ?_
  intro x hx
  have eq := Option.some.inj (hx.symm.trans makes)
  subst name
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
  have mem := (node?_mem node).1
  have wt := well.wellFormed
  rw [canon_of_has wt (has_of_mem mem)]
  intro _ _ t one g content
  have val : (S.perform act).isVal x = true := isVal_iff.2 ⟨_, _, node, rfl⟩
  have targets : (S.perform act).targetsOf (S.perform act).nodes.length x = ts :=
    ReadKey.targetsOf_node wt mem
  rw [targets] at one
  have picked : ts.filter (RefTarget.selected v (evalAll σ v S)) = [t] :=
    (List.filter_congr fun y hy => selected_alike wf wf wt (fun _ h => h) q.adds.nodes output.1
      (after.1.trans cover.1.symm) (ok y hy)).symm.trans one
  have hit : t ∈ ts.filter (RefTarget.selected v (evalAll σ v S)) := by rw [picked]; exact List.mem_cons_self
  obtain ⟨ht, sel⟩ := List.mem_filter.1 hit
  exact Or.inl <| give t ht sel g (given_of_node wf wt q.adds.nodes mem (output.2 x val).symm ok picked content)

/-- On a range source the type of the slice is the source type. The
other branch of slice formation, taking elements of a single place,
cannot be selected by a held run. -/
theorem slice_type (laws : StateLaws σ) (wf : S.WellFormed = true)
    {ref : String} {mode : RangeMode} {ty el : σ.Ty} {t : RefTarget}
    (isRef : S.readsVal ref = true) (known : S.placesKnown ref = true)
    (ok : S.sliceFormed ref mode ty t = true) (refer : σ.referent ty = some el)
    {A : Place → σ.Ty → Prop} (tracked : Tracked σ S v a.store A (S.canon ref))
    {base : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some (.range base es ks))
    (mem : t ∈ S.targetsOf S.nodes.length ref) (sel : t.selected v (evalAll σ v S) = true) :
    S.tyOf (S.canon ref) = some ty ∧
    (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] := by
  unfold State.sliceFormed at ok
  cases hm : t.capture.mode? with
  | some m =>
    rw [hm] at ok
    have typed := sameTy_some laws (Bool.and_eq_true_iff.1 ok).2
    obtain ⟨u, _, one, _⟩ := tracked_target wf isRef known tracked content typed refer
    have hit : t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) :=
      List.mem_filter.2 ⟨mem, sel⟩
    rw [one] at hit
    exact ⟨typed, by rw [List.mem_singleton.1 hit]; exact one⟩
  | none =>
    rw [hm] at ok
    dsimp only at ok
    obtain ⟨_, eq, _⟩ := (Option.any_eq_true _ _).1 ok
    obtain ⟨_, typed, ref'⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨u, _, one, settled⟩ := tracked_target wf isRef known tracked content typed ref'
    have hit : t ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) :=
      List.mem_filter.2 ⟨mem, sel⟩
    rw [one] at hit
    obtain rfl := List.mem_singleton.1 hit
    have run := run_place settled.at_
    unfold Capture.isRun at run
    rw [hm] at run
    cases run


/-- Where a projected root starts in an entry capture, its slots are
disjoint. This also applies to a reference below one of those slots. -/
theorem capture_apart (laws : StateLaws σ) (cover : CoversUnder σ S a v)
    {root ev : String} (ver : S.rootVer root = some ev) :
    StateProof.SavedInput.Apart (S.projectionOf root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) := by
  intro c hp b es ks value
  obtain ⟨d, formal, _, rfl⟩ := projection_formal hp
  rw [hp] at value
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (root, ev) (mem_of_lookup _ ver)
  exact versionOf_apart (versionOf_of_agreement laws agree) formal value

/-- Only taking a run of a single place requires a bound on its
storage, and the same tags above each slot in both contents. Taking a subrange inherits its parent's witnesses. -/
def SlotsPresent (S : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String)
    (base : RunBase) (es : List Place) (ty : σ.Ty) : Prop :=
  let memo := evalAll σ v S
  let proj := S.projectionOf root
  ∀ ev, S.rootVer root = some ev → ∀ q,
    LandsFrom proj (v.place root) (proj.bind (contentIn memo)) base.toPlace q →
    ∀ k, base.below (σ.toRelSetting.slotPath ty k) ∈ es →
      TagsAgree [contentValue memo ev, ownedOf (rootContent S a root)] (q ++ σ.toRelSetting.slotPath ty k) ∧
      ∀ y, some y ∈ [contentValue memo ev, ownedOf (rootContent S a root)] →
        Stands (y.at? q) (σ.toRelSetting.slotPath ty k)

theorem NamedWith.slice (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (formed : (Act.slice name len ref mode lo hi ty e : Act σ).formedIn S = true)
    (kept : ActKept S made (.slice name len ref mode lo hi ty e))
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b (.slice name len ref mode lo hi ty e))
    (output : ActOutput S (.slice name len ref mode lo hi ty e) v w)
    (after : CoversUnder σ (S.perform (.slice name len ref mode lo hi ty e)) b w)
    (size : ∀ (base : RunBase) es ks u (t : RefTarget),
      contentIn (evalAll σ v S) (S.canon ref) = some (.ref base.toPlace ks) →
      v.own name = some (.range base es ks) → (S.tyOf (S.canon ref)).bind σ.referent = some u →
      (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
      SlotsPresent (S.perform (.slice name len ref mode lo hi ty e)) w a t.root base es u) :
    NamedWith (S.perform (.slice name len ref mode lo hi ty e)) w b
      (madeNext S made (.slice name len ref mode lo hi ty e)) := by
  have same := quiet_same (by rfl) taken
  subst b
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, isRef⟩, ends⟩, _⟩, _⟩, known⟩, each⟩ := ok
  have isLo : S.readsVal lo = true := List.all_eq_true.1 ends lo List.mem_cons_self
  have isHi : S.readsVal hi = true := List.all_eq_true.1 ends hi (List.mem_cons_of_mem _ List.mem_cons_self)
  let T := S.perform (.slice name len ref mode lo hi ty e)
  let ts := (S.targetsOf S.nodes.length ref).filterMap
    (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi))
  have node : T.node? name = some ⟨name, .val (.ref ts), ty⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  have valid := sliceAt_valid taken.2.2.1
  have source := was.divided laws wf kept lasts (ref := ref) List.mem_cons_self valid
  obtain ⟨A, al, follows⟩ := lasts
  have track := numbers_divided laws wf kept cover al (fun x hx => (follows x hx).2) (ref := ref) List.mem_cons_self
    (referenceValid_held valid)
  have tracked := number_slice laws taken.2.2.1 track
  refine was.formed laws wf formed rfl cover ⟨A, al, follows⟩ taken output after (name := name) rfl node
    (sliceTarget_ok (wellFormed_iff.1 wf) isRef isLo isHi) ?_
  intro t ht sel g given
  have member : t ∈ T.targetsOf T.nodes.length name := by
    rw [ReadKey.targetsOf_node (perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl).2.wellFormed
      (node?_mem node).1]
    exact ht
  obtain ⟨u, hu, madeT⟩ := List.mem_filterMap.1 ht
  unfold State.sliceTarget at madeT
  obtain ⟨ver, _, rfl⟩ := Option.map_eq_some_iff.1 madeT
  have sliced := taken.2.2.1
  unfold sliceAt at sliced
  dsimp only at sliced
  split at sliced
  · next el b0 slots keys refers run =>
    obtain ⟨tc, cells, run⟩ := Option.bind_eq_some_iff.1 run
    simp only [Bool.and_eq_true] at sliced
    have own := sameHeld_eq sliced.1.2
    obtain rfl := given_run rfl own given
    obtain ⟨_, _, _, l, h, eq, _, _, _, _, from_⟩ := runPartOf_parts laws cells run
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj eq
    rcases from_ with ⟨_, prev, old, _, _, part⟩ | ⟨old, _⟩
    · have content := old
      rw [part]
      have checked := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each u hu)).1
      obtain ⟨typed, one⟩ := slice_type (a := a) laws wf isRef known checked refers tracked content hu sel
      have has := has_of_tyOf typed
      have canon := canon_of_has wf has
      have known' : S.placesKnown (S.canon ref) = true := by
        unfold State.placesKnown
        rw [known_canon S _ canon]
        exact known
      rw [← targetsOf_canon _ canon] at one
      have parent := source known' (by rw [typed, Option.bind_some, refers]; rfl) u one _ content
      rcases parent with parent | ⟨_, _, _, word, eq⟩
      case inr => cases eq
      obtain ⟨q, wt⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
      obtain ⟨⟨ev, root, names⟩, level, _⟩ := parent.quiet wf wt.wellFormed q output.1
        (after.2.1.trans cover.2.1.symm) has
      refine ⟨⟨ev, root, NamesHeld.sliced wt.wellFormed (has_of_mem (node?_mem node).1) member rfl names ?_ _ _⟩,
        sourced_run rfl (Under.part level fun _ h => run_part h)⟩
      rw [tyOf_of_mem (wf_parts wt.wellFormed).1 (node?_mem node).1,
        tyOf_cases wf wt.wellFormed q.adds.nodes (.inl has), typed]
    · obtain ⟨⟨baseTy, elem, b1, es1, ks1, baseType, element, newType, own', below⟩, _⟩ :=
        taken.2.2.2 fun _ _ _ eq => by rw [old] at eq; cases eq
      obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (own.symm.trans own'))
      obtain ⟨tr, typed, refersBase⟩ := Option.bind_eq_some_iff.1 baseType
      obtain ⟨tg, _, chosen, settled⟩ := tracked_target wf isRef known tracked old typed refersBase
      have hit : u ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) :=
        List.mem_filter.2 ⟨hu, sel⟩
      rw [chosen] at hit
      obtain rfl := List.mem_singleton.1 hit
      have fits := size _ _ _ _ _ old own baseType chosen
      have has := has_of_tyOf typed
      have canon := canon_of_has wf has
      have known' : S.placesKnown (S.canon ref) = true := by
        unfold State.placesKnown
        rw [known_canon S _ canon]
        exact known
      rw [← targetsOf_canon _ canon] at chosen
      have parent := source known' (by rw [baseType]; rfl) _ chosen _ old |>.ordinary settled.fixed.noLength
      obtain ⟨q, wt⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
      obtain ⟨⟨ev, root, names⟩, _⟩ := parent.quiet wf wt.wellFormed q output.1
        (after.2.1.trans cover.2.1.symm) has
      refine ⟨⟨ev, root, NamesHeld.taken (steps := [.range]) (mode := mode) names
        (fun _ hd hr => Locations.locations_slice wt.wellFormed (has_of_mem (node?_mem node).1) member rfl hd hr)
        (capture_apart laws after root) ?_ element ?_ below
        (fun q lands k mem => (fits ev root q lands k mem).2) fun q lands k mem => (fits ev root q lands k mem).1⟩,
        sourced_run rfl (under_run below)⟩
      · rw [tyOf_cases wf wt.wellFormed q.adds.nodes (.inl has)]
        exact baseType
      · rw [tyOf_of_mem (wf_parts wt.wellFormed).1 (node?_mem node).1]
        exact newType
  · cases sliced

theorem NamedWith.slice_run (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (formed : (Act.slice name len ref mode lo hi ty e : Act σ).formedIn S = true)
    (kept : ActKept S made (.slice name len ref mode lo hi ty e))
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b (.slice name len ref mode lo hi ty e))
    (output : ActOutput S (.slice name len ref mode lo hi ty e) v w)
    (after : CoversUnder σ (S.perform (.slice name len ref mode lo hi ty e)) b w)
    {base : RunBase} {es ks : List Place}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some (.range base es ks)) :
    NamedWith (S.perform (.slice name len ref mode lo hi ty e)) w b
      (madeNext S made (.slice name len ref mode lo hi ty e)) := by
  refine was.slice laws wf formed kept cover lasts taken output after ?_
  intro _ _ _ _ _ single
  rw [content] at single
  cases single

end Kernel.DescribeProof.SavedPlaces
