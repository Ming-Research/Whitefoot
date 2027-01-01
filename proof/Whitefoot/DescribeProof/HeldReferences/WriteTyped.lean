module

public import Whitefoot.DescribeProof.HeldReferences.Typed

/-!
# What a write puts below a reference is of the type of its place

A valid reference keeps a value of its type where a write below it puts a value of the
part's type at an occupied part (`typed_write`, `typed_through`). Here the act that writes
gives both. The steps that lead to the place of a write give it the type that the act's own
path has (`ActTaken`, `LeavesTyped`), so the value written is of the part's type. A
reference no binding holds refers to a value of its type too: it resolves to an occupied
part of a root, or of what a valid binding refers to (`temporary_there`).
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-! ## A part of a typed value -/

/-- What a value holds at a step of its type is of the type of the step. -/
theorem step_typed (laws : StateLaws σ) {a c : Owned} {ty el : σ.Ty} {t : Path} (typed : σ.typed a ty = true)
    (step : TypeStep σ a.tag? ty t el) (at_ : a.at? t = some c) : σ.typed c el = true := by
  cases step with
  | field f i _ hf =>
    refine laws.parts (fun _ => none) a ty [.field f] [i] el c typed ?_ at_
    simp [walkPath, hf, at_]
  | payload vn f vs i _ hv hf c1 c2 =>
    refine laws.parts (fun _ => none) a ty [.payload vn f] [i] el c typed ?_ at_
    simp [walkPath, hv, hf, at_, c1, c2]
  | slot k _ he => exact laws.slots_typed ty el a c k typed he at_
  | entry k _ he => exact laws.entries_typed ty el a c k typed he at_

/-- What a value holds where steps of its type lead is of the type they lead to. -/
theorem leads_typed (laws : StateLaws σ) {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path}
    (way : TypeLeads σ tags ty q el) : ∀ {a c : Owned}, tags = tagsIn a → σ.typed a ty = true → a.at? q = some c →
      σ.typed c el = true := by
  induction way with
  | nil _ _ =>
    intro a c _ typed at_
    rw [Writes.at_nil] at at_
    obtain rfl := Option.some.inj at_
    exact typed
  | cons t q mid el step _ ih =>
    intro a c eq typed at_
    subst eq
    rw [rel_at?_append] at at_
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 at_
    have tag : tagsIn a [] = a.tag? := by simp only [tagsIn, Writes.at_nil, Option.bind_some]
    rw [tag] at step
    exact ih (tagsIn_below hb) (step_typed laws typed step hb) hc

/-- A place holds a value of a type. -/
def ValueAt (σ : StateSetting) (s : Store) (x : Place × σ.Ty) : Prop :=
  ∃ w, ownedAt s x.1 = some w ∧ typedHeld σ (.owned w) x.2 = true

/-- An occupied part that steps lead to from a value of its type holds one of its own. -/
theorem led_value (laws : StateLaws σ) {s : Store} {u x : Place × σ.Ty} (led : LedFrom σ s u.1 u.2 x.1 x.2)
    (value : ∀ w, ownedAt s u.1 = some w → typedHeld σ (.owned w) u.2 = true) (there : (ownedAt s x.1).isSome = true) :
    ValueAt σ s x := by
  obtain ⟨u, tu⟩ := u
  obtain ⟨x, tx⟩ := x
  obtain ⟨q, eq, way⟩ := led
  dsimp only at eq way value there
  subst eq
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 there
  have at_ := hc
  rw [show u.below q = (⟨u.root, u.path ++ q⟩ : Place) from rfl, ownedAt_suffix] at at_
  obtain ⟨w, hw, at_⟩ := Option.bind_eq_some_iff.1 at_
  rw [tagsAt_owned hw] at way
  exact ⟨c, hc, typedHeld_of_typed laws (leads_typed laws way rfl (typed_of_typedHeld (value w hw)) at_)⟩

theorem there_value {s : Store} {ty : σ.Ty} {h : Held} (there : ReferentThere σ s ty h) :
    ∀ x ∈ h.typedPlaces ty, ValueAt σ s x := by
  obtain ⟨w, cap, typed⟩ := there
  cases h with
  | owned _ => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref p ks =>
    intro x mem
    rw [List.mem_singleton.1 mem]
    exact ⟨w, cap, typed⟩
  | range b es ks =>
    obtain ⟨_, _, el, elem, values⟩ := typed
    intro x mem
    obtain ⟨el', hel, mem⟩ := List.mem_flatMap.1 mem
    rw [elem] at hel
    obtain rfl := List.mem_singleton.1 hel
    obtain ⟨p, inside, rfl⟩ := List.mem_map.1 mem
    exact values p inside

/-! ## A reference no binding holds -/

/-- A reference no binding holds refers to a value of its type where it resolves. -/
theorem temporary_there (laws : StateLaws σ) {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) (was : TypedAt S v a) {ref : String}
    (unheld : S.holdersOf ref = []) (resolves : TemporaryResolves σ S v a ref) {h : Held} {tr ty : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some h) (typed : S.tyOf (S.canon ref) = some tr)
    (refers : σ.referent tr = some ty) : ReferentThere σ a.store ty h := by
  obtain ⟨t, _, target, _, led⟩ := resolves unheld h tr ty content typed refers
  have each : ∀ x ∈ h.typedPlaces ty, ValueAt σ a.store x := by
    intro x mem
    obtain ⟨there, u, spot, way⟩ := led x mem
    refine led_value laws way (fun w hw => ?_) there
    unfold rootSpots at spot
    rcases List.mem_append.1 spot with spot | spot
    · cases formal : S.formal? t.root with
      | some d => simp [formal] at spot
      | none =>
        cases at_ : a.place t.root with
        | none => simp [formal, at_] at spot
        | some p =>
          cases typedV : (S.rootVer t.root).bind S.tyOf with
          | none => simp [formal, at_, typedV] at spot
          | some b =>
            have eq : u = (p, b) := by simpa [formal, at_, typedV] using spot
            obtain ⟨ver, hv, typedV⟩ := Option.bind_eq_some_iff.1 typedV
            subst eq
            have get : a.store.get? p = some (.owned w) := by
              have hw : ownedAt a.store p = some w := hw
              rw [Writes.ownedAt_eq] at hw
              cases hg : a.store.get? p with
              | none =>
                rw [hg] at hw
                exact nomatch (show (none : Option Owned) = some w from hw)
              | some c =>
                rw [hg] at hw
                cases c with
                | owned x =>
                  obtain rfl := Option.some.inj (show some x = some w from hw)
                  rfl
                | _ => exact nomatch (show (none : Option Owned) = some w from hw)
            exact OwnWriteTyped.held_typed cover (mem_of_lookup _ hv) formal at_ typedV _ get
    · obtain ⟨⟨r, ver⟩, root, spot⟩ := List.mem_flatMap.1 spot
      dsimp only at spot
      cases contentV : contentIn (evalAll σ v S) ver with
      | none => simp [contentV] at spot
      | some h' =>
        cases typedV : (S.tyOf ver).bind σ.referent with
        | none => simp [contentV, typedV] at spot
        | some ty' =>
          obtain ⟨tv, typedV', refV⟩ := Option.bind_eq_some_iff.1 typedV
          rw [contentV, typedV] at spot
          cases oneV : (S.targetsOf S.nodes.length ver).filter (RefTarget.selected v (evalAll σ v S)) with
          | nil =>
            rw [oneV] at spot
            cases spot
          | cons t'' more =>
          cases more with
          | cons _ _ =>
            rw [oneV] at spot
            cases spot
          | nil =>
            rw [oneV] at spot
            dsimp only at spot
            split at spot
            · next cond =>
              rw [Bool.and_eq_true, Bool.and_eq_true] at cond
              obtain ⟨p, at_, still⟩ := (Option.any_eq_true _ _).1 cond.1.1
              obtain ⟨w', hw', ok⟩ := there_value (was r ver p h' tv ty' root at_ still contentV typedV' refV cond.1.2) u spot
              obtain rfl := Option.some.inj (hw'.symm.trans hw)
              exact ok
            · cases spot
  cases h with
  | owned _ =>
    rw [target_refers] at target
    cases target
  | ref q ks =>
    obtain ⟨w, hw, ok⟩ := each (q, ty) (List.mem_singleton.2 rfl)
    exact ⟨w, hw, ok⟩
  | range b es ks =>
    obtain ⟨_, _, _, _, run⟩ := targetAt_run target
    obtain ⟨el, elem⟩ := Option.isSome_iff_exists.1 run.element
    refine ⟨projectRange a.store es, rfl, run.nodup, fun p mem => (run.each p mem).1, el, elem, fun p mem => ?_⟩
    exact each (p, el) (List.mem_flatMap.2 ⟨el, by rw [elem]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨p, mem, rfl⟩⟩)

/-- What a reference that a write goes through refers to holds a value of its type. -/
theorem used_there (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {v : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track) (was : TypedAt S v a) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {h : Held} {tr ty : σ.Ty}
    (content : contentIn (evalAll σ v S) (S.canon ref) = some h) (typed : S.tyOf (S.canon ref) = some tr)
    (refers : σ.referent tr = some ty) : ReferentThere σ a.store ty h := by
  by_cases held : S.holdersOf ref = []
  · exact temporary_there laws cover was held resolves content typed refers
  · have known' : S.placesKnown (S.canon ref) = true := by
      unfold State.placesKnown
      rw [known_canon S _ (canon_of_has wf (has_of_tyOf typed))]
      exact known
    exact typed_holder laws wf cover al was (referenceValid_held valid held) held h tr ty content typed refers known'

/-! ## The value written -/

/-- A value of the type of its place replaces an occupied part of what a reference refers to. -/
theorem replaces_of (laws : StateLaws σ) {s : Store} {A : Place → σ.Ty → Prop} (aligned : Aligned σ s A) {h : Held}
    {ty tp : σ.Ty} {p : Place} {y : Option Held} (placed : ∀ x ∈ h.typedPlaces ty, Placed σ s A x)
    (there : ReferentThere σ s ty h) (led : Reached σ s A p tp) (present : p.path = [] ∨ (ownedAt s p).isSome = true)
    (written : y = none → p.path = []) (spared : Spares p y (some h))
    (leaves : ∀ g, y = some g → typedHeld σ g tp = true) : Replaces (σ := σ) s p y tp h ty := by
  intro x mem over
  obtain ⟨w, hw, ok⟩ := there_value there x mem
  have whole : p.path = [] → x.1 = p := fun empty => root_covered empty over
  have occupied : (ownedAt s p).isSome = true := by
    rcases present with empty | some_
    · rw [← whole empty, hw]
      rfl
    · exact some_
  refine ⟨occupied, ?_⟩
  rcases placed x mem with at_ | word
  · -- The place holds a value of its type, so the type is no reference's [REF-1].
    have plain : σ.referent tp = none := by
      obtain ⟨u, _, okU⟩ := led_value (u := x) (x := (p, tp)) laws (aligned_leads laws aligned at_ led over)
        (fun w' hw' => by rw [← Option.some.inj (hw.symm.trans hw')]; exact ok) occupied
      cases hr : σ.referent tp with
      | none => rfl
      | some r =>
        have no := laws.referent_no_value tp r u hr
        rw [typed_of_typedHeld okU] at no
        cases no
    cases y with
    | none =>
      have off := spared.out rfl h rfl x.1 (.inr (places_held mem))
      rw [whole (written rfl), covers_self] at off
      cases off
    | some g =>
      have typed := leaves g rfl
      cases g with
      | owned z => exact ⟨z, rfl, typed⟩
      | _ =>
        have refers : (σ.referent tp).isSome = true := (Bool.and_eq_true_iff.1 typed).2
        rw [plain] at refers
        cases refers
  · rw [word.beside p tp led] at over
    cases over

/-- The place of a write at a root has the type of the act's path, and holds a value where it
is no whole root. -/
theorem write_place (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) (params : FormalTypes S)
    {root ver : String} {path : SPath} {wk : WriteKind} (formed : (Act.write root path wk ver).formedIn S = true)
    {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track)
    (was : TypedAt S v a) (valid : formalValid S a root = true) {p : Place} (under : placeUnder σ S v root path = some p)
    (attributed : attributedWrite S a root p true = true) (alike : leadsAlike σ S v a root path = true) :
    ∃ tq, Reached σ a.store A p tq ∧ S.versionType root path = some tq ∧ (path = [] → S.formal? root = none → p.path = []) ∧
      (p.path = [] ∨ (ownedAt a.store p).isSome = true) := by
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed'
  obtain ⟨⟨⟨⟨⟨_, project⟩, _⟩, _⟩, _, written⟩, _⟩ := formed'
  have kept := State.writtenKept_kept written
  obtain ⟨old, hr⟩ : ∃ old, S.rootVer root = some old := by
    cases hr : S.rootVer root with
    | some old => exact ⟨old, rfl⟩
    | none => simp [State.capturePath, State.versionType, hr] at project
  obtain ⟨ty, ht⟩ := Writes.version_typed (wellFormed_iff.1 wf) hr
  have mem := mem_of_lookup _ hr
  have version := fun tq (pathed : pathTy σ ty path = some tq) =>
    (OwnWriteTyped.versionType_of wf mem hr ht path).trans pathed
  cases formal : S.formal? root with
  | none =>
    obtain ⟨p0, at_, _⟩ := cover.2.2.2.1 (root, old) mem
    obtain ⟨q, tq, eq, way, pathed, there, bare⟩ := OwnWriteTyped.write_led laws cover formal mem hr ht at_ under
    have spot : p0.path = [] ∧ A p0 ty := (al.root root old p0 ty mem formal at_ ht).imp id fun spot =>
      spot.resolve_right (Bool.eq_false_iff.1 (by
        have plain := attributed_plain attributed
        rw [eq] at plain
        exact plain))
    refine ⟨tq, ⟨p0, ty, spot.2, q, eq, way⟩, version tq pathed, fun e _ => ?_, ?_⟩
    · rw [eq, bare e]
      simpa [Place.below] using spot.1
    · cases q with
      | nil => exact .inl (by rw [eq]; simpa [Place.below] using spot.1)
      | cons i q => exact .inr (there (List.cons_ne_nil _ _))
  | some d =>
    have same : placeUnder σ S v root path = formalPlace σ S v a root path := by
      unfold leadsAlike at alike
      rw [formal] at alike
      simpa using alike
    rw [same] at under
    unfold formalPlace at under
    rw [formal] at under
    obtain ⟨_, eq, under⟩ := Option.bind_eq_some_iff.1 under
    obtain rfl := Option.some.inj eq
    obtain ⟨ty', typed, under⟩ := Option.bind_eq_some_iff.1 under
    rw [hr, Option.bind_some, ht] at typed
    obtain rfl := Option.some.inj typed
    obtain ⟨g, captured, sel⟩ := Option.bind_eq_some_iff.1 under
    obtain ⟨g', captured', there⟩ := typed_capture wf cover al params was hr formal ht valid kept
    obtain rfl := Option.some.inj (captured.symm.trans captured')
    obtain ⟨z, hz, q, tq, eqp, way, pathed, x, hx, _⟩ := OwnWriteTyped.selected_led laws sel there
    have entered : S.rootVer d.parameter = some (entryVerName d.parameter) := by
      unfold State.passedKept at kept
      rw [formal] at kept
      exact beq_iff_eq.1 kept
    obtain ⟨p0, at_, still⟩ : ∃ p0, a.place d.parameter = some p0 ∧ σ.refValid a.history p0.root = true := by
      unfold formalValid at valid
      rw [formal] at valid
      exact (Option.any_eq_true _ _).1 valid
    obtain ⟨spot, word⟩ := al.passed root old d p0 g ty mem formal entered at_ still captured ht z hz
    refine ⟨tq, ?_, version tq ((ValueActs.pathTy_canonical S.canon path ty).symm.trans pathed), (fun _ none_ => nomatch none_),
      .inr (by rw [hx]; rfl)⟩
    rcases spot with one | one
    · exact ⟨z.1, z.2, one, q, eqp, way⟩
    · rw [barred_attributes ((word one.beside).imp (fun none_ => ⟨d, formal, none_⟩) id) (congrArg Place.root eqp)] at attributed
      cases attributed

/-- The act that writes at a root leaves values where valid references refer. -/
theorem write_typed (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) (params : FormalTypes S)
    {made : List String} {root ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.write root path wk ver).formedIn S = true) (coded : Coded S (.write root path wk ver))
    (kept : ActKept S made (.write root path wk ver)) {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made) (taken : ActTaken σ S v a b (.write root path wk ver))
    (output : ActOutput S (.write root path wk ver) v w) :
    TypedWith (S.perform (.write root path wk ver)) w b (madeNext S made (.write root path wk ver)) := by
  obtain ⟨A, al, follows⟩ := lasts
  refine typed_write laws wf formed coded.1 kept cover al (fun x mem => (follows x mem).2) was taken output ?_
  intro p y tp under gives _ led tg h ty settled there spared
  obtain ⟨p', y', valid, under', gives', _, _, attributed, _, _, _, alike, leaves⟩ := taken
  obtain rfl := Option.some.inj (under'.symm.trans under)
  obtain ⟨tq, reached, version, whole, present⟩ := write_place laws wf params formed cover al was.1 valid under attributed alike
  obtain rfl := aligned_type (aligned_reached laws al.aligned) led reached
  have same : y' = y := by
    cases wk with
    | value x => exact gives'.1.trans gives.1.symm
    | effect => exact absurd rfl coded.1
    | consumed => exact Eq.trans gives' gives.symm
  subst same
  refine replaces_of laws al.aligned settled.places there led present (fun none_ => ?_) spared fun g eq => ?_
  · have consumed := gone_of_gives coded.1 gives none_
    exact whole (coded.2 consumed).1 (coded.2 consumed).2
  · obtain ⟨t, typed, ok⟩ := leaves g eq
    obtain rfl := Option.some.inj (typed.symm.trans version)
    exact ok

/-- The act that writes through a reference leaves values where valid references refer. -/
theorem through_typed (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {made : List String}
    {ref ver : String} {path : SPath} {wk : WriteKind} (formed : (Act.through ref path wk ver).formedIn S = true)
    (coded : Coded S (.through ref path wk ver)) {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made) (taken : ActTaken σ S v a b (.through ref path wk ver))
    (output : ActOutput S (.through ref path wk ver) v w) :
    TypedWith (S.perform (.through ref path wk ver)) w b (madeNext S made (.through ref path wk ver)) := by
  obtain ⟨A, al, _⟩ := lasts
  refine ⟨typed_through laws wf formed coded.1 cover al was.1 taken output ?_, fun _ h => nomatch h⟩
  intro t p y tp one under gives _ led tg h ty settled there spared
  obtain ⟨t', p', y', _, _, one', valid, under', gives', _, _, attributed, _, _, _, resolves, leaves⟩ := taken
  obtain rfl : t = t' := (List.cons.inj (one.symm.trans one')).1
  obtain rfl := Option.some.inj (under'.symm.trans under)
  have same : y' = y := by
    cases wk with
    | value x => exact gives'.1.trans gives.1.symm
    | effect => exact absurd rfl coded.1
    | consumed => exact absurd rfl coded.2
  subst same
  have known : S.placesKnown ref = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2
  obtain ⟨g, tr, ty0, content, typed0, refers, sel⟩ := through_parts under
  have value := used_there laws wf cover al was.1 valid resolves known content typed0 refers
  obtain ⟨z, hz, q, tq, eqp, way, pathed, x, hx, _⟩ := OwnWriteTyped.selected_led laws sel value
  have reached : Reached σ a.store A p' tq := by
    rcases reference_spots laws wf cover al (has_of_tyOf typed0) valid resolves known one content typed0 refers z hz with
      ⟨u, tu, spot, way'⟩ | ⟨_, only⟩
    · exact ⟨u, tu, spot, ledFrom_trans way' ⟨q, eqp, way⟩⟩
    · rw [barred_attributes only (congrArg Place.root eqp)] at attributed
      cases attributed
  obtain rfl := aligned_type (aligned_reached laws al.aligned) led reached
  refine replaces_of laws al.aligned settled.places there led (.inr (by rw [hx]; rfl))
    (fun none_ => absurd (gone_of_gives coded.1 gives none_) coded.2) spared fun g' eq => ?_
  obtain ⟨t', typed, ok⟩ := leaves g' eq
  rw [typed0, Option.bind_some, refers, Option.bind_some] at typed
  obtain rfl := Option.some.inj (typed.symm.trans ((ValueActs.pathTy_canonical S.canon path ty0).symm.trans pathed))
  exact ok

end Kernel.DescribeProof.HeldReferences
