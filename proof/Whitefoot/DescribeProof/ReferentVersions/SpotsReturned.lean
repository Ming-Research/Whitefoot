module

public import Whitefoot.DescribeProof.HeldReferences.Returns
public import Whitefoot.DescribeProof.ReferentVersions.ArgumentSpots
public import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
public import Whitefoot.DescribeProof.WaysKept.BodyTarget
public import Whitefoot.DescribeProof.WaysKept.ReturnedParts

/-!
# The written parameters' places after a call (#2263)

A call that writes into what a parameter refers to writes at or below a place its
argument holds, to which steps of types lead from one the parameter was given
(`call_led`). Where each such place has a value of its type after the call, each place
the parameters were given does (`spots_returned`): a call writes none strictly above
one (`call_exact`), so the ways between them stay, and a place above a written argument
changes only in parts that are typed again (`returned_parts`). The call can write an
element of another parameter's range whole, where the row names only the range's length.
The row's entry over the element goes there by fields, and a typed value has each of
those (`cut_present`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Growing StateProof.CallWrites StateProof.Writes
open DescribeProof.FormalsApart DescribeProof.HeldReferences
open DescribeProof.ReferencesSelect (leads_congr tagsAt_owned)
open StepHeads (head_tag)
open WaysKept (WritesPlace returned_parts head_unwritten head_eq)

variable {σ : StateSetting}

/-- No place a capture holds lies below another it holds. -/
theorem held_once {c : Held} (apart : ∀ b es ks, c = .range b es ks → placesApart es = true) {u z : Place}
    (hu : u ∈ heldPlaces c) (hz : z ∈ heldPlaces c) (over : u.covers z = true) : u = z := by
  cases c with
  | owned => cases hu
  | ref => exact (List.mem_singleton.1 hu).trans (List.mem_singleton.1 hz).symm
  | range b es ks =>
    obtain ⟨i, left⟩ := List.mem_iff_getElem?.1 (show u ∈ es from hu)
    obtain ⟨j, right⟩ := List.mem_iff_getElem?.1 (show z ∈ es from hz)
    obtain rfl := placesApart_index (apart b es ks rfl) left right over (covers_self z)
    exact Option.some.inj (left.symm.trans right)

/-! ## The part a row entry names -/

private theorem step_present (laws : StateLaws σ) {y : Owned} {w : Option Owned} {t el tz : σ.Ty} {i : Nat} {q : Path}
    {o : ObservationStep} (part : ObservationStep.part σ y t o = some ([i], el)) (typed : σ.typed y t = true)
    (tags : ∀ p, p <+: i :: q → p ≠ i :: q →
      (y.at? p).bind Owned.tag? = (w.bind fun x => x.at? p).bind Owned.tag?)
    (way : TypeLeads σ (tagsIn y) t (i :: q) tz)
    (next : ∀ c : Owned, σ.typed c el = true →
      (∀ p, p <+: q → p ≠ q →
        (c.at? p).bind Owned.tag? = ((w.bind fun x => x.at? [i]).bind fun x => x.at? p).bind Owned.tag?) →
      TypeLeads σ (tagsIn c) el q tz → (c.at? q).isSome = true) : (y.at? (i :: q)).isSome = true := by
  obtain ⟨c, here⟩ := Option.isSome_iff_exists.mp (laws.part_present t el y o [i] typed part)
  have step := DescribeProof.ReferencesSelect.typeStep_of_part part
  have single : TypeLeads σ (tagsIn y) t ([i] ++ []) el := .cons [i] [] el el step (.nil _ _)
  obtain ⟨r, eq, rest⟩ := DescribeProof.ReferencesSelect.leads_split laws single way ⟨q, rfl⟩
  have same : r = q := by simpa using eq.symm
  rw [same] at rest
  have rest : TypeLeads σ (fun r => tagsIn y ([i] ++ r)) el q tz := rest
  rw [DescribeProof.ReferencesSelect.tagsIn_below here] at rest
  show (y.at? ([i] ++ q)).isSome = true
  rw [rel_at?_append, here]
  refine next c (ObligationProblem.part_typed laws typed part here) (fun p pre ne => ?_) rest
  have above := tags ([i] ++ p) ((List.prefix_append_right_inj [i]).2 pre) fun eq =>
    ne (List.append_cancel_left (as := [i]) eq)
  rw [StateProof.CallWrites.at_append, rel_at?_append, here] at above
  exact above

/-- **A typed value has the part a row entry names**, where its tags on the way are those
the entry was read by. The entry goes by fields and by payloads of the variants met, and
steps of types lead to no word of a measure. -/
theorem cut_present (laws : StateLaws σ) (beside : WordsApart σ) {ty tz : σ.Ty} {o : ObservationPath}
    {steps : List RowStep} {idx : String → Option Int} {base : Path} {w : Option Owned} {part : ObservedPart} {y : Owned}
    (cut : CutAt σ ty o steps) (mem : part ∈ observePath σ idx o base ty w false) (terminal : part.support = false)
    (typed : σ.typed y ty = true)
    (tags : ∀ p, p <+: steps.map RowStep.part → p ≠ steps.map RowStep.part →
      (y.at? p).bind Owned.tag? = (w.bind fun x => x.at? p).bind Owned.tag?)
    (way : TypeLeads σ (tagsIn y) ty (steps.map RowStep.part) tz) :
    (y.at? (steps.map RowStep.part)).isSome = true := by
  induction cut generalizing base w y with
  | stop =>
    rw [List.map_nil, at_nil]
    rfl
  | @field t f i el o steps atField _ ih =>
    rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
    split at mem
    · exact step_present laws (i := i) (q := steps.map RowStep.part) (o := .field f) (by simp [ObservationStep.part, atField]) typed tags way
        fun c fits below rest => ih mem fits below rest
    · rw [List.mem_singleton] at mem
      subst part
      cases terminal
  | @payload t v f tag i el o steps atField _ ih =>
    have same : y.tag? = w.bind Owned.tag? := by
      have top := tags [] List.nil_prefix (List.cons_ne_nil _ _).symm
      rw [at_nil, Option.bind_some] at top
      rw [top]
      cases w with
      | none => rfl
      | some x => rw [Option.bind_some, at_nil]
    rw [step_payload, List.mem_cons] at mem
    rcases mem with eq | mem
    · subst part
      cases terminal
    cases variants : σ.variants t with
    | none => simp [variants] at mem
    | some vs =>
      simp only [variants, atField] at mem
      split at mem
      · rename_i active
        exact step_present laws (i := i) (q := steps.map RowStep.part) (o := .payload v f)
          (by simp only [ObservationStep.part, variants, atField, same, active, ite_true]) typed tags way
          fun c fits below rest => ih mem fits below rest
      · cases mem
  | @measure t m i tail word _ =>
    exfalso
    cases w with
    | none =>
      rw [step_measure] at mem
      simp only [layoutWords, List.nil_append, List.mem_singleton] at mem
      subst part
      cases terminal
    | some a =>
      rw [observe_measure, List.mem_append, List.mem_singleton] at mem
      rcases mem with dep | eq
      · exact absurd (layoutWords_marks _ _ _ _ part dep).2 (by simp [terminal])
      subst part
      cases found : σ.measurePath t a m with
      | none => simp [found] at terminal
      | some path =>
        have same := word a path found
        subst path
        obtain ⟨j, rest, eq, _, _, apart⟩ := beside t a [i] (.inl ⟨m, found⟩)
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        rcases DescribeProof.ReferencesSelect.leads_first way with ⟨no, _⟩ | ⟨p, u, mid, whole, step, _⟩
        · cases no
        · exact (pathsApart_iff.1 (apart _ _ _ step)).1 ⟨u, whole.symm⟩

section Call

variable {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- What a written place `x` covers of a set is `x` itself: the place `u`, or one that
holds a value in the store `t` if `u` holds one of its type there. -/
def OnlyAt (σ : StateSetting) (t : Store) (A : Place → σ.Ty → Prop) (u : Place) (tu : σ.Ty) (x : Place) : Prop :=
  ∀ z tz, A z tz → x.covers z = true → x = z ∧
    (z = u ∨ ∀ c, ownedAt t u = some c → σ.typed c tu = true → (ownedAt t z).isSome = true)

/-- A return keeps a selected write attributed to the root it names. -/
theorem returned_attribution {r : String} {q : Place} (ret : CallReturned σ st info v a b params result)
    (listed : (r, q) ∈ callPlaces σ st info v a.store) : attributedWrite st a r q = true := by
  obtain ⟨w, mem, t, chosen, eq, found⟩ := mem_callPlaces.mp listed
  have returned := returned_of (u := v) rfl rfl rfl ret
  obtain ⟨target, ps, one, places⟩ := returned.one w mem
  rw [one, List.mem_singleton] at chosen
  subst t
  rw [places] at found
  have attr := returned.attributed w mem target ps one places q found
  rw [eq] at attr
  exact attr

section Row

variable {α : Type} {known : List (String × FormalReads)} {body : Body α} {act : ActId} {T : String → σ.Ty → Prop}

/-- A place a call writes is apart from everything the written parameters refer to, or
lies under an entry of the row for one of them, which the call's store shows. -/
theorem call_attributed (S : RowStart known body act st a) (laws : StateLaws σ) (formed : info.formedIn st = true)
    (selected : RowsSelected σ st body.row) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result)
    (versions : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true) {r : String} {x : Place}
    (written : (r, x) ∈ callPlaces σ st info v a.store) :
    (∀ z tz, WrittenSpot σ body.row known a.entry act T z tz → x.overlaps z = false) ∨
    ∃ d h, st.formal? r = some d ∧ a.entry.root? (.binding act (entryName d.parameter)) = some h ∧
      (∀ b es ks, h = .range b es ks → placesApart es = true) ∧
      ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry a.entry act e x ∧
        ∀ q ks old ty, h = .ref q ks → st.rootVer r = some old → st.tyOf old = some ty →
          ∃ (o : ObservationPath) (part : ObservedPart) (idx : String → Option Int), CutAt σ ty o e.path.steps ∧
            part ∈ observePath σ idx o [] ty (ownedAt a.store q) false ∧ part.support = false := by
  have well := S.wf.wellFormed
  have rooted := call_rooted formed
  have away := written_plain formed written
  obtain ⟨⟨ref, row⟩, _, tg, _, eq, found⟩ := mem_callPlaces.mp written
  subst eq
  have found : x ∈ (rowPlaces σ st v a.store ref tg row).getD [] := found
  obtain ⟨qs, places⟩ : ∃ qs, rowPlaces σ st v a.store ref tg row = some qs := by
    cases places : rowPlaces σ st v a.store ref tg row with
    | none => simp [places] at found
    | some qs => exact ⟨qs, rfl⟩
  have hx : x ∈ qs := by simpa [places] using found
  obtain ⟨_, _, _, _, _, _, _, value, _, _, _, paths⟩ := rowPlaces_spec places
  obtain ⟨old, ver, _⟩ := Option.bind_eq_some_iff.mp value
  have inRoots := mem_of_lookup _ ver
  cases dest : st.formal? tg.root with
  | none =>
    left
    rintro z tz ⟨r, d, _, c, found, _, saved, _, hz⟩
    have formal : st.formal? r = some d := by
      rw [Iterations.formal?_known well r, S.knows, found]
    obtain ⟨own, version⟩ := Option.isSome_iff_exists.mp (versions r d formal)
    have cap := (S.saved r d found).symm.trans saved
    obtain ⟨base, placed, _⟩ := cover.2.2.2.1 (tg.root, old) inRoots
    dsimp only at placed
    obtain ⟨path, land, _⟩ := paths x hx
    unfold pathOf at land
    rw [cover.2.1, placed] at land
    have plain : (st.rangeSource tg.root ref).projection = none := by
      simp [State.rangeSource, State.projectionOf, dest]
    have eq := path_plain (ks := []) plain land
    simp only [placeOf, Option.some.injEq] at eq
    have off := S.separate.beside laws well cover rooted tg.root old inRoots dest away base placed
      (r, own) (mem_of_lookup _ version) d formal c cap z (typed_held hz)
    refine ov_apart_of_covers off ?_ (ov_covers_refl z)
    rw [← eq]
    exact covers_append base path
  | some d =>
    right
    obtain ⟨h, K, same⟩ := root_capture laws cover rooted ret.1 inRoots
    have cap := same d dest
    obtain ⟨ty, type⟩ := tyOf_of_has (has_of_isVer (wf_rootVer well (tg.root, old) inRoots))
    have saved := (S.saved tg.root d (S.formal dest)).trans cap
    obtain ⟨region, inRow, _, part, seen, terminal, E, physical, above⟩ :=
      attributed_selection dest cap ver type (returned_attribution ret written)
    obtain ⟨e, he, cat, param, cut⟩ :=
      (S.rows laws selected cover rooted).2 _ _ _ _ _ dest ver type cap region inRow
    let offset := fun x => frozenIndex st a.entry (a.inputs d) d (.name x)
    have seen : part ∈ observePath σ offset (region.reached.region (frozenIndex st a.entry (a.inputs d) d)) [] ty
      (captureContents a.store h) (isRange h) := seen
    have under : UnderEntry a.entry act e x :=
      under_entry (idx := offset) (w := captureContents a.store h) (by rw [param]; exact saved) cut seen terminal
        physical above
    refine ⟨d, h, rfl, saved, K.apart, e, he, cat, param, under, fun q ks old' ty' isRef ver' type' => ?_⟩
    obtain rfl := Option.some.inj (ver.symm.trans ver')
    obtain rfl := Option.some.inj (type.symm.trans type')
    subst isRef
    exact ⟨_, part, offset, cut, seen, terminal⟩

/-- A place a call writes is the only one of the written parameters' it covers. -/
theorem call_exact (S : RowStart known body act st a) (laws : StateLaws σ) (formed : info.formedIn st = true)
    (selected : RowsSelected σ st body.row) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result)
    (versions : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true) {r : String} {x : Place}
    (written : (r, x) ∈ callPlaces σ st info v a.store) {z : Place} {tz : σ.Ty}
    (spot : WrittenSpot σ body.row known a.entry act T z tz) (over : x.covers z = true) : x = z := by
  rcases call_attributed (T := T) S laws formed selected cover ret versions written with
    off | ⟨d, h, dest, saved, apart, e, he, cat, param, under, _⟩
  · have no := off z tz spot
    unfold Place.overlaps at no
    rw [over, Bool.true_or] at no
    cases no
  rcases S.owns (S.formal dest) saved he cat param under spot over with held | eq
  · obtain ⟨q, hq, above⟩ := under_held (by rw [param]; exact saved) under
    have same := held_once apart hq held (ov_covers_trans above over)
    rw [same] at above
    exact Kernel.covers_antisymm over above
  · exact eq

/-- **A place a call writes through an argument** is apart from everything the written
parameters refer to, or steps lead to the argument's place above it from one place they
were given. What the write covers of them is that one, or an element of another
parameter's range, which the call leaves occupied. -/
theorem call_led (S : RowStart known body act st a) (laws : StateLaws σ) (beside : WordsApart σ) (parented : Parented st)
    (formed : info.formedIn st = true) (selected : RowsSelected σ st body.row) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result)
    (versions : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true)
    (types : ∀ r d old ty, st.formal? r = some d → st.rootVer r = some old → st.tyOf old = some ty → T r ty)
    (aligned : Aligned σ a.store (WrittenSpot σ body.row known a.entry act T))
    {arg : Held} {t rty tp : σ.Ty} {x y : Place} (writes : WritesPlace σ st info v a.store arg t x)
    (refers : σ.referent t = some rty) (listed : (y, tp) ∈ arg.typedPlaces rty) (over : y.covers x = true) :
    (∀ z tz, WrittenSpot σ body.row known a.entry act T z tz → x.overlaps z = false) ∨
    ∃ u tu, WrittenSpot σ body.row known a.entry act T u tu ∧ LedFrom σ a.store u tu y tp ∧
      OnlyAt σ b.store (WrittenSpot σ body.row known a.entry act T) u tu x := by
  have well := S.wf.wellFormed
  have rooted := call_rooted formed
  obtain ⟨ref, row, mem, content, typed, tg, chosen, qs, places, hx⟩ := writes
  obtain ⟨canon, _⟩ := written_known well formed mem
  obtain ⟨_, _, _, _, _, _, _, value, _, _, _, _⟩ := rowPlaces_spec places
  obtain ⟨old, ver, _⟩ := Option.bind_eq_some_iff.mp value
  have inRoots := mem_of_lookup _ ver
  have written : (tg.root, x) ∈ callPlaces σ st info v a.store := by
    refine mem_callPlaces.mpr ⟨(ref, row), mem, tg, chosen, rfl, ?_⟩
    show x ∈ (rowPlaces σ st v a.store ref tg row).getD []
    rw [places]
    exact hx
  rcases call_attributed (T := T) S laws formed selected cover ret versions written with
    off | ⟨d, h, dest, saved, apart, e, he, cat, param, under, entry⟩
  · exact .inl off
  right
  have cap := (S.saved tg.root d (S.formal dest)).symm.trans saved
  obtain ⟨ty, type⟩ := tyOf_of_has (has_of_isVer (wf_rootVer well (tg.root, old) inRoots))
  obtain ⟨u, tu, hu, led⟩ := argument_spot laws S.wf parented rooted cover (List.mem_filter.1 chosen).1 places hx
    dest ver type cap (by rw [canon]; exact content) (by rw [canon, typed]; exact refers) listed over
  have own : WrittenSpot σ body.row known a.entry act T u tu :=
    ⟨tg.root, d, ty, h, S.formal dest, types _ d old ty dest ver type, saved, ⟨e, he, cat, param⟩, hu⟩
  refine ⟨u, tu, own, led, fun z tz spot above => ?_⟩
  refine ⟨call_exact S laws formed selected cover ret versions written spot above, ?_⟩
  have down : u.covers z = true := ov_covers_trans (ledFrom_covers led) (ov_covers_trans over above)
  obtain ⟨E, chose, overE⟩ := under
  rcases S.owns (S.formal dest) saved he cat param ⟨E, chose, ov_covers_refl E⟩ spot (ov_covers_trans overE above) with
    held | eq
  · exact .inl (held_once apart (typed_held hu) held down).symm
  rw [eq, param, saved] at chose
  cases h with
  | owned => cases hu
  | range base es ks =>
    rw [heldRowPlaces_range] at chose
    split at chose
    · have held : z ∈ heldPlaces (.range base es ks) := chose
      exact .inl (held_once apart (typed_held hu) held down).symm
    · cases chose
  | ref q ks =>
    right
    intro c now fits
    obtain ⟨atPlace, atType⟩ := Prod.mk.inj (List.mem_singleton.1 hu)
    obtain ⟨o, part, idx, cut, seen, terminal⟩ := entry q ks old ty rfl ver type
    rw [← atType] at cut seen
    rw [← atPlace] at seen
    rw [heldRowPlaces_ref, List.mem_singleton, ← atPlace] at chose
    obtain ⟨r, eq', leads⟩ := aligned u tu z tz own spot down
    have path : r = e.path.below := List.append_cancel_left (congrArg Place.path (eq'.symm.trans chose))
    rw [path] at leads
    have tags : ∀ p, p <+: e.path.below → p ≠ e.path.below →
        tagAt b.store (u.below p) = tagAt a.store (u.below p) := by
      intro p pre ne
      have over' : (u.below p).covers z = true := by
        rw [chose]
        exact ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj u.path).2 pre⟩
      refine head_tag (head_unwritten ret fun w hw => Bool.eq_false_iff.mpr fun hit => ne ?_)
      have same := call_exact (r := w.1) (x := w.2) S laws formed selected cover ret versions hw spot
        (ov_covers_trans hit over')
      rw [same] at hit
      exact List.append_cancel_left (congrArg Place.path ((Kernel.covers_antisymm over' hit).trans chose))
    have present := cut_present laws beside cut seen terminal fits (fun p pre ne => by
      have same := tags p pre ne
      unfold tagAt at same
      rw [WaysKept.owned_below, WaysKept.owned_below, now, Option.bind_some] at same
      exact same) (by
        rw [← tagsAt_owned now]
        exact leads_congr leads fun p pre ne => tags p pre ne)
    rw [chose, WaysKept.owned_below, now, Option.bind_some]
    exact present

end Row

/-- **A call leaves the places of a set typed** where each place it writes is apart from
them, or lies below a place steps lead to from one of them, which holds a value of its
type after the call, and covers of the set at most itself (`OnlyAt`). -/
theorem spots_returned (laws : StateLaws σ) (ret : CallReturned σ st info v a b params result)
    {A : Place → σ.Ty → Prop} (aligned : Aligned σ a.store A) (held : SpotsHeld σ a.store A)
    (each : ∀ x ∈ callPlaces σ st info v a.store, (∀ z tz, A z tz → x.2.overlaps z = false) ∨
      ∃ (y : Place) (tp : σ.Ty) (u : Place) (tu : σ.Ty), y.covers x.2 = true ∧ A u tu ∧
        LedFrom σ a.store u tu y tp ∧ OnlyAt σ b.store A u tu x.2 ∧ (ownedAt a.store y).isSome = true ∧
        ∃ w, ownedAt b.store y = some w ∧ σ.typed w tp = true) :
    Aligned σ b.store A ∧ SpotsHeld σ b.store A := by
  have whole : ∀ x ∈ callPlaces σ st info v a.store, ∀ z tz, A z tz → x.2.covers z = true → x.2 = z := by
    intro x hx z tz hz over
    rcases each x hx with off | ⟨_, _, _, _, _, _, _, only, _⟩
    · have no := off z tz hz
      unfold Place.overlaps at no
      rw [over, Bool.true_or] at no
      cases no
    · exact (only z tz hz over).1
  have tags : ∀ z tz, A z tz → ∀ d : Place, d.covers z = true → d ≠ z → tagAt b.store d = tagAt a.store d := by
    intro z tz hz d above ne
    refine head_tag (head_unwritten ret fun x hx => Bool.eq_false_iff.mpr fun over => ne ?_)
    rw [whole x hx z tz hz (ov_covers_trans over above)] at over
    exact Kernel.covers_antisymm above over
  -- A place below one that is typed after the call, and steps lead to it there.
  have below : ∀ z tz, A z tz → ∀ (y : Place) (tp : σ.Ty) (u : Place) (tu : σ.Ty), y.covers z = true → A u tu →
      LedFrom σ a.store u tu y tp → ∀ w, ownedAt b.store y = some w → σ.typed w tp = true →
      ∀ d, ownedAt b.store z = some d → σ.typed d tz = true := by
    intro z tz hz y tp u tu over hu led w now fits d right
    obtain ⟨q, eq, way⟩ := ledFrom_split laws led
      (aligned u tu z tz hu hz (ov_covers_trans (ledFrom_covers led) over)) over
    have way : TypeLeads σ (tagsAt b.store y) tp q tz := leads_congr way fun r pre ne => by
      refine tags z tz hz (y.below r) ?_ fun same => ne ?_
      · rw [eq]
        exact ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj y.path).2 pre⟩
      · rw [eq] at same
        exact List.append_cancel_left (congrArg Place.path same)
    rw [eq, WaysKept.owned_below, now, Option.bind_some] at right
    exact leads_typed laws way (tagsAt_owned now) fits right
  have untouched : ∀ z tz, A z tz → (∀ x ∈ callPlaces σ st info v a.store, x.2.covers z = false) →
      ∃ d, ownedAt b.store z = some d ∧ σ.typed d tz = true := by
    intro z tz hz free
    obtain ⟨c, left, typed⟩ := held z tz hz
    obtain ⟨d, right⟩ : ∃ d, ownedAt b.store z = some d := by
      have same := head_eq (head_unwritten ret free)
      rw [left] at same
      cases now : ownedAt b.store z with
      | none =>
        rw [now] at same
        cases same
      | some d => exact ⟨d, rfl⟩
    refine ⟨d, right, ?_⟩
    by_cases above : ∃ (y : Place) (tp : σ.Ty) (u : Place) (tu : σ.Ty),
        y.covers z = true ∧ A u tu ∧ LedFrom σ a.store u tu y tp ∧
        ∃ w, ownedAt b.store y = some w ∧ σ.typed w tp = true
    · obtain ⟨y, tp, u, tu, over, hu, led, w, now, fits⟩ := above
      exact below z tz hz y tp u tu over hu led w now fits d right
    refine returned_parts laws ret left right typed
      (Y := fun y => y.overlaps z = false ∨ (y.covers z = false ∧ (ownedAt a.store y).isSome = true ∧
        ∃ tp, Reached σ a.store A y tp ∧ ∃ w, ownedAt b.store y = some w ∧ σ.typed w tp = true))
      (fun x hx => ?_) (fun y at_ => ?_) ?_
    · rcases each x hx with off | ⟨y, tp, u, tu, up, hu, led, _, present, typedAt⟩
      · exact ⟨x.2, .inl (off z tz hz), ov_covers_refl x.2⟩
      · exact ⟨y, .inr ⟨Bool.eq_false_iff.mpr fun over => above ⟨y, tp, u, tu, over, hu, led, typedAt⟩, present, tp,
          ⟨u, tu, hu, led⟩, typedAt⟩, up⟩
    · rcases at_ with off | ⟨off, _⟩
      · exact (Bool.or_eq_false_iff.mp off).1
      · exact off
    · rintro r (off | ⟨_, present, tp, reached, w, now, fits⟩)
      · have no := (Bool.or_eq_false_iff.mp off).2
        rw [ov_covers_below z r] at no
        cases no
      obtain ⟨r', eq, steps⟩ := aligned_leads laws aligned hz reached (ov_covers_below z r)
      obtain rfl : r = r' := List.append_cancel_left (congrArg Place.path eq)
      rw [tagsAt_owned left] at steps
      rw [WaysKept.owned_below, left, Option.bind_some] at present
      rw [WaysKept.owned_below, right, Option.bind_some] at now
      exact ⟨present, tp, w, steps, now, fits⟩
  refine ⟨aligned_tags aligned tags, fun z tz hz => ?_⟩
  by_cases hit : ∃ x ∈ callPlaces σ st info v a.store, x.2.covers z = true
  · obtain ⟨x, hx, over⟩ := hit
    rcases each x hx with off | ⟨y, tp, u, tu, up, hu, led, only, _, w, now, fits⟩
    · have no := off z tz hz
      unfold Place.overlaps at no
      rw [over, Bool.true_or] at no
      cases no
    have lower := ov_covers_trans up over
    have down := ov_covers_trans (ledFrom_covers led) lower
    by_cases eq : z = u
    · subst eq
      obtain rfl := Kernel.covers_antisymm (ledFrom_covers led) lower
      obtain rfl := ledFrom_type led
      obtain rfl := aligned_type aligned hz hu
      exact ⟨w, now, fits⟩
    obtain ⟨c, top, good⟩ := untouched u tu hu fun x' hx' => Bool.eq_false_iff.mpr fun above => eq
      ((whole x' hx' z tz hz (ov_covers_trans above down)).symm.trans (whole x' hx' u tu hu above))
    obtain ⟨d, right⟩ := Option.isSome_iff_exists.mp (((only z tz hz over).2.resolve_left eq) c top good)
    exact ⟨d, right, below z tz hz y tp u tu lower hu led w now fits d right⟩
  · exact untouched z tz hz fun x hx => Bool.eq_false_iff.mpr fun over => hit ⟨x, hx, over⟩

end Call

end Kernel.ReferentVersions
