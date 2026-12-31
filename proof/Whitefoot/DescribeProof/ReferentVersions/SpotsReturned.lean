module

public import Whitefoot.DescribeProof.HeldReferences.Returns
public import Whitefoot.DescribeProof.ReferentVersions.ArgumentSpots
public import Whitefoot.DescribeProof.ReferentVersions.OrdinaryReturns
public import Whitefoot.DescribeProof.WaysKept.BodyTarget
public import Whitefoot.DescribeProof.WaysKept.ReturnedParts

/-!
# The written parameters' places after a call (#2263)

A call that writes into what a parameter refers to writes at or below a place its
argument holds, to which steps of types lead from one the parameter was given
(`call_led`). Where each such place has a value of its type after the call, each place
the parameters were given does (`spots_returned`): a call writes none strictly above
one, so the ways between them stay, and a place above a written argument changes only
in parts that are typed again (`returned_parts`).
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

section Call

variable {st : State σ} {info : CallInfo σ} {v : SValuation} {a b : ArrivalAt σ}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- **A place a call writes through an argument** is apart from everything the written
parameters refer to, or steps lead to the argument's place above it from one place they
were given, which is the only one the write can cover. -/
theorem call_led {α : Type} {known : List (String × FormalReads)} {body : Body α} {act : ActId}
    {T : String → σ.Ty → Prop} (S : RowStart known body act st a) (laws : StateLaws σ) (parented : Parented st)
    (formed : info.formedIn st = true) (selected : RowsSelected σ st body.row) (cover : CoversUnder σ st a v)
    (ret : CallReturned σ st info v a b params result)
    (versions : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true)
    (types : ∀ r d old ty, st.formal? r = some d → st.rootVer r = some old → st.tyOf old = some ty → T r ty)
    {arg : Held} {t rty tp : σ.Ty} {x y : Place} (writes : WritesPlace σ st info v a.store arg t x)
    (refers : σ.referent t = some rty) (listed : (y, tp) ∈ arg.typedPlaces rty) (over : y.covers x = true) :
    (∀ z tz, WrittenSpot σ body.row known a.entry act T z tz → x.overlaps z = false) ∨
    ∃ u tu, WrittenSpot σ body.row known a.entry act T u tu ∧ LedFrom σ a.store u tu y tp ∧
      ∀ z tz, WrittenSpot σ body.row known a.entry act T z tz → x.covers z = true → z = u := by
  have well := S.wf.wellFormed
  have rooted := call_rooted formed
  obtain ⟨ref, row, mem, content, typed, tg, chosen, qs, places, hx⟩ := writes
  obtain ⟨canon, _⟩ := written_known well formed mem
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
    have off := S.separate.beside laws well cover rooted tg.root old inRoots dest base placed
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
    have written : (tg.root, x) ∈ callPlaces σ st info v a.store := by
      refine mem_callPlaces.mpr ⟨(ref, row), mem, tg, chosen, rfl, ?_⟩
      show x ∈ (rowPlaces σ st v a.store ref tg row).getD []
      rw [places]
      exact hx
    have under : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry a.entry act e x := by
      refine attributed_region dest cap ver type ?_ (returned_attribution ret written)
      intro region inRow _
      obtain ⟨e, he, cat, param, selects⟩ :=
        (S.rows laws selected cover rooted).2 _ _ _ _ _ dest ver type cap region inRow
      exact ⟨e, he, cat, param, by rw [param]; exact saved, selects⟩
    obtain ⟨e, he, cat, param, below⟩ := under
    have savedAt : a.entry.root? (.binding act (entryName e.path.param)) = some h := by
      rw [param]
      exact saved
    obtain ⟨u, tu, hu, led⟩ := argument_spot laws S.wf parented rooted cover (List.mem_filter.1 chosen).1 places hx
      dest ver type cap (by rw [canon]; exact content) (by rw [canon, typed]; exact refers) listed over
    refine ⟨u, tu, ⟨tg.root, d, ty, h, S.formal dest, types _ d old ty dest ver type, saved,
      ⟨e, he, cat, param, under_elements savedAt below⟩, hu⟩, led, fun z tz spot above => ?_⟩
    exact (held_once K.apart (typed_held hu) (S.owns (S.formal dest) saved he cat param below spot above)
      (ov_covers_trans (ledFrom_covers led) (ov_covers_trans over above))).symm

/-- **A call leaves the places of a set typed** where each place it writes is apart from
them, or lies below a place steps lead to from one of them, which holds a value of its
type after the call, and covers no other place of the set. -/
theorem spots_returned (laws : StateLaws σ) (ret : CallReturned σ st info v a b params result)
    {A : Place → σ.Ty → Prop} (aligned : Aligned σ a.store A) (held : SpotsHeld σ a.store A)
    (each : ∀ x ∈ callPlaces σ st info v a.store, (∀ z tz, A z tz → x.2.overlaps z = false) ∨
      ∃ (y : Place) (tp : σ.Ty) (u : Place) (tu : σ.Ty), y.covers x.2 = true ∧ A u tu ∧
        LedFrom σ a.store u tu y tp ∧
        (∀ z tz, A z tz → x.2.covers z = true → z = u) ∧ (ownedAt a.store y).isSome = true ∧
        ∃ w, ownedAt b.store y = some w ∧ σ.typed w tp = true) :
    Aligned σ b.store A ∧ SpotsHeld σ b.store A := by
  have tags : ∀ z tz, A z tz → ∀ d : Place, d.covers z = true → d ≠ z → tagAt b.store d = tagAt a.store d := by
    intro z tz hz d above ne
    refine head_tag (head_unwritten ret fun x hx => Bool.eq_false_iff.mpr fun over => ?_)
    have through := ov_covers_trans over above
    rcases each x hx with off | ⟨y, _, u, _, up, _, led, only, _⟩
    · have no := off z tz hz
      unfold Place.overlaps at no
      rw [through, Bool.true_or] at no
      cases no
    · obtain rfl := only z tz hz through
      exact ne (Kernel.covers_antisymm above
        (ov_covers_trans (ledFrom_covers led) (ov_covers_trans up over)))
  have after := aligned_tags aligned tags
  refine ⟨after, fun z tz hz => ?_⟩
  obtain ⟨c, left, typed⟩ := held z tz hz
  by_cases hit : ∃ x ∈ callPlaces σ st info v a.store, x.2.covers z = true
  · obtain ⟨x, hx, over⟩ := hit
    rcases each x hx with off | ⟨y, tp, u, tu, up, hu, led, only, _, w, now, fits⟩
    · have no := off z tz hz
      unfold Place.overlaps at no
      rw [over, Bool.true_or] at no
      cases no
    · obtain rfl := only z tz hz over
      obtain rfl := Kernel.covers_antisymm (ledFrom_covers led) (ov_covers_trans up over)
      obtain rfl := ledFrom_type led
      obtain rfl := aligned_type aligned hz hu
      exact ⟨w, now, fits⟩
  have free : ∀ x ∈ callPlaces σ st info v a.store, x.2.covers z = false := fun x hx =>
    Bool.eq_false_iff.mpr fun over => hit ⟨x, hx, over⟩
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

end Call

end Kernel.ReferentVersions
