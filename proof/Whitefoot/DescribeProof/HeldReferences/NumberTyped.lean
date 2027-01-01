module

public import Whitefoot.DescribeProof.HeldReferences.NumberSteps
public import Whitefoot.DescribeProof.HeldReferences.Parameters

/-! # Referent types along transfers with both kinds of target -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences.WithNumbers

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

theorem typed_refPart (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {name ref : String} {path : SPath} {t : σ.Ty}
    (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    (kept : ActKept S made (.refPart name ref path t))
    {a b : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ S a v)
    (lasts : NumberLasts S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.refPart name ref path t)) (output : ActOutput S (.refPart name ref path t) v w)
    (coverT : CoversUnder σ (S.perform (.refPart name ref path t)) b w) :
    TypedWith (S.perform (.refPart name ref path t)) w b (madeNext S made (.refPart name ref path t)) := by
  refine typed_quiet laws wf formed rfl lasts was taken output ?_
  intro x hx
  obtain rfl : name = x := Option.some.inj hx
  obtain ⟨_, al, follows⟩ := lasts
  have valid := fun (held : S.holdersOf ref ≠ []) => referenceValid_held taken.2.2.1 held
  have parent := numbers_divided laws wf kept cover al (fun y hy => (follows y hy).2) List.mem_cons_self valid
  have next := (number_part laws wf formed cover taken output coverT parent).2
  rw [taken.1] at next
  apply next
  intro h tr ty content typed refers known
  rcases kept.divides ref List.mem_cons_self (by rw [typed, Option.bind_some, refers]; rfl) with held | mem
  · exact typed_holder laws wf cover al was.1 (valid held) held h tr ty content typed refers known
  · exact was.2 _ mem h tr ty content typed refers known

theorem typed_old {S T : State σ} (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation} (keeps : KeepsInputs S v w)
    {a b : ArrivalAt σ} (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop}
    (al : AliveNumbers S v a A) (was : TypedAt S v a) {r ver : String} (mem : (r, ver) ∈ S.roots)
    {p : Place} (at_ : a.place r = some p) (valid : σ.refValid b.history p.root = true)
    (stay : S.formal? r = none → ∀ h, a.store.get? p = some h → h.targets.isSome = true → σ.refValid b.history p.root = true →
      σ.refValid a.history p.root = true ∧
      ∀ t ty, contentIn (evalAll σ v S) ver = some h → S.tyOf ver = some t →
        σ.referent t = some ty → S.placesKnown ver = true → TracksEither S v a.store A ver → ReferentThere σ a.store ty h → ReferentThere σ b.store ty h) :
    TypedName T w b.store ver := by
  refine typed_name_move wf well sub keeps (has_of_isVer (wf_rootVer wf (r, ver) mem)) ?_
  intro h t ty content typed ref known
  cases formal : S.formal? r with
  | some d =>
    rw [al.clean r ver t mem (.inl (by rw [formal]; rfl)) typed (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have held := (ordinary_held cover mem formal at_).1.trans content
    have refers : h.targets.isSome = true := by
      cases h with
      | owned x => exact absurd content (al.refers r ver t mem typed (by rw [ref]; rfl) known x)
      | ref | range => rfl
    obtain ⟨before, move⟩ := stay formal h held refers valid
    exact move t ty content typed ref known (al.held r ver p mem at_ before) (was r ver p h t ty mem at_ before content typed ref known)

theorem typed_put (laws : StateLaws σ) {S T : State σ} (wf : S.WellFormed = true)
    (well : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation}
    (keeps : KeepsInputs S v w) {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    (same : a.sameBut b) {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) (was : TypedAt S v a)
    {p : Place} {tp : σ.Ty} (led : Reached σ a.store A p tp) {y : Option Held}
    (put : a.store.put p y = some b.store) {written : String} (apart : PlaceApart S a written p)
    {k : WriteKind} (gone : y = none → k = .consumed) (hist : historyAfter S a b p y (k.event p) = true)
    (part : ∀ tg h ty, Settled σ S v a.store A tg h ty → ReferentThere σ a.store ty h →
      Spares p y (some h) → Replaces (σ := σ) a.store p y tp h ty)
    (roots : ∀ r ver, (r, ver) ∈ T.roots →
      ((r, ver) ∈ S.roots ∧ r ≠ written) ∨ TypedName T w b.store ver) : TypedAt T w b := by
  intro r ver q h t ty mem at_ valid
  rcases roots r ver mem with ⟨old, off⟩ | new
  · rw [same.2.1] at at_
    refine typed_old wf well sub keeps cover al was old at_ valid ?_ h t ty
    intro formal g held refers still
    obtain ⟨before, kept⟩ := valid_beside_event apart hist old off formal at_ held refers still
    have spared := spares_of_event gone kept
    refine ⟨before, fun tr el content typed ref known track there => ?_⟩
    rcases track with ⟨ordinary, _⟩ | ⟨addr, keys, value, number⟩ | here
    · obtain ⟨tg, _, settled⟩ := ordinary _ _ _ content typed ref known
      exact referent_put laws al.aligned settled.places there led put spared (part tg g el settled there spared)
    rotate_left
    · obtain ⟨tg, _, length⟩ := here _ _ _ content typed ref known
      exact (length.put laws al.aligned led put (spares_of_event gone kept)).typed laws
    obtain rfl := Option.some.inj (content.symm.trans value)
    obtain ⟨sel, counted⟩ := number tr el typed ref known
    have ⟨tg, one, mark, other, hit⟩ := sel
    obtain ⟨_, z, eq, _⟩ := length_word laws mark other hit
    obtain ⟨rfl, rfl⟩ := Held.ref.inj eq
    have beside := (counted tg (by rw [one]; exact List.mem_cons_self)).2 z rfl
    refine (sel.put (w := z) laws al.aligned led put gone kept (table_apart (w := z) spared (beside p tp led)) ?_).2
    intro other same ne
    exact (ne (counted other (by rw [same]; exact List.mem_cons_self)).1.1).elim
  · exact new h t ty

/-- A direct write can give its new version a known reference only
by assigning a whole binding. The assigned value comes from the earlier
acts and the write is outside every place it refers to. -/
theorem typed_write (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {root ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.write root path wk ver).formedIn S = true) (coded : wk ≠ .effect)
    (kept : ActKept S made (.write root path wk ver))
    {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A)
    (tracked : ∀ x ∈ made, TracksEither S v a.store A x) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.write root path wk ver))
    (output : ActOutput S (.write root path wk ver) v w)
    (part : ∀ p y tp, placeUnder σ S v root path = some p → WriteGives S (evalAll σ v S) y wk →
      a.store.put p y = some b.store → Reached σ a.store A p tp →
      ∀ tg h ty, Settled σ S v a.store A tg h ty → ReferentThere σ a.store ty h →
        Spares p y (some h) → Replaces (σ := σ) a.store p y tp h ty) :
    TypedWith (S.perform (.write root path wk ver)) w b (madeNext S made (.write root path wk ver)) := by
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, after⟩ := perform_addsWF laws well _ formed
  obtain ⟨p, y, valid, under, gives, put, same, attr, apart, _, hist, alike, _⟩ := taken
  obtain ⟨tp, led⟩ := write_led wf al cover formed valid under attr alike
  refine ⟨typed_put laws wf after.wellFormed adds.nodes output.1 cover same al was.1 led put apart
    (gone_of_gives coded gives) hist (part p y tp under gives put led) ?_, fun _ h => nomatch h⟩
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨fresh, project⟩, reads⟩, types⟩, _⟩, _⟩ := formed
  obtain ⟨old, hr⟩ : ∃ old, S.rootVer root = some old := by
    cases hr : S.rootVer root with
    | some old => exact ⟨old, rfl⟩
    | none => simp [State.capturePath, State.versionType, hr] at project
  obtain ⟨ty, ht⟩ := Writes.version_typed well hr
  obtain ⟨k, shape, kind⟩ := write_kind (ver := ver) hr ht (path.canonical S.canon) (S.canonWrite wk)
  have shape : S.perform (.write root path wk ver) = (S.addNode ver (.ver k) ty).setRoot root ver := shape
  have node : (S.perform (.write root path wk ver)).node? ver = some ⟨ver, .ver k, ty⟩ := by
    rw [shape]
    exact addNode_node?_self S ver _ ty (fresh_name fresh).new
  intro r name mem
  rw [shape] at mem
  have roots := Iterations.setRoot_mem mem
  rw [addNode_roots] at roots
  rcases roots with eq | other
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    right
    intro h t el content typed ref known
    have eqType : ty = t := Option.some.inj ((Extend.tyOf_of_node? node).symm.trans typed)
    subst t
    rcases kind with ⟨nil, z, value, rfl⟩ | nothing
    · have empty := canonical_nil nil
      subst path
      cases wk with
      | effect | consumed => cases value
      | value x =>
        obtain rfl : S.canon x = z := WriteKind.value.inj value
        have has := has_of_isVal (canonWrite_reads reads (S.canon x) rfl)
        have typeX := write_value_type laws wf (x := x) hr ht types
        have refers : (σ.referent ty).isSome = true := by rw [ref]; rfl
        have asks := kept.putsWith tracked typeX refers
        have before := kept.binds x rfl (by rw [typeX]; exact refers)
        rw [Writes.content_node after w node rfl] at content
        have content := (content_kept wf after.wellFormed adds.nodes output.1 has).symm.trans content
        rw [(passes_on after.wellFormed (node?_mem node).1 (.inr (.inl rfl))).2,
          known_in wf after.wellFormed adds.nodes has] at known
        obtain ⟨tg, one, hit⟩ := (asks.tracked.selected laws content typeX ref known).1
        have outside := asks.outside wf cover al hr ht refers under apart has one hit
        refine referent_move (was.2 _ before h ty el content typeX ref known) ?_
        intro q mem z at_ ok
        have off := FormalsApart.apart_of_root (outside q.1 (.inr (places_held mem))).symm
        exact ⟨z, (ownedAt_put put off).trans at_, ok⟩
    · exact Bool.noConfusion (known.symm.trans (unknown_of_kind after.wellFormed (node?_mem node).1 nothing))
  · exact .inl other

/-- Through a reference every changed version is conditional and hence
has no known place. The remaining bindings use the same history argument
as for direct writes. -/
theorem typed_through (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {ref ver : String} {path : SPath} {k : WriteKind}
    (formed : (Act.through ref path k ver).formedIn S = true) (coded : k ≠ .effect)
    {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) (was : TypedAt S v a)
    (taken : ActTaken σ S v a b (.through ref path k ver))
    (output : ActOutput S (.through ref path k ver) v w)
    (part : ∀ t p y tp, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t] →
      throughPlace σ S v a.store ref t path = some p → WriteGives S (evalAll σ v S) y k →
      a.store.put p y = some b.store → Reached σ a.store A p tp →
      ∀ tg h ty, Settled σ S v a.store A tg h ty → ReferentThere σ a.store ty h →
        Spares p y (some h) → Replaces (σ := σ) a.store p y tp h ty) :
    TypedAt (S.perform (.through ref path k ver)) w b := by
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, after⟩ := perform_addsWF laws well _ formed
  obtain ⟨all, passed, past⟩ := past_through (place := path) (wk := k) well (Writes.through_formed well formed)
  obtain ⟨t, p, y, among, _, one, valid, under, gives, put, same, attr, apart, _, hist, resolves, _⟩ := taken
  have writes := through_writable formed one
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨has, _⟩, _⟩, _⟩, _⟩, _⟩, known⟩ := formed
  obtain ⟨tp, led⟩ := number_through_led laws wf cover al (has_of_isVal has) resolves known valid one under writes attr
  refine typed_put laws wf after.wellFormed adds.nodes output.1 cover same al was led put apart
    (gone_of_gives coded gives) hist (part t p y tp one under gives put led) ?_
  intro r name mem
  rcases past.mem (r, name) mem with ⟨old, off⟩ | ⟨_, _, _, _, _, _, _, node, _⟩
  · exact .inl ⟨old, off t (passed t among)⟩
  · refine .inr ?_
    intro _ _ _ _ _ _ known
    have unknown := unknown_of_kind after.wellFormed (node?_mem node).1 trivial
    exact Bool.noConfusion (known.symm.trans unknown)

theorem typed_leave (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {root : String} (formed : (Act.leave root).formedIn S = true)
    {a b : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ S a v)
    (lasts : NumberLasts S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.leave root)) (output : ActOutput S (.leave root) v w) :
    TypedWith (S.perform (.leave root)) w b (madeNext S made (.leave root)) := by
  obtain ⟨same, _, hist⟩ := taken
  obtain ⟨_, al, _⟩ := lasts
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  refine ⟨?_, fun _ h => nomatch h⟩
  intro r ver p h t ty mem at_ valid
  change (r, ver) ∈ S.roots.filter (·.1 != root) at mem
  obtain ⟨old, other⟩ := List.mem_filter.1 mem
  have place : a.place r = some p := by rw [same] at at_; exact at_
  refine typed_old wf well.wellFormed adds.nodes output.1 cover al was.1 old place valid ?_ h t ty
  intro _ g held refers still
  have off : (r == root) = false := by simpa using other
  have before := valid_kept (skip := fun x _ => x == root) (ev := .scopeEnd (a.leaving root))
    hist old place off held refers still
  refine ⟨before.1, fun _ _ _ _ _ _ _ there => ?_⟩
  rw [show b.store = a.store by rw [same]]
  exact there

theorem write_typed (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) (params : FormalTypes S)
    {made : List String} {root ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.write root path wk ver).formedIn S = true) (coded : NumberCode S (.write root path wk ver))
    (kept : ActKept S made (.write root path wk ver)) {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    (lasts : NumberLasts S v a made) (was : TypedWith S v a made) (taken : ActTaken σ S v a b (.write root path wk ver))
    (output : ActOutput S (.write root path wk ver) v w) :
    TypedWith (S.perform (.write root path wk ver)) w b (madeNext S made (.write root path wk ver)) := by
  obtain ⟨A, al, follows⟩ := lasts
  refine typed_write laws wf formed coded.1 kept cover al (fun x mem => (follows x mem).2) was taken output ?_
  intro p y tp under gives _ led tg h ty settled there spared
  obtain ⟨p', y', valid, under', gives', _, _, attributed, _, _, _, alike, leaves, _⟩ := taken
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
    (coded : NumberCode S (.through ref path wk ver)) {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    (lasts : NumberLasts S v a made) (was : TypedWith S v a made) (taken : ActTaken σ S v a b (.through ref path wk ver))
    (output : ActOutput S (.through ref path wk ver) v w) :
    TypedWith (S.perform (.through ref path wk ver)) w b (madeNext S made (.through ref path wk ver)) := by
  obtain ⟨A, al, _⟩ := lasts
  refine ⟨typed_through laws wf formed coded.1 cover al was.1 taken output ?_, fun _ h => nomatch h⟩
  intro t p y tp one under gives _ led tg h ty settled there spared
  obtain ⟨t', p', y', _, _, one', valid, under', gives', _, _, attributed, _, _, _, resolves, leaves, _⟩ := taken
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
  have value := valid.elim (fun valid => used_there laws wf cover al was.1 valid resolves known content typed0 refers)
    fun saved => savedTarget_there saved content typed0 refers
  obtain ⟨z, hz, q, tq, eqp, way, pathed, x, hx, _⟩ := OwnWriteTyped.selected_led laws sel value
  have reached : Reached σ a.store A p' tq := by
    have spots := valid.elim (fun valid => number_reference_spots laws wf cover al (has_of_tyOf typed0) valid resolves known one
        content typed0 refers (through_writable formed one))
      fun saved => saved_number_spots wf al (has_of_tyOf typed0) saved known one content typed0 refers (through_writable formed one)
    rcases spots z hz with
      ⟨u, tu, spot, way'⟩ | ⟨_, only⟩
    · exact ⟨u, tu, spot, ledFrom_trans way' ⟨q, eqp, way⟩⟩
    · rw [readOnly_attributes only] at attributed
      cases attributed
  obtain rfl := aligned_type (aligned_reached laws al.aligned) led reached
  refine replaces_of laws al.aligned settled.places there led (.inr (by rw [hx]; rfl))
    (fun none_ => absurd (gone_of_gives coded.1 gives none_) coded.2) spared fun g' eq => ?_
  obtain ⟨t', typed, ok⟩ := leaves g' eq
  rw [typed0, Option.bind_some, refers, Option.bind_some] at typed
  obtain rfl := Option.some.inj (typed.symm.trans ((ValueActs.pathTy_canonical S.canon path ty0).symm.trans pathed))
  exact ok

end Kernel.DescribeProof.HeldReferences.WithNumbers
