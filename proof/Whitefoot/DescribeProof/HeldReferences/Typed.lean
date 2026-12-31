module

public import Whitefoot.DescribeProof.HeldReferences.Continuation
public import Whitefoot.DescribeProof.OwnWriteTyped

/-!
# Values reached by a held reference

A write below a live reference changes the enclosing value. Alignment
identifies the type of the replaced part even when the write and the
reference use different parameters.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-- Change the store one selected place at a time. A run keeps its
original order and bounds, including when it is empty. -/
theorem referent_move {s t : Store} {ty : σ.Ty} {h : Held} (was : ReferentThere σ s ty h)
    (each : ∀ x ∈ h.typedPlaces ty, ∀ w, ownedAt s x.1 = some w → typedHeld σ (.owned w) x.2 = true →
      ∃ w', ownedAt t x.1 = some w' ∧ typedHeld σ (.owned w') x.2 = true) :
    ReferentThere σ t ty h := by
  obtain ⟨w, cap, typed⟩ := was
  cases h with
  | owned _ => exact nomatch (show (none : Option Owned) = some w from cap)
  | ref p ks => exact each (p, ty) (List.mem_singleton.2 rfl) w cap typed
  | range b es ks =>
    obtain ⟨distinct, below, el, elem, values⟩ := typed
    refine ⟨projectRange t es, rfl, distinct, below, el, elem, ?_⟩
    intro p mem
    obtain ⟨x, at_, ok⟩ := values p mem
    exact each (p, el) (List.mem_flatMap.2 ⟨el, by rw [elem]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨p, mem, rfl⟩⟩) x at_ ok

/-- The replacement need only be an occupied, owned part when a
surviving referent actually contains the write. In particular, a write
to a reference binding beside it need not store an owned value. -/
theorem referent_put (laws : StateLaws σ) {s t : Store} {ty tp : σ.Ty} {h : Held} {p : Place}
    {A : Place → σ.Ty → Prop} {y : Option Held} (aligned : Aligned σ s A)
    (placed : ∀ x ∈ h.typedPlaces ty, Placed σ s A x) (was : ReferentThere σ s ty h)
    (led : Reached σ s A p tp) (put : s.put p y = some t) (spared : Spares p y (some h))
    (part : ∀ x ∈ h.typedPlaces ty, x.1.covers p = true →
      (ownedAt s p).isSome = true ∧ ∃ z, y = some (.owned z) ∧ typedHeld σ (.owned z) tp = true) :
    ReferentThere σ t ty h := by
  refine referent_move was ?_
  intro x mem w old typed
  by_cases over : x.1.covers p = true
  · obtain ⟨there, z, rfl, ok⟩ := part x mem over
    rcases placed x mem with at_ | word
    · obtain ⟨q, rfl, way⟩ := aligned_leads laws aligned at_ led over
      obtain ⟨w', get, holds⟩ := OwnWriteTyped.put_typed laws put old (typed_of_typedHeld typed) there way ok ⟨z, rfl⟩
      exact ⟨w', ownedAt_some get, typedHeld_of_typed laws holds⟩
    · rw [word.beside p tp led] at over
      cases over
  · have off : p.covers x.1 = false := Bool.eq_false_iff.2 fun above => by
      have eq := spared.held h rfl x.1 (places_held mem) above
      exact over (by rw [eq, covers_self])
    have apart : p.overlaps x.1 = false := by simp [Place.overlaps, off, over]
    exact ⟨w, (ownedAt_put put apart).trans old, typed⟩

def TypedWith (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String) : Prop :=
  TypedAt S v a ∧ ∀ x ∈ made, TypedName S v a.store x

theorem typed_name_move {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation} (keeps : KeepsInputs S v w)
    {x : String} (has : S.has x = true) {s : Store} (was : TypedName S v s x) :
    TypedName T w s x := by
  intro h t ty content typed ref known
  rw [content_kept wS wT sub keeps has] at content
  rw [tyOf_cases wS wT sub (.inl has)] at typed
  rw [known_in wS wT sub has] at known
  exact was h t ty content typed ref known

/-- A quiet act need only establish the type of the reference it makes.
The bindings and the earlier temporaries still read the same store. -/
theorem typed_quiet (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {act : Act σ} (formed : act.formedIn S = true) (quiet : act.quiet = true)
    {a b : ArrivalAt σ} {v w : SValuation} {tr : Tracking σ} (lasts : LastsWith tr S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (new : ∀ name, act.makesReference? = some name →
      TypedName (S.perform act) w a.store ((S.perform act).canon name)) :
    TypedWith (S.perform act) w b (madeNext S made act) := by
  have same := quiet_same quiet taken
  subst b
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) act formed quiet
  have move := fun x (has : S.has x = true) =>
    typed_name_move wf well.wellFormed q.adds.nodes output.1 has (s := a.store)
  constructor
  · intro r ver p h t ty mem at_ valid
    rw [q.roots] at mem
    exact move ver (has_of_isVer (wf_rootVer wf (r, ver) mem))
      (fun g u el => was.1 r ver p g u el mem at_ valid) h t ty
  · intro x mem
    rcases mem_madeNext mem with ⟨_, _, _, rfl, _⟩ | ⟨_, ⟨name, eq, rfl⟩ | mem⟩
    · cases quiet
    · exact new name eq
    obtain ⟨_, _, follows⟩ := lasts
    exact move x (follows x mem).1.1 (was.2 x mem)

theorem typed_read (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {name root : String} {path : SPath}
    (formed : (Act.read name root path : Act σ).formedIn S = true)
    {a b : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ S a v)
    {tr : Tracking σ} (lasts : LastsWith tr S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.read name root path)) (output : ActOutput S (.read name root path) v w) :
    TypedWith (S.perform (.read name root path)) w b (madeNext S made (.read name root path)) := by
  refine typed_quiet laws wf formed rfl lasts was taken output ?_
  intro x hx
  obtain rfl : name = x := Option.some.inj hx
  obtain ⟨_, al, _⟩ := lasts
  intro h t ty content typed ref known
  obtain ⟨ver, p, hr, at_, valid, value, typeV, knownV, _⟩ :=
    (read_origin laws wf formed cover al taken output).2 h t ty content typed ref known
  exact was.1 root ver p h t ty (mem_of_lookup _ hr) at_ valid value typeV ref knownV

theorem typed_form (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) (params : FormalTypes S)
    {made : List String} {name root : String} {path : SPath} {t : σ.Ty} {extent : Option Term}
    (formed : (Act.form name root path t extent : Act σ).formedIn S = true)
    {a b : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ S a v)
    {tr : Tracking σ} (lasts : LastsWith tr S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.form name root path t extent))
    (output : ActOutput S (.form name root path t extent) v w)
    (coverT : CoversUnder σ (S.perform (.form name root path t extent)) b w) :
    TypedWith (S.perform (.form name root path t extent)) w b (madeNext S made (.form name root path t extent)) := by
  refine typed_quiet laws wf formed rfl lasts was taken output ?_
  intro x hx
  obtain rfl : name = x := Option.some.inj hx
  obtain ⟨_, al, _⟩ := lasts
  exact (named_form laws wf formed cover al taken output coverT).2 ⟨params, was.1⟩

theorem typed_holder (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop}
    {track : String → Prop} (al : AliveWith σ S v a A track) (was : TypedAt S v a) {ref : String}
    (valid : heldReferenceValid S a v ref = true) (held : S.holdersOf ref ≠ []) :
    TypedName S v a.store (S.canon ref) := by
  obtain ⟨⟨r, ver⟩, mem, p, at_, still, same⟩ := heldReferenceValid_source valid held
  dsimp only at at_
  obtain ⟨root, _, places, types⟩ := holder_link_of_plain laws wf al.plain mem
  intro h t ty content typed ref' known
  rw [types] at typed
  rw [places] at known
  cases formal : S.formal? r with
  | some d =>
    rw [al.clean r ver t root (.inl (by rw [formal]; rfl)) typed (by rw [ref']; rfl)] at known
    cases known
  | none =>
    have value := (ordinary_held cover root formal at_).1.symm.trans ((sameHeld_eq same).trans content)
    exact was r ver p h t ty root at_ still value typed ref' known

theorem typed_refPart (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {name ref : String} {path : SPath} {t : σ.Ty}
    (formed : (Act.refPart name ref path t : Act σ).formedIn S = true) (ordinary : PartOrdinary S ref path)
    (kept : ActKept S made (.refPart name ref path t))
    {a b : ArrivalAt σ} {v w : SValuation} (cover : CoversUnder σ S a v)
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.refPart name ref path t)) (output : ActOutput S (.refPart name ref path t) v w)
    (coverT : CoversUnder σ (S.perform (.refPart name ref path t)) b w) :
    TypedWith (S.perform (.refPart name ref path t)) w b (madeNext S made (.refPart name ref path t)) := by
  refine typed_quiet laws wf formed rfl lasts was taken output ?_
  intro x hx
  obtain rfl : name = x := Option.some.inj hx
  obtain ⟨_, al, follows⟩ := lasts
  have valid := fun (held : S.holdersOf ref ≠ []) => referenceValid_held taken.2.2.1 held
  have parent := divided laws wf kept cover al (fun y hy => (follows y hy).2) List.mem_cons_self valid
  refine (named_refPart laws wf formed ordinary cover taken output coverT parent).2 ?_
  intro h tr ty content typed refers known
  rcases kept.divides ref List.mem_cons_self (by rw [typed, Option.bind_some, refers]; rfl) with held | mem
  · exact typed_holder laws wf cover al was.1 (valid held) held h tr ty content typed refers known
  · exact was.2 _ mem h tr ty content typed refers known

/-- For an unchanged binding, first recover its validity before the
event. Its selected target then supplies the places to preserve. -/
theorem typed_old {S T : State σ} (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation} (keeps : KeepsInputs S v w)
    {a b : ArrivalAt σ} (cover : CoversUnder σ S a v) {A : Place → σ.Ty → Prop}
    (al : Alive σ S v a A) (was : TypedAt S v a) {r ver : String} (mem : (r, ver) ∈ S.roots)
    {p : Place} (at_ : a.place r = some p) (valid : σ.refValid b.history p.root = true)
    (stay : S.formal? r = none → ∀ h, a.store.get? p = some h → h.targets.isSome = true → σ.refValid b.history p.root = true →
      σ.refValid a.history p.root = true ∧
      ∀ tg ty, Settled σ S v a.store A tg h ty → ReferentThere σ a.store ty h → ReferentThere σ b.store ty h) :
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
    obtain ⟨tg, _, settled⟩ := al.held r ver p mem at_ before h t ty content typed ref known
    exact move tg ty settled (was r ver p h t ty mem at_ before content typed ref known)

/-- The part of a write needed for an enclosing referent. The
condition is vacuous for a write apart from all surviving referents. -/
def Replaces (s : Store) (p : Place) (y : Option Held) (tp : σ.Ty) (h : Held) (ty : σ.Ty) : Prop :=
  ∀ x ∈ h.typedPlaces ty, x.1.covers p = true →
    (ownedAt s p).isSome = true ∧ ∃ z, y = some (.owned z) ∧ typedHeld σ (.owned z) tp = true

theorem typed_put (laws : StateLaws σ) {S T : State σ} (wf : S.WellFormed = true)
    (well : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {v w : SValuation}
    (keeps : KeepsInputs S v w) {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    (same : a.sameBut b) {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) (was : TypedAt S v a)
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
    obtain ⟨before, spared⟩ := valid_beside apart gone hist old off formal at_ held refers still
    refine ⟨before, fun tg el settled there => ?_⟩
    exact referent_put laws al.aligned settled.places there led put spared (part tg g el settled there spared)
  · exact new h t ty

/-- After a write, the references still followed are the ones beside a consumption
(`madeNext`). It leaves the values where each of those refers. -/
theorem typed_stays (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {root ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.write root path wk ver).formedIn S = true) (own : wk = .consumed → S.formal? root = none)
    {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S v a A track)
    (taken : ActTaken σ S v a b (.write root path wk ver))
    (output : ActOutput S (.write root path wk ver) v w) (was : TypedWith S v a made)
    (source : ∀ x ∈ made, ∀ h t ty, contentIn (evalAll σ v S) x = some h → S.tyOf x = some t →
      σ.referent t = some ty → S.placesKnown x = true → SelectedSource σ S v a.store x h ty) :
    ∀ x ∈ madeNext S made (.write root path wk ver),
      TypedName (S.perform (.write root path wk ver)) w b.store x := by
  intro x mem
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, after⟩ := perform_addsWF laws well _ formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨_, project⟩, _⟩, _⟩, _⟩, _⟩ := formed
  obtain ⟨old, hr⟩ : ∃ old, S.rootVer root = some old := by
    cases hr : S.rootVer root with
    | some old => exact ⟨old, rfl⟩
    | none => simp [State.capturePath, State.versionType, hr] at project
  obtain ⟨tr, ht⟩ := Writes.version_typed well hr
  rcases mem_madeNext mem with ⟨listed, _, _, eq, beside⟩ | ⟨quiet, _⟩
  · cases eq
    obtain ⟨p, y, _, under, _, put, _, _, apart, _⟩ := taken
    have has : S.has x = true := by
      have refers := beside
      unfold State.beside at refers
      rw [Bool.and_eq_true, Bool.and_eq_true] at refers
      obtain ⟨_, is⟩ := Option.isSome_iff_exists.1 refers.1.1
      obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.1 is
      exact has_of_tyOf typed
    refine typed_name_move wf after.wellFormed adds.nodes output.1 has ?_
    intro h t ty content typed ref known
    have outside := beside_outside cover al hr ht (own rfl) under apart beside (h := h)
      fun t el typed ref known => source x listed h t el content typed ref known
    refine referent_move (was.2 x listed h t ty content typed ref known) ?_
    intro q mem z at_ ok
    have off := FormalsApart.apart_of_root (outside q.1 (.inr (places_held mem))).symm
    exact ⟨z, (ownedAt_put put off).trans at_, ok⟩
  · exact Bool.noConfusion quiet

/-- A direct write can give its new version a known reference only
by assigning a whole binding. The assigned value comes from the earlier
acts and the write is outside every place it refers to. -/
theorem typed_write (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true)
    {made : List String} {root ver : String} {path : SPath} {wk : WriteKind}
    (formed : (Act.write root path wk ver).formedIn S = true) (coded : wk ≠ .effect)
    (own : wk = .consumed → S.formal? root = none)
    (kept : ActKept S made (.write root path wk ver))
    {v w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A)
    (tracked : ∀ x ∈ made, Tracked σ S v a.store A x) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.write root path wk ver))
    (output : ActOutput S (.write root path wk ver) v w)
    (part : ∀ p y tp, placeUnder σ S v root path = some p → WriteGives S (evalAll σ v S) y wk →
      a.store.put p y = some b.store → Reached σ a.store A p tp →
      ∀ tg h ty, Settled σ S v a.store A tg h ty → ReferentThere σ a.store ty h →
        Spares p y (some h) → Replaces (σ := σ) a.store p y tp h ty) :
    TypedWith (S.perform (.write root path wk ver)) w b (madeNext S made (.write root path wk ver)) := by
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, after⟩ := perform_addsWF laws well _ formed
  have stays := typed_stays laws wf formed own cover al taken output was fun x mem h t ty content typed ref known =>
    by
      obtain ⟨tg, one, settled⟩ := tracked x mem h t ty content typed ref known
      exact ⟨tg, one, settled.at_⟩
  obtain ⟨p, y, valid, under, gives, put, same, attr, apart, _, hist, alike, _⟩ := taken
  obtain ⟨tp, led⟩ := write_led wf al cover formed valid under attr alike
  refine ⟨typed_put laws wf after.wellFormed adds.nodes output.1 cover same al was.1 led put apart
    (gone_of_gives coded gives) hist (part p y tp under gives put led) ?_, stays⟩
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
        have asks := kept.puts tracked typeX refers
        have before := kept.binds x rfl (by rw [typeX]; exact refers)
        rw [Writes.content_node after w node rfl] at content
        have content := (content_kept wf after.wellFormed adds.nodes output.1 has).symm.trans content
        rw [(passes_on after.wellFormed (node?_mem node).1 (.inr (.inl rfl))).2,
          known_in wf after.wellFormed adds.nodes has] at known
        obtain ⟨tg, one, settled⟩ := asks.tracked h ty el content typeX ref known
        have outside := asks.outside wf cover al hr ht refers under apart has one settled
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
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) (was : TypedAt S v a)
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
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨has, _⟩, _⟩, _⟩, _⟩, _⟩, known⟩ := formed
  obtain ⟨tp, led⟩ := through_led laws wf cover al (has_of_isVal has) valid resolves known one under attr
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
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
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
  refine ⟨before.1, fun _ _ _ there => ?_⟩
  rw [show b.store = a.store by rw [same]]
  exact there

/-- Only steps of actual transfers are needed. The state before an act
can in particular be obtained from a call continuation. -/
def TypesStep (R : Reader) (src : SourceProgram) : Prop :=
  ∀ p S pre act post, (p, some S, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src) →
    StepAt TypedWith (S.applyAll pre) act

theorem Ordinary.typed_prefixes {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src) (step : TypesStep R src) : TypedPrefixes R src := by
  intro p S pre post mem wf a b inputs out taken start w hw cov
  obtain ⟨made, kept, unknown, init⟩ := Ordinary.transfer_kept know accepts plain mem
  refine (acts_with know.laws TypedWith taken wf (actsKept_append (xs := pre) kept).1
    ?_ ?_ w hw cov).2.1
  · intro xs act ys eq
    apply step p S xs act (ys ++ post)
    rw [eq, List.append_assoc, List.cons_append] at mem
    exact mem
  intro v hv cv
  obtain ⟨⟨A, al⟩, typed⟩ := start v hv cv
  refine ⟨init v a A al, typed, ?_⟩
  intro x hx _ _ _ _ _ _ known
  rw [unknown x hx] at known
  cases known

end Kernel.DescribeProof.HeldReferences
