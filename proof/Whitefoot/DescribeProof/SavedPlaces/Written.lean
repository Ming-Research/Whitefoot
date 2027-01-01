module

public import Whitefoot.DescribeProof.SavedPlaces.Read
public import Whitefoot.DescribeProof.SavedPlaces.SourceNames
public import Whitefoot.StateProof.Header.WrittenPlaces
public import Whitefoot.StateProof.Follows

/-!
# Saved places across a write [REF-1, STATE-3]

A write that ends no reference to a place changes no tag above it, and
leaves a value there. So the location that named the place before the
write names it afterwards, in the store and in the written version. The
name need not be a binding, or even valid. Only the part about bindings
uses the history.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S T : State σ} {a b : ArrivalAt σ} {v w : SValuation}

/-- Nothing above a place the write leaves has another tag. -/
theorem above_put {s t : Store} {p z : Place} {y : Option Held} (put : s.put p y = some t)
    (off : p.covers z = true → p = z) : Above s t z := by
  intro d over ne
  refine ReferencesSelect.tag_put put (Bool.eq_false_iff.2 fun high => ne ?_)
  have eq := off (covers_through high over)
  subst eq
  exact covers_antisymm over high

/-- One name across a write that leaves a value at each place held. Their types do not matter. -/
theorem NamedReference.wrote_present {t : RefTarget} {x r root old : String} {ty : σ.Ty} {p0 p : Place}
    {q : Path} {y : Option Held} {g : Held} (wf : S.WellFormed = true)
    (W : Writes.Wrote S T a w root old ty p0 p q y) (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S w a) (capsT : Captured T w b) (put : a.store.put p y = some b.store) (hx : S.has x = true)
    (spared : Spares p y (some g)) (present : ∀ u ∈ heldPlaces g, (ownedAt b.store u).isSome = true)
    (n : NamedReference S w a x r g (S.locationsOf t x)) : NamedReference T w b x r g (T.locationsOf t x) := by
  obtain ⟨ev, ver, names⟩ := n
  have wt : T.WellFormed = true := W.wf.wellFormed
  have sub : ∀ n ∈ S.nodes, n ∈ T.nodes := W.rooted.adds.nodes
  have keeps : KeepsInputs S w w := fun _ _ => rfl
  have proj : T.projectionOf r = S.projectionOf r := by
    unfold State.projectionOf
    rw [formal?_of_eq W.rooted.known W.rooted.names]
  have parent : (S.projectionOf r).bind (contentIn (evalAll σ w T)) =
      (S.projectionOf r).bind (contentIn (evalAll σ w S)) := by
    cases hp : S.projectionOf r with
    | none => rfl
    | some c =>
      obtain ⟨d, found, _, rfl⟩ := projection_formal hp
      exact content_kept wf wt sub keeps (has_of_isVal (wf_known wf (r, d) (known_of_formal found)).2)
  obtain ⟨z, now⟩ := Option.isSome_iff_exists.1 (W.keeps r (by rw [ver]; rfl))
  have post := root_storeView after capsT now
  rw [proj, parent] at post
  rw [Writes.contentValue_eq, root_storeView cover caps ver] at names
  have stored := names.kept (List.mem_cons_of_mem _ List.mem_cons_self) present
    fun u hu => above_put put (spared.held g rfl u hu)
  have hev : S.has ev = true := has_of_isVer (wf_rootVer wf (r, ev) (mem_of_lookup _ ver))
  have both : T.tyOf z = S.tyOf ev ∧ NamesHeld σ (S.locationsOf t x) r (S.projectionOf r) (w.place r)
      ((S.projectionOf r).bind (contentIn (evalAll σ w S))) (S.tyOf ev) (S.tyOf x) g
      (ownedOf (contentIn (evalAll σ w T) z) ::
        storeView (S.projectionOf r) (w.place r) ((S.projectionOf r).bind (contentIn (evalAll σ w S))) b.store ::
        [ownedOf (contentIn (evalAll σ w S) ev),
          storeView (S.projectionOf r) (w.place r) ((S.projectionOf r).bind (contentIn (evalAll σ w S))) a.store]) := by
    by_cases eq : r = root
    · subst eq
      obtain rfl : old = ev := Option.some.inj (W.rootVer.symm.trans ver)
      obtain ⟨type, wrote⟩ := W.mine (r, z) (mem_of_lookup _ now) rfl
      have lands := landsFrom_of W.lands
      rw [← W.place, ← cover.2.1] at lands
      refine ⟨type.trans W.oldTy.symm, stored.put (List.mem_cons_of_mem _ List.mem_cons_self) lands wrote ?_⟩
      intro u hu over
      have same := spared.held g rfl u hu over
      refine ⟨same, ?_⟩
      have value := present u hu
      rw [← same, Writes.ownedAt_eq, get?_put_self put] at value
      exact value
    · obtain ⟨o, was, content, type⟩ := W.current r z eq now
      obtain rfl : ev = o := Option.some.inj (ver.symm.trans was)
      refine ⟨type.trans (tyOf_cases wf wt sub (.inl hev)), stored.weaken (fun _ h => h) ?_⟩
      rw [content, content_kept wf wt sub keeps hev]
      intro c hc
      rcases List.mem_cons.1 hc with eq | mem
      · rw [eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact mem
  refine ⟨z, now, ?_⟩
  rw [Locations.locations_in t wf wt sub hx, proj, parent, both.1, tyOf_cases wf wt sub (.inl hx),
    Writes.contentValue_eq, post]
  refine both.2.weaken (fun _ h => h) fun c hc => ?_
  rcases List.mem_cons.1 hc with eq | mem
  · rw [eq]
    exact List.mem_cons_self
  · rw [List.mem_singleton.1 mem]
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem NamedReference.wrote {t : RefTarget} {x r root old : String} {ty : σ.Ty} {tr : σ.Ty} {p0 p : Place}
    {q : Path} {y : Option Held} {g : Held} (wf : S.WellFormed = true)
    (W : Writes.Wrote S T a w root old ty p0 p q y) (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S w a) (capsT : Captured T w b) (put : a.store.put p y = some b.store) (hx : S.has x = true)
    (spared : Spares p y (some g)) (there : ReferentThere σ b.store tr g)
    (n : NamedReference S w a x r g (S.locationsOf t x)) : NamedReference T w b x r g (T.locationsOf t x) :=
  n.wrote_present wf W cover after caps capsT put hx spared (present_of_there there)

/-- The name and its source, where the write ends no reference to what the name holds and
leaves a value at each place of it. -/
theorem NamedTarget.wrote_present {t : RefTarget} {x root old : String} {ty : σ.Ty} {p0 p : Place}
    {q : Path} {y : Option Held} {g : Held} (wf : S.WellFormed = true)
    (W : Writes.Wrote S T a w root old ty p0 p q y) (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S w a) (capsT : Captured T w b) (put : a.store.put p y = some b.store) (hx : S.has x = true)
    (spared : Spares p y (some g)) (present : ∀ u ∈ heldPlaces g, (ownedAt b.store u).isSome = true)
    (n : NamedTarget S w a x t g) : NamedTarget T w b x t g := by
  have own := n.1.wrote_present wf W cover after caps capsT put hx spared present
  exact ⟨own, n.2.wrote wf W cover after caps capsT put spared own⟩

/-- The name and its source, where the write ends no reference to what the name holds. -/
theorem NamedTarget.wrote {t : RefTarget} {x root old : String} {ty : σ.Ty} {tr : σ.Ty} {p0 p : Place}
    {q : Path} {y : Option Held} {g : Held} (wf : S.WellFormed = true)
    (W : Writes.Wrote S T a w root old ty p0 p q y) (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S w a) (capsT : Captured T w b) (put : a.store.put p y = some b.store) (hx : S.has x = true)
    (spared : Spares p y (some g)) (there : ReferentThere σ b.store tr g)
    (n : NamedTarget S w a x t g) : NamedTarget T w b x t g :=
  n.wrote_present wf W cover after caps capsT put hx spared (present_of_there there)

/-- One name across a transfer that keeps the places it holds. `Q` is what
the history says of them, and the target is the one the store resolves. -/
theorem NamedValue.carry {A : Place → σ.Ty → Prop} (Q : Held → Prop) (wf : S.WellFormed = true)
    (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (took : w.took = v.took)
    (step : ∀ x t g el, S.has x = true → Q g → targetAt σ S v a.store t g el = true →
      ReferentThere σ b.store el g → NamedTarget S v a x t g → NamedTarget T w b x t g)
    {x : String} (hx : S.has x = true) (tracked : TracksEither S v a.store A x) (typed : TypedName T w b.store x)
    (stays : ∀ g, contentIn (evalAll σ v S) x = some g → S.placesKnown x = true →
      ((S.tyOf x).bind σ.referent).isSome = true → Q g)
    (was : NamedValue S v a x) : NamedValue T w b x := by
  intro known ref t one g content
  have there := typed g
  have refS := ref
  have knownS := known
  rw [tyOf_cases wf wt sub (.inl hx)] at refS
  rw [known_in wf wt sub hx] at knownS
  obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 ref
  obtain ⟨u, typeT, refer⟩ := Option.bind_eq_some_iff.1 hel
  have typeS := (tyOf_cases wf wt sub (.inl hx)).symm.trans typeT
  have contentS := (content_kept wf wt sub keeps hx).symm.trans content
  rw [selected_shared wf wt sub keeps took hx] at one
  obtain ⟨tg, one', settled⟩ := tracked.atTarget contentS typeS refer knownS
  obtain rfl : tg = t := (List.cons.inj (one'.symm.trans one)).1
  refine (was knownS refS tg one g contentS).map (typeT.trans typeS.symm)
    (step x tg g el hx (stays g contentS knownS refS) settled.hit (there u el content typeT refer known))

/-- A version that is a value put in whole has the value's names. -/
theorem NamedValue.bound (wt : T.WellFormed = true) {ver y : String} {ty : σ.Ty}
    (node : (⟨ver, .ver (.value y), ty⟩ : SNode σ) ∈ T.nodes) (has : T.has y = true) (type : T.tyOf y = some ty)
    (was : NamedValue T w b y) : NamedValue T w b ver := by
  have well := wellFormed_iff.1 wt
  intro known ref t one g content
  obtain ⟨copy, passes⟩ := passes_on wt node (.inr (.inl rfl))
  have typeV : T.tyOf ver = some ty := tyOf_of_mem well.nodup node
  rw [passes] at known
  rw [typeV] at ref
  rw [copy] at one
  rw [Writes.content_node well w (node?_of_mem well.nodup node) rfl] at content
  exact (was known (by rw [type]; exact ref) t one g content).map (typeV.trans type.symm) fun n => n.copied wt has (has_of_mem node)
    (typeV.trans type.symm) copy

/-- The bindings across a transfer. Each is one the state had, with what
the history says of it, or is given on its own. -/
theorem PlacesNamed.moved {A : Place → σ.Ty → Prop} (Q : Held → Prop) (wf : S.WellFormed = true)
    (wt : T.WellFormed = true) (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w)
    (cover : CoversUnder σ S a v) (after : CoversUnder σ T b w) (took : w.took = v.took)
    (al : AliveNumbers S v a A) (typed : HeldReferences.TypedAt T w b)
    (step : ∀ x t g el, S.has x = true → Q g → targetAt σ S v a.store t g el = true →
      ReferentThere σ b.store el g → NamedTarget S v a x t g → NamedTarget T w b x t g)
    (roots : ∀ r x, (r, x) ∈ T.roots →
      ((r, x) ∈ S.roots ∧ T.formal? r = S.formal? r ∧ b.place r = a.place r ∧
        ∀ p g, S.formal? r = none → a.place r = some p → a.store.get? p = some g → g.targets.isSome = true →
          σ.refValid b.history p.root = true → σ.refValid a.history p.root = true ∧ Q g) ∨
      (T.placesKnown x = true → ((T.tyOf x).bind σ.referent).isSome = true →
        T.formal? r = none ∧ NamedValue T w b x))
    (was : PlacesNamed S v a) : PlacesNamed T w b := by
  intro r x mem known ref z at_ still t one g held
  rcases roots r x mem with ⟨before, formal, place, valid⟩ | new
  · have hx := has_of_isVer (wf_rootVer wf _ before)
    have refS := ref
    have knownS := known
    rw [tyOf_cases wf wt sub (.inl hx)] at refS
    rw [known_in wf wt sub hx] at knownS
    obtain ⟨el, hel⟩ := Option.isSome_iff_exists.1 refS
    obtain ⟨u, typeS, refer⟩ := Option.bind_eq_some_iff.1 hel
    have refers : (σ.referent u).isSome = true := by rw [refer]; rfl
    have plain : S.formal? r = none := by
      cases eq : S.formal? r with
      | none => rfl
      | some =>
        rw [al.clean r x u before (.inl (by rw [eq]; rfl)) typeS refers] at knownS
        cases knownS
    have posA : a.place r = some z := place.symm.trans at_
    have content := (ordinary_held after mem (formal.trans plain) at_).1.symm.trans held
    have contentS := (content_kept wf wt sub keeps hx).symm.trans content
    have heldA := (ordinary_held cover before plain posA).1.trans contentS
    have targets : g.targets.isSome = true := by
      cases g with
      | owned o => exact absurd contentS (al.refers r x u before typeS refers knownS o)
      | _ => rfl
    obtain ⟨live, stays⟩ := valid z g plain posA heldA targets still
    refine NamedValue.carry Q wf wt sub keeps took step hx (al.held r x z before posA live)
      (fun h tr el' => typed r x z h tr el' mem at_ still) (fun _ eq _ _ => ?_) ?_ known ref t one g content
    · obtain rfl := Option.some.inj (contentS.symm.trans eq)
      exact stays
    · intro known ref t one g content
      exact was r x before known ref z posA live t one g ((ordinary_held cover before plain posA).1.trans content)
  · obtain ⟨plain, value⟩ := new known ref
    exact value known ref t one g ((ordinary_held after mem plain at_).1.symm.trans held)

/-- The value put in a binding whole is one the acts before made. It leads
to other roots, so the write is beside all the places it holds. -/
theorem write_names (laws : StateLaws σ) (root : String) (path : SPath) (wk : WriteKind) (ver : String) :
    NamesAct S (.write root path wk ver) := by
  intro made wf formed coded kept a b v w cover lasts was taken output after capsT typed
  obtain ⟨A, al, follows⟩ := lasts
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, wellT⟩ := perform_addsWF laws well _ formed
  have wt := wellT.wellFormed
  obtain ⟨p, y, _, under, gives, put, same, _, apart, _, hist, _⟩ := taken
  have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have he := FollowsProof.evalAll_kept well output.1
  have coverW := FollowsProof.coversUnder_same he took place cover
  obtain ⟨_, ty, _, _, W⟩ :=
    Writes.write_wrote laws wf coverW formed he place under gives (fun e => absurd e coded.1) put
  have formals := formal?_of_eq W.rooted.known W.rooted.names
  have step : ∀ x t g el, S.has x = true → Spares p y (some g) → targetAt σ S v a.store t g el = true →
      ReferentThere σ b.store el g → NamedTarget S v a x t g →
      NamedTarget (S.perform (.write root path wk ver)) w b x t g := fun _ _ _ _ hx spared _ there n =>
    (n.quiet wf wf (.refl S) output.1 place hx).wrote wf W coverW after
      (was.captured.quiet wf wf (.refl S) output.1) capsT put hx spared there
  refine ⟨PlacesNamed.moved (fun g => Spares p y (some g)) wf wt adds.nodes output.1 cover after took al typed.1
    step ?_ was.named.1, fun _ h => nomatch h⟩
  have hr := W.rootVer
  have ht := W.oldTy
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨fresh, _⟩, reads⟩, types⟩, _⟩, _⟩ := formed
  obtain ⟨k, shape, kind⟩ := write_kind (ver := ver) hr ht (path.canonical S.canon) (S.canonWrite wk)
  have shape : S.perform (.write root path wk ver) = (S.addNode ver (.ver k) ty).setRoot root ver := shape
  have node : (S.perform (.write root path wk ver)).node? ver = some ⟨ver, .ver k, ty⟩ := by
    rw [shape]
    exact addNode_node?_self S ver _ ty (fresh_name fresh).new
  intro r name mem
  have mem' := mem
  rw [shape] at mem'
  have roots := Iterations.setRoot_mem mem'
  rw [addNode_roots] at roots
  rcases roots with eq | ⟨before, off⟩
  · right
    intro known ref
    obtain ⟨eqr, eqn⟩ := Prod.mk.inj eq
    subst eqn
    rcases kind with ⟨nil, z, value, rfl⟩ | nothing
    · have empty := HeldReferences.canonical_nil nil
      subst path
      cases wk with
      | effect | consumed => cases value
      | value x =>
        obtain rfl : S.canon x = z := WriteKind.value.inj value
        have has := has_of_isVal (canonWrite_reads reads (S.canon x) rfl)
        have typeX := write_value_type laws wf (x := x) hr ht types
        have refers : (σ.referent ty).isSome = true := by
          rw [Extend.tyOf_of_node? node] at ref
          exact ref
        have refX : ((S.tyOf (S.canon x)).bind σ.referent).isSome = true := by rw [typeX]; exact refers
        have asks := kept.putsWith (fun y h => (follows y h).2) typeX refers
        have before := kept.binds x rfl refX
        have outside : ∀ g el, contentIn (evalAll σ v S) (S.canon x) = some g → σ.referent ty = some el →
            S.placesKnown (S.canon x) = true → ∀ z, z ∈ anchors g ∨ z ∈ heldPlaces g → z.root ≠ p.root := by
          intro g el content refer known
          obtain ⟨tg, one, settled⟩ := asks.tracked.atTarget content typeX refer known
          exact asks.outside wf cover al hr ht refers under apart has one settled.hit
        refine ⟨by rw [eqr, formals]; exact asks.binding, ?_⟩
        refine NamedValue.bound wt (node?_mem node).1 (has_of_sub adds.nodes has)
          ((tyOf_cases wf wt adds.nodes (.inl has)).trans typeX) ?_
        refine NamedValue.carry (fun g => Spares p y (some g)) wf wt adds.nodes output.1 took step has
          asks.tracked (typed_name_move wf wt adds.nodes output.1 has ?_) (fun g content known _ => ?_)
          (was.named.2 _ before)
        · intro g t el content type refer known
          obtain rfl : ty = t := Option.some.inj (typeX.symm.trans type)
          refine referent_move (was.typed.2 _ before g ty el content typeX refer known) ?_
          intro q mem z at_ ok
          have off := FormalsApart.apart_of_root
            (outside g el content refer known q.1 (.inr (places_held mem))).symm
          exact ⟨z, (ownedAt_put put off).trans at_, ok⟩
        · obtain ⟨el, refer⟩ := Option.isSome_iff_exists.1 refers
          exact spares_apart (outside g el content refer known)
    · exact Bool.noConfusion (known.symm.trans (unknown_of_kind wt (node?_mem node).1 nothing))
  · exact .inl ⟨before, formals r, by rw [same.2.1], fun _ _ plain at_ held refers still =>
      valid_beside apart (gone_of_gives coded.1 gives) hist before off plain at_ held refers still⟩

/-- Each version a write through a reference makes chooses between two
others, so no place is known of it. -/
theorem through_names (laws : StateLaws σ) (ref : String) (path : SPath) (k : WriteKind) (ver : String) :
    NamesAct S (.through ref path k ver) := by
  intro made wf formed coded _ a b v w cover lasts was taken output after capsT typed
  obtain ⟨A, al, _⟩ := lasts
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, wellT⟩ := perform_addsWF laws well _ formed
  have wt := wellT.wellFormed
  obtain ⟨t, p, y, among, chosen, one, _, under, gives, put, same, _, apart, _, hist, _⟩ := taken
  have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have holds : w.holds = v.holds := by
    funext c
    unfold SValuation.holds
    rw [took]
  have he := FollowsProof.evalAll_kept well output.1
  have coverW := FollowsProof.coversUnder_same he took place cover
  obtain ⟨pre, post, split, others⟩ := Writes.selected_split one
  obtain ⟨_, _, _, _, W⟩ := Writes.through_wrote wf coverW formed split chosen others he place holds under gives
    (fun e => absurd e coded.1) put
  have formals := formal?_of_eq W.rooted.known W.rooted.names
  obtain ⟨all, passed, past⟩ := past_through (place := path) (wk := k) well (Writes.through_formed well formed)
  refine ⟨PlacesNamed.moved (fun g => Spares p y (some g)) wf wt adds.nodes output.1 cover after took al typed.1
    (fun _ _ _ _ hx spared _ there n => (n.quiet wf wf (.refl S) output.1 place hx).wrote wf W coverW after
      (was.captured.quiet wf wf (.refl S) output.1) capsT put hx spared there) ?_ was.named.1, fun _ h => nomatch h⟩
  intro r name mem
  rcases past.mem (r, name) mem with ⟨before, off⟩ | ⟨_, _, _, _, _, _, _, node, _⟩
  · exact .inl ⟨before, formals r, by rw [same.2.1], fun _ _ plain at_ held refers still =>
      valid_beside apart (gone_of_gives coded.1 gives) hist before (off t (passed t among)) plain at_ held refers still⟩
  · refine .inr fun known _ => ?_
    exact Bool.noConfusion (known.symm.trans (unknown_of_kind wt (node?_mem node).1 trivial))

end Kernel.DescribeProof.SavedPlaces
