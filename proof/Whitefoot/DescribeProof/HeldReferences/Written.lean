module

public import Whitefoot.DescribeProof.HeldReferences.Access

/-!
# The arrival after a write

`alive_write` and `alive_through` are of a write of a root's place and one through a
reference: the references valid after it keep their targets, and so does each reference
value an act named before it that the write does not end (`After`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

/-- After the act, taken from `a` to `b`, places are left through which each valid
reference refers, and each reference value of the older state whose event the act is not
keeps its target. -/
def After (σ : StateSetting) (S : State σ) (u : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop) (act : Act σ)
    (w : SValuation) (b : ArrivalAt σ) (B : Place → σ.Ty → Prop) : Prop :=
  Alive σ (S.perform act) w b B ∧ ∀ x, S.has x = true →
    (∀ h, contentIn (evalAll σ u S) x = some h → ∀ ev, act.ends S u a = some ev → h.endedBy ev = false) →
    Tracked σ S u a.store A x → Tracked σ (S.perform act) w b.store B x

/-- The version a write gives a root: the value put in it whole, or one that says nothing
of a reference. -/
theorem write_kind {st : State σ} {root old ver : String} {ty : σ.Ty} (hr : st.rootVer root = some old)
    (ht : st.tyOf old = some ty) (path : SPath) (wk : WriteKind) :
    ∃ k, st.write root path wk ver = (st.addNode ver (.ver k) ty).setRoot root ver ∧
      ((path = [] ∧ ∃ x, wk = .value x ∧ k = .value x) ∨ SaysNothing (.ver k)) := by
  have version : ¬ (path = [] ∧ ∃ x, wk = .value x) → SaysNothing (.ver (st.writeVersion root old path wk)) := by
    intro not_
    unfold State.writeVersion
    cases st.projectionOf root with
    | some _ => exact trivial
    | none => exact not_
  unfold State.write
  rw [hr]
  dsimp only
  rw [ht]
  dsimp only
  cases path with
  | cons s rest => exact ⟨_, rfl, .inr (version fun h => nomatch h.1)⟩
  | nil =>
    cases wk with
    | value x => exact ⟨_, rfl, .inl ⟨rfl, x, rfl, rfl⟩⟩
    | effect => exact ⟨_, rfl, .inr (version fun h => nomatch h.2.choose_spec)⟩
    | consumed => exact ⟨_, rfl, .inr (version fun h => nomatch h.2.choose_spec)⟩

theorem canonical_nil {canon : String → String} {path : SPath} (h : path.canonical canon = []) : path = [] := by
  cases path with
  | nil => rfl
  | cons _ _ => exact nomatch h

/-- Two places at the head of their store roots that are apart are in two store roots. -/
theorem apart_roots {p q : Place} (hp : p.path = []) (h : q.overlaps p = false) : q.root ≠ p.root := by
  intro eq
  have over : p.covers q = true := covers_iff.2 ⟨eq, by rw [hp]; exact List.nil_prefix⟩
  rw [Place.overlaps, over, Bool.or_true] at h
  cases h

/-- What a write asks of a reference that it puts in a binding. -/
structure PutsWith (S : State σ) (tr : String → Prop) (root : String)
    (place : SPath) (x : String) : Prop where
  whole : place = []
  binding : S.formal? root = none
  plain : referentBinding root = none
  beside : ∀ t ∈ S.targetsOf S.nodes.length x, t.root ≠ root
  tracked : tr (S.canon x)

abbrev Puts (σ : StateSetting) (S : State σ) (u : SValuation) (s : Store) (A : Place → σ.Ty → Prop) :=
  PutsWith S (Tracked σ S u s A)

theorem gone_of_gives {S : State σ} {memo : List (String × Option Held)} {c : Option Held}
    {wk : WriteKind} (known_ : wk ≠ .effect) (gives : WriteGives S memo c wk) :
    c = none → wk = .consumed := by
  intro none_
  cases wk with
  | consumed => rfl
  | effect => exact absurd rfl known_
  | value x =>
    have some_ : c.isSome = true := gives.2
    rw [none_] at some_
    cases some_

theorem write_value_type (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true)
    {r old x : String} {ty : σ.Ty} (hr : S.rootVer r = some old) (ht : S.tyOf old = some ty)
    (h4 : (S.versionType r []).any (fun ty => (S.tyOf (S.canon x)).any (σ.sameTy ty)) = true) :
    S.tyOf (S.canon x) = some ty := by
  have memOld := mem_of_lookup _ hr
  obtain ⟨t, eq, one⟩ := (Option.any_eq_true _ _).1 h4
  have : S.versionType r [] = some ty := by
    obtain ⟨n, k', hn, hk⟩ := isVer_iff.1 (wf_rootVer wS _ memOld)
    unfold State.versionType
    rw [hr, Option.bind_some, hn]
    obtain ⟨nm, kd, t'⟩ := n
    dsimp only at hk
    subst hk
    rw [Extend.tyOf_of_node? hn] at ht
    exact ht
  rw [this] at eq
  rw [sameTy_some laws one, Option.some.inj eq]

/-- A reference assigned to a binding points outside the binding's store root.
This separates both its targets and their contents from the write. -/
theorem PutsWith.outside {S : State σ} (wS : S.WellFormed = true) {u : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S u a A track)
    {r old x : String} {ty : σ.Ty} (hr : S.rootVer r = some old) (ht : S.tyOf old = some ty)
    (ref : (σ.referent ty).isSome = true) {p : Place} (under : placeUnder σ S u r [] = some p)
    (apart : PlaceApart S a r p) (asks : PutsWith S track r [] x) (hasS : S.has (S.canon x) = true)
    {tg : RefTarget} {h : Held} {el : σ.Ty}
    (one : (S.targetsOf S.nodes.length (S.canon x)).filter (RefTarget.selected u (evalAll σ u S)) = [tg])
    (hit : targetAt σ S u a.store tg h el = true) :
    ∀ z, z ∈ anchors h ∨ z ∈ heldPlaces h → z.root ≠ p.root := by
  have memOld := mem_of_lookup _ hr
  obtain ⟨p', ver', at', hv', inside⟩ := target_root cover hit
  have among : tg ∈ S.targetsOf S.nodes.length x := by
    rw [← targetsOf_canon _ (canon_of_has wS hasS)]
    exact (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self)).1
  have ne := asks.beside tg among
  have atRoot : a.place r = some p := by
    obtain ⟨p0, at0, _⟩ := cover.2.2.2.1 (r, old) memOld
    have at0 : a.place r = some p0 := at0
    have proj : S.projectionOf r = none := by
      unfold State.projectionOf
      rw [asks.binding]
      rfl
    rw [ValueActs.placeUnder_eq, cover.2.1, at0, hr] at under
    dsimp only at under
    rw [proj] at under
    have under : some p0 = some p := under
    rw [at0]
    exact under
  have empty := (al.root r old p ty memOld asks.binding atRoot ht).1
  have rootsApart : p'.root ≠ p.root := by
    cases formal : S.formal? tg.root with
    | none =>
      have one := List.all_eq_true.1 apart (tg.root, ver') (mem_of_lookup _ hv')
      dsimp only at one
      rw [formal] at one
      exact apart_roots empty (by simpa [ne, at'] using one)
    | some d =>
      exact (al.apart r old ty tg.root ver' p p' memOld asks.binding ht (mem_of_lookup _ hv')
        (by rw [formal]; rfl) atRoot at').symm
  intro z mem
  rw [inside z mem]
  exact rootsApart

theorem Puts.outside {S : State σ} (wS : S.WellFormed = true) {u : SValuation} {a : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    {r old x : String} {ty : σ.Ty} (hr : S.rootVer r = some old) (ht : S.tyOf old = some ty)
    (ref : (σ.referent ty).isSome = true) {p : Place} (under : placeUnder σ S u r [] = some p)
    (apart : PlaceApart S a r p) (asks : Puts σ S u a.store A r [] x) (hasS : S.has (S.canon x) = true)
    {tg : RefTarget} {h : Held} {el : σ.Ty}
    (one : (S.targetsOf S.nodes.length (S.canon x)).filter (RefTarget.selected u (evalAll σ u S)) = [tg])
    (settled : Settled σ S u a.store A tg h el) :
    ∀ z, z ∈ anchors h ∨ z ∈ heldPlaces h → z.root ≠ p.root := by
  exact PutsWith.outside wS cover al hr ht ref under apart asks hasS one settled.at_

/-- A reference to places outside the binding a consumption takes refers to nothing in
that binding's store root. Another binding lies apart from it (`PlaceApart`), and so does a
parameter's referent (`AliveWith.apart`). -/
theorem beside_outside {S : State σ} {u : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ S a u)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ S u a A track) {r old x : String} {ty : σ.Ty}
    (hr : S.rootVer r = some old) (ht : S.tyOf old = some ty) (own : S.formal? r = none) {p : Place}
    (under : placeUnder σ S u r [] = some p) (apart : PlaceApart S a r p) (beside : S.beside r x = true) {h : Held}
    (source : ∀ t el, S.tyOf x = some t → σ.referent t = some el → S.placesKnown x = true →
      SelectedSource σ S u a.store x h el) :
    ∀ z, z ∈ anchors h ∨ z ∈ heldPlaces h → z.root ≠ p.root := by
  have memOld := mem_of_lookup _ hr
  unfold State.beside at beside
  rw [Bool.and_eq_true, Bool.and_eq_true] at beside
  obtain ⟨⟨refers, known⟩, others⟩ := beside
  obtain ⟨el, is⟩ := Option.isSome_iff_exists.1 refers
  obtain ⟨t, typed, ref⟩ := Option.bind_eq_some_iff.1 is
  obtain ⟨tg, one, hit⟩ := source t el typed ref known
  have among : tg ∈ S.targetsOf S.nodes.length x := (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self :
    tg ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u S)))).1
  have off := List.all_eq_true.1 others tg among
  have ne : tg.root ≠ r := bne_iff_ne.1 off
  obtain ⟨p', ver', at', hv', inside⟩ := target_root cover hit
  have atRoot : a.place r = some p := by
    obtain ⟨p0, at0, _⟩ := cover.2.2.2.1 (r, old) memOld
    have at0 : a.place r = some p0 := at0
    have proj : S.projectionOf r = none := by
      unfold State.projectionOf
      rw [own]
      rfl
    rw [ValueActs.placeUnder_eq, cover.2.1, at0, hr] at under
    dsimp only at under
    rw [proj] at under
    have under : some p0 = some p := under
    rw [at0]
    exact under
  have empty := (al.root r old p ty memOld own atRoot ht).1
  have rootsApart : p'.root ≠ p.root := by
    cases formal : S.formal? tg.root with
    | none =>
      have between := List.all_eq_true.1 apart (tg.root, ver') (mem_of_lookup _ hv')
      dsimp only at between
      rw [formal] at between
      exact apart_roots empty (by simpa [ne, at'] using between)
    | some d =>
      exact (al.apart r old ty tg.root ver' p p' memOld own ht (mem_of_lookup _ hv')
        (by rw [formal]; rfl) atRoot at').symm
  intro z mem
  rw [inside z mem]
  exact rootsApart

abbrev Tracking (σ : StateSetting) :=
  State σ → SValuation → Store → (Place → σ.Ty → Prop) → String → Prop

def AfterWith (tr : Tracking σ) (S : State σ) (u : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop)
    (act : Act σ) (w : SValuation) (b : ArrivalAt σ) (B : Place → σ.Ty → Prop) : Prop :=
  AliveWith σ (S.perform act) w b B (tr (S.perform act) w b.store B) ∧ ∀ x, S.has x = true →
    (∀ h, contentIn (evalAll σ u S) x = some h → ∀ ev, act.ends S u a = some ev → h.endedBy ev = false) →
    tr S u a.store A x → tr (S.perform act) w b.store B x

/-- The act consumes a binding whole, and `x` refers to nothing there (`State.beside`). -/
def BesideMoved (S : State σ) (act : Act σ) (x : String) : Prop :=
  ∃ root ver, act = .write root [] .consumed ver ∧ S.beside root x = true

/-- The places left by the act are ones each reference beside its consumption keeps its
target among. What the act ends is not asked: the key sets such a reference carries have no
part in where its target is. -/
def StaysBeside (tr : Tracking σ) (S : State σ) (u : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop)
    (act : Act σ) (w : SValuation) (b : ArrivalAt σ) (B : Place → σ.Ty → Prop) : Prop :=
  ∀ x, S.has x = true → BesideMoved S act x → tr S u a.store A x → tr (S.perform act) w b.store B x

theorem StaysBeside.of_none {tr : Tracking σ} {S : State σ} {u w : SValuation} {a b : ArrivalAt σ} {A B : Place → σ.Ty → Prop}
    {act : Act σ} (none_ : act.consumes? = none) : StaysBeside tr S u a A act w b B := by
  rintro x _ ⟨root, ver, eq, _⟩
  rw [eq] at none_
  exact absurd none_ (by simp [Act.consumes?])

/-- Existing names survive an event. For a value being assigned, the
destination binding is outside the target's root instead. -/
structure WriteRules (tr : Tracking σ) : Prop where
  ordinary : ∀ {T w s B z}, Inactive T w z → tr T w s B z
  copy : ∀ {T w s B x y}, tr T w s B y →
    T.targetsOf T.nodes.length x = T.targetsOf T.nodes.length y →
    T.placesKnown x = T.placesKnown y → T.tyOf x = T.tyOf y →
    contentIn (evalAll σ w T) x = contentIn (evalAll σ w T) y → tr T w s B x
  source : ∀ {T w s B x}, tr T w s B x → ∀ h t ty, contentIn (evalAll σ w T) x = some h →
    T.tyOf x = some t → σ.referent t = some ty → T.placesKnown x = true → SelectedSource σ T w s x h ty
  move : ∀ {S T : State σ} {u w : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    {p : Place} {tp : σ.Ty} {y : Option Held} {k : WriteKind},
    S.WellFormed = true → T.WellFormed = true → (∀ n ∈ S.nodes, n ∈ T.nodes) →
    (∀ r, T.formal? r = S.formal? r) → KeepsInputs S u w → w.took = u.took → w.place = u.place →
    CoversUnder σ S a u → b.entry = a.entry →
    (∀ r x t, S.rootVer r = some x → S.tyOf x = some t → ∃ z, T.rootVer r = some z ∧ T.tyOf z = some t) →
    Aligned σ a.store A → Reached σ a.store A p tp → a.store.put p y = some b.store → (y = none → k = .consumed) →
    ∀ x, S.has x = true → ((∀ h, contentIn (evalAll σ u S) x = some h → h.endedBy (k.event p) = false) ∨
      (∀ h, contentIn (evalAll σ u S) x = some h → ∀ z, z ∈ anchors h ∨ z ∈ heldPlaces h → z.root ≠ p.root)) →
      tr S u a.store A x → tr T w b.store (Spared p A) x

theorem write_ordinary (laws : StateLaws σ) : WriteRules (σ := σ) (Tracked σ) := by
  refine ⟨Inactive.tracked, ?_, ?_, ?_⟩
  · intro T w s B x y old targets known types content
    unfold Tracked at *
    rw [targets, known, types, content]
    exact old
  · intro T w s B x old h t ty hc ht hr hk
    obtain ⟨tg, one, settled⟩ := old h t ty hc ht hr hk
    exact ⟨tg, one, settled.at_⟩
  · intro S T u w a b A p tp y k wf well sub formal keeps took place _ entry types al led put gone x has spare
    refine (carried_put laws wf well sub formal keeps took place entry types al led put).tracked x has ?_
    intro h eq
    exact spare.elim (fun ev => spares_of_event gone (ev h eq)) (fun away => spares_apart (away h eq))

theorem aliveWith_write {tr : Tracking σ} (rules : WriteRules tr) (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {root ver : String} {place : SPath}
    {wk : WriteKind} (formed : (Act.write root place wk ver).formedIn S = true) (known_ : wk ≠ .effect)
    (own : wk = .consumed → S.formal? root = none)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop}
    (al : AliveWith σ S u a A (tr S u a.store A)) (taken : ActTaken σ S u a b (.write root place wk ver))
    (output : ActOutput S (.write root place wk ver) u w) (coverT : CoversUnder σ (S.perform (.write root place wk ver)) b w)
    (puts : ∀ x t, wk = .value x → S.tyOf (S.canon x) = some t → (σ.referent t).isSome = true →
      PutsWith S (tr S u a.store A) root place x) :
    ∃ B, AfterWith tr S u a A (.write root place wk ver) w b B ∧ StaysBeside tr S u a A (.write root place wk ver) w b B := by
  have wf := wellFormed_iff.1 wS
  have wT := (perform_addsWF laws wf _ formed).2
  obtain ⟨p, c, valid, under, gives, put, same, attributed, apart, typed, hist, alike, _⟩ := taken
  obtain ⟨tp, led⟩ := write_led wS al cover formed valid under attributed alike
  have formed' := formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩ := formed
  have fresh := fresh_name h1
  obtain ⟨old, hr⟩ : ∃ old, S.rootVer root = some old := by
    cases hr : S.rootVer root with
    | some old => exact ⟨old, rfl⟩
    | none => simp [State.capturePath, State.versionType, hr] at h2
  obtain ⟨ty, ht⟩ := version_typed wf hr
  have memOld := mem_of_lookup _ hr
  obtain ⟨k, shape, kind⟩ := write_kind (ver := ver) hr ht (place.canonical S.canon) (S.canonWrite wk)
  have shape : S.perform (.write root place wk ver) = (S.addNode ver (.ver k) ty).setRoot root ver := shape
  have rooted : Rooted S (S.perform (.write root place wk ver)) := by
    rw [shape]
    exact (addNode_rooted S ver _ ty).trans (setRoot_rooted _ root ver)
  have node : (S.perform (.write root place wk ver)).node? ver = some ⟨ver, .ver k, ty⟩ := by
    rw [shape]
    exact addNode_node?_self S ver _ ty fresh.new
  have roots : ∀ rv ∈ (S.perform (.write root place wk ver)).roots, rv = (root, ver) ∨ (rv ∈ S.roots ∧ rv.1 ≠ root) := by
    intro rv mem
    rw [shape] at mem
    have one := Iterations.setRoot_mem mem
    rw [addNode_roots] at one
    exact one
  have self : (S.perform (.write root place wk ver)).rootVer root = some ver := by
    rw [shape]
    exact setRoot_rootVer_self _ _ _
  have other : ∀ r, r ≠ root → (S.perform (.write root place wk ver)).rootVer r = S.rootVer r := by
    intro r ne
    rw [shape, setRoot_rootVer_ne _ _ ne]
    unfold State.rootVer
    rw [addNode_roots]
  have ends : (Act.write root place wk ver).ends S u a = some (wk.event p) := by
    show (placeUnder σ S u root place).map wk.event = _
    rw [under]
    rfl
  unfold AfterWith StaysBeside
  generalize S.perform (.write root place wk ver) = T at *
  have sub := rooted.adds.nodes
  have formals : ∀ r, T.formal? r = S.formal? r := formal?_of_eq rooted.known rooted.names
  have places : w.place = u.place := by rw [coverT.2.1, cover.2.1, same.2.1]
  have took : w.took = u.took := by rw [coverT.1, cover.1, same.2.2.1]
  have gone := gone_of_gives known_ gives
  have typeT : T.tyOf ver = some ty := Extend.tyOf_of_node? node
  have types : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty := by
    intro r k' ty' hk hty
    by_cases eq : r = root
    · subst eq
      rw [hr] at hk
      obtain rfl := Option.some.inj hk
      rw [ht] at hty
      obtain rfl := Option.some.inj hty
      exact ⟨ver, self, typeT⟩
    · exact ⟨k', (other r eq).trans hk, by
        rw [tyOf_cases wS wT.wellFormed sub (.inl (has_of_isVer (wf_rootVer wS _ (mem_of_lookup _ hk))))]
        exact hty⟩
  have move := rules.move wS wT.wellFormed sub formals output.1 took places cover same.1 types al.aligned led put gone
  have stays : ∀ x, S.has x = true → BesideMoved S (.write root place wk ver) x → tr S u a.store A x →
      tr T w b.store (Spared p A) x := by
    rintro x has ⟨_, _, eq, beside⟩ was
    cases eq
    exact move x has (.inr fun h content => beside_outside cover al hr ht (own rfl) under apart beside
      fun t el typed ref known => rules.source was h t el content typed ref known) was
  refine ⟨Spared p A, ⟨aliveWith_put laws wS wT.wellFormed sub formals output.1 took places cover same al types led put apart
    gone hist ?_ ?_ ?_ (fun _ => rules.ordinary) (fun x has keep => move x has (.inl keep)),
    fun x has kept => move x has (.inl fun h content => kept h content _ ends)⟩, stays⟩
  · intro x here has
    by_cases eq : x = root
    · subst eq
      rw [self] at here
      rw [← Option.some.inj here, fresh.new] at has
      cases has
    · exact (other x eq).symm.trans here
  · intro r v mem
    by_cases eq : r = root
    · exact ⟨ver, by rw [eq]; exact mem_of_lookup _ self⟩
    · cases e : T.rootVer r with
      | some v' => exact ⟨v', mem_of_lookup _ e⟩
      | none => exact absurd ((other r eq).symm.trans e) (lookup_ne_none (x := r) (b := v) _ mem)
  · intro r v mem
    rcases roots (r, v) mem with eq | ⟨old', ne⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      refine .inr ⟨fresh.new, ⟨old, memOld, ht.trans typeT.symm⟩, ?_⟩
      rcases kind with ⟨nil, x', isValue, rfl⟩ | nothing
      · -- The value put in the binding.
        refine ⟨fun n old y here kind => ?_, ?_⟩
        · rw [node] at here
          obtain rfl := Option.some.inj here
          cases kind
        obtain ⟨targets, known⟩ := passes_on wT.wellFormed (node?_mem node).1 (.inr (.inl rfl))
        cases here : T.placesKnown v with
        | false => exact .inl rfl
        | true =>
        right
        intro t typed' ref
        obtain rfl := Option.some.inj (typeT.symm.trans typed')
        have none_ := canonical_nil nil
        subst none_
        cases wk with
        | effect => cases isValue
        | consumed => cases isValue
        | value x =>
        obtain rfl : S.canon x = x' := WriteKind.value.inj isValue
        have valueS : S.isVal (S.canon x) = true := canonWrite_reads h3 (S.canon x) rfl
        have hasS := has_of_isVal valueS
        have typeX := write_value_type laws wS (x := x) hr ht h4
        have asks := puts x ty rfl typeX ref
        have knownX : S.placesKnown (S.canon x) = true := by
          rw [← known_in wS wT.wellFormed sub hasS, ← known]
          exact here
        have formalT : T.formal? r = none := (formals r).trans asks.binding
        have still : tr T w b.store (Spared p A) (S.canon x) := by
          refine move _ hasS (.inr fun h content => ?_) asks.tracked
          cases ref_ : σ.referent ty with
          | none => rw [ref_] at ref; cases ref
          | some el =>
          obtain ⟨tg, one, hit⟩ := rules.source asks.tracked h ty el content typeX ref_ knownX
          exact PutsWith.outside wS cover al hr ht ref under apart asks hasS one hit
        have contents : contentIn (evalAll σ w T) v = contentIn (evalAll σ w T) (S.canon x) :=
          content_node wT w node rfl
        have typeXT : T.tyOf (S.canon x) = some ty := by
          rw [tyOf_cases wS wT.wellFormed sub (.inl hasS)]
          exact typeX
        have through : tr T w b.store (Spared p A) v := by
          exact rules.copy still targets known (typeT.trans typeXT.symm) contents
        refine ⟨⟨formalT, asks.plain⟩, through, fun z content => ?_, ?_⟩
        rotate_left
        · rw [contents, content_kept wS wT.wellFormed sub output.1 hasS, ← gives.1]
          exact gives.2
        cases ref_ : σ.referent ty with
        | none => rw [ref_] at ref; cases ref
        | some el =>
          obtain ⟨tg, _, this⟩ := rules.source through _ ty el content typeT ref_ here
          rw [target_refers] at this
          cases this
      · refine ⟨fun n old y here kind => ?_, .inl (unknown_of_kind wT.wellFormed (node?_mem node).1 nothing)⟩
        rw [node] at here
        obtain rfl := Option.some.inj here
        dsimp only at kind
        rw [kind] at nothing
        exact nothing ⟨rfl, y, rfl⟩
    · exact .inl ⟨old', ne⟩

theorem alive_write (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {root ver : String} {place : SPath}
    {wk : WriteKind} (formed : (Act.write root place wk ver).formedIn S = true) (known_ : wk ≠ .effect)
    (own : wk = .consumed → S.formal? root = none)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop}
    (al : Alive σ S u a A) (taken : ActTaken σ S u a b (.write root place wk ver))
    (output : ActOutput S (.write root place wk ver) u w) (coverT : CoversUnder σ (S.perform (.write root place wk ver)) b w)
    (puts : ∀ x t, wk = .value x → S.tyOf (S.canon x) = some t → (σ.referent t).isSome = true →
      Puts σ S u a.store A root place x) :
    ∃ B, After σ S u a A (.write root place wk ver) w b B ∧
      StaysBeside (Tracked σ) S u a A (.write root place wk ver) w b B := by
  exact aliveWith_write (write_ordinary laws) laws wS formed known_ own cover al taken output coverT puts

/-! ## A write through a reference -/

/-- What a write through a reference does to the roots, once it has passed the targets
`done`: each root one of them is in has a new version that chooses between two others. -/
structure Past (st s : State σ) (done : List RefTarget) : Prop where
  mem : ∀ rv ∈ s.roots, (rv ∈ st.roots ∧ ∀ t ∈ done, rv.1 ≠ t.root) ∨ (st.has rv.2 = false ∧
    ∃ ty c ch f o old, s.node? rv.2 = some ⟨rv.2, .ver (.cond c ch f o), ty⟩ ∧ (rv.1, old) ∈ st.roots ∧
      st.tyOf old = some ty)
  ver : ∀ r n, s.rootVer r = some n → ∃ o, st.rootVer r = some o ∧ s.tyOf n = st.tyOf o ∧ (n = o ∨ st.has n = false)

theorem past_step {st s : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource}
    (F : ThroughFormed st ref targets place wk ver region) {k : Nat} (hk : k < targets.length) {t : RefTarget}
    (ht : t ∈ targets) (I : Stage st s ver k) {done : List RefTarget} (P : Past st s done) :
    Past st (throughStep ref place wk ver region s (t, k)) (t :: done) := by
  rcases (step_spec F hk ht I).2 with ⟨same, none_⟩ | ⟨old, ty, W⟩
  · rw [same]
    refine ⟨fun rv mem => ?_, P.ver⟩
    rcases P.mem rv mem with ⟨here, off⟩ | new
    · refine .inl ⟨here, fun x among => ?_⟩
      rcases List.mem_cons.1 among with rfl | among
      · intro eq
        obtain ⟨r, v⟩ := rv
        dsimp only at eq
        subst eq
        exact lookup_ne_none (x := x.root) (b := v) _ mem none_
      · exact off x among
    · exact .inr new
  · obtain ⟨o, rootO, typeO, _⟩ := P.ver t.root old W.rootVer
    have typeO : st.tyOf o = some ty := typeO.symm.trans W.oldTy
    have fresh := (F.names k hk).2.new
    have kept := throughStep_kept ref place wk ver region s (t, k)
    refine ⟨fun rv mem => ?_, fun r n here => ?_⟩
    · rcases W.roots rv mem with rfl | ⟨older, ne⟩
      · exact .inr ⟨fresh, ty, t.cond, t.choice, _, old, o, W.chosen, mem_of_lookup _ rootO, typeO⟩
      · rcases P.mem rv older with ⟨here, off⟩ | ⟨new, ty', c, ch, f, o', old', node, rest⟩
        · refine .inl ⟨here, fun x among => ?_⟩
          rcases List.mem_cons.1 among with rfl | among
          · exact ne
          · exact off x among
        · exact .inr ⟨new, ty', c, ch, f, o', old', kept _ _ node, rest⟩
    · by_cases eq : r = t.root
      · subst eq
        rw [W.self] at here
        obtain rfl := Option.some.inj here
        exact ⟨o, rootO, (Extend.tyOf_of_node? W.chosen).trans typeO.symm, .inr fresh⟩
      · rw [W.other r eq] at here
        obtain ⟨o', rootO', typeO', which⟩ := P.ver r n here
        obtain ⟨tn, typed⟩ := version_typed I.inv.wf here
        obtain ⟨nn, hn, eqn⟩ := node?_of_tyOf typed
        refine ⟨o', rootO', ?_, which⟩
        rw [← typeO', typed, Extend.tyOf_of_node? (kept _ _ hn), eqn]

theorem past_fold {st : State σ} {ref : String} {targets : List RefTarget} {place : SPath} {wk : WriteKind}
    {ver : String} {region : State.ThroughSource}
    (F : ThroughFormed st ref targets place wk ver region) :
    ∀ (l : List RefTarget) (k : Nat) (s : State σ) (done : List RefTarget), (∀ t ∈ l, t ∈ targets) →
      k + l.length ≤ targets.length → Stage st s ver k → Past st s done →
      ∃ all, (∀ t ∈ l, t ∈ all) ∧ (∀ t ∈ done, t ∈ all) ∧
        Past st ((l.zipIdx k).foldl (throughStep ref place wk ver region) s) all
  | [], _, _, done, _, _, _, P => ⟨done, fun _ h => (nomatch h), fun _ h => h, P⟩
  | t :: l, k, s, done, among, size, I, P => by
    rw [List.length_cons] at size
    have here := among t List.mem_cons_self
    obtain ⟨all, h1, h2, h3⟩ := past_fold F l (k + 1) _ (t :: done) (fun x mem => among x (List.mem_cons_of_mem _ mem))
      (by omega) (step_spec F (by omega) here I).1 (past_step F (by omega) here I P)
    refine ⟨all, fun x mem => ?_, fun x mem => h2 x (List.mem_cons_of_mem _ mem), by
      rw [List.zipIdx_cons, List.foldl_cons]; exact h3⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact h2 _ List.mem_cons_self
    · exact h1 x mem

theorem past_through {S : State σ} {ref ver : String} {place : SPath} {wk : WriteKind}
    (wf : WF S) (F : ThroughFormed S ref (S.targetsOf S.nodes.length ref)
      (place.canonical S.canon) (S.canonWrite wk) ver { locs := S.locationsOf }) :
    ∃ all, (∀ t ∈ S.targetsOf S.nodes.length ref, t ∈ all) ∧
      Past S (S.perform (.through ref place wk ver)) all := by
  have start : Past S S [] := ⟨fun rv mem => .inl ⟨mem, fun _ h => nomatch h⟩, fun r n here => ⟨n, here, rfl, .inl rfl⟩⟩
  obtain ⟨all, passed, _, P⟩ := past_fold F _ 0 S [] (fun _ h => h) (by omega) (Stage.start wf ver) start
  rw [← writeThrough_eq] at P
  exact ⟨all, passed, P⟩

theorem aliveWith_through {tr : Tracking σ} (rules : WriteRules tr) (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {ref ver : String} {place : SPath}
    {wk : WriteKind} (formed : (Act.through ref place wk ver).formedIn S = true) (known_ : wk ≠ .effect)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop}
    (al : AliveWith σ S u a A (tr S u a.store A)) (taken : ActTaken σ S u a b (.through ref place wk ver))
    (output : ActOutput S (.through ref place wk ver) u w)
    (coverT : CoversUnder σ (S.perform (.through ref place wk ver)) b w) :
    (∀ t p, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [t] →
      referenceValid S a u ref = true → TemporaryResolves σ S u a ref → S.placesKnown ref = true →
      throughPlace σ S u a.store ref t place = some p → attributedWrite S a t.root p true = true →
      ∃ tp, Reached σ a.store A p tp) →
    ∃ B, AfterWith tr S u a A (.through ref place wk ver) w b B := by
  intro path
  have wf := wellFormed_iff.1 wS
  have wT := (perform_addsWF laws wf _ formed).2.wellFormed
  obtain ⟨t, p, c, among, _, one, valid, under, gives, put, same, attributed, apart, typed, hist, resolves, _⟩ := taken
  have F := through_formed wf formed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, _⟩, _⟩, knownRef⟩ := formed
  obtain ⟨tp, led⟩ := path t p one valid resolves knownRef under attributed
  obtain ⟨all, passed, P⟩ := past_through (place := place) (wk := wk) wf F
  have I := (fold_stage F _ 0 S (fun _ h => h) (by omega) (Stage.start wf ver)).1
  rw [← writeThrough_eq] at I
  have ends : (Act.through ref place wk ver).ends S u a = some (wk.event p) := by
    show (match (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) with
      | [t] => (throughPlace σ S u a.store ref t place).map wk.event
      | _ => none) = _
    rw [one]
    dsimp only
    rw [under]
    rfl
  change Past S (S.perform (.through ref place wk ver)) all at P
  change Stage S (S.perform (.through ref place wk ver)) ver _ at I
  unfold AfterWith
  generalize S.perform (.through ref place wk ver) = T at *
  have rooted := I.inv.rooted
  have sub := rooted.adds.nodes
  have formals : ∀ r, T.formal? r = S.formal? r := formal?_of_eq rooted.known rooted.names
  have places : w.place = u.place := by rw [coverT.2.1, cover.2.1, same.2.1]
  have took : w.took = u.took := by rw [coverT.1, cover.1, same.2.2.1]
  have gone := gone_of_gives known_ gives
  have types : ∀ r k ty, S.rootVer r = some k → S.tyOf k = some ty → ∃ k', T.rootVer r = some k' ∧ T.tyOf k' = some ty := by
    intro r k ty hk hty
    obtain ⟨n, here⟩ := Option.isSome_iff_exists.1 (I.rooted r (by rw [hk]; rfl))
    obtain ⟨o, rootO, typeO, _⟩ := P.ver r n here
    rw [hk] at rootO
    obtain rfl := Option.some.inj rootO
    exact ⟨n, here, typeO.trans hty⟩
  have move := rules.move wS wT sub formals output.1 took places cover same.1 types al.aligned led put gone
  refine ⟨Spared p A, aliveWith_put laws wS wT sub formals output.1 took places cover same al types led put apart gone hist
    ?_ ?_ ?_ (fun _ => rules.ordinary) (fun x has keep => move x has (.inl keep)),
    fun x has kept => move x has (.inl fun h content => kept h content _ ends)⟩
  · intro x here has
    obtain ⟨o, rootO, _, rfl | new⟩ := P.ver x _ here
    · exact rootO
    · rw [new] at has
      cases has
  · intro r v mem
    have some_ : (S.rootVer r).isSome = true := by
      cases e : S.rootVer r with
      | some _ => rfl
      | none => exact absurd e (lookup_ne_none (x := r) (b := v) _ mem)
    obtain ⟨n, here⟩ := Option.isSome_iff_exists.1 (I.rooted r some_)
    exact ⟨n, mem_of_lookup _ here⟩
  · intro r v mem
    rcases P.mem (r, v) mem with ⟨here, off⟩ | ⟨new, ty, c, ch, f, o, old, node, root, typeO⟩
    · exact .inl ⟨here, off t (passed t among)⟩
    · refine .inr ⟨new, ⟨old, root, typeO.trans (Extend.tyOf_of_node? node).symm⟩, fun n old y here kind => ?_,
        .inl (unknown_of_kind wT (node?_mem node).1 trivial)⟩
      rw [node] at here
      obtain rfl := Option.some.inj here
      cases kind

theorem alive_through (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {ref ver : String} {place : SPath}
    {wk : WriteKind} (formed : (Act.through ref place wk ver).formedIn S = true) (known_ : wk ≠ .effect)
    {u w : SValuation} {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop}
    (al : Alive σ S u a A) (taken : ActTaken σ S u a b (.through ref place wk ver))
    (output : ActOutput S (.through ref place wk ver) u w)
    (coverT : CoversUnder σ (S.perform (.through ref place wk ver)) b w) :
    ∃ B, After σ S u a A (.through ref place wk ver) w b B := by
  refine aliveWith_through (write_ordinary laws) laws wS formed known_ cover al taken output coverT ?_
  intro t p one valid resolves knownRef under attributed
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact through_led laws wS cover al (has_of_isVal h1) valid resolves knownRef one under attributed

end HeldReferences
end DescribeProof
end Kernel
