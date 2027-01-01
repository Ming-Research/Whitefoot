module

public import Whitefoot.StateProof.CheckedReads
public import Whitefoot.StateProof.ReadKey
public import Whitefoot.StateProof.Extend.ValuesFor

/-!
# The reads of the names a point reads (piece 4b)

`State.valuesFor` reads each name whole and then, where the value is a
reference, the referent the clauses ask for. This file shows what one name's
step gives (`name_value`) and what the steps of a list of names give
(`names_value`): each name mapped to a value holding the content of its
root's version, each requested referent to what the reference selects in the
store the read asks for, and no fact but those of the types of values with
contents. A formal's own whole selection, whose version agrees with the store
at its observations alone, is a premise here (`OwnOk`), which
`StateProof/ValuesFor.lean` proves.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace PointReads

open Growing ReadKey

variable {σ : StateSetting}

/-! ## A frame a state describes, over an arrival's stores -/

/-- The frame of a list of roots over an arrival's stores. The point's own
frame is one (`pointFrame`), and every frame a state describes is one, over
the arrival its stores and the valuation's places make. -/
abbrev overRoots (a : ArrivalAt σ) (rs : List (RootEntry σ.toRelSetting)) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history, roots := rs }

/-- What the reads of names take of a frame a state describes: its roots are
the names in scope whose versions have contents, each root that has a place
agrees with the stores, and each formal's root has one. A root of another
kind may have none, as those a view of an exit adds. -/
structure FrameOf (st : State σ) (a : ArrivalAt σ) (v : SValuation) (rs : List (RootEntry σ.toRelSetting)) :
    Prop where
  place : v.place = a.place
  named : ∀ x e, (overRoots a rs).lookup x = some e → ∃ r ver, st.names.lookup x = some r ∧
    st.rootVer r = some ver ∧ contentIn (evalAll σ v st) ver = some e.held ∧ st.tyOf ver = some e.ty
  typed : ∀ x e, (overRoots a rs).lookup x = some e → typedHeld σ e.held e.ty = true
  present : ∀ x r ver h, st.names.lookup x = some r → st.rootVer r = some ver →
    contentIn (evalAll σ v st) ver = some h → ∃ e, (overRoots a rs).lookup x = some e
  roots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
    RootAgreement st (evalAll σ v st) a.entry a.store r ver p
  formals : ∀ r ver, st.rootVer r = some ver → (st.formal? r).isSome = true → ∃ p, v.place r = some p

theorem frameOf_of_models {st : State σ} {a : ArrivalAt σ} {v : SValuation} {rs : List (RootEntry σ.toRelSetting)}
    (hm : ModelsUnder σ st (overRoots a rs) v) (hp : v.place = a.place)
    (hf : ∀ r ∈ st.roots, (st.formal? r.1).isSome = true → (v.place r.1).isSome = true) : FrameOf st a v rs := by
  obtain ⟨_, _, h3, h4, h5, h6, _⟩ := hm
  have hmem : ∀ {x e}, (overRoots a rs).lookup x = some e → e ∈ rs ∧ e.name = x := by
    intro x e he
    unfold RelFrame.lookup at he
    exact ⟨List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
  refine ⟨hp, fun x e he => ?_, fun x e he => h4 e (hmem he).1, fun x r ver h hx hr hc => ?_,
    fun r ver hr p hp => h6 (r, ver) (mem_of_lookup _ hr) p hp,
    fun r ver hr hs => Option.isSome_iff_exists.1 (hf (r, ver) (mem_of_lookup _ hr) hs)⟩
  · obtain ⟨he1, rfl⟩ := hmem he
    exact h3 e he1
  · obtain ⟨e, he, hn⟩ := h5 x r ver h hx hr hc
    cases hl : (overRoots a rs).lookup x with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      unfold RelFrame.lookup at hl
      have := List.find?_eq_none.1 hl e he
      simp [hn] at this

/-- The point's own frame is one its state describes. -/
theorem frameOf_of_covers {st : State σ} {a : ArrivalAt σ} {v : SValuation} (hc : CoversUnder σ st a v) :
    FrameOf st a v (pointFrame σ st v a).roots := by
  refine frameOf_of_models (coversUnder_models hc) hc.2.1 fun r hr _ => ?_
  obtain ⟨p, hp, _⟩ := hc.2.2.2.1 r hr
  rw [hc.2.1, hp]
  rfl

/-! ## A name and what it reads -/

/-- A name in scope, its root's version and the content both have at the
arrival. -/
structure NameFacts (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting) (x r ver : String) (h : Held)
    (ty : σ.Ty) : Prop where
  root : st.names.lookup x = some r
  version : st.rootVer r = some ver
  isVer : st.isVer ver = true
  entry : ∃ e, f.lookup x = some e ∧ e.held = h ∧ e.ty = ty
  content : contentIn (evalAll σ v st) ver = some h
  type : st.tyOf ver = some ty
  typed : typedHeld σ h ty = true

theorem nameFacts_of {st : State σ} (hw : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    {rs : List (RootEntry σ.toRelSetting)} (D : FrameOf st a v rs) {x r ver : String}
    (hx : ∃ e, (overRoots a rs).lookup x = some e)
    (hr : st.names.lookup x = some r) (hv : st.rootVer r = some ver) :
    ∃ h ty, NameFacts st v (overRoots a rs) x r ver h ty := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨r', ver', h1, h2, h3, h4⟩ := D.named x e he
  obtain rfl := Option.some.inj (hr.symm.trans h1)
  obtain rfl := Option.some.inj (hv.symm.trans h2)
  exact ⟨e.held, e.ty, hr, hv, wf_rootVer hw _ (mem_of_lookup _ hv), ⟨e, he, rfl, rfl⟩, h3, h4, D.typed x e he⟩

/-- What a reference and the clauses that read its referent have at the
arrival: `S` gives the store of each leg. -/
structure SelFacts (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting) (S : Bool → Store)
    (R : List ReadUse) (x ver : String) (h : Held) (target : σ.Ty) : Prop where
  shape : (∃ q ks, h = .ref q ks) ∨ ∃ b es ks, h = .range b es ks
  range : ∀ b es ks, h = .range b es ks → (σ.element target).isSome = true ∧
    inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
  source : st.readsTarget ver = true → ∃ T, SelectedSource σ st v T ver h target
  leg : ∀ a, reqs R x a = [] ∨
    ((∃ b es ks, h = .range b es ks) ∧ ∀ u ∈ reqs R x a, ∃ b, u.term = .measure (.deref b) "len") ∨
    ∃ W, captureContents (S a) h = some W ∧
    (∀ n, (⟨n, x, a⟩ : ReadInput).content σ f = some (.owned W)) ∧
    (∀ q ks, h = .ref q ks → typedHeld σ (.owned W) target = true) ∧
    (st.readsTarget ver = true → SelectedSource σ st v (S a) ver h target)
  some : ∃ a, reqs R x a ≠ []

/-- The store of each leg at an arrival. -/
def legStore (a : ArrivalAt σ) (b : Bool) : Store := if b then a.entry else a.store

theorem selFacts_of {st : State σ} {a : ArrivalAt σ} {v : SValuation} {us : List ReadUse}
    {rs : List (RootEntry σ.toRelSetting)} (hsrc : CountedSources σ st v (overRoots a rs) us) {x r ver : String}
    {h : Held} {ty : σ.Ty} (N : NameFacts st v (overRoots a rs) x r ver h ty) :
    (∀ b, reqs us x b = []) ∨ ∃ target, σ.referent ty = some target ∧
      SelFacts st v (overRoots a rs) (legStore a) us x ver h target := by
  obtain ⟨e, he, rfl, rfl⟩ := N.entry
  have hstore : ∀ b, (if b = true then (overRoots a rs).entry else (overRoots a rs).now) = legStore a b :=
    fun b => by cases b <;> rfl
  have hall : ∀ b, ∀ u ∈ reqs us x b, u.root = x ∧ u.selection = some b ∧
      (u.available σ (overRoots a rs) ∨ u.Counted σ (overRoots a rs)) ∧
      ∀ atEntry, u.selection = some atEntry → ∀ r ver,
        st.names.lookup u.root = some r → st.rootVer r = some ver → st.readsTarget ver = true →
        ∃ e ty, (overRoots a rs).lookup u.root = some e ∧ σ.referent e.ty = some ty ∧
          SelectedSource σ st v (if atEntry then a.entry else a.store) ver e.held ty := by
    intro b u hu
    obtain ⟨h1, h2, h3⟩ := mem_reqs.1 hu
    exact ⟨h2, h3, (hsrc.2 u h1).1, (hsrc.2 u h1).2⟩
  by_cases hex : ∃ b, reqs us x b ≠ []
  · refine Or.inr ?_
    obtain ⟨b, hne⟩ := hex
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hr, hs, src, _⟩ := hall b u hu
    have picked : ∃ ty, σ.referent e.ty = some ty ∧
        ((∃ q ks, e.held = .ref q ks) ∨ ∃ b es ks, e.held = .range b es ks) ∧
        ∀ b es ks, e.held = .range b es ks → (σ.element ty).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true := by
      rcases src with hav | ⟨⟨_, e1, ty, b', es, ks, _, _, he1, hty, _, el, held, _, fits⟩, _⟩
      · obtain ⟨e1, ty, w, he1, _, hty, _, hmatch, _⟩ := available_selection hs hav
        rw [hr, he] at he1
        cases he1
        refine ⟨ty, hty, ?_, ?_⟩
        · cases hh : e.held with
          | owned _ => rw [hh] at hmatch; exact hmatch.elim
          | ref q ks => exact Or.inl ⟨q, ks, rfl⟩
          | range b' es ks => exact Or.inr ⟨b', es, ks, rfl⟩
        · intro b' es ks hb
          rw [hb] at hmatch
          exact ⟨hmatch.2.2.2.1, hmatch.2.2.2.2⟩
      · rw [hr, he] at he1
        cases he1
        refine ⟨ty, hty, Or.inr ⟨b', es, ks, held⟩, ?_⟩
        intro b1 es1 ks1 hb
        cases held.symm.trans hb
        exact ⟨el, fits⟩
    obtain ⟨ty, hty, shape, range⟩ := picked
    have source : ∀ a', ∀ u' ∈ reqs us x a', st.readsTarget ver = true →
        SelectedSource σ st v (legStore a a') ver e.held ty := by
      intro a' u' hu' hread
      obtain ⟨hr', hs', _, hsel'⟩ := hall a' u' hu'
      obtain ⟨e2, ty2, h1, h2, h3⟩ := hsel' a' hs' r ver (by rw [hr']; exact N.root) N.version hread
      rw [hr', he] at h1
      cases h1
      rw [hty] at h2
      cases h2
      exact h3
    refine ⟨ty, hty, shape, range, fun hread => ⟨_, source b u hu hread⟩, ?_, ⟨b, hne⟩⟩
    intro a'
    by_cases hne' : reqs us x a' = []
    · exact Or.inl hne'
    refine Or.inr ?_
    by_cases physical : ∃ u ∈ reqs us x a', u.available σ (overRoots a rs)
    · right
      obtain ⟨u', hu', hav'⟩ := physical
      obtain ⟨hr', hs', _⟩ := hall a' u' hu'
      obtain ⟨e', ty', w', he', hv', hty', hw', hmatch', _⟩ := available_selection hs' hav'
      rw [hr', he] at he'
      cases he'
      rw [hty] at hty'
      cases hty'
      refine ⟨w', ?_, ?_, ?_, source a' u' hu'⟩
      · rw [← hstore a']
        exact hw'
      · intro n
        unfold ReadInput.content
        dsimp only
        rw [he]
        simp only [Option.bind_eq_bind, Option.bind_some, hv', hty, hw', guard]
        rfl
      · intro q ks hq
        rw [hq] at hmatch'
        exact hmatch'
    · left
      have counts : ∀ u ∈ reqs us x a', u.CountAvailable σ (overRoots a rs) := fun u hu =>
        ((hall a' u hu).2.2.1.resolve_left fun hit => physical ⟨u, hu, hit⟩).1
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne'
      obtain ⟨_, e', _, b', es, ks, _, _, found, _, _, _, held, _⟩ := counts z hz
      rw [(hall a' z hz).1, he] at found
      cases found
      refine ⟨⟨b', es, ks, held⟩, fun z hz => ?_⟩
      obtain ⟨_, _, _, _, _, _, _, direct, _⟩ := counts z hz
      exact Term.measure_of_directLength direct
  · refine Or.inl fun b => ?_
    cases hq : reqs us x b with
    | nil => rfl
    | cons u l => exact absurd ⟨b, by rw [hq]; exact List.cons_ne_nil _ _⟩ hex

/-! ## The premise on a formal's own whole selection -/

/-- What a formal's own whole selection gives, as `LegSource.own` asks it of
each state the reads pass: a content of the version that `P` holds of, where the
reference has the target's type and the store holds what it selects. -/
def OwnOk (st s : State σ) (v : SValuation) (now : Store) (R : List ReadUse) (x ver : String) (h : Held)
    (target : σ.Ty) (P : Owned → Prop) : Prop :=
  ∀ (t : State σ) (m : ReadMap) (ref tv : String) (tg : RefTarget) (p : Place) (baseTy : σ.Ty),
    Grow st t → Grow t s → m.requests = some R → reqs R x false ≠ [] →
    contentIn (evalAll σ v s) (t.canon ref) = some h →
    (s.tyOf (t.canon ref)).bind σ.referent = some target → ∀ W, captureContents now h = some W →
    st.targetsOf st.nodes.length ver = [tg] → v.place tg.root = some p → st.rootVer tg.root = some tv →
    st.tyOf tv = some baseTy →
    SourceAt (evalAll σ v s) s.tyOf now (s.projectionOf tg.root) p baseTy target tg h → tg.path = [] →
    t.versionRead tg.root tg.path = false → t.knownSelection m x ref tg false true tv = true → ∃ W', P W' ∧
      (tg.capture.isRun = false → readContent σ (evalAll σ v s) s.tyOf tv tg.path = some (.owned W') ∧
        inTypeRange σ (.owned W') target = true) ∧
      (tg.capture.isRun = true → (⟨tg.root, t.canon ref, s.projectionOf tg.root, []⟩ : RangeSource).contents (v.place tg.root)
        ((s.projectionOf tg.root).bind (contentIn (evalAll σ v s))) (some h)
        (contentValue (evalAll σ v s) tv) = some W')

/-- What the version of a formal that one of several targets of a reference selects
whole gives, where it has each part the clauses ask: a content of the referent's
type that `P` holds of. -/
def PartOk (st s : State σ) (v : SValuation) (now : Store) (R : List ReadUse) (parts : Bool) (x ver : String) (h : Held)
    (target : σ.Ty) (P : Owned → Prop) : Prop :=
  ∀ (t : State σ) (m : ReadMap) (tv : String) (tg : RefTarget) (p : Place) (baseTy : σ.Ty),
    Grow st t → Grow t s → m.requests = some R → m.parts = parts → ∀ W, captureContents now h = some W →
    tg ∈ st.targetsOf st.nodes.length ver → v.place tg.root = some p → st.rootVer tg.root = some tv →
    st.tyOf tv = some baseTy →
    SourceAt (evalAll σ v s) s.tyOf now (s.projectionOf tg.root) p baseTy target tg h → tg.capture = .plain →
    t.partsKnown m x false tg = true → ∃ W', P W' ∧
      readContent σ (evalAll σ v s) s.tyOf tv tg.path = some (.owned W') ∧ inTypeRange σ (.owned W') target = true

/-! ## The entry version -/

/-- What a root's entry version holds: all of the store at entry. -/
theorem version_entry {s : State σ} {memo : List (String × Option Held)} {entry now : Store} {root ver : String}
    {p : Place} (h : RootAgreement s memo entry now root ver p) (hhas : s.has (entryVerName root) = true) :
    VersionOf s memo entry entry root (entryVerName root) p true := by
  unfold RootAgreement at h
  unfold VersionOf
  cases hf : s.formal? root with
  | none =>
    rw [hf] at h
    exact (h.2.2 hhas).1
  | some d =>
    rw [hf] at h
    dsimp only at h ⊢
    unfold formalAgreement at h
    dsimp only at h
    split at h
    · next hc ty cur hh hty hcur =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨_, hcap⟩, hval⟩, _⟩, _⟩, _⟩ := h
      exact ⟨hc, ty, hh, hty, hcap, by rw [ite_eq_left rfl]; exact hval⟩
    · cases h

/-! ## One leg -/

section Step

variable {st s : State σ} {v : SValuation} {a : ArrivalAt σ} {f : RelFrame σ.toRelSetting} {R : List ReadUse}
  {x r ver : String} {h : Held} {ty target : σ.Ty} {P : Owned → Prop}

/-- The stores of both versions around the reads of a point. -/
abbrev AroundPoint (st s : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  Around st st s v v a.entry (fun _ => a.store)

/-- What is asked of the entry versions a caller gives. -/
def EntryVers (st : State σ) (ev : String → Option String) : Prop :=
  ∀ r ver, ev r = some ver → ver = entryVerName r ∧ st.isVer ver = true ∧
    ∀ cur, st.rootVer r = some cur → st.tyOf ver = st.tyOf cur

/-- What a leg's version holds, and its type. -/
theorem point_version (C : AroundPoint st s v a)
    (hroots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    {root tv lv : String} {pl : Place} {baseTy : σ.Ty} {b : Bool} (hp : v.place root = some pl)
    (hr0 : st.rootVer root = some tv) (hb0 : st.tyOf tv = some baseTy)
    (hlv : if b = true then lv = entryVerName root ∧ st.isVer lv = true ∧ st.tyOf lv = st.tyOf tv else lv = tv) :
    VersionOf s (evalAll σ v s) a.entry (legStore a b) root lv pl b ∧ s.tyOf lv = some baseTy := by
  cases b with
  | true =>
    obtain ⟨rfl, h3, h4⟩ : lv = entryVerName root ∧ st.isVer lv = true ∧ st.tyOf lv = st.tyOf tv := hlv
    have hA := hroots _ _ hr0 _ hp
    have hhas := has_of_isVer h3
    exact ⟨version_entry hA (C.has C.grow hhas),
      (C.tyOf C.grow (Grow.refl s) hhas).trans (h4.trans hb0)⟩
  | false =>
    have hv : lv = tv := hlv
    subst hv
    have hV := C.after _ _ hr0 _ hp
    exact ⟨hV, (C.tyOf C.grow (Grow.refl s) (has_of_tyOf hb0)).trans hb0⟩

theorem point_leg (C : AroundPoint st s v a)
    (hroots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    (F : SelFacts st v f (legStore a) R x ver h target) (O : OwnOk st s v a.store R x ver h target P)
    {t : State σ} (hst : Grow st t) {ref : String} (href : t.has ref = true)
    (hcn : contentIn (evalAll σ v s) ref = some h) (hrt : (s.tyOf ref).bind σ.referent = some target)
    {m : ReadMap} (hreq : m.requests = some R) {tg : RefTarget} (hs : st.singleTarget ver = some tg) {tv : String}
    (hr0 : st.rootVer tg.root = some tv) {b : Bool} {lv name : String}
    (hlv : if b = true then lv = entryVerName tg.root ∧ st.isVer lv = true ∧ st.tyOf lv = st.tyOf tv else lv = tv)
    (kind : tg.capture.isRun = true ↔ ∃ b es ks, h = .range b es ks) :
    LegOk t s v f a.entry m x ref tg target b true lv name h (readW (legStore a) h b) (fun W' => b = false ∧ P W') := by
  intro physical
  by_cases hasked : reqs R x b = []
  · exact Or.inl (by rw [requested_eq hreq, hasked])
  rcases F.leg b with h0 | ⟨run, lengths⟩ | ⟨W, hW, hin, htyped, hsel⟩
  · exact absurd h0 hasked
  · exact False.elim (physical ⟨kind.mpr run, _, requested_eq hreq x b, lengths⟩)
  · right
    have hWW : readW (legStore a) h b = W := by
      unfold readW
      rw [hW]
      rfl
    rw [hWW]
    refine ⟨legStore a b, hin, fun t' new h1 h2 => ?_⟩
    have hts := single_eq hs
    obtain ⟨tg', hf, hta⟩ := hsel (by
      unfold State.readsTarget
      rw [hs]
      rfl)
    have hmem' : tg' ∈ st.targetsOf st.nodes.length ver := by
      have : tg' ∈ (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [hf]
        exact List.mem_singleton.2 rfl
      exact (List.mem_filter.1 this).1
    have htg : tg' = tg := by
      rw [hts] at hmem'
      exact List.mem_singleton.1 hmem'
    subst htg
    obtain ⟨pl, tv', baseTy, hp, hr1, hb0, hSA⟩ := C.source hmem' hta
    have htv : tv' = tv := Option.some.inj (hr1.symm.trans hr0)
    subst htv
    have hst' := hst.trans h1
    have hself : t'.canon ref = ref := h2.canon_self C.wf' (h1.has href)
    have hversion := point_version C hroots hp hr0 hb0 hlv
    refine ⟨readKey_read C.wf' h2 fun y hy => C.has hst' (C.path_has hmem' y (List.mem_append_left _ hy)), ⟨?_⟩⟩
    exact
      { p := pl
        whole := b
        baseTy := baseTy
        place := hp
        version := hversion.1
        type := hversion.2
        capture := by rw [hself]; exact hcn
        refTy := by rw [hself]; exact hrt
        content := hW
        source := hSA
        typed := htyped
        reads := fun y hy => C.has hst' (C.path_has hmem' y (List.mem_append_left _ hy))
        taken := fun y hy => C.has hst' (C.path_has hmem' y
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy))))
        base := fun c hc => by
          rw [C.projectionOf] at hc
          obtain ⟨h3, h4⟩ := C.base _ _ _ _ hr0 hb0 hc
          exact ⟨C.has hst' h3, by rw [C.tyOf C.grow (Grow.refl s) h3]; exact h4⟩
        entered := fun _ hb _ _ => hb
        own := fun _ hpath hwhole hvr hks => by
          subst hwhole
          have hv : lv = tv' := hlv
          subst hv
          obtain ⟨W', q1, q2⟩ := O t' _ ref lv tg' pl baseTy hst' h2 hreq hasked (by rw [hself]; exact hcn)
            (by rw [hself]; exact hrt) W hW hts hp hr0 hb0 hSA hpath hvr hks
          exact ⟨W', ⟨rfl, q1⟩, q2⟩ }

/-! ## The referent of one name -/

/-- What a name's step makes after the read of the name. -/
def tailStep (ev : String → Option String) (t : State σ) (m : ReadMap) (x ref : String) : State σ × ReadMap :=
  match t.singleTarget ref with
  | some tg =>
    match t.rootVer tg.root with
    | some tv => t.mapSelections m x ref tg ((ev tg.root).map fun e => (e, versionReadName e tg.path))
        (versionReadName tv tg.path) true
    | none => (t, m)
  | none => t.mapAlternatives m x ref ev

theorem tail_grow (ev : String → Option String) (t : State σ) (m : ReadMap) (x ref : String) :
    Grow t (tailStep ev t m x ref).1 ∧ MapGrow m (tailStep ev t m x ref).2 x ∧
      ∀ t0, Grow t0 t → InputsOf t0 t m.inputs →
        InputsOf t0 (tailStep ev t m x ref).1 (tailStep ev t m x ref).2.inputs := by
  unfold tailStep
  split
  · next tg _ =>
    split
    · next tv _ =>
      have hk : ∀ t' ver, Grow t t' → t.rootVer tg.root = some ver →
          NameFree t' (legKey t' true (versionReadName tv tg.path) ver tg.path) :=
        fun t' ver _ _ => readKey_free t' ver tg.path
      have hke : ∀ t', Grow t t' → ∀ e, ((ev tg.root).map fun e => (e, versionReadName e tg.path)) = some e →
          NameFree t' (legKey t' true e.2 e.1 tg.path) :=
        fun t' _ e _ => readKey_free t' e.1 tg.path
      obtain ⟨g1, g2⟩ := mapSelections_grow (m := m) (x := x) (ref := ref) hk hke
      exact ⟨g1, g2, fun t0 h0 h => mapSelections_inputs hk hke h0 h⟩
    · exact ⟨Grow.refl t, MapGrow.refl m x, fun _ _ h => h⟩
  · obtain ⟨g1, g2⟩ := mapAlternatives_grow t m x ref ev
    exact ⟨g1, g2, fun t0 h0 h => mapAlternatives_inputs t m x ref ev h0 h⟩

/-- The choice between paths adds no fact. -/
theorem mapAlternatives_facts (t : State σ) (m : ReadMap) (x ref : String) (ev : String → Option String) :
    (t.mapAlternatives m x ref ev).1.facts = t.facts := by
  cases ha : t.hasAlternatives ref with
  | false =>
    unfold State.mapAlternatives
    rw [ha]
    rfl
  | true =>
  cases ht : (t.tyOf (t.canon ref)).bind σ.referent with
  | none =>
    unfold State.mapAlternatives
    rw [ha, ht]
    rfl
  | some target =>
  rw [mapAlternatives_eq ha ht]
  dsimp only
  generalize (if (t.targetsOf t.nodes.length ref).all (·.capture.isRun) = true then σ.projectionTy target
    else target) = ty
  generalize t.targetsOf t.nodes.length ref = ts
  obtain ⟨_, _, f1, _⟩ := alternativeStep_grow t ts x ref ty ev (t, m) false
  generalize alternativeStep t ts x ref ty ev (t, m) false = a1 at f1 ⊢
  obtain ⟨_, _, f2, _⟩ := alternativeStep_grow t ts x ref ty ev a1 true
  generalize alternativeStep t ts x ref ty ev a1 true = a at f2 ⊢
  split
  · exact f2.trans f1
  · dsimp only
    rw [guardRead_facts, lengthNode_facts]
    exact f2.trans f1

/-- A referent no clause asks for adds no fact. -/
theorem tail_idle {ev : String → Option String} {t : State σ} {m : ReadMap} {x ref : String}
    (hreq : m.requests = some R) (h : ∀ b, reqs R x b = []) : (tailStep ev t m x ref).1.facts = t.facts := by
  unfold tailStep
  split
  · next tg _ =>
    split
    · next tv hr =>
      cases ht : (t.tyOf (t.canon ref)).bind σ.referent with
      | none =>
        unfold State.mapSelections
        rw [hr, ht]
      | some target =>
        have h1 : ∀ b, m.requested x b = some [] := fun b => by rw [requested_eq hreq, h b]
        rw [mapSelections_eq hr ht]
        dsimp only
        rw [guardRead_facts, guardRead_facts, guardRead_facts, mapLeg_unused (h1 false)]
        dsimp only
        cases (ev tg.root).map fun e => (e, versionReadName e tg.path) with
        | none =>
          dsimp only
          rw [ite_eq_left (by simp)]
        | some e =>
          simp only [mapLeg_unused (h1 true)] <;> first
            | rfl
            | rw [ite_eq_left (by simp)]
    · rfl
  · exact mapAlternatives_facts t m x ref ev

/-- **The referent of one name.** The step adds facts of the types of values
with contents, and maps each leg the clauses ask for to what the reference
selects in that leg's store. -/
theorem tail_value (hl : StateLaws σ) {parts : Bool} (C : AroundPoint st s v a)
    (hroots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    {ev : String → Option String} (hev : EntryVers st ev)
    (F : SelFacts st v f (legStore a) R x ver h target)
    (O : OwnOk st s v a.store R x ver h target P ∧ PartOk st s v a.store R parts x ver h target P)
    {t : State σ} (hst : Grow st t) {ref : String} (href : t.has ref = true)
    (htargets : t.targetsOf t.nodes.length ref = st.targetsOf st.nodes.length ver)
    (hrt : (t.tyOf ref).bind σ.referent = some target) (hcn : contentIn (evalAll σ v s) ref = some h) {m : ReadMap}
    (hreq : m.requests = some R) (hparts : m.parts = parts)
    (hnone : m.deref x = none ∧ m.entryDeref x = none ∧ m.length x = none)
    (hg : Grow (tailStep ev t m x ref).1 s)
    (hown : ∀ i ∈ (tailStep ev t m x ref).2.inputs, v.own i.name = i.content σ f) :
    (∀ fact ∈ (tailStep ev t m x ref).1.facts, fact ∈ t.facts ∨ TypeFactHolds s v fact) ∧
      Mapped s v (legStore a) (tailStep ev t m x ref).2 x h target (fun b W' => b = false ∧ P W') := by
  have hmg := (tail_grow ev t m x ref).2.1
  have hts : Grow t s := (tail_grow ev t m x ref).1.trans hg
  have hself : t.canon ref = ref := hts.canon_self C.wf' href
  have ht : (t.tyOf (t.canon ref)).bind σ.referent = some target := by rw [hself]; exact hrt
  have hrs : (s.tyOf ref).bind σ.referent = some target := by rw [hts.tyOf C.wf' href]; exact hrt
  have hcap : contentIn (evalAll σ v s) (t.canon ref) = some h := by rw [hself]; exact hcn
  have hsource : st.readsTarget ver = true → ∃ T tg,
      (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧
      tg ∈ st.targetsOf st.nodes.length ver ∧ tg.selected v (evalAll σ v st) = true ∧
      targetAt σ st v T tg h target = true := by
    intro hread
    obtain ⟨T, tg, h1, h2⟩ := F.source hread
    have h3 : tg ∈ (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) := by
      rw [h1]
      exact List.mem_singleton.2 rfl
    exact ⟨T, tg, h1, (List.mem_filter.1 h3).1, (List.mem_filter.1 h3).2, h2⟩
  have hsingle : t.singleTarget ref = st.singleTarget ver := by
    unfold State.singleTarget
    rw [htargets]
  have hrootVer : ∀ r, t.rootVer r = st.rootVer r := by
    intro r
    unfold State.rootVer
    rw [hst.kept.roots]
  unfold tailStep at hg hown hmg ⊢
  cases hst1 : t.singleTarget ref with
  | some tg =>
    rw [hst1] at hg hown hmg
    dsimp only at hg hown hmg ⊢
    have hs1 : st.singleTarget ver = some tg := hsingle.symm.trans hst1
    have hone := single_eq hs1
    obtain ⟨T, tg', _, hmem, hselv, hta⟩ := hsource (by
      unfold State.readsTarget
      rw [hs1]
      rfl)
    have htg : tg' = tg := by
      have hmem' := hmem
      rw [hone] at hmem'
      exact List.mem_singleton.1 hmem'
    subst htg
    obtain ⟨pl, tv, baseTy, _, hr0, hb0, hSA⟩ := C.source hmem hta
    have hr1 : t.rootVer tg'.root = some tv := (hrootVer _).trans hr0
    rw [hr1] at hg hown hmg ⊢
    dsimp only at hg hown hmg ⊢
    have hkind := kind_of_source hSA
    obtain ⟨h1, h2, h3, h4⟩ := mapSelections_value hl C.wf' (W := readW (legStore a) h)
      (P := fun b W' => b = false ∧ P W') (store := a.entry)
      (entry := (ev tg'.root).map fun e => (e, versionReadName e tg'.path)) (name := versionReadName tv tg'.path)
      (activation := true) hr1 ht
      (fun t' _ => readKey_free t' tv tg'.path) (fun t' _ e _ => readKey_free t' e.1 tg'.path) hg hown
      (point_leg C hroots F O.1 hst href hcn hrs hreq hs1 hr0 (b := false) (lv := tv) (by rw [ite_eq_right Bool.false_ne_true]) hkind)
      (fun e he => by
        obtain ⟨lv, hlv, rfl⟩ := Option.map_eq_some_iff.1 he
        obtain ⟨q1, q2, q3⟩ := hev _ _ hlv
        exact point_leg C hroots F O.1 hst href hcn hrs hreq hs1 hr0 (b := true) (lv := lv)
          (by rw [ite_eq_left rfl]; exact ⟨q1, q2, q3 _ hr0⟩) hkind)
      ((C.selected hmem).trans hselv) hcap (Or.inl href) hkind (fun b es ks he => (F.range b es ks he).2)
    exact ⟨h1, tg'.capture.isRun, hkind, legHolds_requests hmg.requests h2,
      legHolds_requests hmg.requests h3, h4⟩
  | none =>
    rw [hst1] at hg hown hmg
    dsimp only at hg hown hmg ⊢
    have hsame : t.hasAlternatives ref = st.hasAlternatives ver := by
      unfold State.hasAlternatives
      rw [htargets]
    have hread : t.hasAlternatives ref = true → st.readsTarget ver = true := by
      intro hal
      rw [hsame] at hal
      unfold State.readsTarget
      rw [hal, Bool.or_true]
    obtain ⟨h1, range, h2, h3, h4, h5⟩ := mapAlternatives_value hl C.wf' (W := readW (legStore a) h)
      (P := fun b W' => b = false ∧ P W') ht hg hown
      (fun b physical => by
        rcases F.leg b with h0 | ⟨run, lengths⟩ | ⟨W, hW, hin, htyped, hsel⟩
        · exact Or.inl (by rw [requested_eq hreq, h0])
        · exact False.elim (physical ⟨run, _, requested_eq hreq x b, lengths⟩)
        · have hWW : readW (legStore a) h b = W := by
            unfold readW
            rw [hW]
            rfl
          rw [hWW]
          refine Or.inr ⟨hin, fun hnr => ?_, fun hal =>
            ⟨fun u hu hs lv hlv hplain hproj hvr => ?_, fun hb u hu hs lv hlv hplain hproj _ hk => ?_⟩⟩
          · rcases F.shape with ⟨q, ks, hq⟩ | ⟨b', es, ks, hq⟩
            · exact inTypeRange_of_typedHeld (htyped q ks hq)
            · exact absurd hq (hnr b' es ks)
          · obtain ⟨tg, hf, hta⟩ := hsel (hread hal)
            rw [htargets] at hu
            have hu' : u ∈ (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) :=
              List.mem_filter.2 ⟨hu, (C.selected hu).symm.trans hs⟩
            rw [hf] at hu'
            cases List.mem_singleton.1 hu'
            obtain ⟨pl, tv, baseTy, hp, hr0, hb0, hSA⟩ := C.source hu hta
            have hversion := point_version C hroots hp hr0 hb0 (b := b) (lv := lv) (by
              cases b with
              | true =>
                obtain ⟨q1, q2, q3⟩ := hev _ _ hlv
                exact ⟨q1, q2, q3 _ hr0⟩
              | false => exact Option.some.inj ((show t.rootVer u.root = some lv from hlv).symm.trans
                  ((hrootVer _).trans hr0)))
            exact C.target_read hst hts hu hversion.1 hversion.2 hSA hW hplain hproj hvr
          · subst hb
            obtain ⟨tg, hf, hta⟩ := hsel (hread hal)
            rw [htargets] at hu
            have hu' : u ∈ (st.targetsOf st.nodes.length ver).filter (RefTarget.selected v (evalAll σ v st)) :=
              List.mem_filter.2 ⟨hu, (C.selected hu).symm.trans hs⟩
            rw [hf] at hu'
            cases List.mem_singleton.1 hu'
            obtain ⟨pl, tv, baseTy, hp, hr0, hb0, hSA⟩ := C.source hu hta
            have hlv' : tv = lv := Option.some.inj (((hrootVer _).trans hr0).symm.trans
              (show t.rootVer u.root = some lv from hlv))
            subst hlv'
            obtain ⟨W', q1, q2⟩ := O.2 t m tv u pl baseTy hst hts hreq hparts W hW hu hp hr0 hb0 hSA hplain hk
            exact ⟨W', ⟨rfl, q1⟩, q2⟩)
      (fun hal => by
        obtain ⟨T, tg, hf, hmem, _, _⟩ := hsource (hread hal)
        rw [htargets, activeChoice_congr (v' := v) (memo' := evalAll σ v st) _ fun x hx => C.selected hx]
        unfold activeChoice
        rw [hf]
        rfl)
      hcap (Or.inl href)
      (fun hal => by
        obtain ⟨T, tg, _, hmem, _, hta⟩ := hsource (hread hal)
        obtain ⟨_, _, _, _, _, _, hSA⟩ := C.source hmem hta
        rw [hsame] at hal
        rw [htargets, List.all_eq_true]
        refine Iff.trans ⟨fun hall => hall tg hmem, fun hc x hx => ?_⟩ (kind_of_source hSA)
        rw [alternatives_same hal x hx tg hmem]
        exact hc)
      F.range hnone
    exact ⟨h1, range, h2, legHolds_requests hmg.requests h3, legHolds_requests hmg.requests h4, h5⟩

end Step

/-! ## One name -/

/-- The read of a name's version, and the map with it. -/
def headState (t : State σ) (r ver : String) : State σ := t.readInto (t.readKey ver []) r []

def headName (t : State σ) (r ver : String) : String := (headState t r ver).canon (t.readKey ver [])

def headMap (m : ReadMap) (x ref : String) : ReadMap :=
  { m with name := fun y => if y == x then some ref else m.name y }

theorem nameStep_resolved {ev : String → Option String} {t : State σ} {m : ReadMap} {x r ver : String}
    (hx : t.names.lookup x = some r) (hr : t.rootVer r = some ver) (hv : t.isVer ver = true) :
    Extend.nameStep ev (t, m) x =
      tailStep ev (headState t r ver) (headMap m x (headName t r ver)) x (headName t r ver) := by
  unfold Extend.nameStep
  dsimp only
  rw [hx]
  dsimp only
  rw [hr]
  dsimp only
  rw [hv]
  rfl

theorem nameStep_unresolved {ev : String → Option String} {t : State σ} {m : ReadMap} {x : String}
    (h : ∀ r ver, t.names.lookup x = some r → t.rootVer r ≠ some ver) : Extend.nameStep ev (t, m) x = (t, m) := by
  unfold Extend.nameStep
  dsimp only
  cases hx : t.names.lookup x with
  | none => rfl
  | some r =>
    dsimp only
    cases hr : t.rootVer r with
    | none => rfl
    | some ver => exact absurd hr (h r ver hx)

theorem head_grow {t : State σ} {x r ver : String} (hx : t.names.lookup x = some r) (hr : t.rootVer r = some ver) :
    Grow t (headState t r ver) := by
  unfold headState State.readInto
  rw [hr]
  dsimp only
  have hp : t.projectionOf r = none := by
    unfold State.projectionOf
    rw [formal?_of_name hx]
    rfl
  rw [hp]
  exact grow_readVer (readKey_free t ver []) ver []

/-- What a name's step keeps of the state and of the map's other names. -/
structure StepGrow (t : State σ) (m : ReadMap) (r : State σ × ReadMap) (x : String) : Prop where
  grow : Grow t r.1
  requests : r.2.requests = m.requests
  shadowed : r.2.shadowed = m.shadowed
  inputs : ∃ new, r.2.inputs = new ++ m.inputs
  name : ∀ y, y ≠ x → r.2.name y = m.name y
  deref : ∀ y, y ≠ x → r.2.deref y = m.deref y
  entryDeref : ∀ y, y ≠ x → r.2.entryDeref y = m.entryDeref y
  length : ∀ y, y ≠ x → r.2.length y = m.length y
  own : ∀ t0, Grow t0 t → InputsOf t0 t m.inputs → InputsOf t0 r.1 r.2.inputs
  parts : r.2.parts = m.parts

theorem name_grow (ev : String → Option String) {t : State σ} (hw : t.WellFormed = true) (m : ReadMap) (x : String) :
    StepGrow t m (Extend.nameStep ev (t, m) x) x := by
  by_cases h : ∃ r ver, t.names.lookup x = some r ∧ t.rootVer r = some ver
  · obtain ⟨r, ver, hx, hr⟩ := h
    rw [nameStep_resolved hx hr (wf_rootVer hw _ (mem_of_lookup _ hr))]
    have g0 := head_grow hx hr
    obtain ⟨g1, g2, g3⟩ := tail_grow ev (headState t r ver) (headMap m x (headName t r ver)) x (headName t r ver)
    refine ⟨g0.trans g1, g2.requests, g2.shadowed, g2.inputs, fun y hy => ?_, g2.deref, g2.entryDeref, g2.length,
      fun t0 h0 hi => g3 t0 (h0.trans g0) (hi.grow g0), g2.parts⟩
    rw [g2.name]
    show (if (y == x) = true then _ else _) = _
    rw [beq_eq_false_iff_ne.2 hy]
    exact ite_eq_right Bool.false_ne_true
  · rw [nameStep_unresolved fun r ver hx hr => h ⟨r, ver, hx, hr⟩]
    exact ⟨Grow.refl t, rfl, rfl, ⟨[], rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ h => h, rfl⟩

/-- Reading other names or allocating private observations preserves
the target list of a value node already present. -/
theorem named_targets {t s : State σ} (well : t.WellFormed = true)
    (later : s.WellFormed = true) (grow : Grow t s) {x : String} (has : t.has x = true) :
    s.targetsOf s.nodes.length x = t.targetsOf t.nodes.length x := by
  refine targets_grow well (fun _ h => grow.node? later h)
    (fun _ h => canon_of_has later (grow.has h)) ?_ ?_ (grow.canon (.inl has))
  · obtain ⟨new, eq⟩ := grow.nodes
    rw [eq, List.length_append]
    exact Nat.le_add_left _ _
  · rw [canon_of_has well has]
    exact has

/-- A name with no recorded single target or guarded alternatives
cannot have acquired an observation on either leg. -/
theorem tail_no_target {t : State σ} {ref : String} (ev : String → Option String)
    (m : ReadMap) (x : String) (absent : t.readsTarget ref = false) :
    tailStep ev t m x ref = (t, m) := by
  unfold State.readsTarget at absent
  cases one : t.singleTarget ref with
  | some tg => rw [one] at absent; cases absent
  | none =>
    rw [one] at absent
    have no : t.hasAlternatives ref = false := by simpa using absent
    simp only [tailStep, one, State.mapAlternatives, no, Bool.not_false, ↓reduceIte]

/-- What the map gives a name that has a version: a value of the version's
type and content, and what its referent's requested reads need. -/
def NameMapped (st s : State σ) (v : SValuation) (a : ArrivalAt σ)
    (rs : List (RootEntry σ.toRelSetting)) (R : List ReadUse)
    (P : String → Held → σ.Ty → Owned → Prop) (m : ReadMap) (x ver : String) (h : Held) (ty : σ.Ty) : Prop :=
  (∃ n ∈ s.nodes, m.name x = some n.name ∧ n.ty = ty ∧ (∃ sv, n.kind = .val sv) ∧
    contentIn (evalAll σ v s) n.name = some h ∧
    s.targetsOf s.nodes.length n.name = st.targetsOf st.nodes.length ver ∧
    (st.readsTarget ver = false → m.deref x = none ∧ m.entryDeref x = none)) ∧
  ((∀ b, reqs R x b = []) ∨ ∃ target, σ.referent ty = some target ∧
    SelFacts st v (overRoots a rs) (legStore a) R x ver h target ∧
    Mapped s v (legStore a) m x h target (fun b W' => b = false ∧ P x h target W'))

/-- What a name needs before its step. -/
def NameNeeds (st s : State σ) (v : SValuation) (a : ArrivalAt σ)
    (rs : List (RootEntry σ.toRelSetting)) (R : List ReadUse) (parts : Bool)
    (P : String → Held → σ.Ty → Owned → Prop) (x r ver : String) (h : Held) (ty : σ.Ty) : Prop :=
  NameFacts st v (overRoots a rs) x r ver h ty ∧
  ((∀ b, reqs R x b = []) ∨ ∃ target, σ.referent ty = some target ∧
    SelFacts st v (overRoots a rs) (legStore a) R x ver h target ∧
    OwnOk st s v a.store R x ver h target (P x h target) ∧ PartOk st s v a.store R parts x ver h target (P x h target))

section Names

variable {st s : State σ} {v : SValuation} {a : ArrivalAt σ} {rs : List (RootEntry σ.toRelSetting)}
  {R : List ReadUse} {parts : Bool}
  {P : String → Held → σ.Ty → Owned → Prop}

theorem name_value (hl : StateLaws σ) (C : AroundPoint st s v a)
    (hroots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    {ev : String → Option String} (hev : EntryVers st ev) {t : State σ} {m : ReadMap}
    (hst : Grow st t) (hinv : Extend.MapInv st (t, m)) (hreq : m.requests = some R) (hparts : m.parts = parts) {x r ver : String}
    {h : Held} {ty : σ.Ty} (H : NameNeeds st s v a rs R parts P x r ver h ty)
    (hnone : m.deref x = none ∧ m.entryDeref x = none ∧ m.length x = none)
    (hg : Grow (Extend.nameStep ev (t, m) x).1 s)
    (hown : ∀ i ∈ (Extend.nameStep ev (t, m) x).2.inputs, v.own i.name = i.content σ (overRoots a rs)) :
    (∀ fact ∈ (Extend.nameStep ev (t, m) x).1.facts, fact ∈ t.facts ∨ TypeFactHolds s v fact) ∧
      NameMapped st s v a rs R P (Extend.nameStep ev (t, m) x).2 x ver h ty := by
  obtain ⟨N, hreqs⟩ := H
  have hx : t.names.lookup x = some r := by rw [hst.kept.names]; exact N.root
  have hr : t.rootVer r = some ver := by
    unfold State.rootVer
    rw [hst.kept.roots]
    exact N.version
  have hhas := has_of_isVer N.isVer
  have hts : Grow t s := (name_grow ev hinv.wf.wellFormed m x).grow.trans hg
  have hver : t.isVer ver = true := wf_rootVer hinv.wf.wellFormed _ (mem_of_lookup _ hr)
  rw [nameStep_resolved hx hr hver] at hg hown ⊢
  have g0 := head_grow hx hr
  have g1 := (tail_grow ev (headState t r ver) (headMap m x (headName t r ver)) x (headName t r ver)).1
  have gm := (tail_grow ev (headState t r ver) (headMap m x (headName t r ver)) x (headName t r ver)).2.1
  have h1s : Grow (headState t r ver) s := g1.trans hg
  have hproj : t.projectionOf r = none := by
    unfold State.projectionOf
    rw [formal?_of_name hx]
    rfl
  -- The name's value.
  obtain ⟨n, hn, hnn, hnt, hk, hread, hcn, hfacts⟩ := whole_read hl C.wf' hr hproj hver h1s
    ((C.tyOf C.grow (Grow.refl s) hhas).trans N.type) ((C.content _ hhas).trans N.content)
    (inTypeRange_of_typedHeld N.typed)
  have hw1 : (headState t r ver).WellFormed = true :=
    (Extend.readInto_wf hl hinv.wf (name := t.readKey ver []) (root := r) (path := [])
      (fun ver' hv' => by
        rw [hr] at hv'
        rw [← Option.some.inj hv']
        exact Extend.readKey_name hl hinv.wf ver []) (Or.inl hproj) (fun i hi => by cases hi)).wf.wellFormed
  have htargets : (headState t r ver).targetsOf (headState t r ver).nodes.length n.name =
      st.targetsOf st.nodes.length ver := by
    rw [targets_read hw1 hn hread]
    have hst1 := hst.trans g0
    refine targets_grow C.wf (fun y hy => C.node hst1 h1s hy) (fun y hy => ?_) ?_ ?_ (C.canon hst1 (Or.inl hhas))
    · obtain ⟨n', hn', rfl⟩ := node_of_has hy
      rw [C.canon hst1 (Or.inl hy)]
      exact wf_canon C.wf n' hn'
    · obtain ⟨new, he⟩ := hst1.nodes
      rw [he, List.length_append]
      exact Nat.le_add_left _ _
    · obtain ⟨n', hn', he'⟩ := node_of_has hhas
      rw [← he', wf_canon C.wf n' hn']
      exact has_of_mem hn'
  have hname : headName t r ver = n.name := hnn.symm
  rw [hname] at hg hown gm ⊢
  have hvalue : ∃ n' ∈ s.nodes, (tailStep ev (headState t r ver) (headMap m x n.name) x n.name).2.name x = some n'.name ∧
      n'.ty = ty ∧ (∃ sv, n'.kind = .val sv) ∧ contentIn (evalAll σ v s) n'.name = some h ∧
      s.targetsOf s.nodes.length n'.name = st.targetsOf st.nodes.length ver ∧
      (st.readsTarget ver = false →
        (tailStep ev (headState t r ver) (headMap m x n.name) x n.name).2.deref x = none ∧
        (tailStep ev (headState t r ver) (headMap m x n.name) x n.name).2.entryDeref x = none) := by
    refine ⟨n, h1s.mem n hn, ?_, hnt, hk, hcn,
      (named_targets hw1 C.wf' h1s (has_of_mem hn)).trans htargets, ?_⟩
    · rw [gm.name]
      show (if (x == x) = true then some n.name else m.name x) = some n.name
      rw [beq_self_eq_true, ite_eq_left rfl]
    · intro absent
      have no : (headState t r ver).readsTarget n.name = false := by
        unfold State.readsTarget State.singleTarget State.hasAlternatives at absent ⊢
        rw [htargets]
        exact absent
      rw [tail_no_target ev _ _ no]
      exact ⟨hnone.1, hnone.2.1⟩
  rcases hreqs with hidle | ⟨target, htarget, F, O⟩
  · refine ⟨fun fact hf => ?_, hvalue, Or.inl hidle⟩
    rw [tail_idle (m := headMap m x n.name) hreq hidle] at hf
    exact hfacts fact hf
  · obtain ⟨q1, q2⟩ := tail_value hl C hroots hev F O (hst.trans g0) (has_of_mem hn) htargets
      (by rw [tyOf_of_mem (wf_parts hw1).1 hn, hnt]; exact htarget) hcn (m := headMap m x n.name) hreq hparts hnone hg hown
    refine ⟨fun fact hf => ?_, hvalue, Or.inr ⟨target, htarget, F, q2⟩⟩
    rcases q1 fact hf with h' | h'
    · exact hfacts fact h'
    · exact Or.inr h'

/-! ## All the names -/

/-- What the steps of a list of names keep. -/
structure NamesGrow (t : State σ) (m : ReadMap) (r : State σ × ReadMap) (l : List String) : Prop where
  grow : Grow t r.1
  requests : r.2.requests = m.requests
  shadowed : r.2.shadowed = m.shadowed
  inputs : ∃ new, r.2.inputs = new ++ m.inputs
  other : ∀ y, y ∉ l → r.2.name y = m.name y ∧ r.2.deref y = m.deref y ∧ r.2.entryDeref y = m.entryDeref y ∧
    r.2.length y = m.length y
  own : ∀ t0, Grow t0 t → InputsOf t0 t m.inputs → InputsOf t0 r.1 r.2.inputs
  parts : r.2.parts = m.parts

theorem names_grow (hl : StateLaws σ) {st0 : State σ} (ev : String → Option String) :
    ∀ (l : List String) (t : State σ) (m : ReadMap), Extend.MapInv st0 (t, m) ∧ Extend.NamesInv (t, m) →
      NamesGrow t m (l.foldl (Extend.nameStep ev) (t, m)) l
  | [], t, m, _ => ⟨Grow.refl t, rfl, rfl, ⟨[], rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, rfl⟩
  | x :: l, t, m, hinv => by
    have g := name_grow ev hinv.1.wf.wellFormed m x
    have hi := Extend.nameStep_inv hl ev hinv x
    rw [List.foldl_cons]
    generalize Extend.nameStep ev (t, m) x = r at g hi ⊢
    obtain ⟨t', m'⟩ := r
    have k := names_grow hl ev l t' m' hi
    obtain ⟨n1, e1⟩ := g.inputs
    obtain ⟨n2, e2⟩ := k.inputs
    refine ⟨g.grow.trans k.grow, k.requests.trans g.requests, k.shadowed.trans g.shadowed,
      ⟨n2 ++ n1, by rw [e2, List.append_assoc]; exact congrArg (n2 ++ ·) e1⟩, fun y hy => ?_,
      fun t0 h0 h => k.own t0 (h0.trans g.grow) (g.own t0 h0 h), k.parts.trans g.parts⟩
    rw [List.mem_cons, not_or] at hy
    obtain ⟨j1, j2, j3, j4⟩ := k.other y hy.2
    exact ⟨j1.trans (g.name y hy.1), j2.trans (g.deref y hy.1), j3.trans (g.entryDeref y hy.1),
      j4.trans (g.length y hy.1)⟩

theorem NameMapped.later {m m' : ReadMap} {x ver : String} {h : Held} {ty : σ.Ty}
    (H : NameMapped st s v a rs R P m x ver h ty) (h0 : m'.name x = m.name x) (h1 : m'.requests = m.requests)
    (h2 : m'.deref x = m.deref x) (h3 : m'.entryDeref x = m.entryDeref x) (h4 : m'.length x = m.length x) :
    NameMapped st s v a rs R P m' x ver h ty := by
  obtain ⟨⟨n, q1, q2, tyEq, kind, value, targets, absent⟩, q4⟩ := H
  refine ⟨⟨n, q1, h0.trans q2, tyEq, kind, value, targets, fun no =>
    ⟨h2.trans (absent no).1, h3.trans (absent no).2⟩⟩, ?_⟩
  rcases q4 with q4 | ⟨target, q5, q6, q7⟩
  · exact Or.inl q4
  · exact Or.inr ⟨target, q5, q6, q7.later h1 h2 h3 h4⟩

/-- **The names a point reads.** -/
theorem names_value (hl : StateLaws σ) (C : AroundPoint st s v a)
    (hroots : ∀ r ver, st.rootVer r = some ver → ∀ p, v.place r = some p →
      RootAgreement s (evalAll σ v s) a.entry a.store r ver p)
    {ev : String → Option String} (hev : EntryVers st ev) :
    ∀ (l : List String) (t : State σ) (m : ReadMap), l.Nodup →
      (∀ x ∈ l, ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver →
        ∃ h ty, NameNeeds st s v a rs R parts P x r ver h ty) →
      Grow st t → Extend.MapInv st (t, m) ∧ Extend.NamesInv (t, m) → m.requests = some R → m.parts = parts →
      (∀ x ∈ l, m.deref x = none ∧ m.entryDeref x = none ∧ m.length x = none) →
      Grow (l.foldl (Extend.nameStep ev) (t, m)).1 s →
      (∀ i ∈ (l.foldl (Extend.nameStep ev) (t, m)).2.inputs, v.own i.name = i.content σ (overRoots a rs)) →
      (∀ fact ∈ (l.foldl (Extend.nameStep ev) (t, m)).1.facts, fact ∈ t.facts ∨ TypeFactHolds s v fact) ∧
        (∀ x ∈ l, (∀ r ver, st.names.lookup x = some r → st.rootVer r ≠ some ver) →
          (l.foldl (Extend.nameStep ev) (t, m)).2.name x = m.name x) ∧
        ∀ x ∈ l, ∀ r ver, st.names.lookup x = some r → st.rootVer r = some ver →
          ∃ h ty, NameFacts st v (overRoots a rs) x r ver h ty ∧
            NameMapped st s v a rs R P (l.foldl (Extend.nameStep ev) (t, m)).2 x ver h ty
  | [], _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨fun _ h => Or.inl h, fun _ h _ => (nomatch h), fun _ h => nomatch h⟩
  | x :: l, t, m, hd, hneeds, hst, hinv, hreq, hparts, hnone, hg, hown => by
    rw [List.nodup_cons] at hd
    have g := name_grow ev hinv.1.wf.wellFormed m x
    have hi := Extend.nameStep_inv hl ev hinv x
    have hval := fun (r ver : String) (h : Held) (ty : σ.Ty) (H : NameNeeds st s v a rs R parts P x r ver h ty) =>
      name_value hl C hroots hev hst hinv.1 hreq hparts H (hnone x List.mem_cons_self)
    have hidle : (∀ r ver, st.names.lookup x = some r → st.rootVer r ≠ some ver) →
        Extend.nameStep ev (t, m) x = (t, m) := fun h => nameStep_unresolved fun r ver hx hr => by
      rw [hst.kept.names] at hx
      unfold State.rootVer at hr
      rw [hst.kept.roots] at hr
      exact h r ver hx hr
    rw [List.foldl_cons] at hg hown ⊢
    generalize Extend.nameStep ev (t, m) x = r0 at g hi hval hidle hg hown ⊢
    obtain ⟨t', m'⟩ := r0
    have k := names_grow hl ev l t' m' hi
    have hg' : Grow t' s := k.grow.trans hg
    have hown' : ∀ i ∈ m'.inputs, v.own i.name = i.content σ (overRoots a rs) := fun i hi => hown i (by
      obtain ⟨n2, e2⟩ := k.inputs
      rw [e2]
      exact List.mem_append_right _ hi)
    obtain ⟨j1, j2, j3⟩ := names_value hl C hroots hev l t' m' hd.2
      (fun y hy => hneeds y (List.mem_cons_of_mem _ hy)) (hst.trans g.grow) hi (g.requests.trans hreq) (g.parts.trans hparts)
      (fun y hy => by
        have hne : y ≠ x := fun he => hd.1 (he ▸ hy)
        obtain ⟨q1, q2, q3⟩ := hnone y (List.mem_cons_of_mem _ hy)
        exact ⟨(g.deref y hne).trans q1, (g.entryDeref y hne).trans q2, (g.length y hne).trans q3⟩)
      hg hown
    have hother := k.other x hd.1
    refine ⟨fun fact hf => ?_, fun y hy hun => ?_, fun y hy r ver hr hv => ?_⟩
    · rcases j1 fact hf with h | h
      · by_cases hres : ∃ r ver, st.names.lookup x = some r ∧ st.rootVer r = some ver
        · obtain ⟨r, ver, hr, hv⟩ := hres
          obtain ⟨h0, ty, H⟩ := hneeds x List.mem_cons_self r ver hr hv
          exact (hval r ver h0 ty H hg' hown').1 fact h
        · have he := hidle fun r ver hr hv => hres ⟨r, ver, hr, hv⟩
          have he' : t' = t := congrArg Prod.fst he
          rw [he'] at h
          exact Or.inl h
      · exact Or.inr h
    · rcases List.mem_cons.1 hy with rfl | hy'
      · rw [hother.1]
        have he' : m' = m := congrArg Prod.snd (hidle hun)
        rw [he']
      · have hne : y ≠ x := fun he => hd.1 (he ▸ hy')
        exact (j2 y hy' hun).trans (g.name y hne)
    · rcases List.mem_cons.1 hy with rfl | hy'
      · obtain ⟨h0, ty, H⟩ := hneeds y List.mem_cons_self r ver hr hv
        exact ⟨h0, ty, H.1, (hval r ver h0 ty H hg' hown').2.later hother.1 k.requests hother.2.1 hother.2.2.1
          hother.2.2.2⟩
      · exact j3 y hy' r ver hr hv

end Names

theorem eraseDups_nodup : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => List.nodup_nil
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, x :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, eraseDups_nodup n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))⟩
    have h1 := (List.mem_filter.1 (List.mem_eraseDups.1 hm)).2
    simp at h1

/-! ## The value a use is mapped to -/

/-- A use the map gives a value has one with a content. -/
theorem mapped_holds {s : State σ} {v : SValuation} {S : Bool → Store} {m : ReadMap} {R : List ReadUse}
    (hreq : m.requests = some R) {u : ReadUse} (hu : u ∈ R) {b : Bool} (hs : u.selection = some b) {y : String}
    (hy : u.mapped m = some y) {h : Held} {target : σ.Ty} {P : Bool → Owned → Prop}
    (M : Mapped s v S m u.root h target P) : ∃ W ty, Holds1 s v y W ty := by
  obtain ⟨y0, h0, hcase⟩ := mapped_selection hs hy
  obtain ⟨range, hrange, hcur, hent, hlen⟩ := M
  have hleg : (range = true ∧ LengthOnly m u.root b) ∨ ∃ W' ty, Holds1 s v y0 W' ty := by
    cases b with
    | false =>
      rcases hcur y0 h0 with h1 | ⟨W', _, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨W', _, h1⟩
    | true =>
      rcases hent y0 h0 with h1 | ⟨W', _, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨W', _, h1⟩
  have hsome : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
    cases b with
    | false => exact Or.inl (by rw [show m.deref u.root = some y0 from h0]; rfl)
    | true => exact Or.inr (by rw [show m.entryDeref u.root = some y0 from h0]; rfl)
  rcases hcase with ⟨hnone, rfl⟩ | ⟨z, hz, ⟨rfl, _⟩ | ⟨rfl, _, hno⟩⟩
  · rcases hleg with ⟨hr, _⟩ | h1
    · obtain ⟨b', es, ks, rfl⟩ := hrange.1 hr
      obtain ⟨z, hz, _⟩ := hlen hsome
      rw [hnone] at hz
      cases hz
    · exact h1
  · cases h with
    | range b' es ks =>
      obtain ⟨z', hz', h1⟩ := hlen hsome
      rw [hz] at hz'
      cases hz'
      exact ⟨_, _, h1⟩
    | ref _ =>
      have hl : m.length u.root = none := hlen
      rw [hz] at hl
      cases hl
    | owned _ =>
      have hl : m.length u.root = none := hlen
      rw [hz] at hl
      cases hl
  · rcases hleg with ⟨_, us, hus, hall⟩ | h1
    · rw [requested_eq hreq] at hus
      cases hus
      obtain ⟨b', hb'⟩ := hall u (mem_reqs.2 ⟨hu, rfl, hs⟩)
      exact absurd hb' (hno b')
    · exact h1

end PointReads
end StateProof
end Kernel
