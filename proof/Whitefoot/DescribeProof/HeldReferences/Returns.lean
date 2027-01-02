module

public import Whitefoot.DescribeProof.HeldReferences.NumberTracking
public import Whitefoot.DescribeProof.WaysKept.HostEvents
public import Whitefoot.DescribeProof.WaysKept.Written
public import Whitefoot.DescribeProof.HeldReferences.ReturnTags
public import Whitefoot.DescribeProof.HeldReferences.CallVersions
public import Whitefoot.DescribeProof.HeldReferences.Standing

/-!
# References that survive a call

Only bindings cross the call. Both lists of acts are transfers of the
program, but the second starts with the result name alone. The store
and the valuation for that transfer come from the actual return.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting} {P : Prop}

/-- The selected target of the old version resolves in the returned
store. Its original witness is available for comparing the paths. -/
def Survives (P : Prop) (S : State σ) (v : SValuation) (a b : ArrivalAt σ)
    (A : Place → σ.Ty → Prop) : Prop :=
  ∀ r ver p h t ty, (r, ver) ∈ S.roots → a.place r = some p →
    σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
    contentIn (evalAll σ v S) ver = some h → S.tyOf ver = some t → σ.referent t = some ty →
    S.placesKnown ver = true →
    (∃ tg, (S.targetsOf S.nodes.length ver).filter (RefTarget.selected v (evalAll σ v S)) = [tg] ∧
      Settled σ S v a.store A tg h ty ∧ targetAt σ S v b.store tg h ty = true) ∧
    (P → ReferentThere σ b.store ty h) ∧
    ∀ x ∈ heldPlaces h, ∀ d : Place, d.covers x = true → d ≠ x → tagAt b.store d = tagAt a.store d

def NumberSurvives (P : Prop) (S : State σ) (v : SValuation) (a b : ArrivalAt σ) : Prop :=
  ∀ r ver p h t ty, (r, ver) ∈ S.roots → a.place r = some p →
    σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
    contentIn (evalAll σ v S) ver = some h → S.tyOf ver = some t → σ.referent t = some ty →
    S.placesKnown ver = true →
    (∀ tg, (S.targetsOf S.nodes.length ver).filter (RefTarget.selected v (evalAll σ v S)) = [tg] →
      targetAt σ S v a.store tg h ty = true → targetAt σ S v b.store tg h ty = true) ∧
    (P → ReferentThere σ b.store ty h) ∧
    ∀ x ∈ heldPlaces h, ∀ d : Place, d.covers x = true → d ≠ x → tagAt b.store d = tagAt a.store d

/-- A binding of the caller that still holds a valid reference was
valid at the end of argument evaluation. -/
def ValidBefore (S : State σ) (a b : ArrivalAt σ) : Prop :=
  ∀ r ver p (g : Held), (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
    a.store.get? p = some g → g.targets.isSome = true →
    σ.refValid b.history p.root = true → σ.refValid a.history p.root = true

theorem ValidBefore.known {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    {tr : String → Prop} (prior : ValidBefore S a b) (cover : CoversUnder σ S a v) (al : AliveWith σ S v a A tr)
    {r ver : String} {p : Place} {g : Held} {t ty : σ.Ty}
    (mem : (r, ver) ∈ S.roots) (own : referentBinding r = none) (at_ : a.place r = some p)
    (content : contentIn (evalAll σ v S) ver = some g) (typed : S.tyOf ver = some t)
    (ref : σ.referent t = some ty) (known : S.placesKnown ver = true)
    (valid : σ.refValid b.history p.root = true) : σ.refValid a.history p.root = true := by
  have refers : (σ.referent t).isSome = true := by rw [ref]; rfl
  cases formal : S.formal? r with
  | some f =>
    rw [al.clean r ver t mem (.inl (by rw [formal]; rfl)) typed refers] at known
    cases known
  | none =>
    refine prior r ver p g mem own at_ ((ordinary_held cover mem formal at_).1.trans content) ?_ valid
    cases g with
    | owned w => exact False.elim (al.refers r ver t mem typed refers known w content)
    | ref | range => rfl

/-- The argument valuation still describes the types of surviving
bindings in the returned store, before changing version names. -/
theorem Survives.typed {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (kept : Survives P S v a b A) (cover : CoversUnder σ S a v) (al : Alive σ S v a A) (place : b.place = a.place)
    (prior : ValidBefore S a b) (hp : P) : TypedAt S v b := by
  intro r ver p g t ty mem at_ valid content typed ref known
  rw [place] at at_
  cases own : referentBinding r with
  | some x =>
    rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have before := prior.known cover al mem own at_ content typed ref known valid
    exact (kept r ver p g t ty mem at_ before valid content typed ref known).2.1 hp

/-- A call's new versions cannot provide a known target. Every binding
that needs a referent type therefore has its old name and content. -/
theorem typed_call (laws : StateLaws σ) {S : State σ} {info : CallInfo σ} {v w : SValuation}
    {b : ArrivalAt σ} (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (inputs : KeepsInputs S v w) (was : TypedAt S v b) :
    TypedAt (callContinuation σ S info) w b := by
  have more := callContinuation_wf laws (wellFormed_iff.1 wf) formed
  intro r x p h t ty mem at_ valid content typed ref known
  rcases call_root_version laws wf formed mem with old | ⟨_, unknown, _⟩
  · have name : TypedName S v b.store x := fun g tr el => was r x p g tr el old at_ valid
    exact typed_name_move wf more.2.wellFormed more.1.nodes inputs (has_of_isVer (Growing.wf_rootVer wf _ old))
      name h t ty content typed ref known
  rw [unknown] at known
  cases known

/-- An empty range has no element from which to recover its base.
Only the base of such a range needs a separate argument. -/
def EmptyTags (S : State σ) (v : SValuation) (a b : ArrivalAt σ) : Prop :=
  ∀ r ver p base ks t ty, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
    σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
    contentIn (evalAll σ v S) ver = some (.range base [] ks) → S.tyOf ver = some t →
    σ.referent t = some ty → S.placesKnown ver = true → TagsAbove a.store b.store base.toPlace

theorem anchor_tags {S : State σ} {v : SValuation} {s t : Store} {h : Held} {tg : RefTarget} {ty : σ.Ty}
    (target : targetAt σ S v s tg h ty = true) (held : ∀ x ∈ heldPlaces h, TagsAbove s t x)
    (empty : ∀ base ks, h = .range base [] ks → TagsAbove s t base.toPlace) :
    ∀ x ∈ anchors h, TagsAbove s t x := by
  cases h with
  | owned _ => intro x mem; cases mem
  | ref _ _ => exact held
  | range base es ks =>
    intro x mem
    rw [List.mem_singleton.1 mem]
    cases es with
    | nil => exact empty base ks rfl
    | cons e rest =>
      obtain ⟨_, _, _, _, run⟩ := targetAt_run target
      exact (held e List.mem_cons_self).upper (run.each e List.mem_cons_self).1

theorem restoreWith {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (wf : S.WellFormed = true) (unmarked : b.saved = none) (cover : CoversUnder σ S a v) {tr out : String → Prop} (al : AliveWith σ S v a A tr)
    (entry : b.entry = a.entry) (place : b.place = a.place) (prior : ValidBefore S a b)
    (held : ∀ r ver p, (r, ver) ∈ S.roots → a.place r = some p → σ.refValid b.history p.root = true → out ver)
    (tags : ∀ r ver p g, (r, ver) ∈ S.roots → S.formal? r = none → referentBinding r = none →
      a.place r = some p → σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
      contentIn (evalAll σ v S) ver = some g → ∀ x ∈ heldPlaces g, TagsAbove a.store b.store x) :
    AliveWith σ S v b (UnchangedAbove a.store b.store A) out := by
  refine ⟨aligned_return al.aligned, ?_, ?_, ?_, ?_, al.refers, al.clean, al.plain, al.own, ?_, al.filled,
    fun _ _ eq => by rw [unmarked] at eq; cases eq⟩
  · intro x tx hx
    obtain ⟨y, mem, above⟩ := al.inside x tx hx.1
    exact ⟨y, (cover_places place).2 mem, above⟩
  · intro r ver p ty mem own at_ typed
    rw [place] at at_
    obtain ⟨whole, spot⟩ := al.root r ver p ty mem own at_ typed
    exact ⟨whole, spot, fun _ over ne => False.elim (ne (root_covered whole over))⟩
  · intro r ver d p g t mem hd entered at_ valid capture typed x hx
    rw [place] at at_
    unfold ArrivalAt.capture at capture
    rw [place, entry] at capture
    have root := mem_of_lookup _ entered
    obtain ⟨own, ordinary⟩ := al.own r d hd
    have content : contentIn (evalAll σ v S) (entryVerName d.parameter) = some g := by
      rw [← (ordinary_held cover root own at_).2 (has_of_isVer (wf_rootVer wf _ root))]
      rw [at_] at capture
      exact capture
    have targets : g.targets.isSome = true := by
      cases g with
      | owned w => cases hx
      | ref | range => rfl
    have before := prior _ _ p g root ordinary at_ ((ordinary_held cover root own at_).1.trans content) targets valid
    obtain ⟨spot, word⟩ := al.passed r ver d p g t mem hd entered at_ before capture typed x hx
    have same := tags _ _ p g root own ordinary at_ before valid content _ (places_held hx)
    obtain ⟨now, back⟩ := placed_return same spot
    exact ⟨now, fun h => word (back h)⟩
  · intro r ver p mem at_ valid
    exact held r ver p mem (place ▸ at_) valid
  · rw [place]
    exact al.apart

theorem restore_places {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (wf : S.WellFormed = true) (unmarked : b.saved = none) (cover : CoversUnder σ S a v) (al : Alive σ S v a A)
    (entry : b.entry = a.entry) (place : b.place = a.place) (prior : ValidBefore S a b)
    (kept : Survives P S v a b A) (empty : EmptyTags S v a b)
    (tags : ∀ r ver p g, (r, ver) ∈ S.roots → S.formal? r = none → referentBinding r = none →
      a.place r = some p → σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
      contentIn (evalAll σ v S) ver = some g → ∀ x ∈ heldPlaces g, TagsAbove a.store b.store x) :
    Alive σ S v b (UnchangedAbove a.store b.store A) := by
  refine restoreWith wf unmarked cover al entry place prior ?_ tags
  · intro r ver p mem at_ valid g t ty content typed ref known
    cases own : referentBinding r with
    | some d =>
      rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
      cases known
    | none =>
      have before := prior.known cover al mem own at_ content typed ref known valid
      obtain ⟨⟨tg, one, was, now⟩, _, same⟩ := kept r ver p g t ty mem at_ before valid content typed ref known
      refine ⟨tg, one, settled_return was now same (anchor_tags was.at_ same ?_)⟩
      rintro base ks rfl
      exact empty r ver p base ks t ty mem own at_ before valid content typed ref known

theorem restore_numbers {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (wf : S.WellFormed = true) (unmarked : b.saved = none) (cover : CoversUnder σ S a v) (al : AliveNumbers S v a A)
    (entry : b.entry = a.entry) (place : b.place = a.place) (prior : ValidBefore S a b)
    (kept : NumberSurvives P S v a b) (empty : EmptyTags S v a b)
    (tags : ∀ r ver p g, (r, ver) ∈ S.roots → S.formal? r = none → referentBinding r = none →
      a.place r = some p → σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
      contentIn (evalAll σ v S) ver = some g → ∀ x ∈ heldPlaces g, TagsAbove a.store b.store x) :
    AliveNumbers S v b (UnchangedAbove a.store b.store A) := by
  refine restoreWith wf unmarked cover al entry place prior ?_ tags
  intro r ver p mem at_ valid
  by_cases ok : ∃ g t ty, contentIn (evalAll σ v S) ver = some g ∧ S.tyOf ver = some t ∧
      σ.referent t = some ty ∧ S.placesKnown ver = true
  · obtain ⟨g, t, ty, value, type, ref, known⟩ := ok
    have own : referentBinding r = none := by
      cases eq : referentBinding r with
      | none => rfl
      | some d =>
        rw [al.clean r ver t mem (.inr (by rw [eq]; rfl)) type (by rw [ref]; rfl)] at known
        cases known
    have before := prior.known cover al mem own at_ value type ref known valid
    rcases al.held r ver p mem at_ before with ⟨ordinary, runs⟩ | ⟨q, ks, held, num⟩ | here
    · refine .inl ⟨?_, runs.change ?_⟩
      case refine_2 =>
        intro m es ks content u el typed refers knows safe
        obtain ⟨tg, _, was⟩ := ordinary _ u el content typed refers knows
        obtain ⟨_, _, same⟩ := kept r ver p _ u el mem at_ before valid content typed refers knows
        refine safe.returned (anchor_tags was.at_ same ?_ m List.mem_cons_self)
        rintro base keys eq
        rw [eq] at content
        exact empty r ver p base keys u el mem own at_ before valid content typed refers knows
      intro h u el content typed refers knows
      obtain ⟨tg, one, was⟩ := ordinary h u el content typed refers knows
      obtain ⟨target, _, same⟩ := kept r ver p h u el mem at_ before valid content typed refers knows
      refine ⟨tg, one, settled_return was (target tg one was.at_) same (anchor_tags was.at_ same ?_)⟩
      rintro base keys rfl
      exact empty r ver p base keys u el mem own at_ before valid content typed refers knows
    · refine .inr (.inl ⟨q, ks, held, fun u el typed refers knows => ?_⟩)
      obtain ⟨⟨tg, one, mark, other, hit⟩, counted⟩ := num u el typed refers knows
      have now := (kept r ver p _ u el mem at_ before valid held typed refers knows).1 tg one hit
      refine ⟨⟨tg, one, mark, other, now⟩, fun y among => ⟨(counted y among).1, fun z eq => ?_⟩⟩
      have tags : TagsAbove a.store b.store q := (kept r ver p _ u el mem at_ before valid held typed refers knows).2.2 q List.mem_cons_self
      have above : (z.map.below [Layout.lengths]).covers q = true := by
        rw [← (Held.ref.inj eq).1]
        exact covers_iff.mpr ⟨rfl, [z.count], by simp [Place.below, EntriesWord.place]⟩
      rintro d td ⟨x, tx, hx, path, rfl, way⟩
      apply Bool.eq_false_iff.mpr
      intro over
      obtain ⟨dest, tp, lead, hdest⟩ := reached_prefix (tags.upper above) way x rfl over
      cases ((counted y among).2 z eq dest tp ⟨x, tx, hx.1, lead⟩).symm.trans hdest
    · refine .inr (.inr fun h u el content typed refers knows => ?_)
      obtain ⟨tg, one, was⟩ := here h u el content typed refers knows
      obtain ⟨target, _, same⟩ := kept r ver p h u el mem at_ before valid content typed refers knows
      exact ⟨tg, one, was.returned (target tg one was.hit) same⟩
  · apply Inactive.either
    exact fun g t ty value type ref known => (ok ⟨g, t, ty, value, type, ref, known⟩).elim

/-- Transport the witness for the returned store from the caller's
names to the continuation. Only old versions can have known targets. -/
theorem aliveWith_call (laws : StateLaws σ) {S : State σ} {info : CallInfo σ} {v w : SValuation}
    {b : ArrivalAt σ} {B : Place → σ.Ty → Prop} (wf : S.WellFormed = true)
    (formed : info.formedIn S = true) (inputs : KeepsInputs S v w)
    {tr out : String → Prop} (al : AliveWith σ S v b B tr)
    (freshName : ∀ x, (callContinuation σ S info).placesKnown x = false → out x)
    (move : let T := callContinuation σ S info
      T.WellFormed = true → (∀ n ∈ S.nodes, n ∈ T.nodes) → (∀ r, T.formal? r = S.formal? r) →
      (∀ r x t, S.rootVer r = some x → S.tyOf x = some t → ∃ y, T.rootVer r = some y ∧ T.tyOf y = some t) →
      ∀ x, S.has x = true → tr x → out x) :
    AliveWith σ (callContinuation σ S info) w b B out := by
  let T := callContinuation σ S info
  have f := callFormed_of formed
  have q := (callContinuation_quiet laws (wellFormed_iff.1 wf) formed).1
  have more := callContinuation_wf laws (wellFormed_iff.1 wf) formed
  have well : T.WellFormed = true := more.2.wellFormed
  have sub : ∀ n ∈ S.nodes, n ∈ T.nodes := more.1.nodes
  have versions := CallReads.callValued_versions wf info f.formed.nodes
  have formal : ∀ r, T.formal? r = S.formal? r :=
    JoinCovered.formal_same wf well (q.known.trans versions.known)
  have forward : ∀ r x t, S.rootVer r = some x → S.tyOf x = some t →
      ∃ y, T.rootVer r = some y ∧ T.tyOf y = some t := by
    intro r x t root typed
    have eq := versions.types r
    rw [root, Option.bind_some, typed] at eq
    obtain ⟨y, hy, ty⟩ := Option.bind_eq_some_iff.1 eq
    exact ⟨y, (q.rootVer r).trans hy, (tyOf_cases (callValued_inv laws (wellFormed_iff.1 wf) f).wf.wellFormed
      well q.adds.nodes (.inl (has_of_tyOf ty))).trans ty⟩
  have older : ∀ r x, (r, x) ∈ T.roots → ∃ y, (r, y) ∈ S.roots ∧ S.tyOf y = T.tyOf x := by
    intro r x mem
    rcases call_root_version laws wf formed mem with old | ⟨_, _, y, root, ty⟩
    · exact ⟨x, old, (tyOf_cases wf well sub (.inl (has_of_isVer (wf_rootVer wf _ old)))).symm⟩
    exact ⟨y, mem_of_lookup _ root, ty.symm⟩
  refine ⟨al.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun xs rs eq => ?_⟩
  rotate_right
  · obtain ⟨within, kept⟩ := al.saved xs rs eq
    have less : ∀ r, (T.rootVer r).isSome = true → (S.rootVer r).isSome = true := by
      intro r some_
      obtain ⟨z, here⟩ := Option.isSome_iff_exists.1 some_
      obtain ⟨y, old, _⟩ := older r z (mem_of_lookup _ here)
      cases e : S.rootVer r with
      | some _ => rfl
      | none => exact absurd e (lookup_ne_none (x := r) (b := y) _ old)
    refine ⟨fun r some_ => within r (less r some_), fun all x mem => ?_⟩
    obtain ⟨has, one⟩ := kept (fun r mem => less r (all r mem)) x mem
    exact ⟨has_of_sub sub has, move well sub formal forward x has one⟩
  · intro x tx hx
    obtain ⟨y, mem, over⟩ := al.inside x tx hx
    refine ⟨y, cover_kept wf well sub inputs ?_ mem, over⟩
    intro r ver root
    cases hr : S.rootVer r with
    | none => exact absurd hr (lookup_ne_none (x := r) (b := ver) _ root)
    | some k =>
      obtain ⟨t, ht⟩ := HeaderInvariants.root_typed (wellFormed_iff.1 wf) hr
      obtain ⟨z, hz, _⟩ := forward r k t hr ht
      exact .inr ⟨⟨z, mem_of_lookup _ hz⟩, formal r, rfl⟩
  · intro r x p t mem own at_ typed
    obtain ⟨y, old, ty⟩ := older r x mem
    exact al.root r y p t old ((formal r).symm.trans own) at_ (ty.trans typed)
  · intro r x d p h t mem hd entry at_ valid capture typed
    obtain ⟨y, old, ty⟩ := older r x mem
    have was := (q.rootVer d.parameter).symm.trans entry
    rcases (call_versions formed).lookup _ _ was with prior | fresh
    · exact al.passed r y d p h t old ((formal r).symm.trans hd) prior at_ valid capture (ty.trans typed)
    exact absurd rfl (CallReads.prefixed_ne_entry f.formed.site fresh d.parameter)
  · intro r x p mem at_ valid
    rcases call_root_version laws wf formed mem with old | ⟨_, unknown, _⟩
    · exact move well sub formal forward x (has_of_isVer (wf_rootVer wf _ old)) (al.held r x p old at_ valid)
    exact freshName x unknown
  · intro r x t mem typed ref known
    rcases call_root_version laws wf formed mem with old | ⟨_, unknown, _⟩
    · have has := has_of_isVer (wf_rootVer wf _ old)
      rw [tyOf_cases wf well sub (.inl has)] at typed
      rw [known_in wf well sub has] at known
      intro z content
      rw [content_kept wf well sub inputs has] at content
      exact al.refers r x t old typed ref known z content
    rw [unknown] at known
    cases known
  · intro r x t mem other typed ref
    rcases call_root_version laws wf formed mem with old | ⟨_, unknown, _⟩
    · have has := has_of_isVer (wf_rootVer wf _ old)
      rw [formal] at other
      rw [tyOf_cases wf well sub (.inl has)] at typed
      rw [known_in wf well sub has]
      exact al.clean r x t old other typed ref
    exact unknown
  · intro r x n old y mem node kind
    rw [q.roots] at mem
    rcases (call_versions formed).roots (r, x) mem with prior | ⟨pref, _⟩
    · rw [node?_cases wf well sub (.inl (has_of_isVer (wf_rootVer wf _ prior)))] at node
      exact al.plain r x n old y prior node kind
    -- The root already names this node before any private field snapshots.
    have valued := (callValued_inv laws (wellFormed_iff.1 wf) f).wf.wellFormed
    rw [node?_cases valued well q.adds.nodes (.inl (has_of_isVer (wf_rootVer valued (r, x) mem)))] at node
    obtain ⟨hn, name⟩ := node?_mem node
    have nothing := (call_versions formed).nodes n hn (by rw [name]; exact pref)
    rw [kind] at nothing
    exact nothing ⟨rfl, y, rfl⟩
  · intro r d hd
    rw [formal] at hd ⊢
    exact al.own r d hd
  · intro r x t s z p u mem own typed ref other hd at_ there
    obtain ⟨y, old, ty⟩ := older r x mem
    obtain ⟨k, prior, _⟩ := older s z other
    rw [formal] at own hd
    exact al.apart r y t s k p u old own (ty.trans typed) ref prior hd at_ there
  · intro r x mem
    rcases call_root_version laws wf formed mem with old | ⟨_, unknown, _⟩
    · exact present_move wf well sub inputs (has_of_isVer (wf_rootVer wf _ old)) (al.filled r x old)
    intro _ _ _ known
    rw [unknown] at known
    cases known

theorem alive_call (laws : StateLaws σ) {S : State σ} {info : CallInfo σ} {v w : SValuation}
    {b : ArrivalAt σ} {B : Place → σ.Ty → Prop} (wf : S.WellFormed = true)
    (formed : info.formedIn S = true) (inputs : KeepsInputs S v w)
    (took : w.took = v.took) (place : w.place = v.place) (al : Alive σ S v b B) :
    Alive σ (callContinuation σ S info) w b B := by
  refine aliveWith_call laws wf formed inputs al ?_ ?_
  · intro x unknown h t ty _ _ _ known
    rw [unknown] at known
    cases known
  · intro T well sub formal forward x has track
    exact tracked_move wf well sub formal inputs took (fun r _ => congrFun place r) has
      (fun tg _ _ _ _ k t => forward tg.root k t) track

theorem aliveNumbers_call (laws : StateLaws σ) {S : State σ} {info : CallInfo σ} {v w : SValuation}
    {b : ArrivalAt σ} {B : Place → σ.Ty → Prop} (wf : S.WellFormed = true)
    (formed : info.formedIn S = true) (inputs : KeepsInputs S v w)
    (took : w.took = v.took) (place : w.place = v.place) (al : AliveNumbers S v b B) :
    AliveNumbers (callContinuation σ S info) w b B := by
  refine aliveWith_call laws wf formed inputs al ?_ ?_
  · intro x unknown
    apply Inactive.either
    intro h t ty _ _ _ known
    rw [unknown] at known
    cases known
  · intro T well sub formal forward x has track
    exact TracksEither.extend track wf well sub formal inputs took (fun r _ => congrFun place r) has
      (fun tg _ _ _ _ k t => forward tg.root k t)

/-- A parameter's row writes only through a target that is and may be no length. -/
theorem call_writable {S : State σ} {info : CallInfo σ} {ref : String} {row : RowRegion} (formed : info.formedIn S = true) (mem : (ref, row) ∈ callWrites σ info S.canon)
    {tg : RefTarget} (listed : tg ∈ S.targetsOf S.nodes.length ref) : tg.writable = true := by
  obtain ⟨w, hw, actual⟩ := List.mem_filterMap.mp mem
  unfold CallInfo.formedIn at formed
  have h := (Bool.and_eq_true_iff.mp formed).1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, each⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have ok := List.all_eq_true.mp each w hw
  rw [actual] at ok
  simp only [Option.any_some, Bool.and_eq_true] at ok
  obtain ⟨_, _, valid⟩ := (Option.any_eq_true _ _).mp ok.2
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 tg listed)).1

/-- A row attributed to the selected root rules out a read-only
argument. Keep the type of each argument place, even when the row
writes only a part of it. An empty row supplies no attribution. -/
theorem written_argument {S : State σ} {info : CallInfo σ} {v : SValuation}
    {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {A : Place → σ.Ty → Prop} {ref : String} {row : RowRegion} {arg : Held} {t ty : σ.Ty}
    (back : CallReturned σ S info v a b params result) (mem : (ref, row) ∈ callWrites σ info S.canon)
    (writes : ∀ tg, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg] →
      tg.writable = true) (tracked : Tracked σ S v a.store A ref) (content : contentIn (evalAll σ v S) ref = some arg)
    (typed : S.tyOf ref = some t) (refers : σ.referent t = some ty) (known : S.placesKnown ref = true) :
    ∃ tg qs, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg] ∧
      Settled σ S v a.store A tg arg ty ∧ rowPlaces σ S v a.store ref tg row = some qs ∧
      ∀ d ∈ qs, ∀ x ∈ arg.typedPlaces ty, A x.1 x.2 := by
  obtain ⟨tg, one, settled⟩ := tracked arg t ty content typed refers known
  obtain ⟨other, qs, selected, places, each⟩ := back.2.2.2.1 (ref, row) mem
  obtain rfl : tg = other := (List.cons.inj (one.symm.trans selected)).1
  refine ⟨tg, qs, one, settled, places, ?_⟩
  intro d hd x hx
  rcases settled.places x hx with spot | word
  · exact spot
  have written := (each d hd).1
  rw [readOnly_attributes ((settled.word x hx word.beside).readOnly (writes tg one))] at written
  cases written

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {env : Env} {start : EntryStart}

/-- Evidence available at the end of argument evaluation. A temporary
may have fallen off the list because a later operand moved a binding. -/
def ArgumentSource (S : State σ) (pre : List (Act σ)) (a : ArrivalAt σ)
    (v : SValuation) (ref : String) (h : Held) : Prop :=
  let T := S.applyAll pre
  (heldReferenceValid T a v ref = true ∧ T.holdersOf ref ≠ []) ∨
  T.canon ref ∈ madeAfter S [] pre ∨
  ∃ (before : List (Act σ)) (act : Act σ) (since : List (Act σ)), pre = before ++ act :: since ∧ act.givesReference = true ∧
    (S.applyAll before).has (T.canon ref) = false ∧ ((S.applyAll before).perform act).has (T.canon ref) = true ∧
    (∀ z ∈ since, z.quiet = true ∨ ∃ r ver, z = .write r [] .consumed ver) ∧
    ∀ r ver p, Act.write r [] .consumed ver ∈ since → a.place r = some p → h.endedBy (.consume p) = false

/-- Recover the argument places in the very set used to interpret the
caller's bindings. The set is chosen before the argument and its row. -/
theorem Ordinary.call_arguments (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src)
    {p q : SPt} {pre post : List (Act (R.setting src))} {S : State (R.setting src)}
    {info : CallInfo (R.setting src)} {a b c : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a b inputs args)
    (here : ∀ u, inputs u → CoversUnder (R.setting src) S a u → ∃ A, Alive (R.setting src) S u a A)
    {v : SValuation} (holds : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) b v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (back : CallReturned (R.setting src) (S.applyAll pre) info v b c params result) :
    let T := S.applyAll pre
    ∃ A, Alive (R.setting src) T v b A ∧
      ∀ ref row h t ty, (T.canon ref, row) ∈ callWrites (R.setting src) info T.canon →
        ArgumentSource S pre b v ref h → contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h →
        T.tyOf (T.canon ref) = some t → (R.setting src).referent t = some ty →
        T.placesKnown (T.canon ref) = true →
        ∃ tg qs, (T.targetsOf T.nodes.length (T.canon ref)).filter
            (RefTarget.selected v (evalAll (R.setting src) v T)) = [tg] ∧
          Settled (R.setting src) T v b.store A tg h ty ∧
          rowPlaces (R.setting src) T v b.store (T.canon ref) tg row = some qs ∧
          ∀ d ∈ qs, ∀ x ∈ h.typedPlaces ty, A x.1 x.2 := by
  have listed := (call_transfer accepts know.reads into state).1
  have wf := know.states p S state
  obtain ⟨A, al, tracked⟩ := Ordinary.transfer_tracked know accepts plain (p := p) (pre := pre) (post := [])
    (by rw [List.append_nil]; exact listed) wf taken here holds cover
  refine ⟨A, al, ?_⟩
  intro ref row h t ty mem source content typed refers known
  have formed := (call_transfer accepts know.reads into state).2.2
  have writes : ∀ tg, ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ((S.applyAll pre).canon ref)).filter
      (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) = [tg] → tg.writable = true := fun tg one =>
    call_writable formed mem (List.mem_filter.mp (show tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length
      ((S.applyAll pre).canon ref)).filter (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) by
        rw [one]; exact List.mem_cons_self)).1
  refine written_argument back mem writes (tracked ref ?_) content typed refers known
  rcases source with held | made | ⟨before, act, since, eq, gives, old, new, operands, spare⟩
  · exact .inl held
  · exact .inr (.inl made)
  refine .inr (.inr ⟨h, ?_, content⟩)
  subst pre
  obtain ⟨_, ok, _⟩ := Ordinary.transfer_kept know accepts plain listed
  exact saved_argument know.laws (before := before) (since := since) (act := act) wf ok gives old new operands
    (fun r ver x hx place => spare r ver x hx (by rw [← cover.2.1]; exact place))

/-- The references a call writes through, by its callee's row, are among those that
the evaluation of its arguments leaves (`ArgumentSource`). A row that selects no place
is not asked about: nothing is written there. -/
def ArgumentsHeld (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
    ∀ ref row h, (ref, row) ∈ callWrites (R.setting src) info (S.applyAll pre).canon →
      contentIn (evalAll (R.setting src) v (S.applyAll pre)) ref = some h →
      (∃ tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ref).filter
          (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))),
        ∃ qs, rowPlaces (R.setting src) (S.applyAll pre) v a1.store ref tg row = some qs ∧ qs ≠ []) →
      ArgumentSource S pre a1 v ref h

/-- What the formation of a call asks of the parameters its state knows and of the
references it passes. -/
theorem passed_known {S : State σ} {info : CallInfo σ} (formed : info.formedIn S = true) :
    S.formalsRooted = true ∧ ∀ x r, (x, r) ∈ info.refs → S.placesKnown r = true := by
  unfold CallInfo.formedIn at formed
  rw [Bool.and_eq_true] at formed
  have h := formed.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rooted, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, refs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  refine ⟨rooted, fun x r mem => ?_⟩
  have each := List.all_eq_true.1 refs (x, r) mem
  dsimp only at each
  exact (Bool.and_eq_true_iff.1 each).1

/-- A call writes through references whose places the state knows. -/
theorem written_known {S : State σ} (wf : S.WellFormed = true) {info : CallInfo σ} (formed : info.formedIn S = true)
    {ref : String} {row : RowRegion} (mem : (ref, row) ∈ callWrites σ info S.canon) :
    S.canon ref = ref ∧ S.placesKnown ref = true := by
  obtain ⟨⟨x, row0⟩, write, actual⟩ := List.mem_filterMap.mp mem
  obtain ⟨r, listed, canonical⟩ := WaysKept.actual_ref actual
  obtain ⟨ref', row', eq, _, has⟩ := (callFormed_of formed).writes _ write
  have same := Option.some.inj (eq.symm.trans actual)
  cases same
  have canon := (wellFormed_iff.1 wf).canon has
  refine ⟨canon, ?_⟩
  change ref = S.canon r at canonical
  subst canonical
  exact (known_canon S S.nodes.length canon).trans ((passed_known formed).2 x r listed)

/-- One set of places leads the caller's references and has each place that a written
argument names. -/
theorem Ordinary.call_written (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src)
    {p q : SPt} {pre post : List (Act (R.setting src))} {S : State (R.setting src)}
    {info : CallInfo (R.setting src)} {a b c : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a b inputs args)
    (here : ∀ u, inputs u → CoversUnder (R.setting src) S a u → ∃ A, Alive (R.setting src) S u a A)
    {v : SValuation} (holds : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) b v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (back : CallReturned (R.setting src) (S.applyAll pre) info v b c params result)
    (sources : ∀ ref row h, (ref, row) ∈ callWrites (R.setting src) info (S.applyAll pre).canon →
      contentIn (evalAll (R.setting src) v (S.applyAll pre)) ref = some h →
      (∃ tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ref).filter
          (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))),
        ∃ qs, rowPlaces (R.setting src) (S.applyAll pre) v b.store ref tg row = some qs ∧ qs ≠ []) →
      ArgumentSource S pre b v ref h) :
    ∃ A, Alive (R.setting src) (S.applyAll pre) v b A ∧
      ∀ arg t rty, (R.setting src).referent t = some rty →
        ∀ d, WaysKept.WritesPlace (R.setting src) (S.applyAll pre) info v b.store arg t d →
        ∀ x tx, (x, tx) ∈ arg.typedPlaces rty → A x tx := by
  obtain ⟨A, al, each⟩ := Ordinary.call_arguments know accepts plain into state taken here holds cover back
  have wf := (call_continues know accepts into state).2.2.1
  have formed := (call_transfer accepts know.reads into state).2.2
  refine ⟨A, al, ?_⟩
  rintro arg t rty refers d ⟨ref, row, mem, content, typed, tg, chosen, qs, places, hd⟩ x tx hx
  obtain ⟨canon, known⟩ := written_known wf formed mem
  have source := sources ref row arg mem content ⟨tg, chosen, qs, places, List.ne_nil_of_mem hd⟩
  obtain ⟨other, ps, one, _, found, all⟩ := each ref row arg t rty (by rw [canon]; exact mem) source
    (by rw [canon]; exact content) (by rw [canon]; exact typed) refers (by rw [canon]; exact known)
  rw [canon] at one found
  rw [one] at chosen
  obtain rfl := List.mem_singleton.mp chosen
  obtain rfl := Option.some.inj (places.symm.trans found)
  exact all d hd (x, tx) hx

/-- What each call that ended leaves of a reference the caller's binding holds, where
one set of places leads the caller's references before the call and has the places its
written arguments name: a target of known places, what the reference refers to, and the
tags above it. -/
def ReturnsKeepWith (R : Reader) (src : SourceProgram) (tr : Tracking (R.setting src)) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    ∀ params result view, (∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
      CallReturned (R.setting src) (S.applyAll pre) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (S.applyAll pre) info v params) →
    ∀ v A, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
    AliveWith (R.setting src) (S.applyAll pre) v a1 A (tr (S.applyAll pre) v a1.store A) →
    (∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WaysKept.WritesPlace (R.setting src) (S.applyAll pre) info v a1.store arg t d →
      ∀ x tx, (x, tx) ∈ arg.typedPlaces rty → A x tx) →
    ∀ r ver h, (r, ver) ∈ (S.applyAll pre).roots → a1.place r = some (.binding act r) →
      a1.store.get? (.binding act r) = some h → (R.setting src).refValid a1.history (.binding act r) = true →
      (R.setting src).refValid a2.history (.binding act r) = true →
      contentIn (evalAll (R.setting src) v (S.applyAll pre)) ver = some h →
      (∀ t ty, (S.applyAll pre).placesKnown ver = true → (S.applyAll pre).tyOf ver = some t →
        (R.setting src).referent t = some ty →
        (∀ tg ∈ (S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ver,
          tg.selected v (evalAll (R.setting src) v (S.applyAll pre)) = true →
          targetAt (R.setting src) (S.applyAll pre) v a1.store tg h ty = true →
          targetAt (R.setting src) (S.applyAll pre) v a2.store tg h ty = true) ∧
        (ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h)) ∧
      ∀ x ∈ heldPlaces h, TagsAbove a1.store a2.store x

abbrev ReturnsKeep (R : Reader) (src : SourceProgram) := ReturnsKeepWith R src (Tracked (R.setting src))

abbrev NumberReturns (R : Reader) (src : SourceProgram) := ReturnsKeepWith R src TracksEither

theorem ReturnsKeepWith.of_ways {tr : Tracking (R.setting src)} (ways : KeepsWays R src env start m prior) : ReturnsKeepWith R src tr (m :: prior) := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs trace taken params result view back v _ hv cover _ _
    r ver h mem place holds before still content
  obtain ⟨target, there, heads⟩ := ways.returns s act p q a a1 a2 inputs args trace ended pre info post S into state
    taken params result view back v hv cover r ver h mem place holds before still content
  exact ⟨fun t ty known typed refers => ⟨fun tg listed chosen => target known tg listed chosen ty,
    there known t ty typed refers⟩, fun x hx d over ne => tagAt_of_heads (heads x hx d over ne)⟩

theorem ReturnsKeep.of_ways (ways : KeepsWays R src env start m prior) : ReturnsKeep R src (m :: prior) :=
  ReturnsKeepWith.of_ways ways

theorem NumberReturns.of_ways (ways : KeepsWays R src env start m prior) : NumberReturns R src (m :: prior) :=
  ReturnsKeepWith.of_ways ways

theorem numbers_survive {ms : List (Machine SourcePt)} (keep : NumberReturns R src ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (ended : R.CallEnded src s act ms p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a a1 inputs args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
      CallReturned (R.setting src) (S.applyAll pre) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (S.applyAll pre) info v params)
    {v : SValuation} (hv : args v) (cv : CoversUnder (R.setting src) (S.applyAll pre) a1 v)
    (binding : ∀ r, referentBinding r = none → a1.place r = some (Place.binding act r))
    {A : Place → (R.setting src).Ty → Prop} (al : AliveNumbers (S.applyAll pre) v a1 A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WaysKept.WritesPlace (R.setting src) (S.applyAll pre) info v a1.store arg t d →
      ∀ x tx, (x, tx) ∈ arg.typedPlaces rty → A x tx)
    (typed : P → TypedAt (S.applyAll pre) v a1) : NumberSurvives P (S.applyAll pre) v a1 a2 := by
  intro r ver x g t ty root place valid still content type ref known
  have refers : ((R.setting src).referent t).isSome = true := by rw [ref]; rfl
  have own : referentBinding r = none := by
    cases eq : referentBinding r with
    | none => rfl
    | some d =>
      rw [al.clean r ver t root (.inr (by rw [eq]; rfl)) type refers] at known
      cases known
  have formal : (S.applyAll pre).formal? r = none := by
    cases eq : (S.applyAll pre).formal? r with
    | none => rfl
    | some d =>
      rw [al.clean r ver t root (.inl (by rw [eq]; rfl)) type refers] at known
      cases known
  obtain rfl := Option.some.inj (place.symm.trans (binding r own))
  have holds := (ordinary_held cv root formal place).1.trans content
  obtain ⟨kept, tags⟩ := keep s act p q a a1 args a2 ended pre info post S into state inputs trace taken params result
    view returned v A hv cv al written r ver g root place holds valid still content
  obtain ⟨target, there⟩ := kept t ty known type ref
  refine ⟨?_, fun hp => there (typed hp r ver _ g t ty root place valid content type ref known), tags⟩
  intro tg one hit
  have mem := List.mem_filter.1 (show tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ver).filter
    (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) by rw [one]; exact List.mem_cons_self)
  exact target tg mem.1 mem.2 hit

theorem survives_call {ms : List (Machine SourcePt)} (keep : ReturnsKeep R src ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (ended : R.CallEnded src s act ms p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a a1 inputs args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
      CallReturned (R.setting src) (S.applyAll pre) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (S.applyAll pre) info v params)
    {v : SValuation} (hv : args v) (cv : CoversUnder (R.setting src) (S.applyAll pre) a1 v)
    (binding : ∀ r, referentBinding r = none → a1.place r = some (Place.binding act r))
    {A : Place → (R.setting src).Ty → Prop} (al : Alive (R.setting src) (S.applyAll pre) v a1 A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WaysKept.WritesPlace (R.setting src) (S.applyAll pre) info v a1.store arg t d →
      ∀ x tx, (x, tx) ∈ arg.typedPlaces rty → A x tx)
    (typed : P → TypedAt (S.applyAll pre) v a1) : Survives P (S.applyAll pre) v a1 a2 A := by
  intro r ver x g t ty root place valid still content type ref known
  obtain ⟨tg, one, settled⟩ := al.held r ver x root place valid g t ty content type ref known
  have refers : ((R.setting src).referent t).isSome = true := by rw [ref]; rfl
  have own : referentBinding r = none := by
    cases eq : referentBinding r with
    | none => rfl
    | some d =>
      rw [al.clean r ver t root (.inr (by rw [eq]; rfl)) type refers] at known
      cases known
  have formal : (S.applyAll pre).formal? r = none := by
    cases eq : (S.applyAll pre).formal? r with
    | none => rfl
    | some d =>
      rw [al.clean r ver t root (.inl (by rw [eq]; rfl)) type refers] at known
      cases known
  obtain rfl := Option.some.inj (place.symm.trans (binding r own))
  have holds := (ordinary_held cv root formal place).1.trans content
  obtain ⟨kept, tags⟩ := keep s act p q a a1 args a2 ended pre info post S into state inputs trace taken params result
    view returned v A hv cv al written r ver g root place holds valid still content
  obtain ⟨target, there⟩ := kept t ty known type ref
  have mem := List.mem_filter.1 (show tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ver).filter
    (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) by rw [one]; exact List.mem_cons_self)
  exact ⟨⟨tg, one, settled, target tg mem.1 mem.2 settled.at_⟩,
    fun hp => there (typed hp r ver _ g t ty root place valid content type ref known), tags⟩

theorem continuation_listed {p q : SPt} {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S) :
    (p, some (callContinuation (R.setting src) (S.applyAll pre) info), post) ∈
      (R.symbolic src).transfers (R.derives src) := by
  have mem := HeaderCounters.into_mem into (by intro is; cases is)
  have found : (statesOf (R.symbolic src) (R.derives src)).lookup p = some S := state
  unfold SrcCode.transfers
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, ?_⟩))
  dsimp only
  rw [found]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Validity goes back to argument evaluation at this call site. -/
def ReturningValidity (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v → ValidBefore (S.applyAll pre) a1 a2

/-- An empty range retains its base across a call. -/
def ReturningEmptyTags (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    let T := S.applyAll pre
    ∀ params result view v w A {track : String → Prop}, args v →
      CallReturned (R.setting src) T info v a1 { a2 with history := view } params result →
    ReturnArgs (R.setting src) T info v params → ResultEntry (R.setting src) info result →
    CoversUnder (R.setting src) T a1 v → AliveWith (R.setting src) T v a1 A track →
    KeepsInputs T v w → FromCall T info a1 a2 result.held args w →
    CoversUnder (R.setting src) (callContinuation (R.setting src) T info) a2 w →
    EmptyTags T v a1 a2

/-- A call leaves its caller an arrival that saves nothing. -/
theorem _root_.Kernel.Reader.CallEnded.unmarked {ms : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2) : a2.saved = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, leaves, _⟩ := ended
  exact leaves.1.2

theorem call_binding (reads : R.Reads src) {ms : List (Machine SourcePt)} {s : StrandId} {act : ActId}
    {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (taken : ActsTaken (R.setting src) S pre a a1 inputs args)
    (possible : ∃ v, args v ∧ CoversUnder (R.setting src) (S.applyAll pre) a1 v)
    {r : String} (own : referentBinding r = none) : a1.place r = some (Place.binding act r) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row, rfl, rfl, _⟩ := ended
  rw [← row.own]
  exact before_place reads into taken possible own

/-- The support of a range retains its base even when there are no
elements. Use the caller's binding to compare the two machine stores. -/
theorem returning_empty_tags {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms) :
    ReturningEmptyTags R src ms := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs _ taken
  dsimp only
  intro params result view v u A track hv back _ _ cover al _ _ _
  intro r ver x base ks t ty mem own at_ valid still content typed ref known d above _
  have binding := call_binding h.reads ended into taken ⟨v, hv, cover⟩ own
  obtain rfl := Option.some.inj (at_.symm.trans binding)
  cases formal : (S.applyAll pre).formal? r with
  | some f =>
    rw [al.clean r ver t mem (.inl (by rw [formal]; rfl)) typed (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have holds := (ordinary_held cover mem formal binding).1.trans content
    have heads := WaysKept.return_heads h covered formed free ex ended into state taken hv cover back
      mem binding holds valid still
    exact heads.support_tags base.toPlace List.mem_cons_self d above

/-- What holds before any post-call act. -/
theorem Ordinary.continuation_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src) (types : P → TypesStep R src)
    (keep : ReturnsKeep R src (m :: prior)) (sources : ArgumentsHeld R src (m :: prior))
    (validity : ReturningValidity R src (m :: prior)) (resume : ReturningEmptyTags R src (m :: prior))
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (trace : R.Traced src s act (m :: prior) p a inputs)
    (ended : R.CallEnded src s act (m :: prior) p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (at_ : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a a1 inputs args)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {view : (R.setting src).History}
    (returned : ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v →
      CallReturned (R.setting src) (S.applyAll pre) info v a1 { a2 with history := view } params result ∧
      ReturnArgs (R.setting src) (S.applyAll pre) info v params)
    (entry : ResultEntry (R.setting src) info result)
    (ih : HoldsInState R src (AtPoint P) p a inputs) :
    ∀ u, FromCall (S.applyAll pre) info a1 a2 result.held args u →
      CoversUnder (R.setting src) (callContinuation (R.setting src) (S.applyAll pre) info) a2 u →
      AtPoint P (callContinuation (R.setting src) (S.applyAll pre) info) u a2 := by
  have laws := know.laws
  have wf := know.states p S at_
  obtain ⟨_, ok, call⟩ := call_transfer accepts know.reads into at_
  have grown := (Identities.acts_ok laws pre S wf ok).2
  intro u hu cu
  obtain ⟨v, hv, cv, keeps⟩ := hu.1
  have startAt := Ordinary.transfer_points know accepts plain types (call_transfer accepts know.reads into at_).1 wf taken
    (ih S at_) v hv cv
  have binding : ∀ r, referentBinding r = none → a1.place r = some (Place.binding act r) :=
    fun _ own => call_binding know.reads ended into taken ⟨v, hv, cv⟩ own
  obtain ⟨callBack, given⟩ := returned v hv cv
  obtain ⟨A, al, written⟩ := Ordinary.call_written know accepts plain into at_ taken (fun u hu cu => (ih S at_ u hu cu).1) hv cv
    callBack (sources s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv)
  have kept := survives_call keep trace ended into at_ taken returned hv cv binding al written startAt.2
  have valid := validity s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv
  refine ⟨?_, fun hp => typed_call laws grown call keeps (kept.typed cv al callBack.1.2.1 valid hp)⟩
  have empty := resume s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken
    params result view v u A hv callBack given entry cv al keeps hu cu
  have restored := restore_places (b := a2) grown ended.unmarked cv al callBack.1.1 callBack.1.2.1 valid kept empty
    (fun r x z g root formal own place before still content => by
      obtain rfl := Option.some.inj (place.symm.trans (binding r own))
      exact (keep s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken params result view returned
        v A hv cv al written r x g root place ((ordinary_held cv root formal place).1.trans content)
        before still content).2)
  exact ⟨_, alive_call laws grown call keeps (cu.1.trans (callBack.1.2.2.1.trans cv.1.symm))
    (cu.2.1.trans (callBack.1.2.1.trans cv.2.1.symm)) restored⟩

theorem Ordinary.return_points {w : Witness R} {permits : HostPermits} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (keep : ReturnsKeep R src (m :: prior)) (sources : ArgumentsHeld R src (m :: prior))
    (plain : R.NoLengthReferences src) (types : P → TypesStep R src)
    (validity : ReturningValidity R src (m :: prior)) : ReturnPoints R src (m :: prior) P := by
  have know := FormalsApart.runsKnown covered formed h.static
  have accepts := h.accepts
  have resume := returning_empty_tags h covered formed free ex
  intro s act p q a b a1 a2 inputs args out trace back ended ih T state w hw cw
  have laws := know.laws
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  have formed := FormalsApart.formed_nexts know.formed state
  subst eq
  cases back with
  | mk _ _ pre post info S _ _ _ _ _ _ _ params result view into at_ taken returned entry _ _ rest =>
    rw [into] at made formed
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    subst made
    obtain ⟨⟨ok, call⟩, after⟩ := formed
    have wf := know.states p S at_
    have grown := (Identities.acts_ok laws pre S wf ok).2
    have called := ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 _ info grown call).2
    have well := (Identities.acts_ok laws post _ called after).2
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    have before := FormsProof.covers_down laws well cw
    refine AtPoint.quiet well more.wf.wellFormed more.quiet (fun _ _ => rfl) before cw
      (Ordinary.transfer_points know accepts plain types (continuation_listed into at_) called rest ?_ w hw before)
    exact Ordinary.continuation_points know accepts plain types keep sources validity resume trace ended into at_ taken
      returned entry ih

end Kernel.DescribeProof.HeldReferences
