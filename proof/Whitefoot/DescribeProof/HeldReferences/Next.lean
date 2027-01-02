module

public import Whitefoot.DescribeProof.HeldReferences.KeptContent
public import Whitefoot.DescribeProof.HeldReferences.Apart

/-!
# From one arrival to the next

What an act, or a change between two points, does to the references an activation holds
is in two parts: the references it spares keep their targets (`Carried`), and each root
of the later state is an older one left as it was or one whose new version is accounted
for (`Renewed`). `alive_next` puts the parts together.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing ReferencesSelect

variable {σ : StateSetting}

theorem present_move {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {u w : SValuation} (keeps : KeepsInputs S u w) {x : String}
    (has : S.has x = true) (was : Present σ S u x) : Present σ T w x := by
  intro t typed ref known
  rw [tyOf_cases wS wT sub (.inl has)] at typed
  rw [known_in wS wT sub has] at known
  rw [content_kept wS wT sub keeps has]
  exact was t typed ref known

/-- The places a state covers are those of its roots. -/
theorem cover_mem {st : State σ} {v : SValuation} {a : ArrivalAt σ} {y : Place} : y ∈ coverPlaces σ st v a ↔
    ∃ r ver, (r, ver) ∈ st.roots ∧ ((st.formal? r = none ∧ a.place r = some y) ∨
      ∃ d h, st.formal? r = some d ∧ contentIn (evalAll σ v st) d.capture = some h ∧ y ∈ heldPlaces h) := by
  unfold coverPlaces
  constructor
  · intro mem
    obtain ⟨⟨r, ver⟩, root, at_⟩ := List.mem_flatMap.1 mem
    refine ⟨r, ver, root, ?_⟩
    dsimp only at at_
    cases formal : st.formal? r with
    | none =>
      rw [formal] at at_
      exact .inl ⟨rfl, Option.mem_toList.1 at_⟩
    | some d =>
      rw [formal] at at_
      dsimp only at at_
      cases content : contentIn (evalAll σ v st) d.capture with
      | none => simp [content] at at_
      | some h => exact .inr ⟨d, h, rfl, content, by simpa [content] using at_⟩
  · rintro ⟨r, ver, root, at_⟩
    refine List.mem_flatMap.2 ⟨(r, ver), root, ?_⟩
    dsimp only
    rcases at_ with ⟨formal, place⟩ | ⟨d, h, formal, content, mem⟩
    · rw [formal, place]
      exact List.mem_singleton.2 rfl
    · rw [formal]
      dsimp only
      rw [content]
      exact mem

/-- A root that a later state has at the same place, read the same way, covers what it did. -/
theorem cover_kept {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {u w : SValuation} (keeps : KeepsInputs S u w) {a b : ArrivalAt σ}
    {y : Place} (kept : ∀ r ver, (r, ver) ∈ S.roots → (S.formal? r = none ∧ a.place r ≠ some y) ∨
      ((∃ ver', (r, ver') ∈ T.roots) ∧ T.formal? r = S.formal? r ∧ b.place r = a.place r))
    (mem : y ∈ coverPlaces σ S u a) : y ∈ coverPlaces σ T w b := by
  obtain ⟨r, ver, root, at_⟩ := cover_mem.1 mem
  rcases kept r ver root with ⟨none', off⟩ | ⟨⟨ver', root'⟩, formal, place⟩
  · rcases at_ with ⟨_, at_⟩ | ⟨d, h, some_, _, _⟩
    · exact absurd at_ off
    · rw [none'] at some_
      cases some_
  · refine cover_mem.2 ⟨r, ver', root', ?_⟩
    rcases at_ with ⟨none_, at_⟩ | ⟨d, h, some_, content, mem⟩
    · exact .inl ⟨formal.trans none_, place.trans at_⟩
    · refine .inr ⟨d, h, formal.trans some_, ?_, mem⟩
      rw [content_kept wS wT sub keeps (has_of_isVal (wf_known wS (r, d) (known_of_formal some_)).2)]
      exact content

/-- What is held in the state `S` at the arrival `a` is so in the state `T`, grown from it,
at the arrival `b`, for each reference that holds a value of which `P` says that it is
spared. -/
structure CarriedWith (σ : StateSetting) (S : State σ) (u : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop)
    (T : State σ) (w : SValuation) (b : ArrivalAt σ) (B : Place → σ.Ty → Prop) (P : Held → Prop)
    (before after : String → Prop) : Prop where
  wf : T.WellFormed = true
  sub : ∀ n ∈ S.nodes, n ∈ T.nodes
  keeps : KeepsInputs S u w
  entry : b.entry = a.entry
  tracked : ∀ x, S.has x = true → (∀ h, contentIn (evalAll σ u S) x = some h → P h) →
    before x → after x
  placed : ∀ h, P h → (∀ y ∈ heldPlaces h, y ∈ coverPlaces σ S u a) → ∀ (ty : σ.Ty), ∀ y ∈ h.typedPlaces ty,
    Placed σ a.store A y → Placed σ b.store B y ∧ (Wordlike σ b.store B y.1 → Wordlike σ a.store A y.1)

abbrev Carried (σ : StateSetting) (S : State σ) (u : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop)
    (T : State σ) (w : SValuation) (b : ArrivalAt σ) (B : Place → σ.Ty → Prop) (P : Held → Prop) :=
  CarriedWith σ S u a A T w b B P (Tracked σ S u a.store A) (Tracked σ T w b.store B)

/-- A root of the later state with a version of its own there: an older root, or one placed
apart from all the old formal referents. -/
structure RenewedWith (σ : StateSetting) (S T : State σ) (w : SValuation) (a b : ArrivalAt σ) (B : Place → σ.Ty → Prop)
    (after : String → Prop) (r ver : String) : Prop where
  root : T.formal? r = none → ∀ p ty, b.place r = some p → T.tyOf ver = some ty → p.path = [] ∧ B p ty
  tracked : T.formal? r = none → ∀ p, b.place r = some p → σ.refValid b.history p.root = true →
    after ver
  refers : ∀ t, T.tyOf ver = some t → (σ.referent t).isSome = true → T.placesKnown ver = true →
    ∀ x, contentIn (evalAll σ w T) ver ≠ some (.owned x)
  clean : ∀ t, (T.formal? r).isSome = true ∨ (referentBinding r).isSome = true → T.tyOf ver = some t → (σ.referent t).isSome = true →
    T.placesKnown ver = false
  plain : ∀ n old y, T.node? ver = some n → n.kind ≠ .ver (.write old [] (.value y))
  older : (∃ old, (r, old) ∈ S.roots ∧ S.tyOf old = T.tyOf ver ∧ b.place r = a.place r ∧ T.formal? r = S.formal? r) ∨
    (T.formal? r = none ∧ ∀ p, b.place r = some p → ∀ r' old p', (r', old) ∈ S.roots → (S.formal? r').isSome = true → a.place r' = some p' →
      p.root ≠ p'.root)
  filled : Present σ T w ver

abbrev Renewed (σ : StateSetting) (S T : State σ) (w : SValuation) (a b : ArrivalAt σ) (B : Place → σ.Ty → Prop)
    (r ver : String) :=
  RenewedWith σ S T w a b B (Tracked σ T w b.store B) r ver

/-- What is saved of a reference stays so at an arrival that saves the same, in a state
with no other roots. -/
theorem saved_within {S T : State σ} {before after : String → Prop} {saved : Option (List String × List String)}
    (roots : ∀ r, (T.rootVer r).isSome = true → (S.rootVer r).isSome = true)
    (was : ∀ xs rs, saved = some (xs, rs) → (∀ r, (S.rootVer r).isSome = true → r ∈ rs) ∧
      ((∀ r ∈ rs, (S.rootVer r).isSome = true) → ∀ x ∈ xs, S.has x = true ∧ before x))
    (move : ∀ x, S.has x = true → before x → after x) :
    ∀ xs rs, saved = some (xs, rs) → (∀ r, (T.rootVer r).isSome = true → r ∈ rs) ∧
      ((∀ r ∈ rs, (T.rootVer r).isSome = true) → ∀ x ∈ xs, S.has x = true ∧ after x) := by
  intro xs rs eq
  obtain ⟨within, kept⟩ := was xs rs eq
  refine ⟨fun r some_ => within r (roots r some_), fun all x mem => ?_⟩
  obtain ⟨has, one⟩ := kept (fun r mem => roots r (all r mem)) x mem
  exact ⟨has, move x has one⟩

theorem aliveWith_next {S T : State σ} (wS : S.WellFormed = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A B : Place → σ.Ty → Prop} {before after : String → Prop}
    (empty : ∀ ver, Inactive T w ver → after ver)
    (al : AliveWith σ S u a A before) {P : Held → Prop}
    (c : CarriedWith σ S u a A T w b B P before after) (aligned : Aligned σ b.store B)
    (inside : ∀ x tx, B x tx → ∃ y ∈ coverPlaces σ T w b, y.covers x = true)
    (formals : ∀ r d, T.formal? r = some d → S.formal? r = some d)
    (param : ∀ r old d, (r, old) ∈ S.roots → T.formal? r = some d → T.rootVer d.parameter = some (entryVerName d.parameter) →
      S.rootVer d.parameter = some (entryVerName d.parameter) ∧ b.place d.parameter = a.place d.parameter)
    (valid : ∀ r ver p h, (r, ver) ∈ S.roots → (r, ver) ∈ T.roots → S.formal? r = none → a.place r = some p →
      a.store.get? p = some h → h.targets.isSome = true → σ.refValid b.history p.root = true →
      σ.refValid a.history p.root = true ∧ P h)
    (roots : ∀ r ver, (r, ver) ∈ T.roots → ((r, ver) ∈ S.roots ∧ b.place r = a.place r ∧ T.formal? r = S.formal? r ∧
        ∀ p ty, S.formal? r = none → a.place r = some p → p.path = [] → A p ty → B p ty) ∨ RenewedWith σ S T w a b B after r ver)
    (saved : ∀ xs rs, b.saved = some (xs, rs) → (∀ r, (T.rootVer r).isSome = true → r ∈ rs) ∧
      ((∀ r ∈ rs, (T.rootVer r).isSome = true) → ∀ x ∈ xs, S.has x = true ∧ after x)) :
    AliveWith σ T w b B after := by
  have hasS : ∀ {r ver}, (r, ver) ∈ S.roots → S.has ver = true := fun mem => has_of_isVer (wf_rootVer wS _ mem)
  have typeS : ∀ {r ver}, (r, ver) ∈ S.roots → T.tyOf ver = S.tyOf ver := fun mem =>
    tyOf_cases wS c.wf c.sub (.inl (hasS mem))
  have clean : ∀ r ver t, (r, ver) ∈ T.roots →
      (T.formal? r).isSome = true ∨ (referentBinding r).isSome = true → T.tyOf ver = some t →
        (σ.referent t).isSome = true → T.placesKnown ver = false := by
    intro r ver t mem formal typed ref
    rcases roots r ver mem with ⟨old, _, same, _⟩ | new
    · rw [known_in wS c.wf c.sub (hasS old)]
      rw [same] at formal
      rw [typeS old] at typed
      exact al.clean r ver t old formal typed ref
    · exact new.clean t formal typed ref
  have older : ∀ r ver, (r, ver) ∈ T.roots → (∃ old, (r, old) ∈ S.roots ∧ S.tyOf old = T.tyOf ver ∧
      b.place r = a.place r ∧ T.formal? r = S.formal? r) ∨ (T.formal? r = none ∧ ∀ p, b.place r = some p →
        ∀ r' old p', (r', old) ∈ S.roots → (S.formal? r').isSome = true → a.place r' = some p' → p.root ≠ p'.root) := by
    intro r ver mem
    rcases roots r ver mem with ⟨old, place, same, _⟩ | new
    · exact .inl ⟨ver, old, (typeS old).symm, place, same⟩
    · exact new.older
  refine ⟨aligned, inside, ?_, ?_, ?_, ?_, clean, ?_, ?_, ?_, ?_, fun xs rs eq =>
    ⟨(saved xs rs eq).1, fun all x mem =>
      ⟨has_of_sub c.sub ((saved xs rs eq).2 all x mem).1, ((saved xs rs eq).2 all x mem).2⟩⟩⟩
  · intro r ver p ty mem formal at_ typed
    rcases roots r ver mem with ⟨old, place, same, stay⟩ | new
    · have formalS := same.symm.trans formal
      rw [place] at at_
      rw [typeS old] at typed
      obtain ⟨empty, spot⟩ := al.root r ver p ty old formalS at_ typed
      exact ⟨empty, stay p ty formalS at_ empty spot⟩
    · exact new.root formal p ty at_ typed
  · intro r ver d p h ty mem formal entered at_ still captured typed x hx
    have formalS := formals r d formal
    obtain ⟨old, rootS, typedS⟩ : ∃ old, (r, old) ∈ S.roots ∧ S.tyOf old = some ty := by
      rcases older r ver mem with ⟨old, m, e, _⟩ | ⟨none_, _⟩
      · exact ⟨old, m, e.trans typed⟩
      · rw [formal] at none_
        cases none_
    obtain ⟨enteredS, placeS⟩ := param r old d rootS formal entered
    rw [placeS] at at_
    have capturedS : a.capture d = some h := by
      unfold ArrivalAt.capture at captured ⊢
      rw [placeS, c.entry] at captured
      exact captured
    have memS := mem_of_lookup _ enteredS
    have ordinary := (al.own r d formalS).1
    obtain ⟨here, there⟩ := ordinary_held cover memS ordinary at_
    have content : contentIn (evalAll σ u S) (entryVerName d.parameter) = some h := by
      rw [← there (hasS memS)]
      unfold ArrivalAt.capture at capturedS
      rw [at_] at capturedS
      exact capturedS
    have refers : h.targets.isSome = true := by
      cases h with
      | owned _ => cases hx
      | ref _ _ => rfl
      | range _ _ _ => rfl
    obtain ⟨was, spared⟩ := valid _ _ p h memS (mem_of_lookup _ entered) ordinary at_ (here.trans content) refers still
    obtain ⟨spot, word⟩ := al.passed r old d p h ty rootS formalS enteredS at_ was capturedS typedS x hx
    obtain ⟨_, h', _, _, held, given, _⟩ := formal_captured cover rootS formalS
    have same : h' = h := Option.some.inj (given.symm.trans content)
    rw [same] at held
    obtain ⟨now, back⟩ := c.placed h spared
      (fun y my => cover_mem.2 ⟨r, old, rootS, .inr ⟨d, h, formalS, held, my⟩⟩) ty x hx spot
    exact ⟨now, fun one => word (back one)⟩
  · intro r ver p mem at_ still
    cases formal : T.formal? r with
    | some d =>
      apply empty
      intro h t ty _ typed ref known
      rw [clean r ver t mem (.inl (by rw [formal]; rfl)) typed (by rw [ref]; rfl)] at known
      cases known
    | none =>
      rcases roots r ver mem with ⟨old, place, same, _⟩ | new
      · have formalS := same.symm.trans formal
        rw [place] at at_
        by_cases exists_ : ∃ h t ty, contentIn (evalAll σ w T) ver = some h ∧ T.tyOf ver = some t ∧
            σ.referent t = some ty ∧ T.placesKnown ver = true
        case neg =>
          exact empty ver fun h t ty hv ht hr hk => (exists_ ⟨h, t, ty, hv, ht, hr, hk⟩).elim
        obtain ⟨h, t, ty, content, typed, ref, known⟩ := exists_
        have contentS := (content_kept wS c.wf c.sub c.keeps (hasS old)).symm.trans content
        have refers : h.targets.isSome = true := by
          cases h with
          | owned x =>
            exact absurd contentS (al.refers r ver t old ((typeS old).symm.trans typed) (by rw [ref]; rfl)
              ((known_in wS c.wf c.sub (hasS old)).symm.trans known) x)
          | ref _ _ => rfl
          | range _ _ _ => rfl
        obtain ⟨was, spared⟩ := valid r ver p h old mem formalS at_
          ((ordinary_held cover old formalS at_).1.trans contentS) refers still
        refine c.tracked ver (hasS old) (fun h' eq => ?_) (al.held r ver p old at_ was)
        rw [← Option.some.inj (contentS.symm.trans eq)]
        exact spared
      · exact new.tracked formal p at_ still
  · intro r ver t mem typed ref known x content
    rcases roots r ver mem with ⟨old, _⟩ | new
    · rw [typeS old] at typed
      rw [known_in wS c.wf c.sub (hasS old)] at known
      rw [content_kept wS c.wf c.sub c.keeps (hasS old)] at content
      exact al.refers r ver t old typed ref known x content
    · exact new.refers t typed ref known x content
  · intro r ver n old y mem node
    rcases roots r ver mem with ⟨here, _⟩ | new
    · rw [node?_cases wS c.wf c.sub (.inl (hasS here))] at node
      exact al.plain r ver n old y here node
    · exact new.plain n old y node
  · intro r d formal
    obtain ⟨none_, plain⟩ := al.own r d (formals r d formal)
    refine ⟨?_, plain⟩
    cases here : T.formal? d.parameter with
    | none => rfl
    | some d' =>
      rw [formals _ _ here] at none_
      cases none_
  · intro r ver t r' ver' p p' mem formal typed ref mem' formal' at_ at'
    obtain ⟨old', m', _, place', same'⟩ : ∃ old, (r', old) ∈ S.roots ∧ S.tyOf old = T.tyOf ver' ∧
        b.place r' = a.place r' ∧ T.formal? r' = S.formal? r' := by
      rcases older r' ver' mem' with one | ⟨none_, _⟩
      · exact one
      · rw [none_] at formal'
        cases formal'
    rw [place'] at at'
    rcases older r ver mem with ⟨old, m, e, place, same⟩ | ⟨_, off⟩
    · exact al.apart r old t r' old' p p' m (same.symm.trans formal) (e.trans typed) ref m'
        (by rw [← same']; exact formal') (place.symm.trans at_) at'
    · exact off p at_ r' old' p' m' (by rw [← same']; exact formal') at'
  · intro r ver mem
    rcases roots r ver mem with ⟨old, _⟩ | new
    · exact present_move wS c.wf c.sub c.keeps (hasS old) (al.filled r ver old)
    · exact new.filled

/-- What is alive carries over to the next arrival, where each root of the new state was
carried or is renewed. -/
theorem alive_next {S T : State σ} (wS : S.WellFormed = true) {u w : SValuation} {a b : ArrivalAt σ}
    (cover : CoversUnder σ S a u) {A B : Place → σ.Ty → Prop} (al : Alive σ S u a A) {P : Held → Prop}
    (c : Carried σ S u a A T w b B P) (aligned : Aligned σ b.store B)
    (inside : ∀ x tx, B x tx → ∃ y ∈ coverPlaces σ T w b, y.covers x = true)
    (formals : ∀ r d, T.formal? r = some d → S.formal? r = some d)
    (param : ∀ r old d, (r, old) ∈ S.roots → T.formal? r = some d → T.rootVer d.parameter = some (entryVerName d.parameter) →
      S.rootVer d.parameter = some (entryVerName d.parameter) ∧ b.place d.parameter = a.place d.parameter)
    (valid : ∀ r ver p h, (r, ver) ∈ S.roots → (r, ver) ∈ T.roots → S.formal? r = none → a.place r = some p →
      a.store.get? p = some h → h.targets.isSome = true → σ.refValid b.history p.root = true →
      σ.refValid a.history p.root = true ∧ P h)
    (roots : ∀ r ver, (r, ver) ∈ T.roots → ((r, ver) ∈ S.roots ∧ b.place r = a.place r ∧ T.formal? r = S.formal? r ∧
        ∀ p ty, S.formal? r = none → a.place r = some p → p.path = [] → A p ty → B p ty) ∨ Renewed σ S T w a b B r ver)
    (saved : ∀ xs rs, b.saved = some (xs, rs) → (∀ r, (T.rootVer r).isSome = true → r ∈ rs) ∧
      ((∀ r ∈ rs, (T.rootVer r).isSome = true) → ∀ x ∈ xs, S.has x = true ∧ Tracked σ T w b.store B x)) :
    Alive σ T w b B := by
  exact aliveWith_next wS cover (fun _ => Inactive.tracked) al c aligned inside formals param valid roots saved

/-- A state with the same roots at the same arrival, under a valuation that keeps what the
older one held. -/
theorem carried_same {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (roots : T.roots = S.roots) (formals : ∀ r, T.formal? r = S.formal? r)
    {u w : SValuation} (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place)
    (a : ArrivalAt σ) (A : Place → σ.Ty → Prop) : Carried σ S u a A T w a A fun _ => True := by
  refine ⟨wT, sub, keeps, rfl, fun x has _ was => ?_, fun _ _ _ _ _ _ one => ⟨one, id⟩⟩
  refine tracked_move wS wT sub formals keeps took (fun r _ => by rw [place]) has (fun tg h ty _ _ k b hk hb => ?_) was
  refine ⟨k, ?_, ?_⟩
  · unfold State.rootVer at hk ⊢
    rw [roots]
    exact hk
  · rw [tyOf_cases wS wT sub (.inl (has_of_isVer (wf_rootVer wS _ (mem_of_lookup _ hk))))]
    exact hb

theorem aliveWith_same {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (roots : T.roots = S.roots) (formals : ∀ r, T.formal? r = S.formal? r)
    {u w : SValuation} (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place)
    {a : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {before after : String → Prop}
    (al : AliveWith σ S u a A before)
    (empty : ∀ ver, Inactive T w ver → after ver)
    (move : ∀ x, S.has x = true → before x → after x) :
    AliveWith σ T w a A after := by
  have old := carried_same wS wT sub roots formals keeps took place a A
  have carried : CarriedWith σ S u a A T w a A (fun _ => True) before after :=
    ⟨wT, sub, keeps, rfl, fun x has _ => move x has, old.placed⟩
  refine aliveWith_next wS cover empty al carried al.aligned ?_ ?_ ?_ ?_ ?_
    (saved_within (fun r => by unfold State.rootVer; rw [roots]; exact id) al.saved move)
  · intro x tx one
    obtain ⟨y, mem, over⟩ := al.inside x tx one
    refine ⟨y, cover_kept wS wT sub keeps (fun r ver root => .inr ⟨⟨ver, ?_⟩, formals r, rfl⟩) mem, over⟩
    rw [roots]
    exact root
  · intro r d formal
    rw [← formals r]
    exact formal
  · intro r _ d _ _ entered
    refine ⟨?_, rfl⟩
    unfold State.rootVer at entered ⊢
    rw [← roots]
    exact entered
  · exact fun _ _ _ _ _ _ _ _ _ _ still => ⟨still, trivial⟩
  · intro r ver mem
    rw [roots] at mem
    exact .inl ⟨mem, rfl, formals r, fun _ _ _ _ _ one => one⟩

theorem alive_same {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (roots : T.roots = S.roots) (formals : ∀ r, T.formal? r = S.formal? r)
    {u w : SValuation} (keeps : KeepsInputs S u w) (took : w.took = u.took) (place : w.place = u.place)
    {a : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A) :
    Alive σ T w a A := by
  exact aliveWith_same wS wT sub roots formals keeps took place cover al (fun _ => Inactive.tracked)
    (fun x has => (carried_same wS wT sub roots formals keeps took place a A).tracked x has (fun _ _ => trivial))

end HeldReferences
end DescribeProof
end Kernel
