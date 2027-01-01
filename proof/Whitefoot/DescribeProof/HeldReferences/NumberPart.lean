module

public import Whitefoot.DescribeProof.HeldReferences.NumberBorrow
public import Whitefoot.DescribeProof.HeldReferences.NumberAlias

/-! # Classifying the selected part of a reference -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ReferencesSelect ClauseReads

variable {σ : StateSetting} {S : State σ} {u w : SValuation} {a b : ArrivalAt σ}
  {A : Place → σ.Ty → Prop} {tg : RefTarget} {name ref : String} {t : σ.Ty} {path : SPath}

theorem given_same (laws : StateLaws σ) {par : String} {p : Place} {ks : List Place} {h : Held}
    (cap : tg.capture = .element par [])
    (val : contentIn (evalAll σ u S) par = some (.ref p ks))
    (given : tg.given σ u (evalAll σ u S) S.tyOf name = some h) : ∃ zs, h = .ref p zs := by
  have ne : (Capture.element par [] != .plain) = true := by simp
  simp only [RefTarget.given, cap, show (Capture.element par []).isRun = false from rfl, ne, Capture.isSaved, Bool.false_eq_true,
    ↓reduceIte, Capture.source, Capture.below, val] at given
  split at given
  · next r addr =>
    simp [RangeSource.address, RangeSource.placeAddress, Option.bind_eq_some_iff] at addr
    obtain ⟨_, _, _, _, _, _, _, _, eq⟩ := addr
    exact ⟨_, (Option.some.inj given).symm⟩
  · obtain ⟨z, hit, rfl⟩ := Option.map_eq_some_iff.mp given
    rcases (number_shape laws hit).2 with ⟨_, eq, _⟩ | ⟨bad, _⟩
    · exact ⟨ks, (Option.some.inj eq).symm⟩
    · cases bad

theorem ordinary_same (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.refPart name ref [] t : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.refPart name ref [] t))
    (output : ActOutput S (.refPart name ref [] t) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref [] t)) b w)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [tg])
    {p : Place} {ks : List Place} {tr ty : σ.Ty}
    (content : contentIn (evalAll σ u S) (S.canon ref) = some (.ref p ks))
    (typed : S.tyOf (S.canon ref) = some tr) (refers : σ.referent tr = some ty)
    (settled : Settled σ S u a.store A tg (.ref p ks) ty)
    (ne : tg.capture ≠ .plain) (nil : tg.capture.below = []) :
    let T := S.perform (.refPart name ref [] t)
    Follows σ T w a.store (Reached σ a.store A) (T.canon name) ∧
    (TypedName S u a.store (S.canon ref) → TypedName T w a.store (T.canon name)) := by
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨fresh, read⟩, sub⟩, _⟩, known⟩, each⟩ := parts
  have canon := canon_of_has wf (has_of_isVal read)
  have known' : S.placesKnown (S.canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon S _ canon]
    exact known
  let ts := (S.targetsOf S.nodes.length ref).filterMap (S.partTarget (S.canon ref) [])
  have node : (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (S.perform (.refPart name ref [] t)).nodes := by
    change _ ∈ (S.addValue name (.ref ts) t).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  have mem := (List.mem_filter.mp (show tg ∈ (S.targetsOf S.nodes.length ref).filter
    (RefTarget.selected u (evalAll σ u S)) by rw [one]; exact List.mem_cons_self)).1
  obtain ⟨part, made, ok⟩ := (Option.any_eq_true _ _).mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each tg mem)).2
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y, S.partTarget (S.canon ref) [] x = some y →
      y.selected u (evalAll σ u S) = x.selected u (evalAll σ u S) := by
    intro x _ y e
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp e
    split <;> rfl
  refine made_with (TypedName S u a.store (S.canon ref)) laws wf formed rfl cover taken taken.2.1 output after
    (fresh_name fresh).new node (partTarget_ok (wellFormed_iff.mp wf) read sub) (tg := part) ?_
    fun h ty' given ref' => ?_
  · unfold ts
    rw [filter_changed changed, one, List.filterMap_cons_some made]
    rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
  have sel : selectedPlace σ a.store (contentIndex (evalAll σ u S)) ty (.ref p ks) [] = some p := rfl
  have there : ∀ zs, TypedName S u a.store (S.canon ref) → ReferentThere σ a.store ty (.ref p zs) :=
    fun zs parent => typed_selection laws zs sel rfl (parent _ _ _ content typed refers known')
  unfold State.partTarget at made
  obtain ⟨ver, _, eq⟩ := Option.map_eq_some_iff.mp made
  rcases way with ⟨plain, _⟩ | ⟨saved, run, _⟩ | ⟨par, below, base, g, cap, source, old, same, first, _⟩
  · exact absurd plain ne
  · have source : (S.tyOf (S.canon ref)).bind σ.referent = some ty := by rw [typed, Option.bind_some, refers]
    cases cap : tg.capture <;> rw [cap] at saved eq <;> try cases saved
    all_goals
      dsimp only at eq
      subst part
      unfold State.placeFormed at ok
      dsimp only at ok
      have pathTy' := any_typed laws (element_typed (Bool.and_eq_true_iff.mp ok).2 rfl source
        (selected_written (f := S.canon) laws sel)) ref'
      obtain ⟨zs, rfl⟩ := given_same laws (by rfl) content given
      obtain rfl : ty = ty' := Option.some.inj pathTy'
      exact ⟨part_settled laws cover zs settled pathTy' sel source content ne (by rw [cap]; nofun)
        rfl rfl rfl rfl (by rw [cap] at run; simp [run, settled.fixed.noLength]) rfl, there zs⟩
  · rw [cap] at nil eq
    change below = [] at nil
    subst below
    dsimp only at eq
    subst part
    obtain rfl : base = ty := Option.some.inj (sameTy_some laws same)
    cases g with
    | owned | range => cases first
    | ref q keys =>
      obtain rfl : q = p := Option.some.inj first
      unfold State.placeFormed at ok
      dsimp only at ok
      have pathTy' := any_typed laws (element_typed (Bool.and_eq_true_iff.mp ok).2 rfl source
        (selected_written (f := S.canon) laws first)) ref'
      obtain ⟨zs, rfl⟩ := given_same laws (by rfl) old given
      obtain rfl : base = ty' := Option.some.inj pathTy'
      exact ⟨extended_settled laws cover zs settled pathTy' sel rfl rfl (.inr ⟨par, [], cap, rfl, rfl⟩)
        (by simp [CountedPath, SPath.subscripts]) settled.fixed.noLength rfl, there zs⟩

theorem number_source (wf : S.WellFormed = true) (read : S.readsVal ref = true)
    (mem : tg ∈ S.targetsOf S.nodes.length ref)
    {h : Held} {ty : σ.Ty} (settled : Settled σ S u a.store A tg h ty)
    (content : contentIn (evalAll σ u S) (S.canon ref) = some h) :
    let src := S.rangeSource tg.root (tg.capture.source (S.canon ref))
    (∃ par way g q ks, tg.capture = .element par way ∧ h = .ref q ks ∧
      contentIn (evalAll σ u S) src.ref = some g ∧
      ∃ base, selectedPlace σ a.store (contentIndex (evalAll σ u S)) base g way = some q) ∨
    (tg.capture.below = [] ∧ contentIn (evalAll σ u S) src.ref = some h) := by
  dsimp only [State.rangeSource]
  cases cap : tg.capture <;> try exact .inr ⟨rfl, by
    change contentIn _ (S.canon (S.canon ref)) = _
    rw [canon_of_has wf (has_of_isVal read), content]⟩
  next par way =>
    have has : S.has par = true := (targetsOf_ok (wellFormed_iff.mp wf) _ _ tg mem).operands par (by
      unfold RefTarget.operands
      rw [cap]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
    obtain ⟨q, ks, rfl⟩ := one_place settled.at_ (by rw [cap]; rfl)
    obtain ⟨_, _, _, _, _, _, _, _, _, at_⟩ := targetAt_open settled.at_ settled.fixed.noLength
    rcases at_ with ⟨plain, _⟩ | ⟨saved, _⟩ | ⟨x, y, base, g, elem, _, val, _, first, _⟩
    · rw [cap] at plain
      cases plain
    · rw [cap] at saved
      cases saved
    rw [cap] at elem
    obtain ⟨rfl, rfl⟩ := Capture.element.inj elem
    exact .inl ⟨_, _, g, q, ks, rfl, rfl, by rw [Capture.source, canon_of_has wf has]; exact val, base, first⟩

def PartOrigin (S : State σ) (u : SValuation) (a : ArrivalAt σ) (ref : String) (path : SPath) : Prop :=
  ∃ tg p, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected u (evalAll σ u S)) = [tg] ∧
    (throughPlace σ S u a.store ref tg path = some p ∨
      path = [] ∧ tg.capture ≠ .plain ∧ tg.capture.below = [] ∧
      ∃ ks tr ty, contentIn (evalAll σ u S) (S.canon ref) = some (.ref p ks) ∧
        S.tyOf (S.canon ref) = some tr ∧ σ.referent tr = some ty)

theorem part_origin (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.refPart name ref path t))
    (ordinary : Tracked σ S u a.store A (S.canon ref)) (runs : TracksRun S u a.store A (S.canon ref)) :
    let T := S.perform (.refPart name ref path t)
    PartOrigin S u a ref path ∨ TracksNumber T u b.store A (T.canon name) ∨
      ((∃ h, contentIn (evalAll σ u T) (T.canon name) = some h) ∧ TracksLocal σ T u b.store A (T.canon name)) := by
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, known⟩, _⟩ := parts
  obtain ⟨_, _, _, tg, p, one, place, _⟩ := id taken
  unfold throughReadPlace at place
  rcases orElse_cases place with through | found
  · exact .inl ⟨tg, p, one, .inl through⟩
  dsimp only at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨h, content, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ty, ht, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ver, hv, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨z, number, _⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨tg', mem, one', settled⟩ := tracked_target wf read known ordinary content typed refers
  obtain rfl : tg = tg' := List.singleton_inj.mp (one.symm.trans one')
  have src := number_source (a := a) wf read mem settled content
  rcases (number_shape laws number).2 with ⟨nil, val, _⟩ | ⟨len, es, base, val, _⟩
  · obtain ⟨empty, pathNil⟩ := List.append_eq_nil_iff.mp nil
    obtain rfl : path = [] := List.map_eq_nil_iff.mp pathNil
    have refHeld : ∃ ks, h = .ref z.place ks := by
      rcases src with ⟨par, way, g, q, ks, elem, rfl, old, _, first⟩ | ⟨_, old⟩
      · rw [elem] at empty
        obtain rfl : way = [] := empty
        obtain rfl := Option.some.inj (old.symm.trans val)
        obtain rfl : z.place = q := Option.some.inj first
        exact ⟨ks, rfl⟩
      · exact ⟨_, Option.some.inj (old.symm.trans val)⟩
    obtain ⟨ks, rfl⟩ := refHeld
    refine .inl ⟨tg, z.place, one, .inr ⟨rfl, ?_, empty, ks, tr, ty, content, typed, refers⟩⟩
    intro plain
    obtain ⟨x, k, base, g, hp, hr, _, hty, hb, way⟩ := targetAt_open settled.at_ settled.fixed.noLength
    obtain rfl := Option.some.inj (hv.symm.trans hr)
    rw [hp, hty] at number
    rcases way with ⟨_, _, first⟩ | ⟨saved, _⟩ | ⟨_, _, _, _, elem, _⟩
    · exact plain_not_number laws (stand_of cover hp hv hty hb) first number
    · rw [plain] at saved
      cases saved
    · rw [plain] at elem
      cases elem
  · rcases src with ⟨par, way, g, q, ks, elem, _, old, _, first⟩ | ⟨empty, old⟩
    · obtain rfl := Option.some.inj (old.symm.trans val)
      rw [elem, Capture.below] at len
      cases way with
      | nil => cases first
      | cons hd tail =>
        obtain rfl := (List.cons.inj len).1
        cases first
    rw [empty, List.nil_append] at len
    have eq : path = [.field "len"] := by
      cases path with
      | nil => cases len
      | cons hd tail => cases hd <;> simp [SPath.canonical] at len <;> simp [len]
    subst path
    obtain rfl := Option.some.inj (old.symm.trans val)
    have canon := canon_of_has wf (has_of_isVal read)
    have known' : S.placesKnown (S.canon ref) = true := by
      unfold State.placesKnown
      rw [known_canon S _ canon]
      exact known
    obtain ⟨root, safe⟩ := runs _ _ _ _ _ content typed refers known' tg (by
      rw [targetsOf_canon _ canon, one]; exact List.mem_cons_self)
    rcases root with keyed | own
    · exact .inr (.inl (borrow_known laws wf formed taken one (run_place settled.at_) content settled.at_ keyed safe))
    · exact .inr (.inr (borrow_local laws wf cover formed taken one content
        (by rw [typed, Option.bind_some, refers]) settled own safe))

theorem number_fallback (laws : StateLaws σ) (wf : S.WellFormed = true)
    (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a u) (taken : ActTaken σ S u a b (.refPart name ref path t))
    (output : ActOutput S (.refPart name ref path t) u w)
    (after : CoversUnder σ (S.perform (.refPart name ref path t)) b w)
    (ordinary : Tracked σ S u a.store A (S.canon ref)) (runs : TracksRun S u a.store A (S.canon ref)) :
    let T := S.perform (.refPart name ref path t)
    (Follows σ T w a.store (Reached σ a.store A) (T.canon name) ∧
      (TypedName S u a.store (S.canon ref) → TypedName T w a.store (T.canon name))) ∨
    TracksNumber T u b.store A (T.canon name) ∨
      ((∃ h, contentIn (evalAll σ u T) (T.canon name) = some h) ∧ TracksLocal σ T u b.store A (T.canon name)) := by
  rcases part_origin laws wf formed cover taken ordinary runs with ⟨tg, p, one, step⟩ | number
  · left
    rcases step with through | ⟨rfl, ne, empty, ks, tr, ty, content, typed, refers⟩
    · exact named_refPart_at laws wf formed cover taken output after ordinary ⟨tg, p, one, through⟩
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨_, read⟩, _⟩, _⟩, known⟩, _⟩ := parts
    obtain ⟨tg', _, one', settled⟩ := tracked_target wf read known ordinary content typed refers
    obtain rfl := List.singleton_inj.mp (one.symm.trans one')
    exact ordinary_same laws wf formed cover taken output after one content typed refers settled ne empty
  exact .inr number

end Kernel.DescribeProof.HeldReferences
