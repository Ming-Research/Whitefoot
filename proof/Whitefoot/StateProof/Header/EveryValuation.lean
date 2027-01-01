module

public import Whitefoot.StateProof.Header.Correspondence
public import Whitefoot.StateProof.Writes.Contents
public import Whitefoot.DescribeProof.HeldReferences.Apart
public import Whitefoot.ChapterSettingProof.Layout

/-! # The indices of a selected target at every valuation that covers a visit

A visit's summary says where the selected reference leads, and the known steps
of its path lead there. Two offsets select one slot of a value only where they
are equal, and the elements of a captured range lie apart, so the place fixes
the integer of each index of those steps. A tail the header saved has no index,
and the indices of a target the visit did not select are not fixed. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.SavedPaths

variable {σ : StateSetting}

/-- Two offsets select one slot of a value only where they are equal [TYPE-12]. -/
def SlotOnce (σ : StateSetting) : Prop :=
  ∀ (ty : σ.Ty) (a : Owned) (y z : Int) (k : Nat), (σ.element ty).isSome = true →
    σ.slot ty a y = some k → σ.slot ty a z = some k → y = z

/-- The language's own layouts give each offset its own slot. -/
theorem chapter_slotOnce (I : ChapterInput) : SlotOnce I.chapterSetting := by
  intro ty a y z k elem left right
  change (I.element ty).isSome = true at elem
  change I.slot ty a y = some k at left
  change I.slot ty a z = some k at right
  cases ty with
  | owned t =>
    obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 elem
    exact ChapterInput.slot_injective he left right
  | ref _ => simp [ChapterInput.slot] at left
  | unread _ => simp [ChapterInput.slot] at left

section Walk

variable {idx i j : String → Option Int}

private theorem walk_field {w : Owned} {ty : σ.Ty} {f : String} {rest : SPath} {p : Path} {t : σ.Ty}
    (h : walkPath σ idx w ty (.field f :: rest) = some (p, t)) :
    ∃ k el p', σ.field ty f = some (k, el) ∧ p = k :: p' ∧
      (rest = [] ∨ ∃ w', w.at? [k] = some w' ∧ walkPath σ idx w' el rest = some (p', t)) := by
  unfold walkPath at h
  split at h
  · next k el at_ =>
    split at h
    · next w' part =>
      obtain ⟨⟨p', t'⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact ⟨k, el, p', at_, rfl, .inr ⟨w', part, walk⟩⟩
    · split at h
      · next last =>
        cases h
        exact ⟨k, _, [], at_, rfl, .inl (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 last).1)⟩
      · cases h
  · cases h

private theorem walk_payload {w : Owned} {ty : σ.Ty} {vn f : String} {rest : SPath} {p : Path} {t : σ.Ty}
    (h : walkPath σ idx w ty (.payload vn f :: rest) = some (p, t)) :
    ∃ k el p', σ.payloadField ty vn f = some (k, el) ∧ p = k :: p' ∧
      (rest = [] ∨ ∃ w', w.at? [k] = some w' ∧ walkPath σ idx w' el rest = some (p', t)) := by
  unfold walkPath at h
  split at h
  · next vs k el _ at_ =>
    split at h
    · split at h
      · next w' part =>
        obtain ⟨⟨p', t'⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        exact ⟨k, el, p', at_, rfl, .inr ⟨w', part, walk⟩⟩
      · split at h
        · next last =>
          cases h
          exact ⟨k, _, [], at_, rfl, .inl (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 last).1)⟩
        · cases h
    · cases h
  · cases h

private theorem walk_index {w : Owned} {ty : σ.Ty} {x : String} {rest : SPath} {p : Path} {t : σ.Ty}
    (h : walkPath σ idx w ty (.index x :: rest) = some (p, t)) :
    ∃ el z k p', σ.element ty = some el ∧ idx x = some z ∧ σ.slot ty w z = some k ∧
      p = σ.toRelSetting.slotPath ty k ++ p' ∧
      (rest = [] ∨ ∃ w', w.at? (σ.toRelSetting.slotPath ty k) = some w' ∧
        walkPath σ idx w' el rest = some (p', t)) := by
  unfold walkPath at h
  split at h
  · next el z elem at_ =>
    split at h
    · next k slot =>
      dsimp only at h
      split at h
      · next w' part =>
        obtain ⟨⟨p', t'⟩, walk, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        exact ⟨el, z, k, p', elem, at_, slot, rfl, .inr ⟨w', part, walk⟩⟩
      · split at h
        · next last =>
          cases h
          exact ⟨_, z, k, [], elem, at_, slot, (List.append_nil _).symm,
            .inl (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 last).1)⟩
        · cases h
    · cases h
  · cases h

/-- Two walks of one path to places above the same place read each index alike. -/
theorem walk_once (once : SlotOnce σ) : ∀ (path : SPath) (w : Owned) (ty : σ.Ty) {p q r : Path} {t t' : σ.Ty},
    walkPath σ i w ty path = some (p, t) → walkPath σ j w ty path = some (q, t') → p <+: r → q <+: r →
      ∀ y ∈ path.subscripts, i y = j y
  | [], _, _ => by
    intro _ _ _ _ y mem
    simp [SPath.subscripts] at mem
  | .field f :: rest, w, ty => by
    intro hp hq pr qr y mem
    have mem : y ∈ SPath.subscripts rest := mem
    obtain ⟨k, el, p', at_, rfl, next⟩ := walk_field hp
    obtain ⟨k', el', q', at', rfl, next'⟩ := walk_field hq
    cases at_.symm.trans at'
    rcases next with last | ⟨w', part, walk⟩
    · rw [last] at mem
      simp [SPath.subscripts] at mem
    rcases next' with last | ⟨w'', part', walk'⟩
    · rw [last] at mem
      simp [SPath.subscripts] at mem
    cases part.symm.trans part'
    obtain ⟨a, eq⟩ := pr
    obtain ⟨b, eq'⟩ := qr
    have tails : p' ++ a = q' ++ b := (List.cons.inj (eq.trans eq'.symm)).2
    exact walk_once once rest w' el walk walk' ⟨a, rfl⟩ ⟨b, tails.symm⟩ y mem
  | .payload vn f :: rest, w, ty => by
    intro hp hq pr qr y mem
    have mem : y ∈ SPath.subscripts rest := mem
    obtain ⟨k, el, p', at_, rfl, next⟩ := walk_payload hp
    obtain ⟨k', el', q', at', rfl, next'⟩ := walk_payload hq
    cases at_.symm.trans at'
    rcases next with last | ⟨w', part, walk⟩
    · rw [last] at mem
      simp [SPath.subscripts] at mem
    rcases next' with last | ⟨w'', part', walk'⟩
    · rw [last] at mem
      simp [SPath.subscripts] at mem
    cases part.symm.trans part'
    obtain ⟨a, eq⟩ := pr
    obtain ⟨b, eq'⟩ := qr
    have tails : p' ++ a = q' ++ b := (List.cons.inj (eq.trans eq'.symm)).2
    exact walk_once once rest w' el walk walk' ⟨a, rfl⟩ ⟨b, tails.symm⟩ y mem
  | .index x :: rest, w, ty => by
    intro hp hq pr qr y mem
    obtain ⟨el, z, k, p', elem, at_, slot, rfl, next⟩ := walk_index hp
    obtain ⟨el', z', k', q', elem', at', slot', rfl, next'⟩ := walk_index hq
    cases elem.symm.trans elem'
    obtain ⟨a, eq⟩ := pr
    obtain ⟨b, eq'⟩ := qr
    have both : σ.slotsPath ty ++ (k :: (p' ++ a)) = σ.slotsPath ty ++ (k' :: (q' ++ b)) := by
      have whole := eq.trans eq'.symm
      unfold RelSetting.slotPath at whole
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using whole
    obtain ⟨same, tails⟩ := List.cons.inj (List.append_cancel_left both)
    subst same
    have index : i x = j x :=
      at_.trans ((congrArg some (once ty w z z' k (by rw [elem]; rfl) slot slot')).trans at'.symm)
    rcases List.mem_cons.1 (show y ∈ x :: SPath.subscripts rest from mem) with rfl | mem
    · exact index
    rcases next with last | ⟨w', part, walk⟩
    · rw [last] at mem
      simp [SPath.subscripts] at mem
    rcases next' with last | ⟨w'', part', walk'⟩
    · rw [last] at mem
      simp [SPath.subscripts] at mem
    cases part.symm.trans part'
    exact walk_once once rest w' el walk walk' ⟨a, rfl⟩ ⟨b, tails.symm⟩ y mem

end Walk

section Selected

variable {s : Store} {idx i j : String → Option Int}

/-- The place a path selects below one place. -/
def under (σ : StateSetting) (s : Store) (idx : String → Option Int) (p : Place) (el : σ.Ty) (tail : SPath) :
    Option Place :=
  if tail.isEmpty then some p
  else do
    let w ← ownedAt s p
    let (q, _) ← walkPath σ idx w el tail
    return (⟨p.root, p.path ++ q⟩ : Place)

private theorem under_parts {p q : Place} {el : σ.Ty} {tail : SPath} (h : under σ s idx p el tail = some q) :
    tail = [] ∧ q = p ∨ ∃ w p' t, ownedAt s p = some w ∧ walkPath σ idx w el tail = some (p', t) ∧
      q = ⟨p.root, p.path ++ p'⟩ := by
  unfold under at h
  split at h
  · next none_ =>
    exact .inl ⟨List.isEmpty_iff.1 none_, (Option.some.inj h).symm⟩
  · obtain ⟨w, own, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨p', t⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 h
    exact .inr ⟨w, p', t, own, walk, (Option.some.inj eq).symm⟩

private theorem under_covers {p q z : Place} {el : σ.Ty} {tail : SPath} (h : under σ s idx p el tail = some q)
    (above : q.covers z = true) : p.covers z = true := by
  rcases under_parts h with ⟨_, rfl⟩ | ⟨_, p', _, _, _, rfl⟩
  · exact above
  · obtain ⟨root, pre⟩ := covers_iff.1 above
    exact covers_iff.2 ⟨root, (List.prefix_append _ _).trans pre⟩

private theorem under_once (once : SlotOnce σ) {p q q' z : Place} {el : σ.Ty} {tail : SPath}
    (hp : under σ s i p el tail = some q) (hq : under σ s j p el tail = some q') (above : q.covers z = true)
    (above' : q'.covers z = true) : ∀ y ∈ tail.subscripts, i y = j y := by
  intro y mem
  rcases under_parts hp with ⟨none_, _⟩ | ⟨w, a, _, own, walk, rfl⟩
  · rw [none_] at mem
    simp [SPath.subscripts] at mem
  rcases under_parts hq with ⟨none_, _⟩ | ⟨w', b, _, own', walk', rfl⟩
  · rw [none_] at mem
    simp [SPath.subscripts] at mem
  cases own.symm.trans own'
  obtain ⟨c, eq⟩ := (covers_iff.1 above).2
  obtain ⟨d, eq'⟩ := (covers_iff.1 above').2
  have tails : a ++ c = b ++ d := by
    have whole : p.path ++ (a ++ c) = p.path ++ (b ++ d) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact eq.trans eq'.symm
    exact List.append_cancel_left whole
  exact walk_once once tail w el walk walk' ⟨c, rfl⟩ ⟨d, tails.symm⟩ y mem

private theorem range_parts {ty : σ.Ty} {b : RunBase} {es ks : List Place} {x : String} {rest : SPath} {q : Place}
    (h : selectedPlace σ s idx ty (.range b es ks) (.index x :: rest) = some q) :
    ∃ z el e, idx x = some z ∧ 0 ≤ z ∧ σ.element ty = some el ∧ es[z.toNat]? = some e ∧
      under σ s idx e el rest = some q := by
  unfold selectedPlace at h
  dsimp only at h
  obtain ⟨z, at_, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, checked, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨el, elem, h⟩ := Option.bind_eq_some_iff.1 h
  have pos : 0 ≤ z := Decidable.byContradiction fun no => by
    unfold guard at checked
    rw [ite_eq_right no] at checked
    exact nomatch (show (none : Option Unit) = some _ from checked)
  cases found : es[z.toNat]? with
  | none => simp [derefStep, found] at h
  | some e =>
    refine ⟨z, el, e, at_, pos, elem, found, ?_⟩
    simpa [derefStep, found, under] using h

/-- One path selects places above the same place only by the same integers,
from a place or from a range whose elements lie apart. -/
theorem selected_once (once : SlotOnce σ) {ty : σ.Ty} {g : Held} {path : SPath} {p q z : Place}
    (apart : ∀ b es ks, g = .range b es ks → placesApart es = true)
    (hp : selectedPlace σ s i ty g path = some p) (hq : selectedPlace σ s j ty g path = some q)
    (above : p.covers z = true) (above' : q.covers z = true) : ∀ y ∈ path.subscripts, i y = j y := by
  cases g with
  | owned _ => cases path <;> cases hp
  | ref b _ =>
    exact under_once once (p := b) (el := ty) (tail := path) hp hq above above'
  | range b es ks =>
    cases path with
    | nil => cases hp
    | cons st rest =>
    cases st with
    | field _ => cases hp
    | payload _ _ => cases hp
    | index x =>
      obtain ⟨n, el, e, at_, pos, elem, found, below⟩ := range_parts hp
      obtain ⟨n', el', e', at', pos', elem', found', below'⟩ := range_parts hq
      cases elem.symm.trans elem'
      have number : n.toNat = n'.toNat := placesApart_index (apart b es ks rfl) found found'
        (under_covers below above) (under_covers below' above')
      have same : n = n' := by omega
      subst same
      cases found.symm.trans found'
      intro y mem
      rcases List.mem_cons.1 (show y ∈ x :: SPath.subscripts rest from mem) with rfl | mem
      · exact at_.trans at'.symm
      · exact under_once once below below' above above' y mem

end Selected

/-- The place a reference refers to, or the storage its range is of. -/
def heldAt : Held → Option Place
  | .owned _ => none
  | .ref q _ => some q
  | .range b _ _ => some b

/-- The known steps of a selected target lead to a place above the reference. -/
theorem target_known {S : State σ} {w : SValuation} {s : Store} {t : RefTarget} {x : Held} {ty : σ.Ty}
    (cap : t.capture = .plain ∨ ∃ d, t.capture = .saved d) (at_ : targetAt σ S w s t x ty = true) :
    ∃ p ver u parent z, w.place t.root = some p ∧ S.rootVer t.root = some ver ∧ S.tyOf ver = some u ∧
      parentIn (evalAll σ w S) (S.projectionOf t.root) p = some parent ∧ heldAt x = some z ∧
      (t.path = [] ∨ ∃ q, selectedPlace σ s (contentIndex (evalAll σ w S)) u parent t.path = some q ∧
        q.covers z = true) := by
  obtain ⟨p, ver, u, hp, hr, _, ht, src⟩ :=
    sourceAt_of_targetAt (v' := w) (memo := evalAll σ w S) (tyOf := S.tyOf) at_ (fun _ _ => rfl)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have reach : ∀ {parent : Held} {z q0 : Place}, KnownAt σ (evalAll σ w S) s p u parent t.path q0 →
      q0.covers z = true → (t.path = [] ∨ ∃ q, selectedPlace σ s (contentIndex (evalAll σ w S)) u parent t.path =
        some q ∧ q.covers z = true) := by
    intro parent z q0 known above
    rcases known with ⟨none_, _⟩ | ⟨_, sel⟩
    · exact .inl none_
    · exact .inr ⟨q0, sel, above⟩
  cases x with
  | owned _ => exact src.elim
  | ref q ks =>
    rcases src with ⟨_, _, parent, par, sel⟩ | ⟨_, _, _, parent, par, ⟨q0, known, above⟩, _⟩ |
      ⟨_, _, _, _, parent, par, number⟩ | ⟨_, _, _, _, elem, _⟩
    · exact ⟨p, ver, u, parent, q, hp, hr, ht, par, rfl, .inr ⟨q, sel, covers_self q⟩⟩
    · exact ⟨p, ver, u, parent, q, hp, hr, ht, par, rfl, reach known above⟩
    · obtain ⟨q0, known, above⟩ := knownAt_of (b := q) (memo' := evalAll σ w S) (fun _ _ => rfl)
        (option_any_mono (fun _ to_ => DescribeProof.HeldReferences.number_covers to_) number)
      exact ⟨p, ver, u, parent, q, hp, hr, ht, par, rfl, reach known above⟩
    · rcases cap with cap | ⟨_, cap⟩ <;> · rw [cap] at elem; cases elem
  | range b es ks =>
    obtain ⟨_, _, _, parent, par, ⟨q0, known, above⟩, _⟩ := src
    exact ⟨p, ver, u, parent, b, hp, hr, ht, par, rfl, reach known above⟩

/-- A captured range's reference is what the entry store holds at its
parameter, whichever valuation covers the arrival, and its elements lie apart. -/
theorem parent_once {S : State σ} {a : ArrivalAt σ} {w w' : SValuation} (rooted : S.formalsRooted = true)
    (cover : CoversUnder σ S a w) (cover' : CoversUnder σ S a w') {r ver : String} (at_ : S.rootVer r = some ver)
    (p : Place) :
    parentIn (evalAll σ w' S) (S.projectionOf r) p = parentIn (evalAll σ w S) (S.projectionOf r) p ∧
      ∀ b es ks, parentIn (evalAll σ w S) (S.projectionOf r) p = some (.range b es ks) → placesApart es = true := by
  cases proj : S.projectionOf r with
  | none =>
    refine ⟨rfl, fun b es ks eq => ?_⟩
    cases eq
  | some c =>
    obtain ⟨d, formal, _, rfl⟩ := projection_formal proj
    have mem := mem_of_lookup _ at_
    obtain ⟨_, x, _, _, content, held, typed⟩ := DescribeProof.HeldReferences.formal_captured cover mem formal
    obtain ⟨_, x', _, _, content', held', _⟩ := DescribeProof.HeldReferences.formal_captured cover' mem formal
    have entry := (Writes.parameters_held cover rooted mem formal d.parameter List.mem_cons_self).2
    have entry' := (Writes.parameters_held cover' rooted mem formal d.parameter List.mem_cons_self).2
    have same : x' = x := Option.some.inj (held'.symm.trans (entry'.symm.trans (entry.trans held)))
    subst same
    refine ⟨content'.trans content.symm, fun b es ks eq => ?_⟩
    obtain rfl := Option.some.inj (content.symm.trans eq)
    simp only [captureTyped, Bool.and_eq_true] at typed
    exact typed.1.1.2

/-- Two valuations that cover an arrival and lead one target to the same
reference give each index of its known steps the same integer. -/
theorem target_once (once : SlotOnce σ) {S : State σ} {a : ArrivalAt σ} {w w' : SValuation}
    (rooted : S.formalsRooted = true) (cover : CoversUnder σ S a w) (cover' : CoversUnder σ S a w') {s : Store}
    {t : RefTarget} {x : Held} {ty : σ.Ty} (cap : t.capture = .plain ∨ ∃ d, t.capture = .saved d)
    (here : targetAt σ S w s t x ty = true) (there : targetAt σ S w' s t x ty = true) :
    ∀ y ∈ t.path.subscripts, contentIndex (evalAll σ w' S) y = contentIndex (evalAll σ w S) y := by
  obtain ⟨p, ver, u, parent, z, hp, hr, ht, par, hz, known⟩ := target_known cap here
  obtain ⟨p', ver', u', parent', z', hp', hr', ht', par', hz', known'⟩ := target_known cap there
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have place : w'.place = w.place := cover'.2.1.trans cover.2.1.symm
  rw [place] at hp'
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain ⟨same, apart⟩ := parent_once rooted cover cover' hr p
  obtain rfl := Option.some.inj (par.symm.trans (same.symm.trans par'))
  intro y mem
  rcases known with none_ | ⟨q, sel, above⟩
  · rw [none_] at mem
    simp [SPath.subscripts] at mem
  rcases known' with none_ | ⟨q', sel', above'⟩
  · rw [none_] at mem
    simp [SPath.subscripts] at mem
  exact selected_once once (fun b es ks eq => apart b es ks (eq ▸ par)) sel' sel above' above y mem

section Visit

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T} {b : Body T} {pr : Nat → Query T → Bool}
  {j : Nat} {heads : Nat → Option String} {input : AState T} {E I : State σ} {h : HeaderInfo}
  {nexts : List (State σ)} {a0 a : ArrivalAt σ} {v0 v w₀ w : SValuation} {g : Holder T} {act : ActId}

/-- Every valuation that covers the visit and has its summary gives the
selected target the integers the incoming edge recorded. -/
theorem every_valuation (once : SlotOnce σ) (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v w₀) (K : InputSelects I a v)
    (rooted : (headerSummaries E h).formalsRooted = true)
    (cover₀ : CoversUnder σ (headerSummaries E h) a w₀) (from₀ : SummaryFrom σ E I h v w₀ a)
    (cover : CoversUnder σ (headerSummaries E h) a w) (from_ : SummaryFrom σ E I h v w a)
    (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true)
    (hp : a.place g.name = some (Place.binding act g.name))
    (valid : σ.refValid a.history (Place.binding act g.name).root = true) :
    ∃ t u, incomingTargets I v g.name = [t] ∧
      ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName g.name)).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [u] ∧
      ∀ x y, (x, y) ∈ u.path.subscripts.zip t.path.subscripts → ∃ z,
        contentIndex (evalAll σ v I) y = some z ∧ contentIndex (evalAll σ w (headerSummaries E h)) x = some z := by
  obtain ⟨ls, d, t, _, _, _, hr, _, one, _, _, _, _, _, _, pick₀, _, records⟩ := selected read A K from₀ mem req hp valid
  obtain ⟨x, t₀, ty, store, _, leads₀, one₀, _, _, refTy, named, referent, _⟩ :=
    Identities.selected_target from₀.1 hr hp valid
  obtain ⟨x', t', ty', store', _, leads, one', _, _, refTy', named', referent', _⟩ :=
    Identities.selected_target from_.1 hr hp valid
  obtain rfl := Option.some.inj (store.symm.trans store')
  obtain rfl := Option.some.inj (named.symm.trans named')
  obtain rfl := Option.some.inj (referent.symm.trans referent')
  obtain rfl := List.singleton_inj.1 (one₀.symm.trans pick₀)
  have pick : ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName g.name)).filter
      (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [h.target (headerBases E h) g.name d] :=
    (sameSelection A from_ hr).trans pick₀
  obtain rfl := List.singleton_inj.1 (one'.symm.trans pick)
  have cap : (h.target (headerBases E h) g.name d).capture = .plain ∨
      ∃ l, (h.target (headerBases E h) g.name d).capture = .saved l := by
    by_cases shape : d.plain = true
    · exact .inl (by simp [HeaderInfo.target, shape])
    · exact .inr ⟨d, by simp [HeaderInfo.target, shape]⟩
  have same := target_once once rooted cover₀ cover cap leads₀ leads
  refine ⟨t, _, one, pick, fun x y pair => ?_⟩
  obtain ⟨z, left, _, right⟩ := records x y pair
  refine ⟨z, by simp [contentIndex, contentValue, left], ?_⟩
  rw [same x (List.of_mem_zip pair).1]
  simp [contentIndex, contentValue, right]

end Visit

#print axioms every_valuation
#print axioms chapter_slotOnce

end Kernel.HeaderPaths
