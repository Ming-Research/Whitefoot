module

public import Whitefoot.DescribeProof.Expressions.LaterReads
public import Whitefoot.DescribeProof.HeldReferences.Put
public import Whitefoot.DescribeProof.SavedPlaces.Written
public import Whitefoot.DescribeProof.HeldReferences.WriteTyped
public import Whitefoot.DescribeProof.Expressions.ThroughFound
public import Whitefoot.DescribeProof.Expressions.StaysFound
public import Whitefoot.DescribeProof.Expressions.ReadsFound
public import Whitefoot.DescribeProof.HeldReferences.Resolved

/-!
# The second selection across the first write [OP-11]

The physical selection uses the saved subscripts and the new store. Its
agreement with the version and the location check are separate obligations.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {s u : Store}
  {A : Place → σ.Ty → Prop} {tg : RefTarget} {g : Held} {ty : σ.Ty} {p q : Place}

/-- A typed write strictly below an array begins with a complete slot
step. If it covers an element of that array, it is that element. -/
theorem exchange_slot (laws : StateLaws σ) (al : Aligned σ s A) {tp : σ.Ty}
    (led : HeldReferences.Reached σ s A p tp) {b : Place} (base : HeldReferences.Reached σ s A b ty)
    (elements : (σ.element ty).isSome = true) (below : b.covers p = true) (proper : b ≠ p)
    (i : Nat) (over : p.covers (b.below (σ.toRelSetting.slotPath ty i)) = true) :
    p = b.below (σ.toRelSetting.slotPath ty i) := by
  obtain ⟨d, rfl, way⟩ := aligned_reached laws al _ _ _ _ base led below
  rcases ReferencesSelect.leads_first way with ⟨rfl, _⟩ | ⟨step, tail, mid, rfl, first, _⟩
  · exact absurd (by simp [Place.below]) proper
  obtain ⟨j, rfl, _⟩ := ReferencesSelect.typeStep_slot laws first elements
  have pre := (covers_iff.1 over).2
  have same := pre.eq_of_length (Nat.le_antisymm pre.length_le (by
    simp only [Place.below, RelSetting.slotPath, List.length_append, List.length_singleton]
    omega))
  exact congrArg (fun d => (⟨b.root, d⟩ : Place)) same

/-- For a single referent OP-11 suffices. For a run the first write
cannot cover the base because a proper element covers the second place.
Only a write strictly between the base and another element remains. -/
theorem exchange_spares (settled : HeldReferences.Settled σ S v s A tg g ty)
    {idx : String → Option Int} {path : SPath} (sel : selectedPlace σ s idx ty g path = some q)
    (safe : p.covers q = true → p = q)
    (between : ∀ b es ks, g = .range b es ks → b.toPlace.covers p = true → b.toPlace ≠ p →
      ∀ x ∈ es, p.covers x = true → p = x) (y : Held) : Spares p (some y) (some g) := by
  obtain ⟨e, shape, above⟩ := selected_below sel
  have keeps := spared_above safe above
  rcases shape with ⟨ks, rfl⟩ | ⟨b, es, ks, rfl, mem⟩
  · refine ⟨?_, (by intro _ _ _ eq; cases eq), ?_, by intro h; cases h⟩
    · intro h eq x hx
      cases eq
      rw [List.mem_singleton.1 (show x ∈ [e] from hx)]
      exact keeps
    · intro h eq x hx
      cases eq
      rw [List.mem_singleton.1 (show x ∈ [e] from hx)]
      exact keeps
  · obtain ⟨_, _, _, _, run⟩ := targetAt_run settled.at_
    have off : p.covers b.toPlace = false := by
      refine Bool.eq_false_iff.2 fun over => ?_
      have base := (run.each e mem).1
      have eq := keeps (covers_through over base)
      exact settled.fixed.proper b es ks rfl e mem (covers_antisymm base (eq ▸ over))
    refine ⟨?_, ?_, ?_, by intro h; cases h⟩
    · intro h eq x hx over
      cases eq
      rw [List.mem_singleton.1 (show x ∈ [b.toPlace] from hx), off] at over
      cases over
    · rintro _ _ _ eq
      cases eq
      exact off
    · intro h eq x hx over
      cases eq
      rcases covers_comparable (run.each x hx).1 over with below | high
      · exact between b es ks rfl below (by intro eq; subst p; rw [covers_self] at off; cases off) x hx over
      · rw [off] at high
        cases high

/-- The first write preserves the selected target and the physical walk
even when the selected place itself is overwritten. -/
theorem exchange_selected (laws : StateLaws σ) (al : Aligned σ s A) {tp : σ.Ty} (led : HeldReferences.Reached σ s A p tp)
    {y : Held} (put : s.put p (some y) = some u) (safe : p.covers q = true → p = q)
    {a : ArrivalAt σ} {root old : String} {base : σ.Ty} {start : Place} {steps : Path}
    (wf : S.WellFormed = true) (write : Writes.Wrote S T a w root old base start p steps (some y))
    (memo : evalAll σ w S = evalAll σ v S) (same : w.place = v.place) (took : w.took = v.took)
    {ref : String} {path : SPath}
    (only : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg])
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (settled : HeldReferences.Settled σ S v s A tg g ty)
    (sel : selectedPlace σ s (contentIndex (evalAll σ v S)) ty g (path.canonical S.canon) = some q)
    (version : (if tg.capture == .plain then placeAtPath σ T w tg.root (tg.path ++ path.canonical T.canon)
      else (rangeAddress σ T w (T.rangeSource tg.root (tg.capture.source (T.canon ref)))
        (tg.capture.below ++ path.canonical T.canon)).map Prod.fst) = some q)
    (within : (tg.capture == .plain || heldWithin σ T w tg (tg.capture.source (T.canon ref))) = true) :
    (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg] ∧
      throughPlace σ T w u ref tg path = some q := by
  have carry : Carried S T v w :=
    ⟨wf, write.wf.wellFormed, write.rooted.adds, write.rooted.known, fun _ _ => by rw [write.rooted.canon],
      fun _ _ => by rw [memo], took, same⟩
  have known := known_of_content content
  obtain ⟨_, typed, _⟩ := Option.bind_eq_some_iff.1 type
  have has_ := has_of_tyOf typed
  obtain ⟨names, indices⟩ := known_subscripts (selectedPlace_indexed sel)
  have canon : path.canonical T.canon = path.canonical S.canon :=
    canonical_alike path fun x hx => carry.names x (names x hx)
  have one := (filter_carried carry known has_).trans only
  have chosen := (List.mem_filter.1 (show tg ∈
      (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) by
    rw [one]
    exact List.mem_singleton_self _)).2
  refine ⟨one, through_ways chosen (h := g) (rty := ty) ?_ ?_ ?_ version within⟩
  · rw [carry.names ref known, carry.content has_]
    exact content
  · rw [carry.names ref known, carry.type has_]
    exact type
  · rw [canon, selectedPlace_congr fun x hx => carry.index (indices x hx)]
    exact source_kept laws al led put sel (fun _ x hx _ => settled.places x hx) safe (fun h => nomatch h)

/-- A projection from a named parent in a range formation retains
its physical base and uses only slots of that parent. -/
theorem exchange_interval (laws : StateLaws σ) {a c : ArrivalAt σ}
    {name len root lo hi parent : String} {path : SPath} {mode : RangeMode} {extent : Term}
    (taken : ActTaken σ S v a c (.formRange name len root path ty (.interval mode lo hi (some parent)) extent))
    {b : RunBase} {es ks : List Place} (own : v.own name = some (.range b es ks)) :
    ∃ original keys, contentIn (evalAll σ v S) (S.canon parent) = some (.range b original keys) ∧
      ∀ x ∈ es, x ∈ original := by
  obtain ⟨_, _, _, _, _, _, _, cells, _, _, _, _, _, selection, value, _⟩ := rangeAt_parts taken.2.2.1
  obtain ⟨b', slots, keys, rfl, run⟩ := selectionAt_run laws cells (fun h => by cases h) selection
  rw [own] at value
  cases value
  obtain ⟨original, ks', _, _, found, _, _, _, _, _, sub⟩ := run
  refine ⟨original, ks', found, ?_⟩
  rw [sub]
  exact fun _ mem => List.mem_of_mem_drop (List.mem_of_mem_take mem)

/-- A slice through a reference either retains the original slot list
as a parent or obtains its physical slots directly from the act. -/
theorem exchange_slice (laws : StateLaws σ) {a c : ArrivalAt σ}
    {name len ref lo hi : String} {mode : RangeMode} {extent : Term}
    (taken : ActTaken σ S v a c (.slice name len ref mode lo hi ty extent))
    {b : RunBase} {es ks : List Place} (own : v.own name = some (.range b es ks)) :
    (∃ original, contentIn (evalAll σ v S) (S.canon ref) = some (.range b original ks) ∧
      ∀ x ∈ es, x ∈ original) ∨
    TakesSlots σ ((S.tyOf (S.canon ref)).bind σ.referent) (some ty) (some (.range b es ks)) := by
  obtain ⟨_, _, slice, direct⟩ := taken
  unfold sliceAt at slice
  dsimp only at slice
  split at slice
  · next target base slots keys _ part =>
    obtain ⟨_, cells, part⟩ := Option.bind_eq_some_iff.1 part
    simp only [Bool.and_eq_true] at slice
    have eq := own.symm.trans (sameHeld_eq slice.1.2)
    cases eq
    obtain ⟨_, _, _, _, _, eq, _, _, _, _, source⟩ := runPartOf_parts laws cells part
    cases eq
    rcases source with ⟨original, found, _, sub⟩ | ⟨found, _⟩
    · left
      refine ⟨original, found, ?_⟩
      rw [sub]
      exact fun _ mem => List.mem_of_mem_drop (List.mem_of_mem_take mem)
    · right
      rw [← own]
      exact (direct (by intro _ _ _; rw [found]; simp)).1
  · cases slice

/-- Use the physical array type of the original capture. A projection
can retain a subset of its slots without retaining their ordinals. -/
theorem exchange_run_spares (laws : StateLaws σ) (al : Aligned σ s A)
    {tp array : σ.Ty} (led : HeldReferences.Reached σ s A p tp)
    {b : RunBase} {es ks original keys : List Place} {tr : σ.Ty}
    (base : HeldReferences.Reached σ s A b.toPlace array)
    (slots : TakesSlots σ (some array) (some tr) (some (.range b original keys)))
    (subset : ∀ e ∈ es, e ∈ original)
    (settled : HeldReferences.Settled σ S v s A tg (.range b es ks) ty)
    {idx : String → Option Int} {path : SPath}
    (sel : selectedPlace σ s idx ty (.range b es ks) path = some q)
    (safe : p.covers q = true → p = q) (y : Held) :
    Spares p (some y) (some (.range b es ks)) := by
  obtain ⟨arr, el, base', xs, ks', ha, element, _, eq, each⟩ := slots
  cases ha
  cases eq
  refine exchange_spares settled sel safe ?_ y
  rintro _ _ _ eq below proper x mem over
  cases eq
  obtain ⟨k, rfl⟩ := each x (subset x mem)
  exact exchange_slot laws al led base (by rw [element]; rfl) below proper k over

/-- The support of a keyed selection also contains the key places.
The slot argument alone protects only the targets and the run base. -/
theorem exchange_not_ended {y : Held} (spared : Spares p (some y) (some g))
    (keys : ∀ x ∈ g.selectors, p.covers x = false) : g.endedBy (.write p) = false := by
  have protect : ∀ x ∈ heldPlaces g, invalidates machineRel (.write p) x = false := by
    intro x mem
    refine Bool.eq_false_iff.2 fun bad => ?_
    simp only [invalidates, machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at bad
    have eq := spared.held g rfl x mem (covers_iff.2 ⟨bad.1.1.symm, bad.2⟩)
    exact (Nat.ne_of_lt bad.1.2) (congrArg (fun z : Place => z.path.length) eq)
  unfold Held.endedBy
  refine Bool.or_eq_false_iff.2 ⟨?_, ?_⟩
  · refine Bool.eq_false_iff.2 fun bad => ?_
    obtain ⟨x, hx, hit⟩ := List.any_eq_true.1 bad
    exact absurd hit (Bool.eq_false_iff.1 (protect x (by cases g <;> exact hx)))
  · change g.support.places.any (rangePathEnds (.write p)) = false
    refine Bool.eq_false_iff.2 fun bad => ?_
    obtain ⟨x, hx, hit⟩ := List.any_eq_true.1 bad
    change p.covers x = true at hit
    rcases List.mem_append.1 hx with base | key
    · cases g with
      | range b es ks =>
        have same : x = b.toPlace := List.mem_singleton.1 base
        rw [same, spared.run b es ks rfl] at hit
        cases hit
      | _ => cases base
    · exact absurd hit (Bool.eq_false_iff.1 (keys x key))

/-- A write covering a selector rules out the next through-write
when the reference has just its original binding. Equality or separation
of the two destinations alone does not address this guard. -/
theorem exchange_selector_blocks {a b : ArrivalAt σ} {r ver ref : String} {y : Held}
    (history : historyAfter S a b p (some y) (.write p) = true)
    (mem : (r, ver) ∈ S.roots) (loc : a.place r = some q) (off : q ≠ p)
    (held : a.store.get? q = some g) (targets : g.targets.isSome = true)
    (holder : T.holdersOf ref = [(r, ver)]) (same : b.place = a.place)
    {key : Place} (selector : key ∈ g.selectors) (hit : p.covers key = true) :
    ∀ z, referenceValid T b z ref ≠ true := by
  intro z valid
  have nonempty : T.holdersOf ref ≠ [] := by rw [holder]; simp
  rcases Bool.or_eq_true_iff.1 valid with live | temp
  · obtain ⟨x, hx, pos, at_, still, _⟩ := heldReferenceValid_source live nonempty
    rw [holder, List.mem_singleton] at hx
    subst x
    change b.place r = some pos at at_
    rw [same, loc] at at_
    cases Option.some.inj at_
    have kept := (HeldReferences.valid_kept (Bool.and_eq_true_iff.1 history).1 mem loc
      (by simpa using off) held targets still).2
    have support : key ∈ g.support.places := List.mem_append_right _ selector
    have ended : g.support.endedBy (.write p) = true := List.any_eq_true.2 ⟨key, support, hit⟩
    rw [Held.endedBy, ended, Bool.or_true] at kept
    cases kept
  · exact nonempty (temporary_unheld (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 temp).1).1)

/-- Specialize the obstruction to the two successive write acts. The
first act determines the history and the placement at the second cut.
The two acts can use different supplies of fresh values. -/
theorem exchange_selector_pair {a b c : ArrivalAt σ} {r ver ref root x y first last : String}
    (left : ActTaken σ S v a b (.write root [] (.value y) first))
    (dest : placeUnder σ S v root [] = some p)
    (mem : (r, ver) ∈ S.roots) (loc : a.place r = some q) (off : q ≠ p)
    (held : a.store.get? q = some g) (targets : g.targets.isSome = true)
    (holder : (S.perform (.write root [] (.value y) first)).holdersOf ref = [(r, ver)])
    {key : Place} (selector : key ∈ g.selectors) (hit : p.covers key = true)
    (path : SPath) :
    (¬ WriteStands (S.perform (.write root [] (.value y) first)) w b (.through ref path (.value x) last)) ∧
    (¬ ActTaken σ (S.perform (.write root [] (.value y) first)) w b c (.through ref path (.value x) last)) := by
  obtain ⟨_, h, _, found, gives, _, same, _, _, _, history, _⟩ := left
  cases Option.some.inj (found.symm.trans dest)
  obtain ⟨value, eq⟩ := Option.isSome_iff_exists.1 gives.2
  rw [eq] at history
  have blocked := exchange_selector_blocks history mem loc off held targets holder same.2.1 selector hit w
  constructor
  · rintro ⟨_, valid, _⟩
    exact blocked valid
  · rintro ⟨_, _, _, _, _, _, valid, _⟩
    exact blocked valid

/-- For an unchanged holder use the actual history of the first
write, including the selectors of the second operand. -/
theorem exchange_holder {a b : ArrivalAt σ} {r ver ref : String} {y : Held}
    (history : historyAfter S a b p (some y) (.write p) = true)
    (mem : (r, ver) ∈ S.roots) (loc : a.place r = some q) (off : q ≠ p)
    (held : a.store.get? q = some g) (targets : g.targets.isSome = true)
    (valid : σ.refValid a.history q.root = true)
    (spared : Spares p (some y) (some g)) (keys : ∀ x ∈ g.selectors, p.covers x = false)
    (holder : (r, ver) ∈ T.holdersOf ref) (same : b.place = a.place)
    (stored : b.store.get? q = some g) (content : contentIn (evalAll σ w T) (T.canon ref) = some g) :
    referenceValid T b w ref = true := by
  have test := List.all_eq_true.1 (Bool.and_eq_true_iff.1 history).1 (r, ver) mem
  have present : g.targets.isNone = false := by
    cases h : g.targets with
    | none => rw [h] at targets; cases targets
    | some _ => rfl
  have now : σ.refValid b.history q.root = true := by
    simpa [loc, off, held, present, valid, exchange_not_ended spared keys] using test
  have live : (T.holdersOf ref).isEmpty = false := by
    cases hs : T.holdersOf ref with
    | nil => rw [hs] at holder; cases holder
    | cons => rfl
  refine Bool.or_eq_true_iff.2 (.inl ?_)
  unfold heldReferenceValid validReferenceSource
  dsimp only
  simp only [live, Bool.false_eq_true, ite_false]
  refine List.any_eq_true.2 ⟨(r, ver), holder, ?_⟩
  simp [same, loc, now, stored, content, sameHeld_self]

open SavedPlaces

/-- Carry the saved name itself. No lookup in the list of names made
since the last write is available at the second write. -/
theorem exchange_named (laws : StateLaws σ) {a b : ArrivalAt σ} {ref root old : String}
    {base : σ.Ty} {start : Place} {steps : Path} {y : Held}
    (wf : S.WellFormed = true) (write : Writes.Wrote S T a w root old base start p steps (some y))
    (keeps : KeepsInputs S v w) (same : w.place = v.place)
    (cover : CoversUnder σ S a w) (after : CoversUnder σ T b w)
    (caps : Captured S v a) (capsT : Captured T w b)
    (put : a.store.put p (some y) = some b.store) (has_ : S.has (S.canon ref) = true)
    (spared : Spares p (some y) (some g)) (there : ReferentThere σ b.store ty g)
    (named : NamedReference S v a (S.canon ref) tg.root g (S.locationsOf tg (S.canon ref)))
    (content : contentIn (evalAll σ w T) (T.canon ref) = some g) (ordinary : tg.entriesLength = false) :
    heldWithin σ T w tg ref = true := by
  have saved := (named.quiet wf wf (.refl S) keeps same has_).wrote wf write cover after
    (caps.quiet wf wf (.refl S) keeps) capsT put has_ spared there
  have next : NamedReference T w b (T.canon ref) tg.root g (T.locationsOf tg (T.canon ref)) := by
    rw [write.rooted.canon]
    exact saved
  exact next.heldWithin laws content ordinary

/-- Recover the value clause of a temporary from the post-write
referent, for every typed place including all the slots of a run. -/
theorem exchange_temporary {b : ArrivalAt σ} {ref : String} {tr : σ.Ty}
    (content : contentIn (evalAll σ w T) (T.canon ref) = some g)
    (typed : T.tyOf (T.canon ref) = some tr) (refer : σ.referent tr = some ty)
    (one : (T.targetsOf T.nodes.length ref).filter (RefTarget.selected w (evalAll σ w T)) = [tg])
    (settled : HeldReferences.Settled σ T w b.store A tg g ty) (kept : InputsKept T tg.cond)
    (there : ReferentThere σ b.store ty g)
    (paths : ∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootSpots σ T w b tg.root, LedFrom σ b.store u.1 u.2 x.1 x.2) :
    TemporaryResolves σ T w b ref := by
  intro _ h t el value type refers
  cases Option.some.inj (value.symm.trans content)
  cases Option.some.inj (type.symm.trans typed)
  cases Option.some.inj (refers.symm.trans refer)
  refine ⟨tg, one, settled.at_, kept, fun x mem => ⟨?_, paths x mem⟩⟩
  obtain ⟨value, got, _⟩ := there_value there x mem
  exact Option.isSome_iff_exists.2 ⟨value, got⟩

end Kernel.DescribeProof
