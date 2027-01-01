module

public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.DescribeProof.Expressions.TakenApart
public import Whitefoot.DescribeProof.Forms.Holes

/-!
# No operand reads a part an earlier one took (part L8, #2122)

`EventCut.operands_apart` and `EventCut.update_apart` speak of the places that
the operands of one event took. The first row of a statement that moves a part
takes each such part in an event of its own, so its later operands belong to
later events.

A consumption of a proper part ends its whole owner [OWN-17]: the owner is not
live after the event (`moved_dead`), and no later event of the node gives it a
value again (`releasesBeforeReuse`), so it is not live before any of them
(`stays_dead`). The judgment of a place asks that each owner it uses is live,
so no access of a later event is in the owner (`event_off`). With the lemmas on
one event this gives that no read or consumption of a row overlaps a proper part
that the row took before (`parts_apart`), where the row writes whole bindings
only. The premise leaves out the row of an end take, which writes the list's
length after it takes the last element.
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## Operands that take a part -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty}

/-- A consumption of an event with others after it is that of a moved operand,
but for the element an end take removes. -/
theorem consumed_operand {k : Nat} {e : Ev Ty} {s : SAccess Ty} (mem : s ∈ evAccesses kw c a k e)
    (kind : s.kind = .consume) (ends : e.endsStep = false) (nopop : ∀ b x, e ≠ .pop b x) :
    ∃ p, Leaf.use p .move ∈ e.operands ∧ s.locs = resolve a p := by
  have res : ∀ {b : AState Ty} {p : RPlace Ty}, s ∈ resolveAccesses kw c b p → False := fun h => by
    rw [resolveAccesses_read h] at kind
    cases kind
  have val : ∀ {b : AState Ty} {p : RPlace Ty}, s ∈ valueRead kw c b p → False := fun h => by
    rw [valueRead_read h] at kind
    cases kind
  have leaf : ∀ l, s ∈ leafAccesses kw c a l → ∃ p, l = .use p .move ∧ s.locs = resolve a p := by
    intro l h
    cases l with
    | lit v => cases h
    | use p m =>
      cases m with
      | bare => exact ((List.mem_append.mp h).elim res val).elim
      | move =>
        rcases List.mem_append.mp h with h | h
        · exact (res h).elim
        · exact ⟨p, rfl, by rw [List.mem_singleton.mp h]⟩
  have one : ∀ {t : SAccess Ty}, t.kind ≠ .consume → s ∈ [t] → False := fun no h => by
    rw [List.mem_singleton.mp h] at kind
    exact no kind
  have writes : ∀ {α : Type} (g : α → String) (xs : List α),
      s ∈ xs.map (fun x => (⟨.write, [bindingLoc (g x)], false, none, none⟩ : SAccess Ty)) → False := by
    intro α g xs h
    rw [(whole_map g xs s h).1] at kind
    cases kind
  cases e with
  | init x t =>
    simp only [evAccesses, List.mem_append] at mem
    rcases mem with h | h
    · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
      obtain ⟨p, rfl, locs⟩ := leaf l h
      exact ⟨p, hl, locs⟩
    · exact (one (by simp) h).elim
  | assign p t =>
    simp only [evAccesses, List.mem_append] at mem
    rcases mem with ((h | h) | h) | h
    · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
      obtain ⟨p, rfl, locs⟩ := leaf l h
      exact ⟨p, hl, locs⟩
    · exact (res h).elim
    · split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> cases kind
      · cases h
    · exact (one (by simp) h).elim
  | select l v bs cov =>
    simp only [evAccesses, List.mem_append] at mem
    rcases mem with (h | h) | h
    · obtain ⟨p, rfl, locs⟩ := leaf l h
      exact ⟨p, List.mem_singleton_self _, locs⟩
    · exact (writes (fun x => x.1) bs h).elim
    · split at h
      · exact (writes (coverName k) cov h).elim
      · cases h
  | destructure l bs cov =>
    simp only [evAccesses, List.mem_append] at mem
    rcases mem with (h | h) | h
    · obtain ⟨p, rfl, locs⟩ := leaf l h
      exact ⟨p, List.mem_singleton_self _, locs⟩
    · exact (writes (fun x => x.1) bs h).elim
    · split at h
      · exact (writes (coverName k) cov h).elim
      · cases h
  | call f args ws x tail =>
    simp only [evAccesses] at mem
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp mem
    cases y with
    | ref q => exact (res h).elim
    | own l =>
      obtain ⟨p, rfl, locs⟩ := leaf l h
      exact ⟨p, List.mem_filterMap.mpr ⟨_, hy, rfl⟩, locs⟩
  | pop b x => exact absurd rfl (nopop b x)
  | prepareRef _ => obtain rfl := List.mem_singleton.mp mem; cases kind
  | read p =>
    simp only [evAccesses, List.mem_append] at mem
    exact (mem.elim res val).elim
  | swap p q =>
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (h | h) | rfl | rfl | rfl | rfl
    · exact (res h).elim
    · exact (res h).elim
    all_goals cases kind
  | formRef r p =>
    simp only [evAccesses, List.mem_append] at mem
    exact (mem.elim res (one (by simp))).elim
  | formEntries r m keys i =>
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (h | h) | rfl | rfl
    · exact (res h).elim
    · exact (res h).elim
    all_goals cases kind
  | formRange r b lo hi =>
    simp only [evAccesses] at mem
    split at mem
    · exact ((List.mem_append.mp mem).elim res (one (by simp))).elim
    · cases mem
  | selectRef p v bs =>
    simp only [evAccesses, List.mem_append] at mem
    exact (mem.elim res (writes (fun x => x.1) bs)).elim
  | storeRef => cases mem
  | decide h claim =>
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | rfl | rfl
    · exact (res h).elim
    · cases kind
    · cases claim <;> cases kind
  | _ => exact absurd ends (by simp [Ev.endsStep])

/-- Each operand that a list judged without rejection moves has an owner. -/
theorem leaves_owned (inv : RowOwners.RInv c a) (nodup : a.live.Nodup) {ls : List (Leaf Ty)}
    (rooted : ∀ p m, Leaf.use p m ∈ ls → ∀ z, p.root ≠ .state z) (clean : (useLeaves c a ls).2 = []) {p : RPlace Ty}
    (mem : Leaf.use p .move ∈ ls) : ∃ y, ownRoot c p = some y := by
  refine (operands_all (ls.map .own) (.start inv nodup) ?_ (rs := []) ?_).2 _ (List.mem_map.mpr ⟨_, mem, rfl⟩) p rfl
  · intro x hx q m eq
    obtain ⟨l, hl, same⟩ := List.mem_map.mp hx
    rw [eq] at same
    cases same
    exact rooted q m hl
  · rw [← leaves_args]
    exact clean

/-- What follows a move of a proper part does not write its owner. -/
theorem reuse_tail : ∀ (pre es : List (Ev Ty)), releasesBeforeReuse c (pre ++ es) = true →
    releasesBeforeReuse c es = true
  | [], _, h => h
  | _ :: pre, es, h => by
    rw [List.cons_append, releasesBeforeReuse, Bool.and_eq_true] at h
    exact reuse_tail pre es h.2

theorem reuse_off {e : Ev Ty} {es : List (Ev Ty)} (h : releasesBeforeReuse c (e :: es) = true) {p : RPlace Ty}
    (mem : Leaf.use p .move ∈ e.operands) (steps : p.steps.isEmpty = false) {y : String} (owned : ownRoot c p = some y) :
    ∀ x ∈ e :: es, y ∉ x.valueWrites := by
  rw [releasesBeforeReuse, Bool.and_eq_true] at h
  have one := List.all_eq_true.mp h.1 _ mem
  dsimp only at one
  rw [steps, owned, Bool.false_or, Option.any_some, Bool.not_eq_true'] at one
  intro x hx writes
  exact absurd (List.contains_iff_mem.mpr writes) (List.any_eq_false.mp one x hx)

end Static

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}
  {left right : List (SAccess Ty)} {sa : SAccess Ty} {acc : Access} {value : Option Held}

/-- Each operand that an event with others after it moves has an owner. -/
theorem moves_owned (I : Inside d pre post e) (ends : e.endsStep = false) {p : RPlace Ty}
    (mem : Leaf.use p .move ∈ e.operands) : ∃ y, ownRoot d.context p = some y := by
  have clean := d.clean I.split
  have rooted : ∀ q ∈ e.places, ∀ z, q.root ≠ .state z := by
    intro q hq z hz
    rcases (I.typed.2 q hq).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  cases e with
  | init x s =>
    exact leaves_owned I.inv I.good.liveNodup (fun q m hl => rooted q (source_place hl)) clean mem
  | assign t s =>
    exact leaves_owned I.inv I.good.liveNodup (fun q m hl => rooted q (List.mem_cons_of_mem _ (source_place hl)))
      (FirstEvent.assigned clean).1 mem
  | select l v bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    refine leaves_owned (ls := [l]) I.inv I.good.liveNodup (fun q m hl => rooted q ?_)
      (by simpa [useLeaves] using clean.1) mem
    obtain rfl := List.mem_singleton.mp hl
    exact List.mem_singleton_self _
  | destructure l bs cov =>
    simp only [evStep, List.append_eq_nil_iff] at clean
    refine leaves_owned (ls := [l]) I.inv I.good.liveNodup (fun q m hl => rooted q ?_)
      (by simpa [useLeaves] using clean.1) mem
    obtain rfl := List.mem_singleton.mp hl
    exact List.mem_singleton_self _
  | call f args ws x tail =>
    have ok : (RowEditEvents.argsFrom d.context args (d.after pre) []).2 = [] := by
      simp only [evStep, callStep] at clean
      cases x <;> exact (List.append_eq_nil_iff.mp clean).1
    obtain ⟨y, hy, same⟩ := List.mem_filterMap.mp mem
    cases y with
    | ref q => cases same
    | own l =>
      cases same
      refine (operands_all args (.start I.inv I.good.liveNodup) ?_ ok).2 _ hy p rfl
      rintro x hx q m rfl
      exact rooted q (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hx, rfl⟩))
  | _ => first | (simp [Ev.endsStep] at ends; done) | (simp [Ev.operands] at mem; done)

/-! ## An owner that is not live -/

/-- An owner that is not live after some events, and that none of the next ones
gives a value, is not live after those either. -/
theorem stays_dead (d : RowPart C P Ty) {y : String} : ∀ (mid pre post : List (Ev Ty)),
    d.node.evs = pre ++ mid ++ post → (d.after pre).live.Nodup → y ∉ (d.after pre).live →
      (∀ e ∈ mid, y ∉ e.valueWrites) → y ∉ (d.after (pre ++ mid)).live
  | [], pre, _, _, _, dead, _ => by
    rw [List.append_nil]
    exact dead
  | e :: mid, pre, post, split, nodup, dead, quiet => by
    have clean := d.clean (pre := pre) (e := e) (post := mid ++ post) (by rw [split]; simp)
    have step := Occupancy.live_after_event d.context (d.after pre) nodup e clean
    have next : d.after (pre ++ [e]) = (evStep d.context (d.after pre) e).1 := by simp [RowPart.after]
    have rest := stays_dead d mid (pre ++ [e]) (post := post) (by rw [split]; simp) (by rw [next]; exact step.1)
      (by
        rw [next]
        intro live
        rcases step.2 y live with writes | ⟨before, _⟩
        · exact quiet e List.mem_cons_self writes
        · exact dead before)
      fun x hx => quiet x (List.mem_cons_of_mem _ hx)
    rw [List.append_assoc] at rest
    exact rest

/-- The owner of a proper part that an event moves is not live before a later
event of the node. -/
theorem moved_dead {mid : List (Ev Ty)} {e₀ : Ev Ty} (nodup : (d.after pre).live.Nodup)
    (split : d.node.evs = pre ++ e₀ :: (mid ++ e :: post)) {p : RPlace Ty} (mem : Leaf.use p .move ∈ e₀.operands)
    (steps : p.steps.isEmpty = false) {y : String} (owned : ownRoot d.context p = some y) :
    y ∉ (d.after (pre ++ e₀ :: mid)).live := by
  have formed := d.formed
  unfold nodeFormed at formed
  simp only [Bool.and_eq_true, and_assoc] at formed
  obtain ⟨_, _, _, reuse, _⟩ := formed
  rw [split] at reuse
  have quiet := reuse_off (reuse_tail pre _ reuse) mem steps owned
  have step := Occupancy.live_after_event d.context (d.after pre) nodup e₀ (d.clean split)
  have next : d.after (pre ++ [e₀]) = (evStep d.context (d.after pre) e₀).1 := by simp [RowPart.after]
  have rest := stays_dead d (y := y) mid (pre ++ [e₀]) (post := e :: post) (by rw [split]; simp)
    (by rw [next]; exact step.1)
    (by
      rw [next]
      intro live
      rcases step.2 y live with writes | ⟨_, still⟩
      · exact quiet e₀ List.mem_cons_self writes
      · exact still p mem owned)
    fun x hx => quiet x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  rw [List.append_assoc] at rest
  exact rest

/-- An access that a place makes itself, not through an offset of its own, is
in no owner that is not live before the event. It is one that resolves the
place, or is at the locations of the place. -/
theorem Usable.off_dead_direct {I : Inside d pre post e} {b : AState Ty} {gone left : List String} {K : List Place}
    {p : RPlace Ty} (U : Usable I b gone left K p) {y : String} (own : d.context.body.isOwn y = true)
    (dead : y ∉ (d.after pre).live) {sa : SAccess Ty}
    (at_ : sa ∈ directAccesses d.widths d.context (d.after pre) p ∨
      sa.isWord = false ∧ sa.locs = resolve (d.after pre) p ∧ (holderOf d.context p = none → .deref ∉ p.steps))
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa) :
    acc.place.root ≠ .binding d.f.act y := by
  intro root
  obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc T.matched (by
    rcases at_ with res | ⟨off, _⟩
    · exact OffWord.resolve sa (OffsetReads.direct res)
    · exact off)
  have known := matched_root (d := d) (u := d.store) (I.under inside l hl) conc root
  have gone' : ∀ z ∈ [y], z ∉ b.live := by
    intro z hz live
    rw [List.mem_singleton.mp hz] at live
    exact dead (U.operands.restricts.live y live)
  have captured : ∀ x, Captured d.context p x → x ∉ [y] := by
    intro x cap mem
    have readable := (U.captured x cap).1
    rw [List.mem_singleton.mp mem] at readable
    unfold AState.readable at readable
    rcases Bool.or_eq_true_iff.mp readable with alive | valid
    · exact dead (List.contains_iff_mem.mp alive)
    · obtain ⟨g, found, _⟩ := any_witness valid
      have ref := I.inv.declared g (List.mem_of_find?_eq_some found)
      have name : g.name = y := by simpa using List.find?_some found
      obtain ⟨t, decl⟩ := own_decl own
      rw [name] at ref
      simp [Body.isRef, decl] at ref
  have placed : Placed d.context [y] l := by
    rcases at_ with res | ⟨_, locs, plain⟩
    · by_cases byte : KeyByte sa
      · obtain ⟨k, _, _, ref, locs, _⟩ := byte_place res byte T.held
        have through := ref.holder
        exact U.operands.placed (p := keyPlace k) (q := keyPlace k) I.good gone' (key_ready through (U.keys k ref))
          (fun z => by simp [keyPlace]) (fun none_ => by rw [through] at none_; cases none_) rfl rfl (locs ▸ hl)
      · exact U.operands.reads_placed I.good gone' U.ready U.no_state U.named.direct captured res byte hl
    · exact U.operands.placed I.good gone' U.ready U.no_state plain rfl rfl (locs ▸ hl)
  exact placed.1 y known own (List.mem_singleton_self y)

/-- An access of a place, or of an operand inside one of its offsets, is in no
owner that is not live before the event. -/
theorem Usable.off_dead {I : Inside d pre post e} {b : AState Ty} {gone left : List String} {K : List Place}
    {p : RPlace Ty} (U : Usable I b gone left K p) (inner : ∀ q ∈ p.innerPlaces d.b, Usable I b gone left K q)
    {y : String} (own : d.context.body.isOwn y = true) (dead : y ∉ (d.after pre).live) {sa : SAccess Ty}
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) p ∨
      ∃ kind mark, sa = ⟨kind, resolve (d.after pre) p, mark, some p, none⟩)
    (inside : sa ∈ accs d pre e) {acc : Access} {value : Option Held} (T : Tries d acc value sa) :
    acc.place.root ≠ .binding d.f.act y := by
  rcases at_ with res | itself
  · obtain ⟨q, hq, direct, _⟩ := (Names.resolves res).source
    have V : Usable I b gone left K q := by
      rcases List.mem_cons.mp hq with rfl | h
      · exact U
      · exact inner q h
    refine V.off_dead_direct own dead ?_ inside T
    rcases direct with ⟨res⟩ | ⟨slot, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact .inl res
    · exact .inr ⟨rfl, rfl, direct_plain slot T.held⟩
    · exact .inr ⟨rfl, rfl, Usable.plain T.held⟩
  · obtain ⟨_, _, rfl⟩ := itself
    exact U.off_dead_direct own dead (.inr ⟨rfl, rfl, Usable.plain T.held⟩) inside T

/-- The parts of an event where `Handles` speaks. -/
theorem off_handles (I : Inside d pre post e) {y : String} (own : d.context.body.isOwn y = true)
    (dead : y ∉ (d.after pre).live) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (reads : acc.kind ≠ .write) : Handles d.widths d.context (d.after pre) e left sa (acc.place.root ≠ .binding d.f.act y) where
  words := by
    rintro kind handle claim _ rfl _ root
    have word := (matched_word T.matched rfl).2.1
    rw [Access.off_binding root] at word
    cases word
  writes := by
    rintro ⟨write, _⟩
    exact absurd ((matched_kind T.matched).1.trans write) reads
  operands := by
    intro xs rest right' made clean places inside
    obtain ⟨l, x, r, left', p, hx, before, quiet, hp, at_⟩ := attempted_operand inside
    obtain ⟨b, U, inner⟩ := operand_usable I made clean places eq count hx before quiet hp
    exact U.off_dead (U.nested inner) own dead (at_.imp_right fun ⟨kind, _, same⟩ => ⟨kind, false, same⟩) (by rw [eq]; simp) T
  resolves := fun _ ready parts named reads mem =>
    have U := bare_usable I eq count reads ready parts named
    U.off_dead (U.nested (bare_inner U.operands named)) own dead (.inl mem) (by rw [eq]; simp) T
  takes := by
    rintro _ kind mark _ ready parts named reads rfl
    exact (bare_usable I eq count reads ready parts named).off_dead_direct own dead
      (.inr ⟨rfl, rfl, Usable.plain T.held⟩) (by rw [eq]; simp) T

/-! ## Each kind of event -/

/-- An exchange's reads, and what it writes. -/
theorem swap_handled {p q : RPlace Ty} (I : Inside d pre post (.swap p q))
    (eq : accs d pre (.swap p q) = left ++ sa :: right)
    (_count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (kind : sa.kind ≠ .write)
    {Q : Prop} (H : Handles d.widths d.context (d.after pre) (.swap p q) left sa Q) : Q := by
  obtain ⟨⟨readyp, partsp, namedp, _⟩, ⟨readyq, partsq, namedq, _⟩, _⟩ := exchange_ready I
  have whole : resolveAccesses d.widths d.context (d.after pre) p ++
      (resolveAccesses d.widths d.context (d.after pre) q ++
      [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) =
      left ++ sa :: right := (List.append_assoc _ _ _).symm.trans eq
  rcases resolve_split readyp partsp namedp (l₀ := []) rfl (by simp) whole H with done | ⟨l, before, second⟩
  · exact done
  rcases resolve_split readyq partsq namedq before (fun s hs => resolveAccesses_read hs) second H with
    done | ⟨l', rfl, rest⟩
  · exact done
  have quiet : (∀ s ∈ l', s.kind = .read) → ∀ s ∈ left, s.kind = .read := by
    intro all s hs
    rw [before] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    · exact all s hs
  rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l'⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  · exact H.takes p .read false (by simp) readyp partsp namedp
      (quiet (by simp)) rest.1.symm
  · obtain ⟨rfl, here, _⟩ := rest
    exact H.takes q .read false (by simp) readyq partsq namedq
      (quiet (by simp)) here.symm
  · obtain ⟨_, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · obtain ⟨_, _, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · simp at rest

/-- An access of an end take that writes nothing comes after reads alone. It is
a read of the resolution or of a descriptor word, or takes the last element. -/
theorem pop_handled {b : RPlace Ty} {x : String} {t : Ty} (I : Inside d pre post (.pop b x))
    (ty : d.b.placeTy d.R.tc b = some t) (typed : stepsTyped d.context.tc d.context.body (b.extend [.part t .last]) = true)
    (eq : accs d pre (.pop b x) = left ++ sa :: right)
    (_count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (kind : sa.kind ≠ .write)
    {Q : Prop} (H : Handles d.widths d.context (d.after pre) (.pop b x) left sa Q)
    (last : sa = itsAccess (d.after pre) .consume (b.extend [.part t .last]) → (∀ s ∈ left, s.kind = .read) → Q) : Q := by
  obtain ⟨ready, parts, named, _⟩ := pop_ready I.judged
  have whole := (pop_shape (c := d.context) (a := d.after pre) (x := x) ty d.widths _).symm.trans eq
  rcases resolve_split ready parts named (l₀ := []) rfl (by simp) whole H with done | ⟨l, before, rest⟩
  · exact done
  have quiet : (∀ s ∈ l, s.kind = .read) → ∀ s ∈ left, s.kind = .read := by
    intro all s hs
    rw [before] at hs
    exact (List.mem_append.mp hs).elim (fun hs => resolveAccesses_read hs) (all s)
  have word : ∀ w, itsAccess (d.after pre) .read (b.extend [.measure w]) = sa → (∀ s ∈ l, s.kind = .read) → Q :=
    fun w same all => H.takes (b.extend [.measure w]) .read false (by simp)
      (ready_word ready) (parts_word parts) (named_word named typed) (quiet all)
      same.symm
  rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, l⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
  · exact word _ rest.1 (by simp)
  · obtain ⟨rfl, here, _⟩ := rest
    exact word _ here (by simp)
  · obtain ⟨rfl, rfl, here, _⟩ := rest
    exact word _ here (by simp)
  · obtain ⟨rfl, rfl, rfl, here, _⟩ := rest
    exact last here.symm (quiet (by simp))
  · obtain ⟨_, _, _, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := rest
    exact absurd rfl kind
  · simp at rest

/-- What an assignment reads after its operands, where they took the owners of
those that move. -/
theorem assign_handled {p : RPlace Ty} {s : Src Ty} (I : Inside d pre post (.assign p s))
    (eq : accs d pre (.assign p s) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (kind : sa.kind ≠ .write)
    {Q : Prop} (H : Handles d.widths d.context (d.after pre) (.assign p s) left sa Q)
    (after_ : ∀ {b : AState Ty} {gone : List String}, Usable I b gone gone [] p →
      (∀ q ∈ p.innerPlaces d.b, Usable I b gone gone [] q) →
      (∀ t ∈ left, t.kind ≠ .read → ∃ y ∈ gone, Strikes t y) →
      (sa ∈ resolveAccesses d.widths d.context (d.after pre) p ∨
        ∃ kind mark, sa = ⟨kind, resolve (d.after pre) p, mark, some p, none⟩) → Q) : Q := by
  obtain ⟨clean, places, after, _⟩ := assign_operands I.judged
  obtain ⟨tail, made, first⟩ := assign_shape I
  have accepted := d.clean I.split
  rcases args_split (s.leaves.map .own) _ made clean places eq H with done | ⟨l, before, rest⟩
  · exact done
  have parts : namesPart p = false := by
    have typed := I.typed.1
    simp only [evTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
    exact typed.1
  have rooted : ∀ y ∈ s.leaves.map Arg.own, Rooted y := by
    rintro y hy q m rfl z hz
    rcases (I.typed.2 q (places _ hy q rfl)).root with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [hw] at hz <;> cases hz
  have owns := (operands_all _ (.start I.inv I.good.liveNodup) rooted clean).2
  have struck : (∀ t ∈ l, t.kind = .read) → ∀ t ∈ left, t.kind ≠ .read →
      ∃ y ∈ (s.leaves.map Arg.own).flatMap (takes d.context), Strikes t y := by
    intro reads t ht nonread
    rw [before] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨z, taken, strikes⟩ := operand_strikes ht nonread (owns u hu)
      exact ⟨z, List.mem_flatMap.mpr ⟨u, hu, taken⟩, strikes⟩
    · exact absurd (reads t ht) nonread
  have usable : targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p = .displaces →
      (∀ t ∈ l, t.kind = .read) → Usable I (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1
          ((s.leaves.map Arg.own).flatMap (takes d.context)) ((s.leaves.map Arg.own).flatMap (takes d.context)) [] p ∧
        InnerJudges d.context (d.after pre) (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1
          ((s.leaves.map Arg.own).flatMap (takes d.context)) p := by
    intro judged reads
    have U := (after_usable (more := []) I made clean places eq count before
      (fun t ht nonread => absurd (reads t ht) nonread) (by simp) List.mem_cons_self
      (by rw [← after]; exact ⟨(RowOwners.assign_after accepted).1, fun y hy => RowOwners.displaces_live judged hy⟩)
      (by rw [← after]; exact assign_keys accepted) parts
      (fun sb hsb => List.mem_append_left _ hsb)).1
    rw [List.append_nil] at U
    have check : keyRejection d.context
        (RowEditEvents.argsFrom d.context (s.leaves.map .own) (d.after pre) []).1 p = none := by
      rw [← after]
      exact assign_check accepted
    exact ⟨U, I.judged.inner_after (lead := []) U.operands (by rw [List.nil_append]; exact made oneRead 0)
      List.mem_cons_self check (fun sb hsb => List.mem_append_left _ hsb)⟩
  rcases split_append _ _ rest with ⟨r, inside⟩ | ⟨l', rfl, last⟩
  · have res : sa ∈ resolveAccesses d.widths d.context (d.after pre) p := by rw [inside]; simp
    have reads : ∀ t ∈ l, t.kind = .read := fun t ht => resolveAccesses_read (inside ▸ List.mem_append_left _ ht)
    cases judged : targetJudgment d.context (useLeaves d.context (d.after pre) s.leaves).1 p with
    | rejected r => exact absurd judged ((RowOwners.assign_after accepted).2.1 r)
    | reinit y =>
      -- a whole binding given a value again has no resolution
      exfalso
      have whole := ExitPlaces.reinit_whole judged
      rcases p with ⟨r, steps⟩
      cases r <;> cases steps <;> simp [RPlace.wholeBinding] at whole
      simp [resolveAccesses, resolveWith, writtenSteps, holderOf] at res
    | displaces =>
      obtain ⟨U, inner⟩ := usable judged reads
      exact after_ U (U.nested inner) (struck reads) (.inl res)
  · obtain ⟨rfl, here, judged⟩ := first _ _ _ _ last kind
    have reads : ∀ t ∈ resolveAccesses d.widths d.context (d.after pre) p ++ [], t.kind = .read := by
      intro t ht
      rw [List.append_nil] at ht
      exact resolveAccesses_read ht
    obtain ⟨U, inner⟩ := usable judged reads
    exact after_ U (U.nested inner) (struck reads) (.inr ⟨_, _, here⟩)

/-- An access of an event is in no owner that is not live before it. -/
theorem event_off (ordinary : e.preparedName = none) (I : Inside d pre post e) {y : String} (own : d.context.body.isOwn y = true)
    (dead : y ∉ (d.after pre).live) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (reads : acc.kind ≠ .write) : acc.place.root ≠ .binding d.f.act y := by
  have H := off_handles I own dead eq count T reads
  have kind : sa.kind ≠ .write := fun write => reads ((matched_kind T.matched).1.trans write)
  have mem : sa ∈ accs d pre e := by rw [eq]; simp
  cases e with
  | assign p s => exact assign_handled I eq count kind H fun U inner _ at_ => U.off_dead inner own dead at_ mem T
  | swap p q => exact swap_handled I eq count kind H
  | pop b x =>
    obtain ⟨ready, parts, named, t, ty, typed⟩ := pop_ready I.judged
    refine pop_handled I ty typed eq count kind H fun same quiet => ?_
    subst same
    have U := bare_usable I eq count quiet ready parts named
    intro root
    obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc T.matched rfl
    have through : holderOf d.context (b.extend [.part t .last]) = holderOf d.context b :=
      FirstEvent.holder_extend _ _ _ (by simp)
    have plain : holderOf d.context b = none → .deref ∉ b.steps := fun none_ inside =>
      Usable.plain T.held (through.trans none_) (List.mem_append_left _ inside)
    have placed : Placed d.context [y] l :=
      U.operands.placed I.good (by
        intro z hz
        rw [List.mem_singleton.mp hz]
        exact dead) U.ready U.no_state plain (q := b.extend [.part t .last]) rfl through hl
    exact placed.1 y (matched_root (d := d) (u := d.store) (I.under mem l hl) conc root) own (List.mem_singleton_self y)
  | update p f args ws =>
    have ok := RowShares.update_checked (d.clean I.split)
    have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p ::
        args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
      rw [← eq]
      exact (List.append_assoc _ [targetAccess d.context (d.after pre) p] _).symm
    rcases take_split (FirstEvent.access ok) (no_part ok) (I.typed.2 p List.mem_cons_self) (l₀ := [])
      (by split <;> simp) rfl (by simp) whole H with done | ⟨l₁, before₁, rest⟩
    · exact done
    obtain ⟨l, x, r, left', q, hx, before, quiet, hq, at_⟩ := argument_split before₁ rest
    obtain ⟨b, K, U, inner⟩ : ∃ b K, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) K q ∧
        ∀ u ∈ q.innerPlaces d.b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) K u := by
      by_cases take : targetConsumed d.context p = true
      · obtain ⟨b, a, U, inner, _⟩ := taken_left I take eq count hx before quiet hq at_ T
        exact ⟨b, _, U, inner⟩
      · obtain ⟨b, U, inner⟩ := read_left I take eq count hx before quiet hq
        exact ⟨b, _, U, U.nested inner⟩
    exact U.off_dead inner own dead (at_.imp_right fun ⟨kind, _, same⟩ => ⟨kind, false, same⟩) mem T
  | _ =>
    exact binding_event I.judged ordinary (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) eq H

/-! ## The accesses of one event -/

/-- An access that the row made is its node's at that place. -/
theorem record_at (d : RowPart C P Ty) {i : Nat} {a : Access} (at_ : (RowEvent.accesses d.events)[i]? = some a) :
    ∃ sb s events, (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some sb ∧ a.kind = sb.kind ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a sb = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act events a sb = true := by
  have lt : i < d.made := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨row₂, s₂, acc₂, a', added, next, t, rest, path₂, move, size, eq⟩ := CutRow.cut_at d.path lt
  have same := (CutRow.access_made move eq).1
  rw [size, at_] at same
  obtain rfl := Option.some.inj same
  obtain ⟨sb, _, index, matched, held, kind, _⟩ := CutRow.access_at d path₂ move
  rw [size] at index
  exact ⟨sb, s₂, acc₂, index, kind, matched, held⟩

/-- An access of an event that writes nothing overlaps no place that the event
took before it. -/
theorem event_apart (ordinary : e.preparedName = none) (I : Inside d pre post e) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa)
    (reads : acc.kind ≠ .write) {i : Nat} {a : Access} (low : (RowEvent.accesses I.acc₁).length ≤ i)
    (at_ : (RowEvent.accesses d.events)[i]? = some a) (nonread : a.kind ≠ .read) :
    a.place.overlaps acc.place = false := by
  have kind : sa.kind ≠ .write := fun write => reads ((matched_kind T.matched).1.trans write)
  have mem : sa ∈ accs d pre e := by rw [eq]; simp
  have quiet : (∀ s ∈ left, s.kind = .read) → a.place.overlaps acc.place = false := by
    intro all
    obtain ⟨sb, _, _, index, same, _⟩ := record_at d at_
    exact absurd (same.trans (all sb (I.since eq count low (List.getElem?_eq_some_iff.mp at_).1 index))) nonread
  have H : Handles d.widths d.context (d.after pre) e left sa (a.place.overlaps acc.place = false) := {
    words := fun _ _ _ _ _ all => quiet all
    writes := by
      rintro ⟨write, _⟩
      exact absurd write kind
    operands := fun _ _ _ made clean places inside =>
      operands_apart I made clean places eq count inside T low at_ nonread
    resolves := fun _ _ _ _ all _ => quiet all
    takes := fun _ _ _ _ _ _ _ all _ => quiet all }
  cases e with
  | assign p s =>
    refine assign_handled I eq count kind H fun {_ _} U inner struck here => ?_
    obtain ⟨y, hy, root⟩ := struck_root (fun s high index nonread =>
      struck s (I.since eq count low high index) nonread) at_ nonread
    have own := (U.operands.dead y hy).1
    have away : acc.place.root ≠ .binding d.f.act y := by
      rcases here with res | ⟨kind', mark, same⟩
      · exact U.off_left inner (fun z hz => (U.operands.dead z hz).1) (.inl res) mem T y hy
      · intro at_y
        obtain ⟨_, l, hl, conc⟩ := RowOwners.match_loc T.matched (by rw [same]; rfl)
        have known := matched_root (d := d) (u := d.store) (I.under mem l hl) conc at_y
        subst same
        exact (U.located hl (Usable.plain T.held)).1 y known own hy
    exact ov_overlaps_of_root fun same => away (same.symm.trans root)
  | swap p q => exact swap_handled I eq count kind H
  | pop b x =>
    obtain ⟨_, _, _, t, ty, typed⟩ := pop_ready I.judged
    exact pop_handled I ty typed eq count kind H fun _ all => quiet all
  | update p f args ws =>
    have ok := RowShares.update_checked (d.clean I.split)
    have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p ::
        args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
      rw [← eq]
      exact (List.append_assoc _ [targetAccess d.context (d.after pre) p] _).symm
    rcases take_split (FirstEvent.access ok) (no_part ok) (I.typed.2 p List.mem_cons_self) (l₀ := [])
      (by split <;> simp) rfl (by simp) whole H with done | ⟨l₁, before₁, rest⟩
    · exact done
    exact update_apart I eq count before₁ rest T low at_ nonread
  | _ =>
    exact binding_event I.judged ordinary (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) eq H

/-! ## The events of a row -/

/-- An end take the row is past wrote the length of its list, which is no whole
binding. -/
theorem no_pop {mid : List (Ev Ty)} {b : RPlace Ty} {x : String} (I : Inside d pre post (.pop b x))
    (whole : ∀ w v, RowEvent.access w v ∈ d.events → w.kind = .write → w.place.path = [])
    (past : (nodeAccesses d.widths d.context d.input (pre ++ .pop b x :: mid)).length ≤ d.made) : False := by
  obtain ⟨_, _, _, t, ty, _⟩ := pop_ready I.judged
  have shape := pop_shape (c := d.context) (a := d.after pre) (x := x) ty d.widths pre.length
  have size : (accs d pre (.pop b x)).length = (resolveAccesses d.widths d.context (d.after pre) b).length + 6 := by
    rw [accs, shape]
    simp
  have more : (nodeAccesses d.widths d.context d.input pre).length + (accs d pre (.pop b x)).length ≤
      (nodeAccesses d.widths d.context d.input (pre ++ .pop b x :: mid)).length := by
    unfold nodeAccesses
    rw [nodeAccessesFrom_append, List.length_append, nodeAccessesFrom, List.length_append, Nat.zero_add]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have lt : (nodeAccesses d.widths d.context d.input pre).length +
      ((resolveAccesses d.widths d.context (d.after pre) b).length + 4) < (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = d.made := rfl
    omega
  obtain ⟨w, at_⟩ : ∃ w, (RowEvent.accesses d.events)[(nodeAccesses d.widths d.context d.input pre).length +
      ((resolveAccesses d.widths d.context (d.after pre) b).length + 4)]? = some w := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨sb, s, events, index, kind, _, held⟩ := record_at d at_
  rw [node_at I.split (by omega), accs, shape, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    at index
  obtain rfl : itsAccess (d.after pre) .write (b.extend [.measure Layout.len]) = sb := Option.some.inj index
  obtain ⟨ev, mem, same⟩ := List.mem_filterMap.mp (List.mem_of_getElem? at_)
  cases ev with
  | refBind => cases same
  | access w' v =>
    cases same
    have none_ := whole _ v mem kind
    simp only [accessHeld] at held
    split at held
    · rename_i sel fresh
      have inside := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1
      rcases word_base fresh inside with ⟨q, _, below, _⟩ | ⟨len, _⟩
      · rw [below] at none_
        simp [Place.below] at none_
      · unfold RowEdit.lengthPlace at len
        rw [none_] at len
        cases len
    · cases held

/-- No read or consumption of a row that writes whole bindings overlaps a part
of a binding that the row took before. -/
theorem parts_apart (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (whole : ∀ w v, RowEvent.access w v ∈ d.events → w.kind = .write → w.place.path = [])
    (starts : d.row.attempt d.st.reach = .access acc value) (reads : acc.kind ≠ .write) {x : Access} {v : Option Held}
    (made : RowEvent.access x v ∈ d.events) (kind : x.kind = .consume) (part : x.place.path ≠ []) :
    x.place.overlaps acc.place = false := by
  rcases d.role with ordinary | alone
  case inr =>
    obtain ⟨i, at_⟩ := List.getElem?_of_mem (show x ∈ RowEvent.accesses d.events from
      List.mem_filterMap.mpr ⟨_, made, rfl⟩)
    obtain ⟨sb, _, _, index, same, _⟩ := record_at d at_
    obtain ⟨_, _, _, _, read⟩ := d.prepared_access alone index
    subst read
    cases same.symm.trans kind
  obtain ⟨sa, marked, index, matched, held, stores, _⟩ := d.next starts
  have T : Tries d acc value sa := ⟨starts, marked, matched, held, stores⟩
  obtain ⟨i, at_⟩ := List.getElem?_of_mem (show x ∈ RowEvent.accesses d.events from
    List.mem_filterMap.mpr ⟨_, made, rfl⟩)
  obtain ⟨sb, s₂, _, index₂, kind₂, matched₂, _⟩ := record_at d at_
  have high : i < d.made := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
    nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
  rw [Nat.zero_add] at inside
  have eq : accs d pre e = left ++ sa :: right := inside
  have count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length := count
  have hold := partBoundariesHold C P Ty d named
  obtain ⟨I⟩ := inside_at d headers named states hold split (by omega)
  by_cases low : (RowEvent.accesses I.acc₁).length ≤ i
  · exact event_apart (ordinary e (by rw [split]; simp)) I eq count T reads low at_ (by rw [kind]; simp)
  rw [I.count₁, Nat.not_le] at low
  have here : (nodeAccessesFrom d.widths d.context 0 d.input pre)[i]? = some sb := by
    rw [split] at index₂
    unfold nodeAccesses at index₂ low
    rw [nodeAccessesFrom_append, List.getElem?_append_left low] at index₂
    exact index₂
  obtain ⟨pre₀, e₀, mid, l₀, r₀, split₀, inside₀, count₀⟩ := nodeAccesses_at d.widths d.context pre 0 d.input _ _ here
  rw [Nat.zero_add] at inside₀
  have count₀ : i = (nodeAccesses d.widths d.context d.input pre₀).length + l₀.length := count₀
  have mem : sb ∈ accs d pre₀ e₀ := by
    show sb ∈ evAccesses d.widths d.context (d.after pre₀) pre₀.length e₀
    rw [show evAccesses d.widths d.context (d.after pre₀) pre₀.length e₀ = l₀ ++ sb :: r₀ from inside₀]
    simp
  have ends : e₀.endsStep = false := I.S.goes e₀ (by rw [split₀]; simp)
  have split' : d.node.evs = pre₀ ++ e₀ :: (mid ++ e :: post) := by
    rw [split, split₀]
    simp
  obtain ⟨I₀⟩ := inside_at d headers named states hold split' (by omega)
  have nopop : ∀ b y, e₀ ≠ .pop b y := by
    rintro b y rfl
    exact no_pop I₀ whole (mid := mid) (by rw [← split₀]; omega)
  obtain ⟨p, moved, locs⟩ := consumed_operand mem (kind₂.symm.trans kind) ends nopop
  obtain ⟨y, owned⟩ := moves_owned I₀ ends moved
  have locs : sb.locs = [Loc.path p] := locs.trans (RowEditEvents.resolve_own owned)
  obtain ⟨root, own, direct⟩ := RowOperands.ownRoot_some owned
  have steps : p.steps.isEmpty = false := by
    refine Bool.eq_false_iff.mpr fun empty => part ?_
    obtain ⟨r, steps⟩ := p
    obtain rfl : r = .binding y := root
    obtain rfl : steps = [] := List.isEmpty_iff.mp empty
    rw [at_binding (x := y) matched₂ locs]
    rfl
  have dead := moved_dead I₀.good.liveNodup split' moved steps owned
  rw [← split₀] at dead
  have away := event_off (ordinary e (by rw [split]; simp)) I own dead eq count T reads
  exact ov_overlaps_of_root fun same => away (same.symm.trans (RowShape.path_root matched₂ locs root direct))

end EventCut

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}

/-- The row of a frame of an accepted program keeps clear of the parts it took,
where it writes whole bindings only. -/
theorem operands_apart_row (h : DescribePremises w permits src env entryStart received) (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (whole : ∀ row u acc, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc →
      ∀ x v, RowEvent.access x v ∈ acc → x.kind = .write → x.place.path = []) :
    OperandsApart strand.reach (Code.rowAt (R.code src) f.point f.act) m.store := by
  intro row u acc c added next t path move reads x v made kind part
  obtain ⟨good, run⟩ := row_runs (h.runsAt free reach) ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  obtain ⟨value, starts, _⟩ := move.attempted
  exact EventCut.parts_apart
    (RowPart.ofPrefix good (h.tries free).attempts run point body atNode state path)
    (h.tries free).headers h.ownership.named h.ownership.states (whole row u acc path) starts
    reads made kind part

/-! ## A row that writes whole bindings -/

/-- Each write of the row is to a whole binding. -/
inductive WholeWrites {P : Type} : Row P → Prop
  | outside (why : String) : WholeWrites (.outside why)
  | finish (c : Control P) : WholeWrites (.finish c)
  | read (p : Place) {k : Held → Row P} (rest : ∀ h, WholeWrites (k h)) : WholeWrites (.read p k)
  | consume (p : Place) {k : Held → Row P} (mark : Bool) (rest : ∀ h, WholeWrites (k h)) :
      WholeWrites (.consume p k mark)
  | write (act : ActId) (x : String) (v : Held) {next : Row P} (rest : WholeWrites next) :
      WholeWrites (.write (Place.binding act x) v next)

namespace WholeWrites

variable {P : Type} {r : StrandReach} {start row next : Row P} {initial u t : Store} {acc added : List RowEvent}
  {c : Access}

theorem operands : OperandRelation (fun (x : Row P) (_ : Row P) => WholeWrites x) where
  outside := .outside
  read := fun p _ _ rest => .read p rest
  consume := fun p _ _ mark rest => .consume p mark rest

/-- An access of such a row leaves one, and a write among them is to a whole
binding. -/
theorem advance (plain : r.redirect = []) (whole : WholeWrites row) (move : RowAdvance r row u c added next t) :
    WholeWrites next ∧ ∀ x v, RowEvent.access x v ∈ added → x.kind = .write → x.place.path = [] := by
  cases move with
  | read ha hd hg =>
    subst ha
    cases whole with
    | read _ rest =>
      refine ⟨rest _, fun x v mem write => ?_⟩
      cases List.mem_singleton.1 mem
      cases write
  | consume ha hd hg hp =>
    subst ha
    cases whole with
    | consume _ _ rest =>
      refine ⟨rest _, fun x v mem write => ?_⟩
      cases List.mem_singleton.1 mem
      cases write
  | write ha hd hp =>
    subst ha
    cases whole with
    | write act y _ rest =>
      refine ⟨rest, fun x v mem _ => ?_⟩
      have here : x ∈ RowEvent.accesses (RowEvent.ofWrite _ _ _) := List.mem_filterMap.2 ⟨_, mem, rfl⟩
      rw [(RowAdvance.write (r := r) (next := next) rfl hd hp).one_access] at here
      rw [List.mem_singleton.1 here, plain]
      rfl
  | claim => cases whole

/-- The records of such a row up to any place of it. -/
theorem upto (plain : r.redirect = []) (whole : WholeWrites start) (path : RowPrefix r start initial row u acc) :
    WholeWrites row ∧ ∀ x v, RowEvent.access x v ∈ acc → x.kind = .write → x.place.path = [] := by
  induction path with
  | entry => exact ⟨whole, fun _ _ mem => nomatch mem⟩
  | step _ move before =>
    obtain ⟨left, more⟩ := before.1.advance plain move
    exact ⟨left, fun x v mem => (List.mem_append.1 mem).elim (before.2 x v) (more x v)⟩

theorem holdAll {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat} {pos : SPos}
    {next : Row P} (rest : WholeWrites next) :
    ∀ held : List (String × Tree), WholeWrites (Kernel.holdAll prm src act scope fuel pos held next)
  | [] => rest
  | (_, a) :: held =>
    (operands.operands prm src act scope fuel).1 a _ (fun _ => next) fun _ => .write _ _ _ (holdAll rest held)

/-- The row that takes a part move's operands writes only the bindings it holds
them in. -/
theorem hold {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId}
    {pi : PosInfo} {move : PartMove} {second : Nat} : WholeWrites (holdRow mk prm src pt act pi move second) := by
  unfold holdRow
  split
  · exact .outside _
  · exact holdAll (.finish _) _

end WholeWrites

end FormsProof
end Kernel
