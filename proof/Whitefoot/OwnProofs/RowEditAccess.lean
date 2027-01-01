module

public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.OwnProofs.RowPrefixPositions

/-! # Part L4, block D, part 5c4d. The checks for one edit -/

@[expose] public section


namespace Kernel.RowEditAccess

variable {Ty : Type} [DecidableEq Ty]

/-- A valid holder carried through invalidation passed the test at
every one of its possible locations. -/
theorem invalidate_survives (c : Ctx Ty) (a : AState Ty)
    (e : InvEv (Loc Ty) String) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.invalidate c e why).holders) :
    h ∈ a.holders ∧ ∀ l ∈ h.targets, invalidates (staticRel c) e l = false := by
  change h ∈ a.holders.map (fun old =>
    if old.invalid.isNone && old.endedBy c e then
      { old with invalid := some why } else old) at kept
  obtain ⟨old, mem, eq⟩ := List.mem_map.mp kept
  split at eq
  · have changed := congrArg Holder.invalid eq
    simp [valid] at changed
  · rename_i untouched
    subst old
    refine ⟨mem, fun l hl => ?_⟩
    cases hit : invalidates (staticRel c) e l with
    | false => rfl
    | true =>
      have any := List.any_eq_true.mpr ⟨l, hl, hit⟩
      simp [valid, Holder.endedBy, any] at untouched

/-- REF-2's relations with the test of a key set in place of a proper
prefix's: a write of the set itself ends a reference that depends on it, as
one above it does [PRE-1]. -/
def keyRel (c : Ctx Ty) : PlaceRel (Loc Ty) String :=
  { staticRel c with properPrefix := (staticRel c).prefixOrSelf }

/-- A valid holder carried through invalidation passed the test at every place
it stands on (`Holder.supports`). -/
theorem invalidate_supports (c : Ctx Ty) (a : AState Ty)
    (e : InvEv (Loc Ty) String) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.invalidate c e why).holders) :
    ∀ l ∈ h.supports, invalidates (keyRel c) e l = false := by
  change h ∈ a.holders.map (fun old =>
    if old.invalid.isNone && old.endedBy c e then
      { old with invalid := some why } else old) at kept
  obtain ⟨old, _, eq⟩ := List.mem_map.mp kept
  split at eq
  · have changed := congrArg Holder.invalid eq
    simp [valid] at changed
  · rename_i untouched
    subst old
    intro l hl
    cases hit : invalidates (keyRel c) e l with
    | false => rfl
    | true =>
      exfalso
      apply untouched
      have any : h.supports.any (invalidates { staticRel c with properPrefix := (staticRel c).prefixOrSelf } e) = true :=
        List.any_eq_true.mpr ⟨l, hl, hit⟩
      simp only [valid, Option.isNone_none, Bool.true_and, Holder.endedBy, any, Bool.or_true]

/-- So it passed the test at every key set it depends on. -/
theorem invalidate_keys (c : Ctx Ty) (a : AState Ty)
    (e : InvEv (Loc Ty) String) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.invalidate c e why).holders) :
    ∀ k ∈ h.dependencies, invalidates (keyRel c) e k.selector = false :=
  fun _ hk => invalidate_supports c a e why h valid kept _ (Holder.selector_supports hk)

private theorem invalidations_survive {α : Type} (c : Ctx Ty) (a : AState Ty)
    (edits : List α) (event : α → InvEv (Loc Ty) String) (why : String)
    (h : Holder Ty) (valid : h.invalid = none)
    (kept : h ∈ (edits.foldl (fun st x => st.invalidate c (event x) why) a).holders) :
    h ∈ a.holders ∧ ∀ x ∈ edits, ∀ l ∈ h.targets, invalidates (staticRel c) (event x) l = false := by
  induction edits generalizing a with
  | nil => exact ⟨kept, by simp⟩
  | cons x xs ih =>
    obtain ⟨before, later⟩ := ih (a := a.invalidate c (event x) why) kept
    obtain ⟨mem, first⟩ := invalidate_survives c a (event x) why h valid before
    refine ⟨mem, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with eq | tail
    · subst y
      exact first
    · exact later y tail

omit [DecidableEq Ty] in
private theorem find_map_names (f : Holder Ty → Holder Ty) (names : ∀ h, (f h).name = h.name) (x : String)
    (hs : List (Holder Ty)) : (hs.map f).find? (·.name == x) = (hs.find? (·.name == x)).map f := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons, List.find?_cons, names]
    cases h.name == x
    · exact ih
    · rfl

/-- A holder valid after an update's target was taken at `l` was valid before,
and the take does not end it. -/
theorem takeTarget_survives (c : Ctx Ty) (a : AState Ty) (l : Loc Ty) (why : String) (h : Holder Ty)
    (valid : h.invalid = none) (kept : h ∈ (a.takeTarget c l why).holders) :
    h ∈ a.holders ∧ h.endedByTake c l = false := by
  change h ∈ a.holders.map (fun old =>
    if old.invalid.isNone && old.endedByTake c l then
      { old with invalid := some why } else old) at kept
  obtain ⟨old, mem, eq⟩ := List.mem_map.mp kept
  split at eq
  · have changed := congrArg Holder.invalid eq
    simp [valid] at changed
  · rename_i untouched
    subst old
    refine ⟨mem, ?_⟩
    cases hit : h.endedByTake c l with
    | false => rfl
    | true => exact (untouched (by rw [valid, hit]; rfl)).elim

/-- The place taken may not be at or above what such a reference names, or,
where that is a run of elements, may not be above it; and it may not be at or
above a place the reference stands on. -/
theorem outlives_take {c : Ctx Ty} {h : Holder Ty} {l : Loc Ty} (kept : h.endedByTake c l = false) :
    (∀ t ∈ h.targets, mayPrefixOrSelf c.tc c.proves l t = false ∨
      (namesRun c h.name = true ∧ mayProperPrefix c.tc c.proves l t = false)) ∧
    ∀ k ∈ h.supports, mayPrefixOrSelf c.tc c.proves l k = false := by
  unfold Holder.endedByTake takeEnds at kept
  obtain ⟨targets, keys⟩ := Bool.or_eq_false_iff.mp kept
  refine ⟨fun t ht => ?_, fun k hk => by simpa using List.any_eq_false.mp keys k hk⟩
  have one := List.any_eq_false.mp targets t ht
  cases above : mayPrefixOrSelf c.tc c.proves l t with
  | false => exact .inl rfl
  | true =>
    simp only [above, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', not_or] at one
    exact .inr ⟨by simpa using one.1, by simpa using one.2⟩

/-- A holder valid after an update's target was taken at the locations `ls`
was valid before, and none of the takes ends it. -/
theorem takes_survive (c : Ctx Ty) (why : String) (x : String) (ls : List (Loc Ty)) : ∀ (a : AState Ty) (g : Holder Ty),
    (ls.foldl (fun s l => s.takeTarget c l why) a).holders.find? (·.name == x) = some g → g.invalid = none →
    a.holders.find? (·.name == x) = some g ∧ ∀ l ∈ ls, g.endedByTake c l = false := by
  induction ls with
  | nil => exact fun a g found _ => ⟨found, by simp⟩
  | cons l ls ih =>
    intro a g found valid
    obtain ⟨first, rest⟩ := ih (a.takeTarget c l why) g found valid
    have hit := (takeTarget_survives c a l why g valid (List.mem_of_find?_eq_some first)).2
    refine ⟨?_, fun m hm => ?_⟩
    · have mapped : (a.holders.map fun h =>
          if h.invalid.isNone && h.endedByTake c l then { h with invalid := some why } else h).find?
            (·.name == x) = some g := first
      rw [find_map_names _ (fun h => by split <;> rfl)] at mapped
      obtain ⟨old, before, eq⟩ := Option.map_eq_some_iff.mp mapped
      split at eq
      · subst eq
        cases valid
      · exact eq ▸ before
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hit
      · exact rest m hm

theorem write_survives (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    (h : Holder Ty) (valid : h.invalid = none) (kept : h ∈ (writeEffect c a p).holders) :
    h ∈ a.holders ∧ (((c.body.placeTy c.tc p).map c.tc.primitive).getD false = false →
      ∀ w ∈ resolve a p, ∀ l ∈ h.targets, mayProperPrefixAt c w l = false) := by
  unfold writeEffect at kept
  split at kept
  · rename_i primitive
    exact ⟨kept, fun structural => by simp [primitive] at structural⟩
  · obtain ⟨mem, later⟩ := invalidations_survive c a (resolve a p) InvEv.write _ h valid kept
    exact ⟨mem, fun _ => later⟩

theorem consume_survives (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty)
    (h : Holder Ty) (valid : h.invalid = none) (kept : h ∈ (consumeEffect c a p).holders) :
    h ∈ a.holders ∧
      match ownRoot c p with
      | some x => ∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves (.path (wholeOf x)) l = false
      | none => ∀ w ∈ resolve a p, ∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves w l = false := by
  cases eq : ownRoot c p with
  | some x =>
    simp only [consumeEffect, eq] at kept
    exact invalidate_survives c a (.consume (.path (wholeOf x))) _ h valid kept
  | none =>
    simp only [consumeEffect, eq] at kept
    exact invalidations_survive c a (resolve a p) InvEv.consume _ h valid kept

/-- A pop ends every location into its filled slots, even if the
location captured an empty range. -/
theorem pop_survives (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (dest : String)
    (h : Holder Ty) (t : Ty) (valid : h.invalid = none)
    (checked : accessRejection c a p = none) (typed : c.body.placeTy c.tc p = some t)
    (kept : h ∈ (evStep c a (.pop p dest)).1.holders) :
    ∀ w ∈ resolve a p, ∀ l ∈ h.targets,
      mayProperPrefixAt c w l = false ∨ overlapsLoc c.tc c.proves l (w.extend [.part t .filled]) = false := by
  simp only [evStep, popStep, checked, typed] at kept
  let window := endWindowRefs c a p t (fun _ _ => false)
  have written : h ∈ (writeEffect c window (wholeOf dest)).holders := kept
  have before := (write_survives c window (wholeOf dest) h valid written).1
  have survived := invalidations_survive c a (resolve a p)
    (fun w => .other fun l => intoWindow c t w l && !(false : Bool)) _ h valid before
  intro w hw l hl
  have test := survived.2 w hw l hl
  cases above : mayProperPrefixAt c w l with
  | false => exact Or.inl rfl
  | true => exact Or.inr (by simpa [invalidates, intoWindow, above] using test)

/-! ## Read the comparisons as access protections -/

private theorem selection_of_targets {held : Held} {ts : List Place}
    (ht : held.targets = some ts) :
    ∃ sel, held.sel? = some sel ∧ sel.places = ts ∧ sel.base? = held.base := by
  cases held with
  | owned => cases ht
  | ref p => exact ⟨.one p, rfl, Option.some.inj ht, rfl⟩
  | range b es => exact ⟨.elems b es, rfl, Option.some.inj ht, rfl⟩

/-- A location that selects what `held` holds and reads below its target
under the map selects it in the sense of the comparisons, from the very same
mapped start for a cover. -/
theorem selected_reads {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {G : TargetMap} {s : Store} {l : Loc Ty} {held : Held} {ts : List Place}
    (targets : held.targets = some ts) (holds : locHolds tc val s act l ts held.base = true)
    (below : l.readsBelow tc val s G held = true)
    (known : .deref ∉ l.known.steps) (suffix : l.suffixResolved) :
    ∃ y, held.sel? = some y ∧ y.places = ts ∧ y.base? = held.base ∧ l.selectsUnder tc val s act G y := by
  obtain ⟨y, hy, places, base⟩ := selection_of_targets targets
  have fits : locHolds tc val s act l y.places y.base? = true := by
    rw [places, base]
    exact holds
  have noDeref : l.known.hasDeref = false := by simpa [RPlace.hasDeref] using known
  refine ⟨y, hy, places, base, noDeref, fits, ?_⟩
  cases l with
  | path => trivial
  | cover p id steps _ =>
    simp only [Loc.readsBelow] at below
    cases hg : G id with
    | none => simp [hg] at below
    | some start =>
      rw [hg] at below
      obtain ⟨wellFormed, run⟩ := Bool.and_eq_true_iff.mp below
      cases hs : stepsFrom tc val s start steps with
      | none => simp [hs] at run
      | some endSel =>
        rw [hs] at run
        have run' : endSel.matchesCapture steps ts held.base = true := by
          simpa [targets] using run
        refine ⟨suffix, start, by simp [hg], wellFormed, endSel, hs, ?_⟩
        rw [places, base]
        exact run'

/-- Use the location of the typed witness for the comparison, including
the very same mapped start for a cover. -/
theorem selected_witness {tc : TypeCells Ty} {val : Valuation} {act : ActId}
    {G : TargetMap} {s : Store} {rt : Root → Option Ty} {b : Body Ty}
    {h : Holder Ty} {w : RowSelection Ty}
    (hw : w.Witness tc val act G s rt b h)
    (known : .deref ∉ w.loc.known.steps) (suffix : w.loc.suffixResolved) :
    ∃ y, w.held.sel? = some y ∧ y.places = w.targets ∧ y.base? = w.held.base ∧
      w.loc.selectsUnder tc val s act G y := by
  exact selected_reads hw.1.2.1 hw.1.2.2.2.1 hw.reads known suffix

omit [DecidableEq Ty] in
theorem keeps_read {a : Access} (kind : a.kind = .read) (w : RowSelection Ty)
    (strand origin : StrandId) : keepsPathTests strand origin a w = true := by
  simp [keepsPathTests, invEvOf, kind]

private theorem any_false {α : Type} {f : α → Bool} {l : List α} (h : ∀ x ∈ l, f x = false) :
    l.any f = false := by
  cases hl : l.any f with
  | false => rfl
  | true =>
    obtain ⟨x, hx, hfx⟩ := List.any_eq_true.mp hl
    exact absurd ((h x hx).symm.trans hfx) (by decide)

private theorem option_any_false {α : Type} {f : α → Bool} {o : Option α}
    (h : ∀ x ∈ o, f x = false) : o.any f = false := by
  cases o with
  | none => rfl
  | some x => exact h x rfl

omit [DecidableEq Ty] in
private theorem keepsPathTests_of {strand origin : StrandId} {a : Access} {w : RowSelection Ty}
    {inv : InvEv Place Root}
    (ev : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some inv)
    (targets : w.targets.any (invalidates machineRel inv) = false)
    (base : w.held.base.any (fun b => rangePathEnds inv b.toPlace) = false) :
    keepsPathTests strand origin a w = true := by
  unfold keepsPathTests
  rw [ev]
  simp [targets, base]

omit [DecidableEq Ty] in
/-- A write, or the marked take of an update, passes REF-2's test of every
selected place and of a range's base. -/
theorem keeps_write {a : Access} (kind : a.kind = .write ∨ a.kind = .consume ∧ a.updateTarget = true)
    (w : RowSelection Ty) (strand origin : StrandId)
    (targets : ∀ q ∈ w.targets, machineRel.properPrefix a.place q = false)
    (base : ∀ b ∈ w.held.base, a.place.covers b = false) :
    keepsPathTests strand origin a w = true := by
  have ev : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some (.write a.place) := by
    rcases kind with write | ⟨take, marked⟩
    · simp [invEvOf, write]
    · simp [invEvOf, take, marked]
  exact keepsPathTests_of ev (any_false fun q hq => targets q hq) (option_any_false fun b hb => base b hb)

omit [DecidableEq Ty] in
/-- An unmarked consumption passes the test of every selected place and of
a range's base. -/
theorem keeps_consume {a : Access} (kind : a.kind = .consume) (mark : a.updateTarget = false)
    (w : RowSelection Ty) (strand origin : StrandId)
    (targets : ∀ q ∈ w.targets, a.place.covers q = false)
    (base : ∀ b ∈ w.held.base, a.place.covers b = false) :
    keepsPathTests strand origin a w = true := by
  have ev : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some (.consume a.place) := by
    simp [invEvOf, kind, mark]
  exact keepsPathTests_of ev (any_false fun q hq => targets q hq) (option_any_false fun b hb => base b hb)

/-! ## The comparison at the access, read as the tests of the selected places -/

/-- The comparison of the location of an access with a surviving location,
where the static test of a proper prefix passes. -/
theorem write_tests {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {G : TargetMap} (cmp : CompareAt c val entry now act) {l : Loc Ty} {xs y : Sel}
    {w : RowSelection Ty} (hx : l.selectsUnder c.tc val now act G xs)
    (hy : w.loc.selectsUnder c.tc val now act G y)
    (yt : y.places = w.targets) (yb : y.base? = w.held.base)
    (static : mayProperPrefixAt c l w.loc = false) {p : Place} (hp : p ∈ xs.places)
    (nf : p.root.isFrozen = false) :
    (∀ q ∈ w.targets, machineRel.properPrefix p q = false) ∧
      ∀ b ∈ w.held.base, p.covers b = false := by
  obtain ⟨apart, missing⟩ := (cmp.2 G l w.loc xs y hx hy).1 static
  exact ⟨fun q hq => ov_unfrozen nf (apart p hp q (by rw [yt]; exact hq)),
    fun b hb => ov_unfrozen nf (missing p hp b (by rw [yb]; exact hb))⟩

/-- The same for a consumption, where the test is the covering of a place. -/
theorem consume_tests {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {G : TargetMap} (cmp : CompareAt c val entry now act) {l : Loc Ty} {xs y : Sel}
    {w : RowSelection Ty} (hx : l.selectsUnder c.tc val now act G xs)
    (hy : w.loc.selectsUnder c.tc val now act G y)
    (yt : y.places = w.targets) (yb : y.base? = w.held.base)
    (static : mayPrefixOrSelf c.tc c.proves l w.loc = false) {p : Place} (hp : p ∈ xs.places)
    (nf : p.root.isFrozen = false) :
    (∀ q ∈ w.targets, p.covers q = false) ∧ ∀ b ∈ w.held.base, p.covers b = false := by
  obtain ⟨apart, missing⟩ := (cmp.2 G l w.loc xs y hx hy).2.1 static
  exact ⟨fun q hq => ov_unfrozen nf (apart p hp q (by rw [yt]; exact hq)),
    fun b hb => ov_unfrozen nf (missing p hp b (by rw [yb]; exact hb))⟩

/-! ## What the types of the selected places leave to the tests -/

/-- Every place a selection holds is placed under its root, and the base of a
range is a storage. -/
theorem targets_typed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {b : Body Ty}
    {h : Holder Ty} {w : RowSelection Ty} (ht : w.held.targets = some w.targets)
    (hq : w.held.qualified tc s rt b h = true) :
    (∀ q ∈ w.targets, RowEdit.Placed tc s rt q) ∧
    (∀ c ∈ w.held.base, ∃ t, RowEdit.storageAt tc s rt c = some t) := by
  obtain ⟨sel, hsel, places, base⟩ := selection_of_targets ht
  obtain ⟨t, sel', _, hsel', placed⟩ := qualified_placed hq
  obtain rfl := Option.some.inj (hsel'.symm.trans hsel)
  cases sel' with
  | one q =>
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · rw [← places] at hx
      have : x = q := by simpa [Sel.places] using hx
      rw [this]
      exact RowEdit.placed_of_selection placed
    · rw [← base] at hc
      simp [Sel.base?] at hc
  | elems q es =>
    rw [selectionPlaced_elems] at placed
    obtain ⟨t', e, hs, _, _, _, typed⟩ := RowEdit.range_types placed
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · rw [← places] at hx
      exact .inl ⟨e, typed x (by simpa [Sel.places] using hx)⟩
    · rw [← base] at hc
      have : q = c := by simpa [Sel.base?] using hc
      subst this
      exact ⟨t', hs⟩

omit [DecidableEq Ty] in
/-- A write at a primitive place changes nothing a typed place lies under. -/
theorem primitive_no_proper {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {a q : Place} {t tq : Ty} (prim : tc.primitive t = true)
    (ha : RowEdit.addressTy tc s rt a = some t) (hq : RowEdit.addressTy tc s rt q = some tq) :
    machineRel.properPrefix a q = false := by
  cases hpp : machineRel.properPrefix a q with
  | false => rfl
  | true =>
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at hpp
    obtain ⟨⟨root, lt⟩, tail, htail⟩ := hpp
    unfold RowEdit.addressTy at ha hq
    cases h0 : rt a.root with
    | none => simp [h0] at ha
    | some t0 =>
      rw [h0, Option.bind_some] at ha
      rw [← htail] at lt
      rw [← root, h0, Option.bind_some, ← htail, RowEdit.route_append ha tail] at hq
      cases tail with
      | nil => simp at lt
      | cons i rest => simp [RowEdit.route, prim] at hq

omit [DecidableEq Ty] in
/-- A place whose root has no declared type holds nothing a selection uses. -/
theorem untyped_root_apart {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {w : RowSelection Ty} {a : Place} (untyped : rt a.root = none)
    (targets : ∀ q ∈ w.targets, RowEdit.Placed tc s rt q)
    (base : ∀ c ∈ w.held.base, ∃ t, RowEdit.storageAt tc s rt c = some t) :
    (∀ q ∈ w.targets, machineRel.properPrefix a q = false ∧ a.covers q = false) ∧
      ∀ b ∈ w.held.base, a.covers b = false := by
  have differs : ∀ x : Place, RowEdit.Placed tc s rt x → (x.root == a.root) = false := by
    intro x placed
    obtain ⟨T, hx⟩ := placed.rooted
    cases e : (x.root == a.root) with
    | false => rfl
    | true =>
      have same : x.root = a.root := beq_iff_eq.mp e
      rw [same, untyped] at hx
      cases hx
  refine ⟨fun q hq => ?_, fun b hb => ?_⟩
  · have d := differs q (targets q hq)
    have d' : (a.root == q.root) = false := by
      cases e : (a.root == q.root) with
      | false => rfl
      | true => rw [beq_iff_eq.mp e, beq_self_eq_true] at d; exact absurd d (by decide)
    refine ⟨by simp [machineRel, d'], by simp [Place.covers, d]⟩
  · obtain ⟨t, hs⟩ := base b hb
    simp [Place.covers, differs b (.inl ⟨t, (RowEdit.storage_facts hs).1⟩)]

omit [DecidableEq Ty] in
/-- A word of a storage that is no slot lies under no typed place. -/
theorem word_apart {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q x : Place} {t ty : Ty}
    (st : RowEdit.storageAt tc s rt q = some t) {i : Nat} (hi : i ≠ Layout.slots)
    (hx : RowEdit.addressTy tc s rt x = some ty) : (q.below [i]).covers x = false := by
  cases hcov : (q.below [i]).covers x with
  | false => rfl
  | true =>
    simp only [Place.covers, Place.below, Bool.and_eq_true, beq_iff_eq,
      List.isPrefixOf_iff_prefix] at hcov
    obtain ⟨root, extra, hextra⟩ := hcov
    obtain ⟨hq, _, e, el⟩ := RowEdit.storage_facts st
    unfold RowEdit.addressTy at hq hx
    cases h0 : rt q.root with
    | none => simp [h0] at hq
    | some t0 =>
      rw [h0, Option.bind_some] at hq
      rw [root, h0, Option.bind_some, ← hextra, List.append_assoc,
        RowEdit.route_append hq ([i] ++ extra)] at hx
      obtain ⟨j, rest, eq⟩ := RowEdit.storage_tail el hx (by simp)
      have same : i = Layout.slots := by simpa using congrArg List.head? eq
      exact (hi same).elim

omit [DecidableEq Ty] in
/-- A descriptor word lies above no typed place. -/
theorem path_apart {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q x : Place} {t ty : Ty} {ws : Path}
    (word : wordPath tc t ws = true) (base : RowEdit.addressTy tc s rt q = some t)
    (hx : RowEdit.addressTy tc s rt x = some ty) : (q.below ws).covers x = false := by
  refine Bool.eq_false_iff.mpr fun cover => ?_
  obtain ⟨root, m, path⟩ := ov_covers_iff.mp cover
  have eq : x = q.below (ws ++ m) := by
    obtain ⟨r, p⟩ := x
    simp only [Place.below] at root path ⊢
    rw [root, ← path, List.append_assoc]
  rw [eq, RowEdit.word_route word base (List.prefix_refl ws) (wordPath_ne word) m] at hx
  cases hx

omit [DecidableEq Ty] in
/-- A place of a primitive type covers no storage. -/
theorem primitive_no_cover {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {a b : Place} {t t' : Ty} (prim : tc.primitive t = true)
    (ha : RowEdit.addressTy tc s rt a = some t) (hb : RowEdit.storageAt tc s rt b = some t') :
    a.covers b = false := by
  cases hc : a.covers b with
  | false => rfl
  | true =>
    obtain ⟨hb', hnp, _⟩ := RowEdit.storage_facts hb
    simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at hc
    obtain ⟨root, tail, htail⟩ := hc
    unfold RowEdit.addressTy at ha hb'
    cases h0 : rt a.root with
    | none => simp [h0] at ha
    | some t0 =>
      rw [h0, Option.bind_some] at ha
      rw [root, h0, Option.bind_some, ← htail, RowEdit.route_append ha tail] at hb'
      cases tail with
      | nil =>
        have same : t = t' := by simpa [RowEdit.route] using hb'
        rw [← same] at hnp
        simp [prim] at hnp
      | cons i rest => simp [RowEdit.route, prim] at hb'

omit [DecidableEq Ty] in
/-- A write at a primitive place changes nothing a placed position lies under:
what a word belongs to is under no primitive place. -/
theorem primitive_no_placed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {a q : Place} {t : Ty} (prim : tc.primitive t = true)
    (ha : RowEdit.addressTy tc s rt a = some t) (hq : RowEdit.Placed tc s rt q) :
    machineRel.properPrefix a q = false := by
  rcases hq with ⟨tq, hq⟩ | word
  · exact primitive_no_proper prim ha hq
  obtain ⟨z, ws, u, rfl, path, base⟩ := wordPos_iff.mp word
  cases hpp : machineRel.properPrefix a (z.below ws) with
  | false => rfl
  | true =>
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at hpp
    obtain ⟨⟨root, lt⟩, pre⟩ := hpp
    rcases RowEdit.word_over path base (.inl ⟨t, ha⟩) (ov_covers_iff.mpr ⟨root.symm, pre⟩) with above | same
    · obtain ⟨same, l, tail⟩ := ov_covers_iff.mp above
      have eq : z = a.below l := by
        obtain ⟨r, p⟩ := z
        simp only [Place.below] at same tail ⊢
        rw [same, tail]
      by_cases empty : l = []
      · subst empty
        have eq : z = a := by simpa [Place.below] using eq
        rw [eq, ha] at base
        cases base
        have plain := (wordPath_shape path).1
        simp [prim] at plain
      · have clear := primitive_no_proper prim ha base
        have pos := List.length_pos_iff.mpr empty
        have lt : a.path.length < z.path.length := by
          rw [eq]
          simp only [Place.below, List.length_append]
          omega
        simp only [machineRel, same, beq_self_eq_true, lt, decide_true, Bool.true_and,
          List.isPrefixOf_iff_prefix.mpr ⟨l, tail⟩] at clear
        cases clear
    · rw [same] at lt
      exact (Nat.lt_irrefl _ lt).elim

/-- A place of a primitive type has no reference strictly inside. Checking the
base of a range here matters even when the range has no elements. -/
theorem primitive_clear {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {b : Body Ty}
    {d : Place} {holder : Holder Ty} {t : Ty} {x : Held}
    (address : RowEdit.addressTy tc s rt d = some t) (prim : tc.primitive t = true)
    (qualified : x.qualified tc s rt b holder = true) : x.selectsInside d = false := by
  obtain ⟨u, sel, _, hsel, placed⟩ := qualified_placed qualified
  cases x with
  | owned v => rfl
  | ref q _ =>
    obtain rfl : Sel.one q = sel := Option.some.inj hsel
    have no := primitive_no_placed prim address (RowEdit.placed_of_selection placed)
    cases under : d.covers q with
    | false => simp [Held.selectsInside, under]
    | true =>
      obtain ⟨same, tail, path⟩ := ov_covers_iff.mp under
      have empty : tail = [] := by
        cases tail with
        | nil => rfl
        | cons i tail =>
          have proper : machineRel.properPrefix d q = true := by
            simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
              List.isPrefixOf_iff_prefix]
            exact ⟨⟨same.symm, by rw [← path, List.length_append, List.length_cons]; omega⟩, _, path⟩
          rw [proper] at no
          cases no
      have eq : q = d := by
        obtain ⟨r, l⟩ := d
        obtain ⟨r', l'⟩ := q
        subst empty
        simp only [List.append_nil] at path
        simp only at same
        rw [same, path]
      simp [Held.selectsInside, eq]
  | range q es _ =>
    obtain rfl : Sel.elems q es = sel := Option.some.inj hsel
    rw [selectionPlaced_elems] at placed
    obtain ⟨_, _, base, _⟩ := RowEdit.range_types placed
    exact primitive_no_cover prim address base

omit [DecidableEq Ty] in
/-- The tests of a write at a place of a primitive type. -/
theorem write_primitive {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {w : RowSelection Ty} {a : Place} {t : Ty} (prim : tc.primitive t = true)
    (ha : RowEdit.addressTy tc s rt a = some t)
    (targets : ∀ q ∈ w.targets, RowEdit.Placed tc s rt q)
    (base : ∀ c ∈ w.held.base, ∃ t, RowEdit.storageAt tc s rt c = some t) :
    (∀ q ∈ w.targets, machineRel.properPrefix a q = false) ∧ ∀ b ∈ w.held.base, a.covers b = false := by
  refine ⟨fun q hq => ?_, fun b hb => ?_⟩
  · exact primitive_no_placed prim ha (targets q hq)
  · obtain ⟨tb, hb'⟩ := base b hb
    exact primitive_no_cover prim ha hb'

end Kernel.RowEditAccess
