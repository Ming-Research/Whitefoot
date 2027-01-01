module

public import Whitefoot.OwnProofs.RowBinding
public import Whitefoot.OwnProofs.RowEditShares
public import Whitefoot.OwnProofs.RowPopComparison
public import Whitefoot.OwnProofs.RowPrefixes

/-! # Preserving reference selections during an end take [OP-10, REF-2] -/

@[expose] public section


namespace Kernel.RowPop
open Joins RowComparison

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowInput C P Ty}
  {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String} {s : Store} {prior : List RowEvent}
  {G : TargetMap} {h : Holder Ty} {y : Sel}

/-- The window of an end take is of no frozen value: the take writes its length. -/
theorem window_unfrozen {d : RowRun C P Ty} {pre : List (Ev Ty)} {op : RPlace Ty} {dest : String} {s : Store}
    {prior : List RowEvent} (k : d.TakeAccesses pre op dest s prior) : k.window.root.isFrozen = false := by
  have nf := k.shorten.unfrozen (by rw [k.shortenKind]; intro h; cases h)
  rw [k.shortenPlace] at nf
  exact nf

/-- The length read of an end take resolves the operand to the window, which
is a storage at the event's boundary, as the consumption of its last slot
asks. -/
theorem window_typed (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (operand : k.len.operandAt (wordRead (resolve (d.captures pre).input p) p Layout.len)) :
    RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesAfter s prior p) d.f.act
      (boundSoFar d.f.act prior) p = some (.one k.window) ∧
    ∃ t, RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window = some t := by
  obtain ⟨_, _, _, fresh, _⟩ := operand (p.extend [.measure Layout.len]) rfl
  rw [k.lenStore, k.lenRefs, d.typesAfter_same _ k.lenRefs k.lenSupports,
    d.typesAfter_extend _ _ _ (by simp) (by simp)] at fresh
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ p (.measure Layout.len) (by simp)] at fresh
  obtain ⟨z, hz, _⟩ := Option.bind_eq_some_iff.mp fresh
  have first : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.typesAfter s prior p) d.f.act
      (boundSoFar d.f.act prior) p = some z := hz
  have same := Option.some.inj ((RowEdit.fresh_resolves first).symm.trans k.resolves)
  subst z
  refine ⟨first, k.windowTy, ?_⟩
  obtain ⟨_, _, _, slot, _⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
  rw [k.takeStore, k.takeRefs, d.typesAfter_same _ k.takeRefs k.takeSupports,
    d.typesAfter_extend _ _ _ (by simp) (by simp)] at slot
  unfold RowEdit.fresh at slot
  rw [resolve_final_step _ _ _ _ _ p (.part k.windowTy .last) (by simp)] at slot
  obtain ⟨z, hz', slot⟩ := Option.bind_eq_some_iff.mp slot
  have same : Sel.one k.window = z := Option.some.inj (hz.symm.trans hz')
  subst z
  simp only [RowEdit.freshStep] at slot
  split at slot
  · rename_i fits
    exact (d.storage_after (window_unfrozen k)).symm.trans (beq_iff_eq.mp fits)
  · contradiction

private theorem entry_witness
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none) :
    HeldFrozen s d.f.act d.b h ∨ ∃ w : RowSelection Ty, w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s
      (d.R.rootTy d.st.frames s) d.b h := by
  have hit := List.all_eq_true.mp shared h member
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  cases stored : s.root? (.binding d.f.act h.name) with
  | none => simp [stored] at hit
  | some held =>
    cases targets : held.targets with
    | none => simp [stored, targets] at hit
    | some ts =>
      simp only [stored, targets, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hit
      rcases hit with frozen | ⟨qualified, l, member, ⟨holds, typed⟩, below⟩
      · exact .inl ⟨held, stored, frozen⟩
      exact .inr ⟨⟨held, ts, l⟩, ⟨stored, targets, member, holds, qualified, typed⟩, below⟩

omit [DecidableEq Ty] in
/-- A place of no frozen value is above none of what a selection in one holds. -/
theorem frozen_apart {q : Place} (nf : q.root.isFrozen = false) (sibs : SibsO (some y))
    (frozen : y.inFrozen = true) : NoProper (.one q) y := by
  refine ⟨fun w hw z hz => ?_, fun w hw b hb => ?_⟩
  · obtain rfl : w = q := List.mem_singleton.mp hw
    refine ov_outside_of fun _ => Bool.eq_false_iff.mpr fun hit => ?_
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq] at hit
    have := ov_place_frozen sibs hz
    rw [← hit.1.1, nf, frozen] at this
    cases this
  · obtain rfl : w = q := List.mem_singleton.mp hw
    refine Bool.eq_false_iff.mpr fun hit => ?_
    cases y with
    | one => cases hb
    | elems c es =>
      obtain rfl : c = b := Option.some.inj hb
      have same := ov_frozen_covers (Bool.and_eq_true_iff.mp hit).1
      rw [nf] at same
      exact Bool.noConfusion (same.symm.trans frozen)

/-- At the operation's entry a surviving reference selects a descriptor word of
the actual window, or the window is neither a strict ancestor of its selection
nor an ancestor of its range base. Both selections use the same target map. -/
theorem window_noProper (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    (selectedAtEntry : (s.root? (.binding d.f.act h.name)).bind Held.sel? = some y) :
    (∃ i < Layout.slots, y = .one (k.window.below [i])) ∨ RowComparison.NoProper (.one k.window) y := by
  by_cases word : ∃ i < Layout.slots, y = .one (k.window.below [i])
  · exact .inl word
  refine .inr ?_
  have facts := ((rowPrefixCorrespondenceFromInput C P Ty d).2.2.1 k.len).2 _ _ _ k.lenEvent
  obtain ⟨fresh, wt, storage⟩ := window_typed k facts.2.2.2.1
  obtain ⟨roots, held, grounds⟩ := facts.2.2.2.2
  rw [k.lenStore] at roots held grounds
  have checked := RowBinding.take_checked (d := d) events
  obtain ⟨l, hl, window⟩ := RowBinding.take_location events boundary k.type roots shared fresh (window_unfrozen k)
  rcases entry_witness shared member valid with ⟨held', stored, frozen, _⟩ | ⟨w, witness⟩
  · rw [stored] at selectedAtEntry
    have eq : held' = y.capture held'.selectors := by
      cases held' <;> cases selectedAtEntry <;> rfl
    exact frozen_apart (window_unfrozen k)
      (RowBinding.stored_sibs (ks := held'.selectors) (Bool.and_eq_true_iff.mp held).2 (by rw [← eq]; exact stored))
      ((RowBinding.capture_frozen y held'.selectors).symm.trans (by rw [← eq]; exact frozen))
  have paths := (RowEdit.prefix_good (d := d.toRowRun) boundary.1).holders.paths h member w.loc witness.1.2.2.1
  obtain ⟨y', hy, places, base, holder⟩ := RowEditAccess.selected_witness witness
    (fun hm => paths.known _ hm rfl) paths.suffix
  have same : y' = y := by
    rw [witness.1.1, Option.bind_some, hy] at selectedAtEntry
    exact Option.some.inj selectedAtEntry
  subst y'
  have cells := RowEditAccess.lawful d
  have answers := d.answers d.strand d.st d.f d.fn d.j d.running d.point _ (KeyVals.refl _)
  have entryHeld := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at entryHeld
  have comp := rowComparisonSound Ty d.context (d.R.val d.m d.f) d.m.store s d.f.act
    cells entryHeld.1.2.2 held roots answers (d.grounded · ·) grounds
  have f : Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store s d.f.act :=
    ⟨cells, held, answers, fun _ _ _ _ ha hx hy => comp.1 _ _ _ _ ha (hx.comparedAt roots) (hy.comparedAt roots)⟩
  have test := RowEditAccess.pop_survives d.context (d.captures pre).input p dest h k.windowTy valid
    checked k.type survives l hl w.loc witness.1.2.2.1
  apply noProper_of_survival f comp roots window holder paths.knownParts paths.suffixParts test
  intro i hi enclosed
  have unfrozen := RowEdit.known_outside witness.1 fun _ => rfl
  have typed := RowEditAccess.targets_typed witness.1.2.1 witness.1.2.2.2.2.1
  cases y with
  | one z =>
    have mem : z ∈ w.targets := by rw [← places]; simp [Sel.places]
    obtain ⟨a, ha, covers⟩ := enclosed.1 z (by simp [Sel.places]) (unfrozen.1 z mem)
    obtain rfl := ov_cell_one.mp ha
    rcases typed.1 z mem with ⟨zt, addr⟩ | isWord
    · rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) addr] at covers
      contradiction
    · obtain ⟨c, ws, u, rfl, path, base'⟩ := wordPos_iff.mp isWord
      have apart := RowEditAccess.word_apart storage (Nat.ne_of_lt hi) base'
      obtain ⟨_, ⟨_, rfl, _⟩ | ⟨n, _, rfl, _⟩⟩ := wordPath_shape path
      · rcases cover_one covers with above | same
        · rw [apart] at above
          contradiction
        · exact word ⟨i, hi, by rw [same]⟩
      · have deeper : c.below [Layout.lengths, n] = (c.below [Layout.lengths]).below [n] := by simp [Place.below]
        rw [deeper] at covers
        rcases cover_one covers with table | same
        · rcases cover_one table with above | same
          · rw [apart] at above
            contradiction
          · have paths' : k.window.path ++ [i] = c.path ++ [Layout.lengths] := congrArg Place.path same
            have eq : i = Layout.lengths := (List.cons.inj (List.append_inj' paths' rfl).2).1
            exact absurd hi (by rw [eq]; decide)
        · exact word ⟨i, hi, by rw [deeper, same]⟩
  | elems b es =>
    have mem : b ∈ w.held.base := by rw [← base]; rfl
    obtain ⟨bt, bs⟩ := typed.2 b mem
    rcases enclosed.2 b rfl (unfrozen.2 b mem) with ⟨a, ha, covers⟩ | ⟨_, _, impossible, _, _⟩
    · obtain rfl := ov_cell_one.mp ha
      rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) (RowEdit.storage_facts bs).1] at covers
      contradiction
    · cases impossible

private theorem adjacent_store {x prev : RowAccess d.toRowRun}
    (adjacent : (RowEvent.accesses prev.prior).length + 1 = (RowEvent.accesses x.prior).length) :
    x.before = prev.after := by
  have after := prev.snapshot_after
  rw [adjacent] at after
  exact Option.some.inj ((x.path.storeBefore (point := d.f.point)).symm.trans after)

/-- Accesses at one index of the row are one access. -/
theorem matching_access_run {row : RowRun C P Ty} {x z : RowAccess row}
    (index : (RowEvent.accesses x.prior).length = (RowEvent.accesses z.prior).length) :
    x.before = z.before ∧ x.access = z.access := by
  have access := x.traceAccess
  rw [index] at access
  exact ⟨(x.path.same_cut row.f.point z.path index).1, Option.some.inj (access.symm.trans z.traceAccess)⟩

theorem matching_access {x z : RowAccess d.toRowRun}
    (index : (RowEvent.accesses x.prior).length = (RowEvent.accesses z.prior).length) :
    x.before = z.before ∧ x.access = z.access :=
  matching_access_run index

/-- An end take consumes a slot of its window. -/
theorem take_below (k : d.toRowRun.TakeAccesses pre p dest s prior) :
    ∃ i, k.take.access.place = k.window.below [Layout.slots, i] := by
  obtain ⟨_, selected, mem⟩ := k.slot
  exact last_slot selected mem

private theorem root_before_edit (k : d.toRowRun.TakeAccesses pre p dest s prior)
    {x : RowAccess d.toRowRun} {w : RowSelection Ty}
    (indices : (RowEvent.accesses x.prior).length = k.start + 3 ∨
      (RowEvent.accesses x.prior).length = k.start + 4)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h) :
    s.root? (.binding d.f.act h.name) = some w.held := by
  rcases indices with take | shorten
  · have same := (matching_access (take.trans k.takeIndex.symm)).1.trans k.takeStore
    exact same ▸ known.1
  have beforeShorten : x.before = k.take.after := adjacent_store (by rw [k.takeIndex, shorten])
  have takeAway : k.take.access.place ≠ Place.binding d.f.act h.name := by
    obtain ⟨i, eq⟩ := take_below k
    intro hit
    have path := congrArg Place.path (eq.symm.trans hit)
    simp [Place.below, Place.binding] at path
  have afterTake : k.take.after.root? (.binding d.f.act h.name) = some w.held := beforeShorten ▸ known.1
  have beforeTake : k.take.before.root? (.binding d.f.act h.name) = some w.held := by
    rcases k.take.advance.storeEffect with ⟨same, _⟩ | ⟨v, put, _, _⟩
    · rwa [same] at afterTake
    · exact ((reference_after_put put afterTake known.2.1).elim id (fun hit => (takeAway hit.1).elim))
  exact k.takeStore ▸ beforeTake

private theorem window_noProper_known (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    {x : RowAccess d.toRowRun} {w : RowSelection Ty}
    (indices : (RowEvent.accesses x.prior).length = k.start + 3 ∨
      (RowEvent.accesses x.prior).length = k.start + 4)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h) :
    ∃ y, y.places = w.targets ∧ y.base? = w.held.base ∧
      ((∃ i < Layout.slots, y = .one (k.window.below [i])) ∨ RowComparison.NoProper (.one k.window) y) := by
  have stored := root_before_edit k indices known
  obtain ⟨y, hy, places, base⟩ := RowEdit.held_selection known.2.1
  exact ⟨y, places, base, window_noProper k events boundary shared member survives valid (by rw [stored]; exact hy)⟩

/-- Transfer the window's entry comparison to the selection held at either
edit. Only its stored targets and range base are determined by the binding. -/
theorem window_noProper_selected (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} {w : RowSelection Ty}
    (atEvent : x.atEvent pre (.pop p dest) sa) (kind : sa.kind ≠ .read) (place : sa.place ≠ none)
    (selected : RowSelected d.toRowRun h x.before x.prior w) :
    ∃ y, y.places = w.targets ∧ y.base? = w.held.base ∧
      ((∃ i < Layout.slots, y = .one (k.window.below [i])) ∨ RowComparison.NoProper (.one k.window) y) :=
  window_noProper_known k events boundary shared member survives valid (k.accesses x sa atEvent kind place)
    (RowEdit.selected_known selected)

omit [DecidableEq Ty] in
/-- A place strictly below one that is above no target and no base covers
neither. -/
theorem below_excluded {q a : Place} {w : RowSelection Ty}
    (targets : ∀ z ∈ w.targets, machineRel.properPrefix q z = false)
    (base : ∀ b ∈ w.held.base, q.covers b = false)
    (covers : q.covers a = true) (strict : q.path.length < a.path.length) :
    (∀ z ∈ w.targets, a.covers z = false) ∧ (∀ b ∈ w.held.base, a.covers b = false) := by
  constructor
  · intro z hz
    cases hit : a.covers z with
    | false => rfl
    | true =>
      obtain ⟨root, pref⟩ := ov_covers_iff.mp (ov_covers_trans covers hit)
      have lt := Nat.lt_of_lt_of_le strict (ov_covers_iff.mp hit).2.length_le
      have proper := RowEditClass.proper_of_prefix root.symm lt pref
      rw [targets z hz] at proper
      contradiction
  · intro b hb
    cases hit : a.covers b with
    | false => rfl
    | true =>
      have bad := ov_covers_trans covers hit
      rw [base b hb] at bad
      contradiction

/-- What a selection has of a window an end take edits: no target lies strictly
under the window but a descriptor word of it, and no range base at or under it. -/
def Aside (q : Place) (w : RowSelection Ty) : Prop :=
  (∀ z ∈ w.targets, machineRel.properPrefix q z = false ∨ ∃ i < Layout.slots, z = q.below [i]) ∧
    ∀ b ∈ w.held.base, q.covers b = false

omit [DecidableEq Ty] in
/-- The comparison with a selection, read as one of what is held. -/
theorem aside_of {q : Place} {w : RowSelection Ty} (nf : q.root.isFrozen = false) (places : y.places = w.targets) (base : y.base? = w.held.base)
    (window : (∃ i < Layout.slots, y = .one (q.below [i])) ∨ RowComparison.NoProper (.one q) y) : Aside q w := by
  rcases window with ⟨i, lt, rfl⟩ | clear
  · refine ⟨fun z hz => .inr ⟨i, lt, ?_⟩, fun b hb => ?_⟩
    · rw [← places] at hz
      simpa [Sel.places] using hz
    · rw [← base] at hb
      simp [Sel.base?] at hb
  · exact ⟨fun z hz => .inl (ov_unfrozen nf (clear.1 _ (by simp [Sel.places]) z (by rw [places]; exact hz))),
      fun b hb => ov_unfrozen nf (clear.2 _ (by simp [Sel.places]) b (by rw [base]; exact hb))⟩

omit [DecidableEq Ty] in
/-- A place strictly below the window is strictly above no target and covers no
range base; deeper than its words, it covers no target. -/
theorem Aside.below {q a : Place} {w : RowSelection Ty} (aside : Aside q w)
    (covers : q.covers a = true) (strict : q.path.length < a.path.length) :
    (∀ z ∈ w.targets, machineRel.properPrefix a z = false) ∧
      (q.path.length + 1 < a.path.length → ∀ z ∈ w.targets, a.covers z = false) ∧
      ∀ b ∈ w.held.base, a.covers b = false := by
  have miss {z : Place} (clear : machineRel.properPrefix q z = false) : a.covers z = false := by
    cases hit : a.covers z with
    | false => rfl
    | true =>
      obtain ⟨root, pref⟩ := ov_covers_iff.mp (ov_covers_trans covers hit)
      have lt := Nat.lt_of_lt_of_le strict (ov_covers_iff.mp hit).2.length_le
      rw [RowEditClass.proper_of_prefix root.symm lt pref] at clear
      cases clear
  refine ⟨fun z hz => ?_, fun deep z hz => ?_, fun b hb => ?_⟩
  · rcases aside.1 z hz with clear | ⟨i, _, rfl⟩
    · exact RowEditClass.proper_of_covers (miss clear)
    · have short : (q.below [i]).path.length ≤ a.path.length := by
        simp only [Place.below, List.length_append, List.length_cons, List.length_nil]
        omega
      cases hit : machineRel.properPrefix a (q.below [i]) with
      | false => rfl
      | true =>
        simp only [machineRel, Bool.and_eq_true, decide_eq_true_eq] at hit
        omega
  · rcases aside.1 z hz with clear | ⟨i, _, rfl⟩
    · exact miss clear
    · cases hit : a.covers (q.below [i]) with
      | false => rfl
      | true =>
        have le := (ov_covers_iff.mp hit).2.length_le
        simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at le
        omega
  · cases hit : a.covers b with
    | false => rfl
    | true =>
      have bad := ov_covers_trans covers hit
      rw [aside.2 b hb] at bad
      cases bad

omit [DecidableEq Ty] in
/-- No walk that ends at the selection steps into the slots of the window. -/
private theorem no_projection {q : Place} {w : RowSelection Ty}
    (held : w.held.targets = some w.targets) (aside : Aside q w)
    (inside : (∀ z ∈ w.targets, ∃ k, Layout.slots ≤ k ∧ (q.below [k]).covers z = true) ∧
      (∀ b ∈ w.held.base, q.covers b = true)) : False := by
  obtain ⟨y, _, places, baseEq⟩ := RowEdit.held_selection held
  cases y with
  | one z =>
    have mem : z ∈ w.targets := by rw [← places]; simp [Sel.places]
    obtain ⟨k, part, hit⟩ := inside.1 z mem
    have strict : q.path.length < (q.below [k]).path.length := by simp [Place.below]
    obtain ⟨root, pref⟩ := ov_covers_iff.mp (ov_covers_trans (ov_covers_below q [k]) hit)
    have lt := Nat.lt_of_lt_of_le strict (ov_covers_iff.mp hit).2.length_le
    rcases aside.1 z mem with clear | ⟨i, small, rfl⟩
    · rw [RowEditClass.proper_of_prefix root.symm lt pref] at clear
      cases clear
    · rcases cover_one hit with above | same
      · have le := (ov_covers_iff.mp above).2.length_le
        omega
      · obtain ⟨_, rfl⟩ := below_one_inj same
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le small part)
  | elems b es =>
    have mem : b ∈ w.held.base := by rw [← baseEq]; rfl
    have hit := inside.2 b mem
    rw [aside.2 b mem] at hit
    contradiction

/-- The known path of any qualified witness cannot read a descriptor of
the window when the entry comparison excludes its targets and base there. -/
theorem known_storage_excluded {tc : TypeCells Ty} {val : Valuation} {now : Store}
    {act : ActId} {w : RowSelection Ty} {q : Place}
    (held : w.held.targets = some w.targets) (out : w.Outside)
    (holds : locHolds tc val now act w.loc w.targets w.held.base = true)
    (hd : .deref ∉ w.loc.known.steps)
    (aside : Aside q w) :
    ∀ step, ¬ w.loc.knownStorageStep tc val now act q step := by
  intro step use
  obtain ⟨slot, n, atStep, atBase⟩ := use
  have encloses := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encloses atBase
  exact no_projection held aside ⟨RowEdit.projected_slots hd out encloses atStep slot atBase,
    (RowEdit.projected_encloses hd out encloses held atStep atBase).2⟩

/-- The same of both walks of a location that reads what a selection holds. -/
theorem storage_excluded {tc : TypeCells Ty} {val : Valuation} {now : Store}
    {act : ActId} {w : RowSelection Ty} {q : Place}
    (held : w.held.targets = some w.targets) (out : w.Outside)
    (holds : locHolds tc val now act w.loc w.targets w.held.base = true)
    (below : w.loc.readsBelow tc val now G w.held = true)
    (hd : .deref ∉ w.loc.known.steps) (nd : w.loc.suffixResolved)
    (aside : Aside q w) :
    ∀ step, ¬ w.loc.storageStep tc val now act G q step := by
  intro step use
  rcases use with known | ⟨slot, path, id, ss, _, start, n, loc, map, atStep, atBase⟩
  · exact known_storage_excluded held out holds hd aside step known
  obtain ⟨y, _, places, baseEq, selected⟩ := RowEditAccess.selected_reads held holds below hd nd
  rw [loc] at selected
  obtain ⟨resolved, start', map', _, final, run, capture⟩ := selected.2.2
  have same := Option.some.inj (map'.symm.trans map)
  subst start'
  have yPrefix := Sel.matchesCapture_prefix capture
  have enclosure : Encloses (some final) w.targets w.held.base := by
    rw [← places, ← baseEq]
    refine ⟨fun z hz _ => .of_mem (yPrefix.places_subset hz) (ov_covers_refl _), ?_⟩
    intro b hb _
    rw [yPrefix.base_eq] at hb
    cases final with
    | one => cases hb
    | elems b es => cases hb; exact .inr ⟨_, es, rfl, rfl, rfl⟩
  rw [← (ov_stepsFrom run (shaped run)).1] at enclosure
  have before := (ov_stepsFrom atBase (shaped atBase)).1
  exact no_projection held aside ⟨RowEdit.projected_slots resolved out enclosure atStep slot before,
    (RowEdit.projected_encloses resolved out enclosure held atStep before).2⟩

omit [DecidableEq Ty] in
/-- The length write of an end take covers no descriptor word of a storage with
a selected slot, nor of a range's base: the window is no such storage. -/
private theorem slots_aside {tc : TypeCells Ty} {now : Store} {rt : Root → Option Ty}
    {a : Access} {q : Place} {w : RowSelection Ty} (word : a.place = q.below [Layout.len])
    (aside : Aside q w) : slotWordsKept tc now rt a w = true := by
  have covers : q.covers a.place = true := by rw [word]; exact ov_covers_below _ _
  obtain ⟨targets, _, base⟩ := aside.below covers (by simp [word, Place.below])
  refine RowEditClass.slot_words_above (fun Q t i _ _ selected hit => ?_) targets base
  rcases cover_one hit with above | same
  · exact above
  exfalso
  rw [word] at same
  obtain ⟨rfl, _⟩ := below_one_inj same
  rcases selected with ⟨j, mem⟩ | mem
  · rcases aside.1 _ mem with clear | ⟨k, _, eq⟩
    · simp [machineRel, Place.below] at clear
      rw [List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at clear
      cases clear
    · have len := congrArg (fun p : Place => p.path.length) eq
      simp [Place.below] at len
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp mem)
    have hit := aside.2 c hc
    rw [ov_covers_refl] at hit
    cases hit

/-- The window an end take shortens is a storage when its length is written. -/
theorem shorten_storage (k : d.toRowRun.TakeAccesses pre p dest s prior) :
    ∃ t, RowEdit.storageAt d.R.tc k.shorten.before (d.R.rootTy d.st.frames k.shorten.before) k.window = some t := by
  obtain ⟨_, _, _, _, typed⟩ := k.shortenOperand (p.extend [.measure Layout.len]) rfl
  have last : (p.extend [.measure Layout.len]).steps.getLast? = some (.measure Layout.len) := by
    simp [RPlace.extend]
  have write : (k.shorten.access.kind == .read) = false := by rw [k.shortenKind]; rfl
  simp only [RowEdit.editTyped, write, Bool.false_eq_true, ↓reduceIte, last, Bool.and_eq_true] at typed
  have base := typed.2
  rw [k.shortenPlace] at base
  simp only [Place.below, List.dropLast_concat] at base
  obtain ⟨t, storage⟩ := Option.isSome_iff_exists.mp base
  exact ⟨t, (d.storage_after (window_unfrozen k)).symm.trans storage⟩

theorem rowPopSharesFromInput :
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowInput C P Ty)
    (pre : List (Ev Ty)) (e : Ev Ty) (s : Store) (prior : List RowEvent) (G : TargetMap)
    (x : RowAccess d.toRowRun) (sa : SAccess Ty) (h : Holder Ty) (w : RowSelection Ty),
    let val := d.R.val d.m d.f
    let a := (d.captures pre).input
    d.boundary pre s prior → d.prefixFacts pre s prior →
    x.atEvent pre e sa → x.factsAt sa →
    (∃ p dest, e = .pop p dest ∧ sa.kind ≠ .read ∧ sa.place ≠ none) →
    CompareAt d.context val d.m.store x.before d.f.act →
    (d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before ∧
      ∀ n ∈ d.b.atomicBinders, x.access.place ≠ Place.binding d.f.act n) →
    targetsShared d.R.tc val s (d.R.rootTy d.st.frames s) d.b d.f.act G a = true →
    h ∈ a.holders → h ∈ (evStep d.context a e).1.holders → h.invalid = none → h.name ∉ e.boundRefs →
    w.Witness d.R.tc val d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h →
    x.KeepsPath h w ∧ w.observations d.R.tc val d.f.act G x.before x.after x.access ∧
    w.Witness d.R.tc val d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h := by
  intro C P Ty _ _ d pre e s prior G x sa h w
  dsimp only
  intro boundary _ atEvent facts edit _ roots shared member survives valid _ witness
  obtain ⟨p, dest, rfl, nonread, place⟩ := edit
  have event := atEvent
  obtain ⟨post, _, _, events, _⟩ := event
  obtain ⟨k⟩ := d.toRowRun.take_accesses pre p dest post events s prior boundary
  have indices := k.accesses x sa atEvent nonread place
  obtain ⟨y, places, baseEq, window⟩ :=
    window_noProper_known k events boundary shared member survives valid indices witness.1
  have aside := aside_of (window_unfrozen k) places baseEq window
  obtain ⟨hd, nd⟩ := RowEdit.witness_resolved boundary.1 member witness.1.2.2.1
  have ranges := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  have finish
      (tests : keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true)
      (binds : RowEdit.bindingsKept d.f.act h.name w.loc.root x.access)
      (slots : slotWordsKept d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access w = true)
      (classified : RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access
        (w.loc.storageStep d.R.tc (d.R.val d.m d.f) x.before d.f.act G)) :
      x.KeepsPath h w ∧ w.observations d.R.tc (d.R.val d.m d.f) d.f.act G x.before x.after x.access ∧
        w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h := by
    have step := RowEdit.rowEditWalk P Ty d.R.tc (d.R.val d.m d.f) (d.R.rootTy d.st.frames x.before)
      d.b d.f.act d.strand (d.m.originOf d.strand) d.st.reach x.row x.next x.before x.after x.access x.added h w
      (RowEditAccess.lawful d) ranges x.advance hd binds tests
      (RowEdit.known_outside witness.1 fun _ => rfl)
    obtain ⟨kept, observed, after⟩ := step.2 G witness nd classified
    exact ⟨⟨tests, kept, slots⟩, observed, by rw [roots.1]; exact after⟩
  rcases indices with take | shorten
  · obtain ⟨before, access⟩ := matching_access (take.trans k.takeIndex.symm)
    have kind := (congrArg Access.kind access).trans k.takeKind
    have mark := (congrArg Access.updateTarget access).trans k.takeMark
    obtain ⟨i, slot⟩ := take_below k
    have eq := (congrArg Access.place access).trans slot
    obtain ⟨_, deep, base⟩ := aside.below (a := x.access.place)
      (by rw [eq]; exact ov_covers_below _ _) (by simp [eq, Place.below])
    have targets := deep (by simp [eq, Place.below])
    obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
    replace typed := (k.take.edit_address (by rw [k.takeKind]; decide) _).symm.trans typed
    rw [← before, ← access] at typed
    exact finish (RowEditAccess.keeps_consume kind mark w _ _ targets base)
      (RowEditAccess.typed_bindings_kept events member witness.1 rfl typed)
      (RowEditClass.slot_words_kept (.inl ⟨t, typed⟩)
        (fun z hz => RowEditClass.proper_of_covers (targets z hz)) base)
      (.inr (.inr (.inl ⟨t, typed⟩)))
  · obtain ⟨before, access⟩ := matching_access (shorten.trans k.shortenIndex.symm)
    have kind := (congrArg Access.kind access).trans k.shortenKind
    have eq := (congrArg Access.place access).trans k.shortenPlace
    obtain ⟨t, storage⟩ := shorten_storage k
    rw [← before] at storage
    have typed := (RowEdit.storage_facts storage).1
    have sameRoot := congrArg Place.root eq
    have covers : k.window.covers x.access.place = true := by rw [eq]; exact ov_covers_below _ _
    obtain ⟨targets, _, base⟩ := aside.below covers (by simp [eq, Place.below])
    exact finish (RowEditAccess.keeps_write (.inl kind) w _ _
      targets base)
      (RowEditAccess.typed_bindings_kept (a := k.window) events member witness.1 sameRoot typed)
      (slots_aside eq aside)
      (.inr (.inr (.inr ⟨k.window, t, kind, eq, storage,
        storage_excluded witness.1.2.1 (RowEdit.known_outside witness.1 fun _ => rfl) witness.1.2.2.2.1 witness.reads hd nd aside⟩)))

theorem rowPopShares : RowPopShares := by
  intro C P Ty _ _ d
  exact rowPopSharesFromInput C P Ty d.toInput

/-- An end take's two window edits keep every selection of a holder the take
leaves valid whose known path takes no referent step, beside the witness the
induction carries: the entry comparison excludes the window from the
selection's targets and base (`window_noProper_known`), and its known path
reads no word of the window (`known_storage_excluded`). -/
theorem keeps_selected (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    {x : RowAccess d.toRowRun} {sa : SAccess Ty} {w : RowSelection Ty}
    (atEvent : x.atEvent pre (.pop p dest) sa) (facts : x.factsAt sa)
    (nonread : sa.kind ≠ .read) (place : sa.place ≠ none)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h)
    (hd : .deref ∉ w.loc.known.steps) :
    x.KeepsPath h w := by
  obtain ⟨k⟩ := d.toRowRun.take_accesses pre p dest post events s prior boundary
  have indices := k.accesses x sa atEvent nonread place
  obtain ⟨y, places, baseEq, window⟩ :=
    window_noProper_known k events boundary shared member survives valid indices known
  have aside := aside_of (window_unfrozen k) places baseEq window
  have ranges := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  have finish
      (tests : keepsPathTests d.strand (d.m.originOf d.strand) x.access w = true)
      (binds : RowEdit.bindingsKept d.f.act h.name w.loc.root x.access)
      (slots : slotWordsKept d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access w = true)
      (classified : RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access
        (w.loc.knownStorageStep d.R.tc (d.R.val d.m d.f) x.before d.f.act)) :
      x.KeepsPath h w := by
    have kept := (RowEdit.rowEditKnown (RowEditAccess.lawful d) ranges x.advance hd binds tests
      (RowEdit.known_outside known fun _ => rfl) known
      classified).1
    exact ⟨tests, kept, slots⟩
  rcases indices with take | shorten
  · obtain ⟨before, access⟩ := matching_access (take.trans k.takeIndex.symm)
    have kind := (congrArg Access.kind access).trans k.takeKind
    have mark := (congrArg Access.updateTarget access).trans k.takeMark
    obtain ⟨i, slot⟩ := take_below k
    have eq := (congrArg Access.place access).trans slot
    obtain ⟨_, deep, base⟩ := aside.below (a := x.access.place)
      (by rw [eq]; exact ov_covers_below _ _) (by simp [eq, Place.below])
    have targets := deep (by simp [eq, Place.below])
    obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
    replace typed := (k.take.edit_address (by rw [k.takeKind]; decide) _).symm.trans typed
    rw [← before, ← access] at typed
    exact finish (RowEditAccess.keeps_consume kind mark w _ _ targets base)
      (RowEditAccess.typed_bindings_kept events member known rfl typed)
      (RowEditClass.slot_words_kept (.inl ⟨t, typed⟩)
        (fun z hz => RowEditClass.proper_of_covers (targets z hz)) base)
      (.inr (.inr (.inl ⟨t, typed⟩)))
  · obtain ⟨before, access⟩ := matching_access (shorten.trans k.shortenIndex.symm)
    have kind := (congrArg Access.kind access).trans k.shortenKind
    have eq := (congrArg Access.place access).trans k.shortenPlace
    obtain ⟨t, storage⟩ := shorten_storage k
    rw [← before] at storage
    have typed := (RowEdit.storage_facts storage).1
    have sameRoot := congrArg Place.root eq
    have covers : k.window.covers x.access.place = true := by rw [eq]; exact ov_covers_below _ _
    obtain ⟨targets, _, base⟩ := aside.below covers (by simp [eq, Place.below])
    exact finish (RowEditAccess.keeps_write (.inl kind) w _ _
      targets base)
      (RowEditAccess.typed_bindings_kept (a := k.window) events member known sameRoot typed)
      (slots_aside eq aside)
      (.inr (.inr (.inr ⟨k.window, t, kind, eq, storage,
        known_storage_excluded known.2.1 (RowEdit.known_outside known fun _ => rfl) known.2.2.2.1 hd aside⟩)))

end Kernel.RowPop
