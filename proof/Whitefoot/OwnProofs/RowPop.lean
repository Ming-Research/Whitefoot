import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowEditShares
import Whitefoot.OwnProofs.RowPopComparison
import Whitefoot.OwnProofs.RowPrefixes

/-! # Preserving reference selections during an end take [OP-10, REF-2] -/

namespace Kernel.RowPop
open Joins RowComparison

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}
  {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String} {s : Store} {prior : List RowEvent}
  {G : TargetMap} {h : Holder Ty} {y : Sel}

private theorem window_typed (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (operand : k.len.operandAt (wordRead (resolve (d.captures pre).input p) p Layout.len)) :
    RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act prior) p = some (.one k.window) ∧
    ∃ t, RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window = some t := by
  obtain ⟨_, _, _, fresh, _⟩ := operand (p.extend [.measure Layout.len]) rfl
  rw [k.lenStore, k.lenRefs] at fresh
  unfold RowEdit.fresh at fresh
  rw [resolve_final_step _ _ _ _ _ p (.measure Layout.len) (by simp)] at fresh
  obtain ⟨z, hz, last⟩ := Option.bind_eq_some_iff.mp fresh
  have first : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act prior) p = some z := hz
  have same := Option.some.inj ((RowEdit.fresh_resolves first).symm.trans k.resolves)
  subst z
  simp only [RowEdit.freshStep] at last
  split at last
  · rename_i fits
    refine ⟨first, ?_⟩
    change (RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window).isSome &&
      decide (Layout.len < Layout.slots) = true at fits
    cases ht : RowEdit.storageAt d.R.tc s (d.R.rootTy d.st.frames s) k.window with
    | none => simp [ht] at fits
    | some t => exact ⟨t, rfl⟩
  · contradiction

private theorem entry_witness
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders) (valid : h.invalid = none) :
    ∃ w : RowSelection Ty, w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G s
      (d.R.rootTy d.st.frames s) d.b h := by
  have hit := List.all_eq_true.mp shared h member
  rw [valid, Option.isSome_none, Bool.false_or] at hit
  cases stored : s.root? (.binding d.f.act h.name) with
  | none => simp [stored] at hit
  | some held =>
    cases targets : held.targets with
    | none => simp [stored, targets] at hit
    | some ts =>
      simp only [stored, targets, Bool.and_eq_true, List.any_eq_true] at hit
      obtain ⟨qualified, l, member, ⟨holds, typed⟩, below⟩ := hit
      exact ⟨⟨held, ts, l⟩, ⟨stored, targets, member, holds, qualified, typed⟩, below⟩

/-- At the operation's entry the actual window is neither a strict
ancestor of a surviving reference's selection nor an ancestor of its
range base. Both selections use the same target map. -/
theorem window_noProper (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    (selectedAtEntry : (s.root? (.binding d.f.act h.name)).bind Held.sel? = some y) :
    RowComparison.NoProper (.one k.window) y := by
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 k.len).2 _ _ _ k.lenEvent
  obtain ⟨fresh, wt, storage⟩ := window_typed k facts.2.2.2.1
  obtain ⟨roots, held, grounds⟩ := facts.2.2.2.2
  rw [k.lenStore] at roots held grounds
  have checked := RowBinding.take_checked (d := d) events
  obtain ⟨l, hl, window⟩ := RowBinding.take_location events boundary k.type roots shared fresh
  obtain ⟨w, witness⟩ := entry_witness shared member valid
  have paths := (RowEdit.prefix_good (d := d.toRowRun) boundary.1).holders.paths h member w.loc witness.1.2.2.1
  obtain ⟨y', hy, places, base, holder⟩ := RowEditAccess.selected_witness witness
    (fun hm => paths.known _ hm rfl) paths.suffix
  have same : y' = y := by
    rw [witness.1.1, Option.bind_some, hy] at selectedAtEntry
    exact Option.some.inj selectedAtEntry
  subst y'
  have cells := RowEditAccess.lawful d
  have answers := d.reached.2.1 d.m d.strand d.st d.f d.fn d.j d.running d.point
  have entryHeld := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at entryHeld
  have comp := rowComparisonSound Ty d.context (d.R.val d.m d.f) d.m.store s d.f.act
    cells entryHeld.1.2.2 held roots answers grounds
  have f : Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store s d.f.act :=
    ⟨cells, held, answers, fun _ _ _ _ ha hx hy => comp.1 _ _ _ _ ha (hx.comparedAt roots) (hy.comparedAt roots)⟩
  have test := RowEditAccess.pop_survives d.context (d.captures pre).input p dest h k.windowTy valid
    checked k.type survives l hl w.loc witness.1.2.2.1
  apply noProper_of_survival f comp roots window holder paths.knownParts paths.suffixParts test
  intro i hi enclosed
  have typed := RowEditAccess.targets_typed witness.1.2.1 witness.1.2.2.2.2.1
  cases y with
  | one z =>
    have mem : z ∈ w.targets := by rw [← places]; simp [Sel.places]
    obtain ⟨zt, addr⟩ := typed.1 z mem
    obtain ⟨a, ha, covers⟩ := enclosed.1 z (by simp [Sel.places])
    obtain rfl := ov_mem_one.mp ha
    rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) addr] at covers
    contradiction
  | elems b es =>
    have mem : b ∈ w.held.base := by rw [← base]; rfl
    obtain ⟨bt, bs⟩ := typed.2 b mem
    rcases enclosed.2 b rfl with ⟨a, ha, covers⟩ | ⟨_, impossible⟩
    · obtain rfl := ov_mem_one.mp ha
      rw [RowEditAccess.word_apart storage (Nat.ne_of_lt hi) (RowEdit.storage_facts bs).1] at covers
      contradiction
    · cases impossible

private theorem adjacent_store {x prev : RowAccess d.toRowRun}
    (adjacent : (RowEvent.accesses prev.prior).length + 1 = (RowEvent.accesses x.prior).length) :
    x.before = prev.after := by
  have after := prev.snapshot_after
  rw [adjacent] at after
  exact Option.some.inj (x.path.storeBefore.symm.trans after)

private theorem matching_access {x z : RowAccess d.toRowRun}
    (index : (RowEvent.accesses x.prior).length = (RowEvent.accesses z.prior).length) :
    x.before = z.before ∧ x.access = z.access := by
  have access := x.traceAccess
  rw [index] at access
  exact ⟨(x.path.same_cut d.f.point z.path index).1, Option.some.inj (access.symm.trans z.traceAccess)⟩

private theorem take_below (k : d.toRowRun.TakeAccesses pre p dest s prior) :
    ∃ i, k.take.access.place = k.window.below [Layout.slots, i] := by
  obtain ⟨last, selected, mem⟩ := k.slot
  have step := (formation_ok selected).1
  change ovStep d.R.tc (d.R.val d.m d.f) s (some (.one k.window)) (.part k.windowTy .last) = some last at step
  rw [ov_step_some] at step
  cases ht : descriptor s k.window with
  | none => simp [selStep, ht] at step
  | some words =>
    obtain ⟨len, head, cap⟩ := words
    simp only [selStep, ht, Option.map_some, Option.some.injEq] at step
    rw [← step] at mem
    exact ov_slotsOf_slotPlaces _ _ _ _ _ _ mem

private theorem root_before_edit (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post)
    {x : RowAccess d.toRowRun} {w : RowSelection Ty}
    (indices : (RowEvent.accesses x.prior).length = k.start + 3 ∨
      (RowEvent.accesses x.prior).length = k.start + 5)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h) :
    s.root? (.binding d.f.act h.name) = some w.held := by
  rcases indices with take | shorten
  · have same := (matching_access (take.trans k.takeIndex.symm)).1.trans k.takeStore
    exact same ▸ known.1
  have beforePut : k.put.before = k.take.after := adjacent_store (by rw [k.takeIndex, k.putIndex])
  have beforeShorten : x.before = k.put.after := adjacent_store (by rw [k.putIndex, shorten])
  obtain ⟨t, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
  have own := (RowEditEvents.ev_facts d events).own dest (by simp [Ev.valueWrites])
  have different : dest ≠ h.name := by
    intro eq
    rw [eq] at own
    change d.b.isOwn h.name = true at own
    simp [Body.isOwn, decl] at own
  have through (a : RowAccess d.toRowRun)
      (away : a.access.place ≠ Place.binding d.f.act h.name)
      (root : a.after.root? (.binding d.f.act h.name) = some w.held) :
      a.before.root? (.binding d.f.act h.name) = some w.held := by
    rcases a.advance.storeEffect with ⟨same, _⟩ | ⟨v, put, _, _⟩
    · rwa [same] at root
    · exact (reference_after_put put root known.2.1).elim id (fun hit => (away hit.1).elim)
  have putAway : k.put.access.place ≠ Place.binding d.f.act h.name := by
    rw [k.putPlace]
    intro eq
    exact different (Root.binding.inj (congrArg Place.root eq)).2
  have takeAway : k.take.access.place ≠ Place.binding d.f.act h.name := by
    obtain ⟨i, eq⟩ := take_below k
    intro hit
    have path := congrArg Place.path (eq.symm.trans hit)
    simp [Place.below, Place.binding] at path
  have afterPut : k.put.after.root? (.binding d.f.act h.name) = some w.held := beforeShorten ▸ known.1
  have afterTake : k.take.after.root? (.binding d.f.act h.name) = some w.held :=
    beforePut ▸ through k.put putAway afterPut
  exact k.takeStore ▸ through k.take takeAway afterTake

private theorem window_noProper_known (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    {x : RowAccess d.toRowRun} {w : RowSelection Ty}
    (indices : (RowEvent.accesses x.prior).length = k.start + 3 ∨
      (RowEvent.accesses x.prior).length = k.start + 5)
    (known : w.Known d.R.tc (d.R.val d.m d.f) d.f.act x.before (d.R.rootTy d.st.frames x.before) d.b h) :
    ∃ y, y.places = w.targets ∧ y.base? = w.held.base ∧ RowComparison.NoProper (.one k.window) y := by
  have stored := root_before_edit k events indices known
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
    ∃ y, y.places = w.targets ∧ y.base? = w.held.base ∧ RowComparison.NoProper (.one k.window) y :=
  window_noProper_known k events boundary shared member survives valid (k.accesses x sa atEvent kind place)
    (RowEdit.selected_known selected)

omit [DecidableEq Ty] in
private theorem below_excluded {q a : Place} {w : RowSelection Ty}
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

omit [DecidableEq Ty] in
private theorem no_projection {q : Place} {w : RowSelection Ty}
    (held : w.held.targets = some w.targets)
    (targets : ∀ z ∈ w.targets, machineRel.properPrefix q z = false)
    (base : ∀ b ∈ w.held.base, q.covers b = false)
    (inside : (∀ z ∈ w.targets, q.covers z = true ∧ q.path.length < z.path.length) ∧
      (∀ b ∈ w.held.base, q.covers b = true)) : False := by
  obtain ⟨y, _, places, baseEq⟩ := RowEdit.held_selection held
  cases y with
  | one z =>
    have mem : z ∈ w.targets := by rw [← places]; simp [Sel.places]
    obtain ⟨covers, lt⟩ := inside.1 z mem
    obtain ⟨root, pref⟩ := ov_covers_iff.mp covers
    have hit := RowEditClass.proper_of_prefix root.symm lt pref
    rw [targets z mem] at hit
    contradiction
  | elems b es =>
    have mem : b ∈ w.held.base := by rw [← baseEq]; rfl
    have hit := inside.2 b mem
    rw [base b mem] at hit
    contradiction

/-- The known path of any qualified witness cannot read a descriptor of
the window when the entry comparison excludes its targets and base there. -/
theorem known_storage_excluded {tc : TypeCells Ty} {val : Valuation} {now : Store}
    {act : ActId} {rt : Root → Option Ty} {b : Body Ty} {w : RowSelection Ty} {q : Place}
    (known : w.Known tc val act now rt b h) (hd : .deref ∉ w.loc.known.steps)
    (targets : ∀ z ∈ w.targets, machineRel.properPrefix q z = false)
    (base : ∀ z ∈ w.held.base, q.covers z = false) :
    ∀ step, ¬ w.loc.knownStorageStep tc val now act q step := by
  intro step use
  obtain ⟨_, n, atStep, atBase⟩ := use
  have encloses := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp known.2.2.2.1).1
  rw [ov_conc_fold] at encloses atBase
  exact no_projection known.2.1 targets base (RowEdit.projected_encloses hd encloses known.2.1 atStep atBase)

private theorem storage_excluded {tc : TypeCells Ty} {val : Valuation} {now : Store}
    {act : ActId} {rt : Root → Option Ty} {b : Body Ty} {w : RowSelection Ty} {q : Place}
    (witness : w.Witness tc val act G now rt b h) (hd : .deref ∉ w.loc.known.steps)
    (nd : w.loc.suffixResolved)
    (targets : ∀ z ∈ w.targets, machineRel.properPrefix q z = false)
    (base : ∀ z ∈ w.held.base, q.covers z = false) :
    ∀ step, ¬ w.loc.storageStep tc val now act G q step := by
  intro step use
  rcases use with known | ⟨_, path, id, ss, start, n, loc, map, atStep, atBase⟩
  · exact known_storage_excluded witness.1 hd targets base step known
  obtain ⟨y, _, places, baseEq, selected⟩ := RowEditAccess.selected_witness witness hd nd
  rw [loc] at selected
  obtain ⟨resolved, start', map', _, final, run, capture⟩ := selected.2.2
  have same := Option.some.inj (map'.symm.trans map)
  subst start'
  have yPrefix := Sel.matchesCapture_prefix capture
  have enclosure : Encloses (some final) w.targets w.held.base := by
    rw [← places, ← baseEq]
    refine ⟨fun z hz => ⟨z, yPrefix.places_subset hz, ov_covers_refl _⟩, ?_⟩
    intro b hb
    rw [yPrefix.base_eq] at hb
    cases final with
    | one => cases hb
    | elems b es => cases hb; exact .inr ⟨es, rfl⟩
  rw [← (ov_stepsFrom run (shaped run)).1] at enclosure
  have before := (ov_stepsFrom atBase (shaped atBase)).1
  exact no_projection witness.1.2.1 targets base
    (RowEdit.projected_encloses resolved enclosure witness.1.2.1 atStep before)

omit [DecidableEq Ty] in
private theorem slots_below {tc : TypeCells Ty} {now : Store} {rt : Root → Option Ty}
    {a : Access} {q : Place} {t : Ty} {w : RowSelection Ty}
    (kind : a.kind = .write) (typed : RowEdit.addressTy tc now rt q = some t)
    (covers : q.covers a.place = true)
    (targets : ∀ z ∈ w.targets, machineRel.properPrefix q z = false)
    (base : ∀ b ∈ w.held.base, q.covers b = false) : slotWordsKept tc now rt a w = true := by
  let parent : Access := { a with place := q }
  have keeps : slotWordsKept tc now rt parent w = true :=
    RowEditClass.slot_words_kept (.inl ⟨t, typed⟩) targets base
  have misses : (slotWords tc now rt w).any q.covers = false := by
    simpa [slotWordsKept, parent, kind] using keeps
  have nonread : (a.kind == .read) = false := by rw [kind]; rfl
  simp only [slotWordsKept, nonread, Bool.false_or, Bool.not_eq_true']
  apply List.any_eq_false.mpr
  intro z mem hit
  exact List.any_eq_false.mp misses z mem (ov_covers_trans covers hit)

private theorem shorten_storage (k : d.toRowRun.TakeAccesses pre p dest s prior) :
    ∃ t, RowEdit.storageAt d.R.tc k.shorten.before (d.R.rootTy d.st.frames k.shorten.before) k.window = some t := by
  obtain ⟨sel, _, member, fresh, _⟩ := k.shortenOperand (p.extend [.measure Layout.len]) rfl
  obtain ⟨q, fits, rfl⟩ := RowKept.fresh_measure (root := p.root) (ys := p.steps) fresh
  have eq : k.shorten.access.place = q.below [Layout.len] := by simpa [Sel.places] using member
  have word := eq.symm.trans k.shortenPlace
  have same : q = k.window := by
    have root := congrArg Place.root word
    have path := congrArg Place.path word
    change q.path ++ [Layout.len] = k.window.path ++ [Layout.len] at path
    have equalPath := List.append_cancel_right path
    change Place.mk q.root q.path = Place.mk k.window.root k.window.path
    rw [Place.mk.injEq]
    exact ⟨root, equalPath⟩
  subst q
  exact Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp fits).1

theorem rowPopShares : RowPopShares := by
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
  have htargets : ∀ z ∈ w.targets, machineRel.properPrefix k.window z = false := by
    intro z hz
    exact window.1 _ (by simp [Sel.places]) z (by rw [places]; exact hz)
  have hbase : ∀ b ∈ w.held.base, k.window.covers b = false := by
    intro b hb
    exact window.2 _ (by simp [Sel.places]) b (by rw [baseEq]; exact hb)
  obtain ⟨hd, nd⟩ := RowEdit.witness_resolved boundary.1 member witness.1.2.2.1
  have ranges := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  have finish
      (tests : keepsTests d.strand (d.m.originOf d.strand) x.access w = true)
      (binds : RowEdit.bindingsKept d.f.act h.name w.loc.root x.access)
      (slots : slotWordsKept d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access w = true)
      (classified : RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access
        (w.loc.storageStep d.R.tc (d.R.val d.m d.f) x.before d.f.act G)) :
      x.Keeps h w ∧ w.observations d.R.tc (d.R.val d.m d.f) d.f.act G x.before x.after x.access ∧
        w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.after (d.R.rootTy d.st.frames x.after) d.b h := by
    have step := RowEdit.rowEditWalk P Ty d.R.tc (d.R.val d.m d.f) (d.R.rootTy d.st.frames x.before)
      d.b d.f.act d.strand (d.m.originOf d.strand) d.st.reach x.row x.next x.before x.after x.access x.added h w
      (RowEditAccess.lawful d) ranges x.advance hd binds tests
    obtain ⟨kept, observed, after⟩ := step.2 G witness nd classified
    exact ⟨by simp only [RowAccess.Keeps, keepsAccess, Bool.and_eq_true]; exact ⟨⟨tests, kept⟩, slots⟩,
      observed, by rw [roots.1]; exact after⟩
  rcases indices with take | shorten
  · obtain ⟨before, access⟩ := matching_access (take.trans k.takeIndex.symm)
    have kind := (congrArg Access.kind access).trans k.takeKind
    have mark := (congrArg Access.updateTarget access).trans k.takeMark
    obtain ⟨i, slot⟩ := take_below k
    have eq := (congrArg Access.place access).trans slot
    obtain ⟨targets, base⟩ := below_excluded (a := x.access.place) htargets hbase
      (by rw [eq]; exact ov_covers_below _ _) (by simp [eq, Place.below])
    obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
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
    obtain ⟨targets, base⟩ := below_excluded htargets hbase covers (by simp [eq, Place.below])
    exact finish (RowEditAccess.keeps_write (.inl kind) w _ _
      (fun z hz => RowEditClass.proper_of_covers (targets z hz)) base)
      (RowEditAccess.typed_bindings_kept (a := k.window) events member witness.1 sameRoot typed)
      (slots_below kind typed covers htargets hbase)
      (.inr (.inr (.inr ⟨k.window, t, kind, eq, storage, storage_excluded witness hd nd htargets hbase⟩)))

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
    x.Keeps h w := by
  obtain ⟨k⟩ := d.toRowRun.take_accesses pre p dest post events s prior boundary
  have indices := k.accesses x sa atEvent nonread place
  obtain ⟨y, places, baseEq, window⟩ :=
    window_noProper_known k events boundary shared member survives valid indices known
  have htargets : ∀ z ∈ w.targets, machineRel.properPrefix k.window z = false := by
    intro z hz
    exact window.1 _ (by simp [Sel.places]) z (by rw [places]; exact hz)
  have hbase : ∀ b ∈ w.held.base, k.window.covers b = false := by
    intro b hb
    exact window.2 _ (by simp [Sel.places]) b (by rw [baseEq]; exact hb)
  have ranges := (Bool.and_eq_true_iff.mp facts.2.2.2.2.2.1).2
  have finish
      (tests : keepsTests d.strand (d.m.originOf d.strand) x.access w = true)
      (binds : RowEdit.bindingsKept d.f.act h.name w.loc.root x.access)
      (slots : slotWordsKept d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access w = true)
      (classified : RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access
        (w.loc.knownStorageStep d.R.tc (d.R.val d.m d.f) x.before d.f.act)) :
      x.Keeps h w := by
    have kept := (RowEdit.rowEditKnown (RowEditAccess.lawful d) ranges x.advance hd binds tests known
      classified).1
    simp only [RowAccess.Keeps, keepsAccess, Bool.and_eq_true]
    exact ⟨⟨tests, kept⟩, slots⟩
  rcases indices with take | shorten
  · obtain ⟨before, access⟩ := matching_access (take.trans k.takeIndex.symm)
    have kind := (congrArg Access.kind access).trans k.takeKind
    have mark := (congrArg Access.updateTarget access).trans k.takeMark
    obtain ⟨i, slot⟩ := take_below k
    have eq := (congrArg Access.place access).trans slot
    obtain ⟨targets, base⟩ := below_excluded (a := x.access.place) htargets hbase
      (by rw [eq]; exact ov_covers_below _ _) (by simp [eq, Place.below])
    obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
    obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
      (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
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
    obtain ⟨targets, base⟩ := below_excluded htargets hbase covers (by simp [eq, Place.below])
    exact finish (RowEditAccess.keeps_write (.inl kind) w _ _
      (fun z hz => RowEditClass.proper_of_covers (targets z hz)) base)
      (RowEditAccess.typed_bindings_kept (a := k.window) events member known sameRoot typed)
      (slots_below kind typed covers htargets hbase)
      (.inr (.inr (.inr ⟨k.window, t, kind, eq, storage, known_storage_excluded known hd htargets hbase⟩)))

end Kernel.RowPop
