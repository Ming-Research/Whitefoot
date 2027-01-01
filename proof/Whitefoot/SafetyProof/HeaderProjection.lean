module

public import Whitefoot.SafetyProof.HeaderCopies
public import Whitefoot.SafetyProof.EdgeFacts
public import Whitefoot.DescribeProof.SiteReturn
public import Whitefoot.EntryHandleTypes
public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.CallProof.RowPlaces
public import Whitefoot.WalkSafe
public import Whitefoot.OwnProofs.KeptSteps
public import Whitefoot.OwnProofs.NamedBindings
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.ReferenceTracking

/-! # Reading a counted header through the stores at one projection boundary -/

@[expose] public section

namespace Kernel.MemberEntry

variable {m b q : Machine SourcePt} {k : InOrder.Kept}

/-- Only the store of the boundary machine is used. The projection may
have inserted events and may still hold names of earlier iterations. -/
theorem headerGet {P : Type} {b q : Machine P} (view : b.store = m.asSource.store) (carry : k.Carries b q)
    {p : Place} {v : Held} (get : m.store.get? p = some v) :
    q.store.get? (p.renamed (viewNames m.running)) = some (v.renamed (viewNames m.running)) := by
  have named : b.store.get? (p.renamed (viewNames m.running)) = some (v.renamed (viewNames m.running)) := by
    rw [view]
    exact (Store.get?_renamed (viewNames_injective _) m.store p).trans (by rw [get]; rfl)
  have kept := KeptSteps.get_store k named
  change (k.add b).store.get? _ = _ at kept
  unfold Store.get? at kept ⊢
  rw [carry.store] at kept
  exact kept

theorem headerCounts {P : Type} {b q : Machine P} (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ p v, q.store.get? p = some v → v.counted) :
    ∀ p v, m.store.get? p = some v → v.counted := by
  intro p v get
  have bound := counts _ _ (headerGet view carry get)
  cases v with
  | owned _ | ref _ _ => trivial
  | range base es ks =>
    simpa only [Held.renamed, Held.counted, List.length_map] using bound

/-- The last step of an iteration can retain only ranges that were
already bounded in its input store. Ordinary steps only drop entries. -/
theorem countedAfterIteration {old : InOrder.Kept} {was now : Store}
    (base : ActId) (ended : List Root) (part : k.roots.Sublist old.roots)
    (prior : ∀ x ∈ old.roots, x.2.counted)
    (once : (was.roots.map Prod.fst).Nodup)
    (counts : ∀ p v, was.get? p = some v → v.counted) :
    ∀ x ∈ (k.finish base ended was now).roots, x.2.counted := by
  rintro ⟨r, v⟩ mem
  rcases List.mem_append.mp mem with new | kept
  · exact counts ⟨r, []⟩ v (Store.root?_of_mem once (List.mem_filter.mp new).1)
  · exact prior _ (part.subset kept)

private theorem renamedRootCount {r : Root} {h : Held}
    (counts : ∀ p v, m.store.get? p = some v → v.counted)
    (hit : m.asSource.store.root? r = some h) : h.counted := by
  have mem := ov_root?_mem hit
  change (r, h) ∈ (m.store.renamed (viewNames m.running)).roots at mem
  unfold Store.renamed at mem
  obtain ⟨⟨a, _⟩, _, eq⟩ := List.mem_map.mp mem
  have key : viewNames m.running a = r := congrArg Prod.fst eq
  change (m.store.renamed (viewNames m.running)).root? r = some h at hit
  rw [← key, Store.root?_renamed (viewNames_injective _)] at hit
  obtain ⟨raw, original, rfl⟩ := Option.map_eq_some_iff.mp hit
  have bound := counts ⟨a, []⟩ raw original
  cases raw with
  | owned _ | ref _ _ => trivial
  | range base es ks =>
    simpa only [Held.renamed, Held.counted, List.length_map] using bound


/-- Transfer range bounds to a projection boundary. A lookup in the
renamed part must be the first lookup at its preimage, even if other
entries in the list have the same name. -/
theorem projectedCounts {P : Type} {b q : Machine P}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ p v, m.store.get? p = some v → v.counted)
    (kept : ∀ x ∈ k.roots, x.2.counted) :
    ∀ p v, q.store.get? p = some v → v.counted := by
  rintro ⟨r, path⟩ v get
  cases path with
  | cons =>
    obtain ⟨_, rfl⟩ := ov_get_deep (by simp) get
    trivial
  | nil =>
    change q.store.root? r = some v at get
    rw [← carry.store] at get
    change (k.store b.store).root? r = some v at get
    rw [InOrder.Kept.root?_store, view] at get
    cases hit : m.asSource.store.root? r with
    | none =>
      rw [hit] at get
      change k.root? r = some v at get
      obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp get
      exact kept x (List.mem_of_find?_eq_some found)
    | some h =>
      rw [hit] at get
      change some h = some v at get
      have hv := Option.some.inj get
      subst v
      exact renamedRootCount (m := m) counts hit


/-- Removing an activation introduces no new range. This also applies
to stores between projected turns. -/
theorem dropCounts {s : Store} (counts : DescribeProof.StoreCounts s) (act : ActId) :
    DescribeProof.StoreCounts (s.dropActivation act) := by
  apply DescribeProof.StoreCounts.of_roots
  intro root h get
  exact counts ⟨root, []⟩ h (Store.root?_of_dropActivation get)

/-- Each write copies the value of the immediately preceding read.
The next name is checked in the store left by that write. -/
theorem handBackCounts {r : StrandReach} {own : ActId} {owner : String → ActId}
    {names : List String} {s t : Store} {before after : List RowEvent} {ctl : Control SourcePt}
    (counts : DescribeProof.StoreCounts s)
    (ran : execRow r (Row.handBackEach own owner names) s before = .ok t after ctl) :
    ctl = .ret [] ∧ DescribeProof.StoreCounts t := by
  induction names generalizing s before with
  | nil =>
    rw [Row.handBackEach, execRow] at ran
    cases ran
    exact ⟨rfl, counts⟩
  | cons name names ih =>
    rw [Row.handBackEach, execRow] at ran
    split at ran
    · rename_i v _ get
      have bound := counts _ v get
      split at ran
      · exact ih counts ran
      · rw [execRow] at ran
        split at ran
        · rename_i next _ put
          refine ih (DescribeProof.StoreCounts.put counts put ?_) ran
          intro h eq
          rw [← Option.some.inj eq]
          exact bound
        · cases ran
    · cases ran

/-- A member returning to a caller passes the range bound through all
handback writes and the actual removal of the member activation. -/
theorem memberReturnCounts {code : Started SiteCode} {env : Env}
    {m u : Machine SourcePt} {st : Strand SourcePt} {f g : Frame SourcePt}
    {fs : List (Frame SourcePt)} {t : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {w : MemberAt}
    (running : Launch.Running code env m st f (g :: fs) t events ctl)
    (step : stepBy code env m st.id = some u)
    (role : f.point.caller = some (.member w)) (placed : code.code.hasMember w = true)
    (phase : f.point.phase = memberReturnPhase)
    (counts : DescribeProof.StoreCounts m.store) : DescribeProof.StoreCounts u.store := by
  have row := running.row
  change execRow st.reach (Code.rowAt code.code f.point f.act) m.store [] = _ at row
  rw [DescribeProof.Loop.returnRow role placed phase] at row
  obtain ⟨rfl, written⟩ := handBackCounts counts row
  obtain ⟨next, eff, raw, rfl⟩ := ReplaySteps.rowNextOf step running.lookup running.empty
    running.mode running.frames running.row
  change DescribeProof.StoreCounts next.store
  rw [DescribeProof.MemberStacks.ret_next raw, ReplayEffects.setStrand_store,
    Machine.dropActivation_store, Machine.emit_store, ReplaySteps.stamped_store]
  exact dropCounts written f.act

#print axioms handBackCounts
#print axioms memberReturnCounts

/-- A selection of distinct present slots fits in the physical slot array,
even when a window wraps or the selected places are out of order. -/
theorem rangeOfArray {store : Store} {base : RunBase} {es keys : List Place}
    {heap : Bool} {tag : Nat} {slots : Parts}
    (ok : rangeHeldOk (base.root, .range base es keys) = true)
    (present : ∀ q ∈ es, store.placeExists q = true)
    (array : store.get? (base.below [Layout.slots]) = some (.owned (.agg heap tag slots)))
    (small : slots.length < 2 ^ 64) : es.length < 2 ^ 64 := by
  obtain ⟨inside, distinct⟩ := ov_range_ok ok
  have subset : es ⊆ (List.range slots.length).map (fun i => base.below [Layout.slots, i]) := by
    intro q mem
    obtain ⟨i, rfl⟩ := inside q mem
    refine List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, rfl⟩
    have hit := (Bool.and_eq_true_iff.mp (present _ mem)).2
    change store.get? ⟨base.root, base.path ++ [Layout.slots]⟩ = _ at array
    simp only [Place.below, show base.path ++ [Layout.slots, i] =
      (base.path ++ [Layout.slots]) ++ [i] by rw [List.append_assoc]; rfl,
      List.getLast?_concat, List.dropLast_concat, array, decide_eq_true_eq] at hit
    exact hit
  have le := distinct.length_le_of_subset subset
  rw [List.length_map, List.length_range] at le
  exact Nat.lt_of_le_of_lt le small

/-- An ordinary storage has a physical capacity. For entries selected
by key, bound the number of indices, regardless of their magnitude. -/
def EntrySlots (store : Store) (base : RunBase) (es : List Place) : Prop :=
  (∃ heap tag slots, store.get? (base.below [Layout.slots]) =
    some (.owned (.agg heap tag slots)) ∧ slots.length < 2 ^ 64) ∨
  ∃ indices : List Nat, indices.length < 2 ^ 64 ∧
    es ⊆ indices.map (fun i => base.below [Layout.slots, i])

theorem EntrySlots.ofStorage {T : Type} [DecidableEq T] {tc : TypeCells T}
    {store : Store} {rt : Root → Option T} {base : RunBase} {es : List Place}
    {t : T} {n head cap : Nat} (law : LawfulCells tc)
    (storage : RowEdit.storageAt tc store rt base = some t)
    (target : TargetAt tc store rt t base)
    (desc : descriptor store base = some (n, head, cap)) : EntrySlots store base es := by
  have small := (ReferenceKinds.desc_small law target.fits rfl storage desc).2
  obtain ⟨_, _, _, elem⟩ := RowEdit.storage_facts storage
  obtain ⟨v, get, shape, _⟩ := target.storage elem desc
  have capacity := (ov_desc_words desc).2
  unfold wordAt at capacity
  rw [ov_get_below get] at capacity
  left
  rw [ov_get_below get]
  unfold windowShaped windowShapedExcept at shape
  split at shape
  · simp [Owned.at?, Parts.get?, Layout.cap] at capacity
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    refine ⟨_, _, _, rfl, ?_⟩
    rw [shape.1.1.1, capacity]
    exact small
  · cases shape

theorem EntrySlots.ofKeys {store : Store} {base : RunBase} {es : List Place}
    {p : Place} {v : Owned} {ks : Prelude.KeySet}
    (read : Prelude.KeySet.ofOwned v = some ks)
    (chosen : entriesAt p ks.capture = some (.elems base es)) : EntrySlots store base es := by
  unfold entriesAt at chosen
  rw [Prelude.KeySet.capturedKeys_capture] at chosen
  dsimp only at chosen
  split at chosen
  · cases chosen
    right
    refine ⟨ks.keys.map Sparse.index, ?_, ?_⟩
    · rw [List.length_map]
      exact ReferenceKinds.keys_small read
    · rw [List.map_map]
      exact List.Subset.refl _
  · cases chosen

#print axioms EntrySlots.ofStorage
#print axioms EntrySlots.ofKeys

/-- The initial bound needs only the selections at direct reference
parameters. For sparse storage the index list can be nonconsecutive. -/
theorem entryRangeBounds {T : Type} [DecidableEq T] {code : Started SiteCode}
    {tc : TypeCells T} {prog : OwnProgram T} {nodes : NodeMap SourcePt T} {body : Body T}
    (real : EntryRealized code tc prog nodes) (first : prog[0]? = some body)
    (capacity : ∀ y t, (y, t, BindMode.ref) ∈ body.params → ∀ base es keys,
      (y, Held.range base es keys) ∈ (Code.entryStart code).args →
      argPlaced tc (Machine.start code).store
        (stackRootTy prog nodes [] (Machine.start code).store) body y t (.elems base es) = true →
      EntrySlots (Machine.start code).store base es) :
    DescribeProof.StoreCounts (Machine.start code).store := by
  apply DescribeProof.StoreCounts.of_roots
  intro r h hit
  cases h with
  | owned _ | ref _ _ => trivial
  | range base es keys =>
    rcases Machine.start_root?_some hit with held | ⟨_, _, _, _, bad⟩
    · cases held with
      | arg mem =>
        obtain ⟨y, t, param, _, direct⟩ := real.referenceParameter first mem rfl
        have args := real.args body first
        obtain ⟨z, selected, placed⟩ := args.selections y t param _ direct
        change some (Sel.elems base es) = some z at selected
        cases Option.some.inj selected
        obtain ⟨ok, _, _, targets⟩ := (args.values.reference y t param _ direct).1
        rcases capacity y t param base es keys direct placed with
          ⟨_, _, _, array, small⟩ | ⟨indices, small, sub⟩
        · exact rangeOfArray ok (fun q hq => (targets q hq).present) array small
        · have le := (ov_range_ok ok).2.length_le_of_subset sub
          rw [List.length_map] at le
          exact Nat.lt_of_le_of_lt le small
    · cases bad

/-- Read the argument bounds in the form used before the first step. -/
theorem entryArgumentCounts {code : Started SiteCode}
    (initial : DescribeProof.StoreCounts (Machine.start code).store) :
    ∀ arg ∈ (Code.entryStart code).args, arg.2.counted := by
  rintro ⟨x, v⟩ mem
  exact initial (Place.binding (Code.entryStart code).act x) v (Machine.start_arg mem)

#print axioms entryRangeBounds
#print axioms entryArgumentCounts

/-- The selected process entry receives no reference. Only arguments
can install a range at startup, even when the caller retains storage. -/
theorem entryCountsOfSupport {code : Started SiteCode}
    (support : ∀ x h, (x, h) ∈ (Code.entryStart code).args → h.targets = none) :
    DescribeProof.StoreCounts (Machine.start code).store := by
  apply DescribeProof.StoreCounts.of_roots
  intro r h hit
  cases h with
  | owned _ | ref _ _ => trivial
  | range base es keys =>
    obtain ⟨x, _, mem⟩ := Machine.start_reference (c := code) (record := true)
      (EntryStart.mem_of_lookup hit) (ts := es) rfl
    cases support x _ mem

section StartRanges

variable {T : Type} [DecidableEq T] {code : Started SiteCode}
  {tc : TypeCells T} {prog : OwnProgram T} {nodes : NodeMap SourcePt T} {body : Body T}

/-- Use the body selected at index zero. Its process signature rules
out both a direct reference argument and a saved entry copy. -/
theorem processCounts (real : EntryRealized code tc prog nodes) (first : prog[0]? = some body)
    {inputs : T} (shape : body.params = [] ∨ ∃ x, body.params = [(x, inputs, BindMode.own)]) :
    DescribeProof.StoreCounts (Machine.start code).store := by
  apply entryCountsOfSupport
  intro x h mem
  cases targets : h.targets with
  | none => rfl
  | some ps =>
    obtain ⟨y, t, param, _⟩ := real.referenceParameter first mem (by rw [targets]; rfl)
    rcases shape with empty | ⟨name, one⟩
    · rw [empty] at param
      cases param
    · simp [one] at param

#print axioms entryCountsOfSupport
#print axioms processCounts

private theorem entryRootFit (real : EntryRealized code tc prog nodes)
    (constants : constantsHeld tc prog (Machine.start code).store = true)
    {r : Root} {t : T}
    (typed : stackRootTy prog nodes [] (Machine.start code).store r = some t) :
    holdsFitExcept tc (Machine.start code).store t ⟨r, []⟩ [] = true := by
  cases r with
  | constant => exact constantsHeld_fit constants typed
  | state | word | frozen => cases typed
  | binding act x =>
    change (if act = ([], 0) then nodes.caller x else none) = some t at typed
    split at typed
    · rename_i eq
      subst act
      obtain ⟨v, mem⟩ := real.typed x t typed
      obtain ⟨u, same, fit⟩ := real.caller x v mem
      have eq := Option.some.inj (same.symm.trans typed)
      subst u
      have get : (Machine.start code).store.get? (Place.binding ([], 0) x) = some (.owned v) :=
        Machine.start_root?_of_holds (.caller mem)
      change holdsFitExcept tc _ _ (Place.binding ([], 0) x) [] = true
      unfold holdsFitExcept
      rw [get]
      exact fit
    · cases typed

/-- A selected slot witnesses every step to the storage above it. Only
the caller's bindings and constants have a root type on the empty stack. -/
private theorem entryStorage (real : EntryRealized code tc prog nodes)
    (constants : constantsHeld tc prog (Machine.start code).store = true)
    (law : LawfulCells tc) {q : Place} {t e : T} {j : Nat}
    (addr : RowEdit.addressTy tc (Machine.start code).store
      (stackRootTy prog nodes [] (Machine.start code).store) q = some t)
    (slot : TargetAt tc (Machine.start code).store (stackRootTy prog nodes [] (Machine.start code).store)
      e (q.below [Layout.slots, j])) :
    TargetAt tc (Machine.start code).store (stackRootTy prog nodes [] (Machine.start code).store) t q := by
  let rt := stackRootTy prog nodes [] (Machine.start code).store
  have bound : FrameStep.Bound (Machine.start code).store := by
    intro act name has
    obtain ⟨v, hit⟩ := Option.isSome_iff_exists.mp has
    exact List.contains_iff_mem.mp (Machine.start_rootExists (EntryStart.mem_of_lookup hit))
  obtain ⟨u, declared, _⟩ := Option.bind_eq_some_iff.mp addr
  have root : RowEdit.addressTy tc (Machine.start code).store rt ⟨q.root, []⟩ = some u := by
    simp only [RowEdit.addressTy, rt, declared, Option.bind_some, RowEdit.route]
  have full := TargetAt.of_fit bound root (entryRootFit real constants declared)
  have above : (Place.mk q.root []).covers q = true := ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩
  refine (full.follow (d := q) law root above addr ?_).1
  obtain ⟨v, got, _⟩ := slot.value
  intro p covers
  exact slotsReady_of_exists slot.present (.inl (by simp [Store.holds, got]))
    p (ov_covers_trans covers (ov_covers_below q _))

private theorem ordinarySlots {store : Store} {rt : Root → Option T} {base : RunBase} {es : List Place}
    {t : T} (law : LawfulCells tc) (storage : RowEdit.storageAt tc store rt base = some t)
    (target : TargetAt tc store rt t base) (plain : tc.keyed t ≠ true) :
    EntrySlots store base es := by
  obtain ⟨_, flags, _, elem⟩ := RowEdit.storage_facts storage
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp flags
  obtain ⟨heap, tag, ps, get, fit⟩ := target.aggregate np nh
  have shape := (storage_fit_except (ex := []) fit rfl elem).1.resolve_left plain
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := window_form shape
  rw [eq] at get
  have desc : ∃ n head cap, descriptor store base = some (n, head, cap) := by
    unfold descriptor wordAt
    simp only [ov_get_below get]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨_, _, _, desc⟩ := desc
  exact EntrySlots.ofStorage law storage target desc

/-- Empty ranges need no descriptor. For nonempty ranges only a keyed
storage still needs the evidence for its selection by keys. -/
private theorem entryRanges (real : EntryRealized code tc prog nodes) (first : prog[0]? = some body)
    (constants : constantsHeld tc prog (Machine.start code).store = true) (law : LawfulCells tc)
    (keyed : ∀ y t, (y, t, BindMode.ref) ∈ body.params → ∀ base es keys,
      (y, Held.range base es keys) ∈ (Code.entryStart code).args → es ≠ [] →
      ∀ u, RowEdit.storageAt tc (Machine.start code).store
        (stackRootTy prog nodes [] (Machine.start code).store) base = some u →
      tc.keyed u = true → (tc.entryView t).isSome = true → EntrySlots (Machine.start code).store base es) :
    DescribeProof.StoreCounts (Machine.start code).store := by
  refine entryRangeBounds real first ?_
  intro y t param base es keys direct placed
  by_cases empty : es = []
  · subst es
    exact .inr ⟨[], by decide, List.nil_subset _⟩
  have valid : RowEdit.selectionTyped tc (Machine.start code).store
      (stackRootTy prog nodes [] (Machine.start code).store) t (.elems base es) = true := by
    rcases Bool.or_eq_true_iff.mp placed with valid | other
    · exact valid
    · simpa only [RowEdit.selectionPlaced, Bool.or_false] using (Bool.and_eq_true_iff.mp other).2
  obtain ⟨u, storage, shape⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp valid).1
  by_cases map : tc.keyed u = true
  · have same : tc.keyed u = (tc.entryView t).isSome :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp shape).2
    exact keyed y t param base es keys direct empty u storage map (same.symm.trans map)
  obtain ⟨ok, _, _, targets⟩ := ((real.args body first).values.reference y t param _ direct).1
  obtain ⟨q, mem⟩ := List.exists_mem_of_ne_nil es empty
  obtain ⟨j, rfl⟩ := (ov_range_ok ok).1 q mem
  exact ordinarySlots law storage
    (entryStorage real constants law (RowEdit.storage_facts storage).1 (targets _ mem)) map

theorem entryRangesOfKeys (real : EntryRealized code tc prog nodes) (first : prog[0]? = some body)
    (constants : constantsHeld tc prog (Machine.start code).store = true) (law : LawfulCells tc)
    (keyed : ∀ y t, (y, t, BindMode.ref) ∈ body.params → ∀ base es keys,
      (y, Held.range base es keys) ∈ (Code.entryStart code).args → es ≠ [] →
      ∀ u, RowEdit.storageAt tc (Machine.start code).store
        (stackRootTy prog nodes [] (Machine.start code).store) base = some u →
      tc.keyed u = true → EntrySlots (Machine.start code).store base es) :
    DescribeProof.StoreCounts (Machine.start code).store := by
  exact entryRanges real first constants law fun y t param base es keys direct ne u storage map _ =>
    keyed y t param base es keys direct ne u storage map

/-- At entry, only direct parameters declared as entry views need a
separate length check. The saved copies follow from the same arguments. -/
theorem entryCounts_iff (real : EntryRealized code tc prog nodes) (first : prog[0]? = some body)
    (constants : constantsHeld tc prog (Machine.start code).store = true) (law : LawfulCells tc) :
    DescribeProof.StoreCounts (Machine.start code).store ↔
      ∀ y t, (y, t, BindMode.ref) ∈ body.params → (tc.entryView t).isSome = true →
        ∀ base es keys, (y, Held.range base es keys) ∈ (Code.entryStart code).args →
          es.length < 2 ^ 64 := by
  constructor
  · intro initial y t _ _ base es keys direct
    exact entryArgumentCounts initial (y, .range base es keys) direct
  · intro lengths
    refine entryRanges real first constants law ?_
    intro y t param base es keys direct _ _ _ _ view
    have small := lengths y t param view base es keys direct
    obtain ⟨ok, _⟩ := ((real.args body first).values.reference y t param _ direct).1
    simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    refine .inr ⟨es.map (fun p => p.path.getLastD 0), by simpa using small, ?_⟩
    intro p mem
    refine List.mem_map.mpr ⟨p.path.getLastD 0, List.mem_map.mpr ⟨p, mem, rfl⟩, ?_⟩
    exact (ok.1 p mem).symm

theorem entryCountsWithoutViews (real : EntryRealized code tc prog nodes) (first : prog[0]? = some body)
    (constants : constantsHeld tc prog (Machine.start code).store = true) (law : LawfulCells tc)
    (plain : ∀ y t, (y, t, BindMode.ref) ∈ body.params → tc.entryView t = none) :
    DescribeProof.StoreCounts (Machine.start code).store := by
  apply (entryCounts_iff real first constants law).mpr
  intro y t param view
  rw [plain y t param] at view
  cases view

#print axioms entryCounts_iff
#print axioms entryCountsWithoutViews
#print axioms entryRangesOfKeys

end StartRanges

/-- A range longer than any previously stored range. This excludes
copies and subranges, even under another name or in a new activation. -/
def LongerAt (ms : Nat → Machine SourcePt) (i : Nat) (es : List Place) : Prop :=
  ∀ j ≤ i, ∀ p b ys ks, (ms j).store.get? p = some (.range b ys ks) → ys.length < es.length

theorem LongerAt.of_unbounded {ms : Nat → Machine SourcePt} {i : Nat} {es : List Place}
    (bounds : ∀ j ≤ i, DescribeProof.StoreCounts (ms j).store)
    (large : ¬ es.length < 2 ^ 64) : LongerAt ms i es := by
  intro j le p base ys keys hit
  exact Nat.lt_of_lt_of_le (bounds j le p _ hit : ys.length < 2 ^ 64) (Nat.le_of_not_lt large)

/-- Only ordinary rows can introduce a longer range. The launch case
uses the earlier saved values and the handback case uses its actual writes. -/
def OrdinaryRanges (code : Started SiteCode) (env : Env)
    (ms : Nat → Machine SourcePt) (n : Nat) : Prop :=
  ∀ i < n, (∀ j ≤ i, DescribeProof.StoreCounts (ms j).store) →
    ∀ st f fs t evs ctl, Launch.Running code env (ms i) st f fs t evs ctl →
    stepBy code env (ms i) st.id = some (ms (i+1)) →
    (¬ ∃ w, f.point.caller = some (.member w) ∧ code.code.hasMember w = true ∧
      f.point.phase = memberReturnPhase) →
    (¬ ∃ es cells dest, ctl = .overlap es cells dest) →
    ∀ act name base es keys,
      LongerAt ms i es →
      (ms (i+1)).store.root? (.binding act name) = some (.range base es keys) →
      (t.root? (.binding act name) = some (.range base es keys) ∨
        (name, Held.range base es keys) ∈ FrameReach.binds ctl) →
      es.length < 2 ^ 64

/-- A preparation witness also supplies the saved values when the
consumer already recovered the actual starter and its earlier step. -/
structure RangeSources (code : Started SiteCode) (env : Env)
    (ms : Nat → Machine SourcePt) (n : Nat) : Prop where
  preparation : ∀ i < n, ∀ st f fs es cells dest,
    Launch.Running code env (ms i) st f fs (ms i).store [] (.overlap es cells dest) →
    stepBy code env (ms i) st.id = some (ms (i+1)) →
    es ≠ [] → f.point.refs ≠ [] → Preparation code env ms i st f
  ordinary : OrdinaryRanges code env ms n

/-- A newly stored range can only have come from the selected strand's
row or its argument list. The base witnesses this even at length zero. -/
private theorem rangeInduction {code : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n : Nat}
    (run : RunTo code env ms n) (localRows : RowsStayLocalIn code env (ms n))
    (initial : DescribeProof.StoreCounts (Machine.start code).store)
    (ordinary : OrdinaryRanges code env ms n)
    (install : ∀ i < n, ∀ st f fs entries cells dest,
      Launch.Running code env (ms i) st f fs (ms i).store [] (.overlap entries cells dest) →
      stepBy code env (ms i) st.id = some (ms (i+1)) →
      (∀ j < i, DescribeProof.StoreCounts (ms j).store) →
      ∀ e ∈ entries, ∀ arg ∈ e.2, arg.2.counted) :
    ∀ i ≤ n, DescribeProof.StoreCounts (ms i).store := by
  suffices all : ∀ i ≤ n, FrameReach.Refs code env (ms i) ∧
      ∀ j ≤ i, DescribeProof.StoreCounts (ms j).store from (all n (Nat.le_refl n)).2
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by rw [run.1]; exact FrameReach.Refs.start, ?_⟩
    intro j le
    rw [show j = 0 by omega, run.1]
    exact initial
  | succ i ih =>
    intro le
    have lt : i < n := le
    obtain ⟨refs, counts⟩ := ih (Nat.le_of_lt lt)
    obtain ⟨src, step⟩ := run.2 i lt
    have reached := run.started (Nat.le_of_lt lt)
    have rest := PrefixInduction.run_reaches run (i+1) (n-(i+1)) (by omega)
    rw [show i+1+(n-(i+1)) = n by omega] at rest
    have given : ∀ st, (ms i).strand? src.concerns = some st →
        FrameReach.Given code env (ms i) st src := by
      intro st found
      have named := Lineage.foundId found
      have listed := List.mem_of_find?_eq_some found
      cases src with
      | terminate => trivial
      | host s =>
        change st.id = s at named
        subst s
        exact fun k d w nx mode => localRows.2.1 _ _ st k d w nx reached step rest found mode
      | strand s =>
        change st.id = s at named
        subst s
        refine ⟨?_, refs.plain, refs.result, refs.host st listed⟩
        intro f fs t evs ctl frames mode clear ran
        exact localRows.1 _ st f fs t evs ctl ⟨reached, _, step, rest⟩ listed mode clear frames ran
    refine ⟨refs.step reached step given, ?_⟩
    intro j bound
    by_cases past : j ≤ i
    · exact counts j past
    rw [show j = i+1 by omega]
    have inv := FrameReach.struct_reaches reached
    have old := counts i (Nat.le_refl i)
    rcases FrameReach.takenWithRows inv.inv inv.nd inv.org step with ⟨_, same⟩ |
      ⟨st, _, _, _, _, found, _, feeds⟩
    · rw [same]
      exact old
    apply DescribeProof.StoreCounts.of_roots
    intro r h hit
    cases h with
    | owned | ref => trivial
    | range base es keys =>
      have nonempty : (Held.range base es keys).places ≠ [] := by
        simp [Held.places, Held.targets, Held.support, RefSupport.places, Held.base]
      by_cases kept : (ms i).store.root? r = some (.range base es keys)
      · exact old ⟨r, []⟩ _ kept
      obtain ⟨_, _, _, act, name, _, clear, rfl, _, _, slot⟩ :=
        ((feeds (given st found)).1 r _ hit nonempty).resolve_left kept
      obtain ⟨f, fs, t, evs, ctl, frames, mode, ran, source⟩ := slot
      have live : src ≠ .terminate := by
        rintro rfl
        rw [(terminate_shape step).2.2.2.1] at hit
        exact kept hit
      have selected := CallProof.ran_step step live found mode
      have idEq := Lineage.foundId found
      rw [← idEq] at selected found
      obtain ⟨_, _, raw⟩ := stepBy_next selected
      obtain ⟨active, ⟨other, lookup, ready⟩, room⟩ := stepStrand_next_shape raw
      have eq := Option.some.inj (lookup.symm.trans found)
      subst other
      have running : Launch.Running code env (ms i) st f fs t evs ctl :=
        ⟨active, found, ready, room, clear, mode, frames, ran⟩
      by_cases back : ∃ w, f.point.caller = some (.member w) ∧ code.code.hasMember w = true ∧
          f.point.phase = memberReturnPhase
      · obtain ⟨w, role, placed, phase⟩ := back
        change execRow st.reach (Code.rowAt code.code f.point f.act) _ _ = _ at ran
        rw [DescribeProof.Loop.returnRow role placed phase] at ran
        obtain ⟨rfl, written⟩ := handBackCounts old ran
        rcases source with get | ⟨_, mem⟩
        · exact written ⟨_, []⟩ _ get
        · cases mem
      by_cases launch : ∃ entries cells dest, ctl = .overlap entries cells dest
      · obtain ⟨entries, cells, dest, rfl⟩ := launch
        obtain ⟨_, _, _, _, finish⟩ := SiteCode.launch_row (c := code.code) ran
        change execRow st.reach (Code.rowAt code.code f.point f.act) _ _ = _ at ran
        rw [finish, execRow] at ran
        cases ran
        rcases source with get | ⟨_, mem⟩
        · exact (kept get).elim
        change (name, Held.range base es keys) ∈ entries.flatMap (·.2) at mem
        obtain ⟨e, listed, arg⟩ := List.mem_flatMap.mp mem
        exact install i lt st f fs entries cells dest running selected
          (fun j hj => counts j (Nat.le_of_lt hj)) e listed _ arg
      by_cases small : es.length < 2 ^ 64
      · exact small
      exact ordinary i lt counts st f fs t evs ctl running selected back launch
        act name base es keys (LongerAt.of_unbounded counts small) hit (source.imp_right And.right)

/-- Use the per-launch preparation from the stack proof. No launch
decision or saved reads are needed for an empty member list. -/
theorem physicalRangeBounds {code : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n : Nat}
    (run : RunTo code env ms n) (localRows : RowsStayLocalIn code env (ms n))
    (initial : DescribeProof.StoreCounts (Machine.start code).store)
    (sources : RangeSources code env ms n) :
    ∀ i ≤ n, DescribeProof.StoreCounts (ms i).store := by
  refine rangeInduction run localRows initial sources.ordinary ?_
  intro i lt st f fs entries cells dest running step bounds e listed
  obtain ⟨_, _, made, _, _⟩ := SiteCode.launch_row (c := code.code) running.row
  have prep : Preparation code env ms i st f := by
    by_cases empty : f.point.refs = []
    · intro x v mem
      simp [empty] at mem
    exact sources.preparation i lt st f fs entries cells dest running step (List.ne_nil_of_mem listed) empty
  exact launchArgumentCounts made prep bounds e listed

/-- A reader with the source checks can instead recover each saved
value directly from the same strict prefix. -/
theorem physicalRangeBoundsOfInputs {code : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n : Nat} {ty : SourceTyping}
    (run : RunTo code env ms n) (localRows : RowsStayLocalIn code env (ms n))
    (initial : DescribeProof.StoreCounts (Machine.start code).store)
    (inputs : CalleeRows.Inputs code ty) (ordinary : OrdinaryRanges code env ms n) :
    ∀ i ≤ n, DescribeProof.StoreCounts (ms i).store := by
  refine rangeInduction run localRows initial ordinary ?_
  intro i lt st f fs entries cells dest running _ bounds
  obtain ⟨_, _, made, _, _⟩ := SiteCode.launch_row (c := code.code) running.row
  have frame : RunningFrame code env (ms i) st.id st f :=
    ⟨run.started (Nat.le_of_lt lt), running.live, running.lookup, running.empty,
      running.mode, fs, running.frames⟩
  exact launchCountsFromRun inputs (run.before (Nat.le_of_lt lt)) frame made bounds

#print axioms physicalRangeBounds
#print axioms physicalRangeBoundsOfInputs

section Prefix

variable {ms : Nat → Machine SourcePt} {n : Nat}

/-- Each retained binding comes from an actual earlier lookup. Keep the
renaming at the time of that lookup, even across later rebindings. -/
def RetainedAt (ms : Nat → Machine SourcePt) (n : Nat) (k : InOrder.Kept) : Prop :=
  ∀ e ∈ k.roots, ∃ i < n, (ms i).asSource.store.root? e.1 = some e.2

theorem RetainedAt.initial (ms : Nat → Machine SourcePt) : RetainedAt ms 0 {} := by
  intro e mem
  cases mem

theorem RetainedAt.step {old : InOrder.Kept} (earlier : RetainedAt ms n old)
    (part : k.roots.Sublist old.roots) : RetainedAt ms (n + 1) k := by
  intro e mem
  obtain ⟨i, lt, hit⟩ := earlier e (part.subset mem)
  exact ⟨i, Nat.lt_succ_of_lt lt, hit⟩

theorem RetainedAt.finish {old : InOrder.Kept} {now : Store}
    (base : ActId) (ended : List Root) (earlier : RetainedAt ms n old)
    (part : k.roots.Sublist old.roots)
    (once : ((ms n).asSource.store.roots.map Prod.fst).Nodup) :
    RetainedAt ms (n + 1) (k.finish base ended (ms n).asSource.store now) := by
  intro e mem
  rcases List.mem_append.mp mem with new | kept
  · exact ⟨n, Nat.lt_succ_self _, Store.root?_of_mem once (List.mem_filter.mp new).1⟩
  · exact earlier.step part e kept

theorem RetainedAt.counts (earlier : RetainedAt ms n k)
    (physical : ∀ i ≤ n, ∀ p h, (ms i).store.get? p = some h → h.counted) :
    ∀ e ∈ k.roots, e.2.counted := by
  rintro ⟨r, h⟩ mem
  obtain ⟨i, lt, hit⟩ := earlier _ mem
  exact renamedRootCount (m := ms i) (physical i (Nat.le_of_lt lt)) hit

/-- A projection boundary and the intervening stores during a change of
iteration. Dropping an activation and writing the next binder need no
new physical turn. -/
inductive HeaderStore (ms : Nat → Machine SourcePt) (n : Nat) : Store → Prop where
  | boundary {P : Type} {a u : Machine P} {i : Nat} {left : InOrder.Kept}
      (before : i < n) (view : a.store = (ms i).asSource.store)
      (carry : left.Carries a u) (kept : RetainedAt ms i left) : HeaderStore ms n u.store
  | drop {s : Store} (act : ActId) (old : HeaderStore ms n s) : HeaderStore ms n (s.dropActivation act)
  | binder {s : Store} (r : Root) (v : Int) (old : HeaderStore ms n s) :
      HeaderStore ms n (s.setRoot r (some (.owned (.int 64 false v))))

/-- Extending the physical prefix keeps the renaming of each old store
at its own turn, including stores between iterations. -/
theorem HeaderStore.extend {s : Store} {j : Nat} (history : HeaderStore ms n s) (le : n ≤ j) :
    HeaderStore ms j s := by
  induction history with
  | boundary before view carry kept =>
    exact .boundary (Nat.lt_of_lt_of_le before le) view carry kept
  | drop act _ ih => exact .drop act ih
  | binder root v _ ih => exact .binder root v ih

theorem HeaderStore.counts {s : Store} (history : HeaderStore ms n s)
    (physical : ∀ i ≤ n, ∀ p h, (ms i).store.get? p = some h → h.counted) :
    ∀ p h, s.get? p = some h → h.counted := by
  change DescribeProof.StoreCounts s
  induction history with
  | boundary before view carry kept =>
    exact projectedCounts view carry (physical _ (Nat.le_of_lt before))
      (kept.counts fun i le => physical i (Nat.le_trans le (Nat.le_of_lt before)))
  | drop act _ ih => exact dropCounts ih act
  | binder root v _ ih =>
    apply DescribeProof.StoreCounts.setRoot ih
    intro h hit
    cases hit
    trivial

#print axioms RetainedAt.finish
#print axioms HeaderStore.counts

end Prefix

#print axioms countedAfterIteration
#print axioms projectedCounts

/-- Use the actual lookup to identify the prepared value before looking
up its declaration in the projected activation. This covers a range
with no elements, whose base still determines the key flag. -/
theorem headerSelected {T P : Type} {b q : Machine P} {body : Body T} {runs : String → Option Bool}
    {act : ActId} {p : Place} {x : String} {v : Held} {ty : T}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (get : m.store.get? p = some v) (ref : v.targets.isSome = true)
    (mapped : p.renamed (viewNames m.running) = Place.binding act x)
    (held : ReferenceKinds.HeldSo body runs q.store act)
    (named : body.decl? x = some (ty, .ref)) :
    ∃ z, v.sel? = some z ∧ z.run? = runs x := by
  have found := headerGet view carry get
  rw [mapped] at found
  cases v with
  | owned _ => cases ref
  | ref p ks =>
    exact ⟨.one p, rfl, held x ty named _ (.one (p.renamed (viewNames m.running))) found rfl⟩
  | range base es ks =>
    let g := viewNames m.running
    exact ⟨.elems base es, rfl, held x ty named _
      (.elems ⟨base.toPlace.renamed g, base.start⟩ (es.map (·.renamed g))) found rfl⟩

theorem headerSelection {T : Type} {body : Body T} {runs : String → Option Bool}
    {act : ActId} {r : StrandReach} {home : String → ActId} {names : List String}
    {value : String → Held}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (prepared : PreparedReads r m.store home names value)
    (mapped : ∀ x ∈ names, (holderRead r home x).place.renamed (viewNames m.running) =
      Place.binding act x)
    (held : ReferenceKinds.HeldSo body runs q.store act)
    (decl : ∀ x ∈ names, ∃ ty, body.decl? x = some (ty, .ref)) :
    ∀ x ∈ names, ∀ v, m.store.get? (holderRead r home x).place = some v →
      ∃ z, v.sel? = some z ∧ z.run? = runs x := by
  intro x mem v get
  have ref := prepared.reference x mem
  rw [Option.some.inj ((prepared.lookup x mem).symm.trans get)] at ref
  obtain ⟨ty, named⟩ := decl x mem
  exact headerSelected view carry get ref (mapped x mem) held named

theorem headerBindingAllowed {s : Store} {r : StrandReach} {base : ActId} {x : String} {v : Held}
    (straight : r.redirect = []) (live : base ∈ s.acts)
    (get : s.get? (Place.binding base x) = some v) :
    (holderRead r (fun _ => base) x).defined s r.holding = true := by
  have reads := SavedReads.ofBindings (s := s) (home := fun _ => base)
    (names := [x]) (value := fun _ => v) straight (fun _ _ => live) (by
      intro y mem
      obtain rfl := List.mem_singleton.mp mem
      exact get)
  exact reads.allowed x List.mem_cons_self

/-- Every name in the projected preparation is available at the
reaching activation. Read them in the order of the projected row. -/
private theorem finishHeaderRefs {s : Store} {u : StrandReach} {base : ActId}
    {names : List String} (straight : u.redirect = []) (live : base ∈ s.acts)
    (bound : ∀ x ∈ names, ∃ v, s.get? (Place.binding base x) = some v)
    (next : List (String × Held) → SourcePt) (before : List RowEvent) :
    ∃ es dest, execRow u (readRefs (fun _ => base) names [] fun refs =>
      .finish (.goto (next refs))) s before = .ok s es (.goto dest) := by
  let value := fun x => (s.get? (Place.binding base x)).getD (.owned (.int 64 false 0))
  have reads : SavedReads u s (fun _ => base) names value := by
    apply SavedReads.ofBindings straight (fun _ _ => live)
    intro x hx
    obtain ⟨v, got⟩ := bound x hx
    change s.get? (Place.binding base x) = some (value x)
    rw [show value x = v by simp [value, got]]
    exact got
  exact ⟨_, _, reads.run next [] before⟩

/-- A completed physical header supplies both words and, only on the
nonempty branch, every name the projected preparation will read. -/
theorem projectHeaderReads {P : Type} {b q : Machine P} {r u : StrandReach}
    {home : String → ActId} {base : ActId} {i top : String}
    {names kept : List String} {next done : Int → Int → List (String × Held) → SourcePt}
    {leave exit dest : SourcePt} {t : Store} {after : List RowEvent}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (mapped : ∀ x, (holderRead r home x).place.renamed (viewNames m.running) =
      Place.binding base x)
    (straight : u.redirect = []) (live : base ∈ q.store.acts)
    (part : kept ⊆ names)
    (ran : execRow r (headerReads (Place.binding (home i) i) (Place.binding (home top) top)
      home names next leave) m.store [] = .ok t after (.goto dest)) :
    ∃ es target, execRow u (headerReads (Place.binding base i) (Place.binding base top)
      (fun _ => base) kept done exit) q.store [] = .ok q.store es (.goto target) := by
  have transfer (x : String) (v : Held) (get : m.store.get? (holderRead r home x).place = some v) :
      q.store.get? (Place.binding base x) = some (v.renamed (viewNames m.running)) := by
    rw [← mapped x]
    exact headerGet view carry get
  rw [headerReads, execRow] at ran
  split at ran
  · rename_i v _ low
    rw [execRow] at ran
    split at ran
    · rename_i w _ high
      split at ran
      · rename_i lo hi
        have first := transfer i _ low
        have second := transfer top _ high
        have allowed := headerBindingAllowed straight live first
        have valid := headerBindingAllowed straight live second
        rw [holderRead, straight] at allowed valid
        change q.store.get? (Place.binding base i) = some (.owned (.int 64 false lo)) at first
        change q.store.get? (Place.binding base top) = some (.owned (.int 64 false hi)) at second
        have lowRead : q.store.get? ((Place.binding base i).redirectBy []) = _ := first
        have highRead : q.store.get? ((Place.binding base top).redirectBy []) = _ := second
        simp only [headerReads, execRow, straight, allowed, valid, lowRead, highRead]
        split at ran
        · rename_i lt
          rw [ite_eq_left lt]
          obtain ⟨vs, _, keys, gets⟩ := prepared ran
          refine finishHeaderRefs straight live ?_ _ _
          intro x mem
          have hx := part mem
          rw [← keys] at hx
          obtain ⟨⟨y, h⟩, entry, eq⟩ := List.mem_map.mp hx
          change y = x at eq
          subst y
          exact ⟨_, transfer x h (gets x h entry)⟩
        · rename_i ge
          simp [ge, execRow]
      · cases ran
    · cases ran
  · cases ran

#print axioms projectHeaderReads

private theorem wordBack {T : Type} {tc : TypeCells T} {v : Held} {g : Root → Root}
    (fit : Kind.admitsAt tc (some (.value tc.word)) (v.renamed g)) :
    Kind.admitsAt tc (some (.value tc.word)) v := by
  cases v <;> exact fit

/-- The projected row need only agree up to the second read. A stop at
either endpoint or during the later preparation requires no launch. -/
theorem headerEndpoints {T P : Type} {b q : Machine P} {tc : TypeCells T} {r u : StrandReach}
    {home : String → ActId} {base : ActId} {i top : String}
    {names : List String} {next : Int → Int → List (String × Held) → SourcePt}
    {leave : SourcePt} {rest : Held → Held → Row P}
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (mapped : ∀ x, (holderRead r home x).place.renamed (viewNames m.running) =
      Place.binding base x)
    (straight : u.redirect = []) (live : base ∈ q.store.acts)
    (answers : RowAnswers tc u
      (.read (Place.binding base i) fun v => .read (Place.binding base top) (rest v))
      [some (.value tc.word), some (.value tc.word)] q.store) :
    RowAnswers tc r (headerReads (Place.binding (home i) i) (Place.binding (home top) top)
      home names next leave) [some (.value tc.word), some (.value tc.word)] m.store := by
  have transport (x : String) (v : Held) (get : m.store.get? (holderRead r home x).place = some v) :
      q.store.get? (Place.binding base x) = some (v.renamed (viewNames m.running)) := by
    rw [← mapped x]
    exact headerGet view carry get
  simp only [headerReads, RowAnswers] at answers ⊢
  intro v _ low
  have first := transport i v low
  have allowed := headerBindingAllowed straight live first
  rw [holderRead, straight] at allowed
  rw [straight] at answers
  obtain ⟨kind, more⟩ := answers _ allowed first
  refine ⟨wordBack kind, ?_⟩
  intro w _ high
  have second := transport top w high
  have valid := headerBindingAllowed straight live second
  rw [holderRead, straight] at valid
  refine ⟨wordBack (more _ valid second).1, ?_⟩
  split
  · split
    · cases names <;> simp [readRefs, RowAnswers]
    · simp [RowAnswers]
  · simp [RowAnswers]

/-- One exchange of roots covers both endpoints and all the subsequent
copies, including names held outside the current member. -/
theorem memberHeaderPlaces {xs ys : List (ActId × MemberAt)} {act : ActId}
    {w : MemberAt} {r : StrandReach}
    (running : m.running = xs ++ (act, w) :: ys) (apart : ∀ y ∈ xs ++ ys, w.ApartFrom act y)
    (plain : r.redirect = []) (x : String) :
    (holderRead r (w.home act) x).place.renamed (viewNames m.running) = Place.binding w.base x := by
  rw [holderRead, plain]
  change Place.mk (viewNames m.running (.binding (w.home act x) x)) [] = _
  exact congrArg (fun root => Place.mk root []) (MemberSelections.memberRoots running apart x)

#print axioms memberHeaderPlaces
#print axioms headerEndpoints

theorem projectedHeaderAnswers {T K : Type} [DecidableEq T] {tc : TypeCells T}
    {r : StrandReach} {home : String → ActId} {base : ActId} {x : SourceTypes T} {code : SiteCode}
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
    {nodes : SourcePt → Option (Nat × Nat)} {fns : Prog T K} {site : SourcePt → Option (String × Nat)}
    {pt : SourcePt} {act : ActId} {fn j : Nat} {c : Ctx T} {a : AState T} {node : Node T}
    {f : SourceFn} {kw : KeyWidths} {widths : List Nat}
    {i top : String} {u : StrandReach} {rest : Held → Held → Row SourcePt}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (typed : SourceTyped x code tc pr bodies nodes fns site)
    (point : nodes pt = some (fn, j)) (found : nodeAt? tc bodies pr fn j = some (c, a, node))
    (header : (codePlan x tc code pt act).header = some (f, { pt with caller := none }))
    (expanded : expandBlocks (nodeTape sourceWidths c (x.runs fn) a node) widths =
      some (nodeTape kw c (x.runs fn) a node))
    (row : code.rowAt pt act = headerReads (Place.binding (home i) i)
      (Place.binding (home top) top) home (usedRefs f [pt.pos]) next leave)
    (view : b.store = m.asSource.store) (carry : k.Carries b q)
    (counts : ∀ p v, q.store.get? p = some v → v.counted)
    (mapped : ∀ y, (holderRead r home y).place.renamed (viewNames m.running) =
      Place.binding base y)
    (straight : u.redirect = []) (live : base ∈ q.store.acts)
    (answers : RowAnswers tc u
      (.read (Place.binding base i) fun v => .read (Place.binding base top) (rest v))
      (nodeTape kw c (x.runs fn) a node) q.store)
    (copies : ∀ lo hi : Int,
      m.store.get? (holderRead r home i).place = some (.owned (.int 64 false lo)) →
      m.store.get? (holderRead r home top).place = some (.owned (.int 64 false hi)) →
      lo < hi → (∃ value, PreparedReads r m.store home (usedRefs f [pt.pos]) value) ∧
        ReferenceKinds.HeldSo c.body (x.runs fn) q.store base) :
    RowAnswers tc r (code.rowAt pt act) (nodeTape kw c (x.runs fn) a node) m.store ∧
    RowAnswers tc r (code.rowAt pt act)
      (nodeTape kw c (x.runs fn) a (node.preparing (usedRefs f [pt.pos]))) m.store := by
  have checked := typed.rows pt act fn j c a node point found
  have words := (headerWords checked header expanded).2
  have ends : RowAnswers tc r (code.rowAt pt act) (nodeTape kw c (x.runs fn) a node) m.store := by
    rw [words] at answers
    rw [words, row]
    exact headerEndpoints view carry mapped straight live answers
  refine ⟨ends, ?_⟩
  refine headerNodeAnswers typed point found header expanded row (headerCounts view carry counts) ends ?_
  intro lo hi low high lt
  obtain ⟨⟨value, prep⟩, held⟩ := copies lo hi low high lt
  exact headerSelection view carry prep (fun y _ => mapped y) held (headerKinds checked header).2

#print axioms projectedHeaderAnswers
#print axioms headerGet
#print axioms headerCounts
#print axioms headerSelected
#print axioms headerSelection

end Kernel.MemberEntry
