module

public import Whitefoot.OwnProofs.RowEdit
public import Whitefoot.OwnProofs.RowBinding

/-!
# Where a formed selection finds its filled slots (L4, block D, part 4c)

A reference formation reads the descriptors of the storages it steps through
and checks each subscript, range end, page and segment against them, so a
place its steps select is a filled slot of its storage (`slotFilled`). A place
no step selected was supplied by a reference parameter's entry target or by a
reference variable valid at the event's start, whose occupancy the caller
supplies. `fresh` states exactly that split.
-/

@[expose] public section


namespace Kernel.SlotFilled

variable {Ty : Type} {tc : TypeCells Ty} {rt : Root → Option Ty} {s : Store}
  {q d : Place} {t : Ty} {n h c k i : Nat} {val : Valuation}

/-- Only actual storage slots require a membership proof. The storage
declaration itself gives such a slot a physical element type even if
the last component is vacant. -/
theorem of_physical (member : ∀ u, RowEdit.addressTy tc s rt d = some u →
    slotFilled tc s rt d = true) : slotFilled tc s rt d = true := by
  cases path : d.path.reverse with
  | nil => simp [slotFilled, path]
  | cons j rest =>
    cases rest with
    | nil => simp [slotFilled, path]
    | cons k tail =>
      by_cases eq : k = Layout.slots
      · subst k
        let base : Place := ⟨d.root, tail.reverse⟩
        cases storage : RowEdit.storageAt tc s rt base with
        | none =>
          simp only [base] at storage
          simp [slotFilled, path, storage]
        | some a =>
          obtain ⟨_, _, e, el⟩ := RowEdit.storage_facts storage
          have shape : d = base.below [Layout.slots, j] := by
            have rev := congrArg List.reverse path
            simp at rev
            exact congrArg (fun xs => (⟨d.root, xs⟩ : Place)) rev
          have slots : SlotsOf base [d] := by
            intro x hx
            exact ⟨j, (List.mem_singleton.mp hx).trans shape⟩
          exact member e (RowEdit.slot_types storage el slots d List.mem_cons_self)
      · simp [slotFilled, path, eq]

/-- A field cannot end at a storage slot. Its parent has a physical
type, whereas the intermediate slots component has none. -/
theorem field (addr : RowEdit.addressTy tc s rt q = some t) (i : Nat) :
    slotFilled tc s rt (q.below [i]) = true := by
  unfold slotFilled
  simp only [Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append,
    List.nil_append]
  cases path : q.path.reverse with
  | nil => rfl
  | cons j rest =>
    by_cases same : j = Layout.slots
    · subst j
      let b : Place := ⟨q.root, rest.reverse⟩
      cases base : RowEdit.storageAt tc s rt b with
      | none => simp only [b] at base; simp [base]
      | some a =>
        have eq : q = b.below [Layout.slots] := by
          have p := congrArg List.reverse path
          have hp : q.path = rest.reverse ++ [Layout.slots] := by simpa using p
          exact congrArg (Place.mk q.root) hp
        obtain ⟨decl, _, e, el⟩ := RowEdit.storage_facts base
        rw [eq] at addr
        unfold RowEdit.addressTy at decl addr
        cases root : rt b.root with
        | none => simp [root] at decl
        | some u =>
          simp only [Place.below, root, Option.bind_some] at decl addr
          obtain ⟨_, _, bad⟩ := RowEdit.storage_tail el
            (RowEdit.route_cut (tail := [Layout.slots]) decl addr) (by simp)
          cases bad
    · simp [same]

theorem slot (base : RowEdit.storageAt tc s rt q = some t)
    (desc : descriptor s q = some (n, h, c)) (bound : k < filledEnd tc t n c) :
    slotFilled tc s rt (q.below (Layout.slotPath ((tc.subscript t).slot h c k))) = true := by
  have mem : (tc.subscript t).slot h c k ∈
      (offsets 0 (filledEnd tc t n c)).map ((tc.subscript t).slot h c) :=
    List.mem_map_of_mem (mem_offsets.mpr ⟨Nat.zero_le k, bound⟩)
  have self : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
  simp only [slotFilled, Place.below, Layout.slotPath, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base, desc]
  exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr mem))

/-- Every slot of a keyed storage passes: a map's keys each name a slot. -/
theorem keyed_slot (base : RowEdit.storageAt tc s rt q = some t) (keyed : tc.keyed t = true) (j : Nat) :
    slotFilled tc s rt (q.below (Layout.slotPath j)) = true := by
  have self : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
  simp only [slotFilled, Place.below, Layout.slotPath, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base]
  exact Bool.or_eq_true_iff.mpr (.inl keyed)

theorem interval {lo hi : Nat} (base : RowEdit.storageAt tc s rt q = some t)
    (desc : descriptor s q = some (n, h, c)) (bound : hi ≤ filledEnd tc t n c)
    (member : d ∈ slotPlaces (tc.subscript t) q h c (offsets lo hi)) :
    slotFilled tc s rt d = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
  exact slot base desc (Nat.lt_of_lt_of_le (mem_offsets.mp hj).2 bound)

variable [DecidableEq Ty]

/-- A key or key-set step's checked base is a keyed storage. -/
theorem keyed_base {a : StepR Ty} (key : RowEdit.slotBase tc s rt (.one q) a = true)
    (isKey : (∃ j, a = .key j) ∨ ∃ j, a = .keys j) :
    ∃ u, RowEdit.storageAt tc s rt q = some u ∧ tc.keyed u = true := by
  have any : (RowEdit.storageAt tc s rt q).any tc.keyed = true := by
    rcases isKey with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simpa only [RowEdit.slotBase] using key
  cases base : RowEdit.storageAt tc s rt q with
  | none => simp [base] at any
  | some u => exact ⟨u, rfl, by simpa [base] using any⟩

theorem single {a : StepR Ty} {z : Sel}
    (checked : RowEdit.parentFits tc s rt (.one q) a = true)
    (bound : (Sel.one q).stepBound tc val s a = true)
    (shape : (Sel.one q).stepShaped tc val s a = true)
    (sel : selStep tc val s (.one q) a = some z)
    (member : d ∈ z.places) (part : ∀ t w, a ≠ .part t w) :
    slotFilled tc s rt d = true := by
  have atField (i : Nat) (eq : some (Sel.one (q.below [i])) = some z)
      (addr : ∃ u, RowEdit.addressTy tc s rt q = some u) : slotFilled tc s rt d = true := by
    obtain ⟨u, ty⟩ := addr
    obtain rfl := Option.some.inj eq
    rw [List.mem_singleton.mp member]
    exact field ty i
  cases a with
  | deref => simp [RowEdit.parentFits] at checked
  | part t w => exact (part t w rfl).elim
  | key j =>
    obtain ⟨u, base, keyed⟩ := keyed_base (by simpa only [RowEdit.parentFits] using checked) (.inl ⟨j, rfl⟩)
    simp only [selStep] at sel
    split at sel
    · obtain rfl := Option.some.inj sel
      rw [List.mem_singleton.mp member]
      exact keyed_slot base keyed _
    · contradiction
  | keys j =>
    obtain ⟨u, base, keyed⟩ := keyed_base (by simpa only [RowEdit.parentFits] using checked) (.inr ⟨j, rfl⟩)
    simp only [selStep] at sel
    split at sel
    · unfold entriesAt at sel
      cases hk : Prelude.KeySet.capturedKeys (val j) with
      | none => simp [hk] at sel
      | some keys =>
        simp only [hk] at sel
        by_cases nd : (keys.map q.entry).Nodup
        · simp only [nd, ↓reduceIte, Option.some.injEq] at sel
          subst sel
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
          exact keyed_slot base keyed _
        · simp [nd] at sel
    · contradiction
  | content =>
    simp only [selStep] at sel
    split at sel
    · obtain rfl := Option.some.inj sel
      rw [List.mem_singleton.mp member]
      rfl
    · cases sel
  | field i | payload _ i =>
    apply atField i sel
    cases addr : RowEdit.addressTy tc s rt q with
    | none => simp [RowEdit.parentFits, addr] at checked
    | some u => exact ⟨u, rfl⟩
  | measure i =>
    apply atField i sel
    obtain ⟨u, base, _⟩ := measure_word checked
    exact ⟨u, base⟩
  | index t j =>
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using checked
    cases desc : descriptor s q with
    | none => simp [selStep, desc] at sel
    | some triple =>
      obtain ⟨n, h, c⟩ := triple
      simp [selStep, desc, slotPlaces] at sel
      subst z
      rw [List.mem_singleton.mp member]
      simp only [Sel.stepShaped, Sel.lenShaped, Bool.and_eq_true, Bool.not_eq_true'] at shape
      have unseg := shape.1
      simp only [Sel.stepBound, Sel.len?, (ov_desc_words desc).1, Option.any_some, decide_eq_true_eq] at bound
      exact slot base desc (by simpa [filledEnd, unseg] using bound)
  | range t lo hi =>
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using checked
    cases desc : descriptor s q with
    | none => simp [selStep, desc] at sel
    | some triple =>
      obtain ⟨n, h, c⟩ := triple
      simp [selStep, desc] at sel
      subst z
      simp only [Sel.stepShaped, Sel.lenShaped, Bool.and_eq_true, Bool.not_eq_true'] at shape
      have unseg := shape.1.1
      simp only [Sel.stepBound, Sel.len?, (ov_desc_words desc).1, Option.any_some, decide_eq_true_eq] at bound
      exact interval base desc (by simpa [filledEnd, unseg] using bound) member
  | page t j =>
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using checked
    cases desc : descriptor s q with
    | none => simp [selStep, desc] at sel
    | some triple =>
      obtain ⟨n, h, c⟩ := triple
      simp [selStep, desc] at sel
      subst z
      simp only [Sel.stepShaped, Sel.lenShaped, Bool.and_eq_true, Bool.not_eq_true'] at shape
      have unseg := shape.1.1
      exact interval base desc (by
        simpa [filledEnd, unseg] using Nat.min_le_right ((val j + 1) * tc.pageSize t) n) member
  | segAll t =>
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using checked
    cases desc : descriptor s q with
    | none => simp [selStep, desc] at sel
    | some triple =>
      obtain ⟨n, h, c⟩ := triple
      simp [selStep, desc] at sel
      subst z
      have seg : tc.segmented t = true := shape
      exact interval base desc (by simp [filledEnd, seg]) member
  | segment t j =>
    have base : RowEdit.storageAt tc s rt q = some t := by
      simpa only [RowEdit.parentFits, RowEdit.slotBase, StepR.baseTy?, beq_iff_eq] using checked
    cases desc : descriptor s q with
    | none =>
      cases hq : s.get? q with
      | none => simp [Sel.stepShaped, hq] at shape
      | some v => cases v <;> simp [Sel.stepShaped, hq, desc] at shape
    | some triple =>
      obtain ⟨n, h, c⟩ := triple
      cases value : s.get? q with
      | none => simp [Sel.stepShaped, value] at shape
      | some v =>
        cases v with
        | owned w =>
          cases extent : tc.segmentExtent t w (val j) with
          | none => simp [Sel.stepShaped, value, desc, extent] at shape
          | some pair =>
            obtain ⟨lo, hi⟩ := pair
            simp [Sel.stepShaped, value, desc, extent] at shape
            simp [selStep, value, desc, extent] at sel
            subst z
            exact interval base desc (by simpa [filledEnd, shape.1] using shape.2.2) member
        | _ => simp [Sel.stepShaped, value] at shape

/-- A fresh projection either proves window membership directly or
retains an element of the incoming range, with no storage arithmetic. -/
theorem step {a : StepR Ty} {x z : Sel}
    (fresh : RowEdit.freshStep tc val s rt x a = some z)
    (member : d ∈ z.places) (part : ∀ t w, a ≠ .part t w) :
    slotFilled tc s rt d = true ∨ d ∈ x.places := by
  unfold RowEdit.freshStep formationStep at fresh
  split at fresh
  · rename_i parent
    split at fresh
    · rename_i check
      obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp check
      cases x with
      | one q => exact .inl (single parent bound shape fresh member part)
      | elems b es =>
        cases a <;> simp only [RowEdit.parentFits, selStep] at parent fresh <;> try contradiction
        case measure i =>
          left
          split at fresh
          · obtain rfl := Option.some.inj fresh
            rw [List.mem_singleton.mp member]
            simp [slotFilled, Place.below, show (Layout.lengths != Layout.slots) = true from rfl]
          · cases fresh
        case index t j =>
          right
          obtain ⟨w, get, eq⟩ := Option.map_eq_some_iff.mp fresh
          subst z
          rw [List.mem_singleton.mp member]
          exact List.mem_of_getElem? get
        case range t lo hi =>
          right
          split at fresh
          · cases fresh
          have eq : Sel.elems (b.advance (val lo)) ((es.drop (val lo)).take (val hi - val lo)) = z := Option.some.inj fresh
          subst z
          obtain ⟨_, _, _, get⟩ := ov_mem_drop_take es (val lo) (val hi - val lo) d member
          exact List.mem_of_getElem? get
    · contradiction
  · contradiction

theorem steps {z : Sel} (ss : List (StepR Ty)) (start : Option Sel)
    (fresh : ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) start = some z)
    (member : d ∈ z.places) (part : ∀ t w, StepR.part t w ∉ ss) :
    slotFilled tc s rt d = true ∨ ∃ x, start = some x ∧ d ∈ x.places := by
  induction ss generalizing start with
  | nil => exact .inr ⟨z, fresh, member⟩
  | cons a ss ih =>
    rw [List.foldl_cons] at fresh
    rcases ih _ fresh (fun t w h => part t w (List.mem_cons_of_mem _ h)) with ok | ⟨y, next, mem⟩
    · exact .inl ok
    obtain ⟨x, init, advance⟩ := Option.bind_eq_some_iff.mp next
    have no : ∀ t w, a ≠ .part t w := by
      rintro t w rfl
      exact part t w List.mem_cons_self
    exact (step advance mem no).imp_right (fun h => ⟨x, init, h⟩)


/-- If no step freshly selected this slot, it was supplied by an
entry parameter or a still-valid holder at the event boundary. Only
that slot needs membership, even when the holder is a longer range.
The valid holders at the boundary each hold a reference in the store
(`held`), and a place that starts at a reference parameter has the entry
target the row started with (`roots`). -/
theorem fresh {C P : Type} [Code C P] {r : RowInput C P Ty} {pre : List (Ev Ty)}
    {prior : List RowEvent} {a : AState Ty} {p : RPlace Ty} {z : Sel}
    (cut : r.boundary pre s prior)
    (held : ∀ g ∈ a.holders, g.invalid = none →
      ∃ x, (s.root? (.binding r.f.act g.name)).bind Held.sel? = some x)
    (ready : FirstEvent.Ready r.context a p)
    (roots : ∀ name, p.root = .refParam name →
      rootSel s r.f.act (.refParam name) = rootSel r.m.store r.f.act (.refParam name))
    (noPart : namesPart p = false)
    (checked : RowEdit.fresh r.context (r.R.val r.m r.f) r.m.store s (r.R.rootTy r.st.frames s)
      r.f.act (boundSoFar r.f.act prior) p = some z)
    (member : d ∈ z.places) :
    slotFilled r.R.tc s (r.R.rootTy r.st.frames s) d = true ∨
    (∃ name x, p.root = .refParam name ∧ rootSel s r.f.act (.refParam name) = some x ∧ d ∈ x.places) ∨
    (∃ g ∈ a.holders, g.invalid = none ∧ holderOf r.context p = some g.name ∧
      ∃ x, (s.root? (.binding r.f.act g.name)).bind Held.sel? = some x ∧ d ∈ x.places) := by
  have part : ∀ t w, StepR.part t w ∉ p.steps := by
    intro t w mem
    have bad : namesPart p = true := by
      unfold namesPart
      exact List.any_eq_true.mpr ⟨_, mem, rfl⟩
    rw [noPart] at bad
    cases bad
  have nd := RowBinding.fresh_suffix checked
  cases ref : holderOf r.context p with
  | none =>
    have plain : .deref ∉ p.steps := by simpa [writtenSteps, ref] using nd
    unfold RowEdit.fresh at checked
    rw [RowBinding.direct_resolution plain] at checked
    rcases steps _ _ checked member part with ok | ⟨x, root, mem⟩
    · exact .inl ok
    cases hr : p.root with
    | refParam name =>
      rw [hr] at root
      have start : rootSel r.m.store r.f.act (.refParam name) = some x := by
        simpa only [formationStore, rootSel, Store.root?_setRoot_self] using root
      exact .inr (.inl ⟨name, x, rfl, (roots name hr).trans start, mem⟩)
    | binding name | constant name =>
      rw [hr] at root
      simp only [rootSel, Option.some.injEq] at root
      subst x
      rw [List.mem_singleton.mp mem]
      exact .inl rfl
    | state name =>
      rw [hr] at root
      simp only [formationStore, rootSel] at root
      split at root
      · obtain rfl := Option.some.inj root
        rw [List.mem_singleton.mp mem]
        exact .inl rfl
      · contradiction
  | some name =>
    obtain ⟨g, found, valid⟩ := ready.1 name ref
    have named : g.name = name := by simpa using List.find?_some found
    subst name
    obtain ⟨x, heldAt⟩ := held g (List.mem_of_find?_eq_some found) valid
    obtain ⟨ss, rfl, isRef⟩ := RowBinding.holder_shape ref
    have suffix : ss.foldl (fun o b => o.bind fun y =>
        RowEdit.freshStep r.context.tc (r.R.val r.m r.f) s (r.R.rootTy r.st.frames s) y b) (some x) = some z := by
      rcases RowBinding.bound_lookup (d := r) cut heldAt with missing | captured
      · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, missing, heldAt]
          using checked
      · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, captured]
          using checked
    rcases steps ss _ suffix member (fun t w h => part t w (List.mem_cons_of_mem _ h)) with ok | ⟨y, eq, mem⟩
    · exact .inl ok
    obtain rfl := Option.some.inj eq
    exact .inr (.inr ⟨g, List.mem_of_find?_eq_some found, valid, rfl, _, heldAt, mem⟩)

omit [DecidableEq Ty] in
/-- A place of a storage the roots' declared types give a type lies in a
declared root. -/
theorem storage_declared {b : Place} {t : Ty} (h : RowEdit.storageAt tc s rt b = some t) :
    (rt b.root).isSome = true := by
  unfold RowEdit.storageAt RowEdit.addressTy at h
  cases hr : rt b.root with
  | none => simp [hr] at h
  | some _ => rfl

omit [DecidableEq Ty] in
/-- Stores that agree on every declared root agree on whether a place is
a filled slot of its storage: the storage and its descriptor words lie in
declared roots. -/
theorem slotFilled_eq {u : Store}
    (same : ∀ r, (rt r).isSome = true → u.root? r = s.root? r) (q : Place) :
    slotFilled tc u rt q = slotFilled tc s rt q := by
  cases path : q.path.reverse with
  | nil => simp [slotFilled, path]
  | cons j rest =>
    cases rest with
    | nil => simp [slotFilled, path]
    | cons k tail =>
      by_cases eq : k = Layout.slots
      · subst k
        cases hs : RowEdit.storageAt tc s rt ⟨q.root, tail.reverse⟩ with
        | none =>
          have hu : RowEdit.storageAt tc u rt ⟨q.root, tail.reverse⟩ = none :=
            (RowBinding.storage_eq same _).trans hs
          simp [slotFilled, path, hs, hu]
        | some t =>
          have hu : RowEdit.storageAt tc u rt ⟨q.root, tail.reverse⟩ = some t :=
            (RowBinding.storage_eq same _).trans hs
          have decl := storage_declared hs
          have desc : descriptor u ⟨q.root, tail.reverse⟩ = descriptor s ⟨q.root, tail.reverse⟩ := by
            have words (i : Nat) :
                wordAt u ⟨q.root, tail.reverse⟩ i = wordAt s ⟨q.root, tail.reverse⟩ i := by
              rw [wordAt, wordAt, RowBinding.declared_get same
                (q := (⟨q.root, tail.reverse⟩ : Place).below [i]) decl]
            simp only [descriptor, words]
          simp [slotFilled, path, hs, hu, desc]
      · simp [slotFilled, path, eq]

end Kernel.SlotFilled
