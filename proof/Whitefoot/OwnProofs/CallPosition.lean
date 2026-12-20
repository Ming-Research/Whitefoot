import Whitefoot.OwnProofs.RowEdit
import Whitefoot.OwnProofs.CallAccess

/-!
# Slot membership at an update (L4, block F, part 3)

The access checks a new subscript against the descriptor at that access.
A subscript of an existing range instead keeps one of its saved slots.
These facts concern the position, independently of the fit of the value
being taken or returned.
-/

namespace Kernel.CallPosition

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

private theorem slot (base : RowEdit.storageAt tc s rt q = some t)
    (desc : descriptor s q = some (n, h, c)) (bound : k < filledEnd tc t n c) :
    slotFilled tc s rt (q.below (Layout.slotPath ((tc.subscript t).slot h c k))) = true := by
  have mem : (tc.subscript t).slot h c k ∈
      (offsets 0 (filledEnd tc t n c)).map ((tc.subscript t).slot h c) :=
    List.mem_map_of_mem (mem_offsets.mpr ⟨Nat.zero_le k, bound⟩)
  have self : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
  simp only [slotFilled, Place.below, Layout.slotPath, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base, desc]
  exact List.contains_iff_mem.mpr mem

private theorem interval {lo hi : Nat} (base : RowEdit.storageAt tc s rt q = some t)
    (desc : descriptor s q = some (n, h, c)) (bound : hi ≤ filledEnd tc t n c)
    (member : d ∈ slotPlaces (tc.subscript t) q h c (offsets lo hi)) :
    slotFilled tc s rt d = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
  exact slot base desc (Nat.lt_of_lt_of_le (mem_offsets.mp hj).2 bound)

variable [DecidableEq Ty]

private theorem single {a : StepR Ty} {z : Sel}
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
  | field i | payload _ i =>
    apply atField i sel
    cases addr : RowEdit.addressTy tc s rt q with
    | none => simp [RowEdit.parentFits, addr] at checked
    | some u => exact ⟨u, rfl⟩
  | measure i =>
    apply atField i sel
    simp only [RowEdit.parentFits, Bool.and_eq_true] at checked
    obtain ⟨u, base⟩ := Option.isSome_iff_exists.mp checked.1
    exact ⟨u, (RowEdit.storage_facts base).1⟩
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
private theorem step {a : StepR Ty} {x z : Sel}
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
        right
        cases a <;> simp only [RowEdit.parentFits, selStep] at parent fresh <;> try contradiction
        case index t j =>
          obtain ⟨w, get, eq⟩ := Option.map_eq_some_iff.mp fresh
          subst z
          rw [List.mem_singleton.mp member]
          exact List.mem_of_getElem? get
        case range t lo hi =>
          have eq : Sel.elems b ((es.drop (val lo)).take (val hi - val lo)) = z := Option.some.inj fresh
          subst z
          obtain ⟨_, _, _, get⟩ := ov_mem_drop_take es (val lo) (val hi - val lo) d member
          exact List.mem_of_getElem? get
    · contradiction
  · contradiction

private theorem steps {z : Sel} (ss : List (StepR Ty)) (start : Option Sel)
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
that slot needs membership, even when the holder is a longer range. -/
theorem fresh {C P : Type} [Code C P] {r : RowContext C P Ty} {pre : List (Ev Ty)}
    {prior : List RowEvent} {a : AState Ty} {G : TargetMap} {p : RPlace Ty} {z : Sel}
    (cut : r.boundary pre s prior) (good : Joins.Good (fun _ => True) a)
    (shared : targetsShared r.R.tc (r.R.val r.m r.f) s (r.R.rootTy r.st.frames s) r.b r.f.act G a = true)
    (ready : FirstEvent.Ready r.context a p)
    (roots : ∀ name, rootSel s r.f.act (.refParam name) = rootSel r.m.store r.f.act (.refParam name))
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
      exact .inr (.inl ⟨name, x, rfl, (roots name).trans start, mem⟩)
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
    obtain ⟨_, _, x, held, _⟩ := RowComparison.holder good shared (List.mem_of_find?_eq_some found) valid
    obtain ⟨ss, rfl, isRef⟩ := RowBinding.holder_shape ref
    have suffix : ss.foldl (fun o b => o.bind fun y =>
        RowEdit.freshStep r.context.tc (r.R.val r.m r.f) s (r.R.rootTy r.st.frames s) y b) (some x) = some z := by
      rcases RowBinding.bound_lookup (d := r) cut held with missing | captured
      · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, missing, held]
          using checked
      · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, captured]
          using checked
    rcases steps ss _ suffix member (fun t w h => part t w (List.mem_cons_of_mem _ h)) with ok | ⟨y, eq, mem⟩
    · exact .inl ok
    obtain rfl := Option.some.inj eq
    exact .inr (.inr ⟨g, List.mem_of_find?_eq_some found, valid, rfl, _, held, mem⟩)

/-- The position comes from the access immediately following target
resolution. A later move can change other bindings before the call. -/
theorem update {C P : Type} [Code C P] {r : RowContext C P Ty}
    {prior : List RowEvent} {G : TargetMap} {p : RPlace Ty}
    {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {old : Owned}
    (last : r.node.evs = r.node.evs.dropLast ++ [.update p fn args ws])
    (cut : r.boundary r.node.evs.dropLast s prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast r.context r.input r.node.evs))
    (shared : targetsShared r.R.tc (r.R.val r.m r.f) s (r.R.rootTy r.st.frames s) r.b r.f.act G
      (stateBeforeLast r.context r.input r.node.evs) = true)
    (ok : (evStep r.context (stateBeforeLast r.context r.input r.node.evs)
      (.update p fn args ws)).2 = [])
    (pending : r.ctl.pendingDest = [d])
    (selected : resolvePlace r.R.tc r.b (r.R.val r.m r.f) r.store r.f.act p = some (.one d))
    (matched : updateMatches r.context (r.R.val r.m r.f) r.store r.f.act r.input
      (stateBeforeLast r.context r.input r.node.evs) r.node.evs r.events p [d] old = true) :
    let a := stateBeforeLast r.context r.input r.node.evs
    slotFilled r.R.tc s (r.R.rootTy r.st.frames s) d = true ∨
    (∃ name x, p.root = .refParam name ∧ rootSel s r.f.act (.refParam name) = some x ∧ d ∈ x.places) ∨
    (∃ g ∈ a.holders, g.invalid = none ∧ holderOf r.context p = some g.name ∧
      ∃ x, (s.root? (.binding r.f.act g.name)).bind Held.sel? = some x ∧ d ∈ x.places) := by
  have access : accessRejection r.context (stateBeforeLast r.context r.input r.node.evs) p = none := by
    cases check : accessRejection r.context (stateBeforeLast r.context r.input r.node.evs) p with
    | none => rfl
    | some why => simp [evStep, check] at ok
  have noPart : namesPart p = false := by
    cases h : namesPart p with
    | false => rfl
    | true => simp [accessRejection, h] at access
  obtain ⟨_, _, checked, mem, _⟩ := CallAccess.target (r := r.toRowRun) last cut pending selected matched
  obtain ⟨x, _, _, before, _⟩ := CallAccess.targetAt (r := r.toRowRun) last cut
  have roots := ((rowPrefixReferences C P Ty r (rowPrefixBindings C P Ty r).1).1 x).1
  rw [before] at roots
  exact fresh (r := r) cut good shared (FirstEvent.access access) roots noPart checked mem

end Kernel.CallPosition
