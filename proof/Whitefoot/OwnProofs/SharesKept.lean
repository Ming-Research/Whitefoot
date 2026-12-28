import Whitefoot.OwnProofs.ArgumentWords
import Whitefoot.OwnProofs.ExitControlSame
import Whitefoot.OwnProofs.ExitHolding
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.KeySetCalls
import Whitefoot.OwnProofs.KeySetEdits
import Whitefoot.OwnProofs.KeySetHeads
import Whitefoot.OwnProofs.RowHeldFit
import Whitefoot.OwnProofs.RowKeySets
import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowOperands
import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.StructuralRow
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.TargetIdentities

/-!
# What a step keeps of the shared targets

`Keeps` is `Realized.AllShare` of one frame under a valuation, a store and a
stack chosen apart. A frame keeps it where the store changes no root its
references name (`Keeps.kept`) and where a plain value is put at a typed place
no reference of it selects something inside of (`Keeps.put`). A row keeps it
of the frames that wait (`after_row`), with the running frame's targets shared
as the node leaves them, and an edge, the arrival at a function's first node
and a stay at a node carry it to the valuation after the step (`edge_lands`,
`entry_shares`, `Keeps.land`).

Each of these carries, for one reference at a time (`HolderShared`), what the
reference selects and the key sets it depends on [PRE-1]. A key set an
argument was passed with is known by the parameter's entry binding, which no
step of the frame writes, and what the frame may write stays apart from it
(`apart_kept`).
-/

namespace Kernel
namespace SharesKept

open RowShares

/-! ## One reference -/

section Witness
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s t u : Store}
  {rt rt' : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {h : Holder Ty} {w : RowSelection Ty}

/-- The references activation `act` held in `s` are held in `u`, and its entry
bindings hold no other in `u`. -/
structure RefsKept (s u : Store) (act : ActId) : Prop where
  keep : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → u.root? (.binding act n) = some v
  back : ∀ n v ts, machineName n = true → u.root? (.binding act n) = some v → v.targets = some ts →
    s.root? (.binding act n) = some v

theorem RefsKept.of_same (same : ∀ n, u.root? (.binding act n) = s.root? (.binding act n)) :
    RefsKept s u act :=
  ⟨fun n _ _ root _ => (same n).trans root, fun _ _ _ _ root _ => (same _).symm.trans root⟩

theorem RefsKept.trans (one : RefsKept s t act) (two : RefsKept t u act) : RefsKept s u act :=
  ⟨fun n v ts root targets => two.keep n v ts (one.keep n v ts root targets) targets,
    fun n v ts machine root targets => one.back n v ts machine (two.back n v ts machine root targets) targets⟩

/-- A plain value put outside every binding that holds a reference keeps the
references. -/
theorem RefsKept.of_put {q : Place} {x : Option Held} (put : s.put q x = some u)
    (plain : ∀ y, x = some y → y.targets = none)
    (free : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → q.root ≠ .binding act n) :
    RefsKept s u act := by
  refine ⟨fun n v ts root targets => ?_, fun n v ts _ root targets => ?_⟩
  · exact (StoreEdits.edit_root (.inr ⟨x, put⟩) (free n v ts root targets)).trans root
  · by_cases same : q.root = .binding act n
    · exfalso
      obtain ⟨r, path⟩ := q
      have same : r = .binding act n := same
      subst same
      cases path with
      | nil =>
        rw [Store.put_root] at put
        rw [← Option.some.inj put, Store.root?_setRoot_self] at root
        rw [plain v root] at targets
        cases targets
      | cons k path =>
        obtain ⟨y, rfl, below⟩ := put_shape put
        obtain ⟨_, v1, rfl⟩ := below (by simp)
        rw [Store.root?_setRoot_self] at root
        cases root
        cases targets
    · exact (StoreEdits.edit_root (.inr ⟨x, put⟩) same).symm.trans root

theorem sel_targets {v : Held} {z : Sel} (sel : v.sel? = some z) : ∃ ts, v.targets = some ts := by
  cases v with
  | owned x => cases sel
  | ref p _ => exact ⟨_, rfl⟩
  | range b es _ => exact ⟨_, rfl⟩

/-- The root of a held selection is one the reference names. -/
theorem sel_selects {v : Held} {z : Sel} {ts : List Place} (targets : v.targets = some ts)
    (sel : v.sel? = some z) : ExitHistory.Selects ts v.base (selRoot z) := by
  cases v with
  | owned x => cases sel
  | ref p _ =>
    cases sel
    cases targets
    exact .inl ⟨p, List.mem_singleton_self p, rfl⟩
  | range b es _ =>
    cases sel
    exact .inr ⟨b, rfl, rfl⟩

theorem of_points {Z : Root → Prop} {ts : List Place} {held : Held} {r : Root}
    (all : ExitFacts.rootsOf ts held.support Z)
    (sel : ExitHistory.Selects ts held.base r ∨ ∃ q ∈ held.selectors, q.root = r) : Z r := by
  rcases sel with (⟨q, mem, rfl⟩ | ⟨q, eq, rfl⟩) | ⟨q, mem, rfl⟩
  · exact all.1 q mem
  · exact all.2 q (by simp [RefSupport.places, Held.support, eq])
  · exact all.2 q (by simp [RefSupport.places, Held.support, mem])

omit [DecidableEq Ty] in
/-- The type of a place is read from its root's. -/
theorem rooted_type {q : Place} {T : Ty} (typed : RowEdit.addressTy tc s rt q = some T) : ∃ T, rt q.root = some T := by
  obtain ⟨T, eq, _⟩ := Option.bind_eq_some_iff.mp typed
  exact ⟨T, eq⟩

/-- A root a typed selection's reference selects has a declared type. -/
theorem selects_typed {t : Ty} {v : Held} {ts : List Place} {z : Sel} {r : Root} (targets : v.targets = some ts)
    (sel : v.sel? = some z) (typed : RowEdit.selectionPlaced tc s rt t z = true)
    (at' : ExitHistory.Selects ts v.base r) : ∃ T, rt r = some T := by
  cases v with
  | owned _ => cases targets
  | ref q _ =>
    cases targets
    cases sel
    rcases at' with ⟨p, mem, rfl⟩ | ⟨p, eq, _⟩
    · rw [List.mem_singleton.mp mem]
      exact (RowEdit.placed_of_selection typed).rooted
    · cases eq
  | range b es _ =>
    cases targets
    cases sel
    rw [selectionPlaced_elems] at typed
    obtain ⟨_, _, base, _, _, _, elems⟩ := RowEdit.range_types typed
    rcases at' with ⟨p, mem, rfl⟩ | ⟨p, eq, rfl⟩
    · exact rooted_type (elems p mem)
    · have eq : b = p := Option.some.inj eq
      subst p
      obtain ⟨_, address, _⟩ := Option.bind_eq_some_iff.mp base
      exact rooted_type address

/-- Outside a frozen value an argument selects a part of its type or a descriptor word. -/
theorem arg_placed {x : String} {t : Ty} {z : Sel} (outside : z.storage.root.isFrozen = false)
    (h : argPlaced tc s rt b x t z = true) :
    RowEdit.selectionPlaced tc s rt t z = true := by
  rcases Bool.or_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_left (Bool.eq_false_iff.mp outside)) with typed | word
  · exact placed_of_typed typed
  · exact (Bool.and_eq_true_iff.mp word).2

/-- What an argument may select depends on the type and the value of the root
it lies under. -/
theorem arg_moved {x : String} {t : Ty} {z : Sel} (agree : rt' (selRoot z) = rt (selRoot z))
    (same : u.root? (selRoot z) = s.root? (selRoot z)) :
    argPlaced tc u rt' b x t z = argPlaced tc s rt b x t z := by
  unfold argPlaced
  rw [selectionTyped_rt agree t, selectionPlaced_rt agree t,
    RowOperands.typed_congr (s := u) (u := s) (by cases z <;> exact same),
    RowOperands.placed_congr (s := u) (u := s) (by cases z <;> exact same)]

/-- A witness selects a place or, where its range is empty, has a base. -/
theorem some_target (hw : w.Witness tc val act G s rt b h) : ∃ q, q ∈ w.targets ∨ w.held.basePlace = some q := by
  have targets := hw.1.2.1
  cases hh : w.held with
  | owned v => rw [hh] at targets; cases targets
  | ref p _ =>
    rw [hh] at targets
    exact ⟨p, .inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p)⟩
  | range b' es _ => exact ⟨b', .inr rfl⟩

theorem start_known (hw : w.Witness tc val act G s rt b h) (resolved : Joins.Resolved w.loc)
    (wf : rangesWellFormed s = true) : ∃ z, rootSel s act w.loc.known.root = some z := by
  obtain ⟨q, hq⟩ := some_target hw
  obtain ⟨z, hz, _⟩ := known_start (fun m => resolved _ m rfl) (fun _ hz => start_rooted wf hz)
    hw.1.2.2.2.1 hq
  exact ⟨z, hz⟩

/-- A location starts where it did, where the references are kept. -/
theorem rootSel_kept (refs : RefsKept s u act) {r : SRoot} {z : Sel} (start : rootSel s act r = some z) :
    rootSel u act r = some z := by
  cases r with
  | binding x => exact start
  | constant c => exact start
  | refParam x =>
    simp only [rootSel] at start ⊢
    split at start
    · rename_i p _ eq
      rw [refs.keep _ _ _ eq rfl]
      exact start
    · rename_i b es _ eq
      rw [refs.keep _ _ _ eq rfl]
      exact start
    · cases start
  | state x =>
    simp only [rootSel] at start ⊢
    split at start
    · rename_i o _ eq
      rw [refs.keep _ _ _ eq rfl]
      exact start
    · cases start

/-- A parameter's argument starts where it did, where the references are
kept. -/
theorem param_kept (refs : RefsKept s u act) (x : String) :
    rootSel u act (.refParam x) = rootSel s act (.refParam x) := by
  cases start : rootSel s act (.refParam x) with
  | some z => exact rootSel_kept refs start
  | none =>
    cases now : rootSel u act (.refParam x) with
    | none => rfl
    | some z =>
      exfalso
      have held : ∃ v ts, u.root? (.binding act (entryName x)) = some v ∧ v.targets = some ts := by
        simp only [rootSel] at now
        split at now
        · rename_i at'
          exact ⟨_, _, at', rfl⟩
        · rename_i at'
          exact ⟨_, _, at', rfl⟩
        · cases now
      obtain ⟨v, ts, root, targets⟩ := held
      have old := refs.back _ v ts (Creation.entry_machine x) root targets
      have same : rootSel u act (.refParam x) = rootSel s act (.refParam x) := by simp only [rootSel, root, old]
      rw [same, start] at now
      cases now

/-- Each binding a witness is read through holds a reference. -/
theorem reads_refs (hw : w.Witness tc val act G s rt b h) (resolved : Joins.Resolved w.loc)
    (wf : rangesWellFormed s = true) :
    ∀ n ∈ StoreEdits.readThrough h.name w.loc.root,
      ∃ v ts, s.root? (.binding act n) = some v ∧ v.targets = some ts := by
  have own : ∃ v ts, s.root? (.binding act h.name) = some v ∧ v.targets = some ts :=
    ⟨w.held, w.targets, hw.1.1, hw.1.2.1⟩
  have eq : w.loc.known.root = w.loc.root := by
    generalize w.loc = l
    cases l <;> rfl
  obtain ⟨z, start⟩ := start_known hw resolved wf
  rw [eq] at start
  intro n mem
  cases root : w.loc.root with
  | binding x =>
    simp only [root, StoreEdits.readThrough, List.mem_singleton] at mem
    rw [mem]
    exact own
  | constant c =>
    simp only [root, StoreEdits.readThrough, List.mem_singleton] at mem
    rw [mem]
    exact own
  | refParam x =>
    simp only [root, StoreEdits.readThrough, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact own
    · rw [root] at start
      simp only [rootSel] at start
      split at start
      · rename_i at'
        exact ⟨_, _, at', rfl⟩
      · rename_i at'
        exact ⟨_, _, at', rfl⟩
      · cases start
  | state x =>
    simp only [root, StoreEdits.readThrough, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact own
    · rw [root] at start
      simp only [rootSel] at start
      split at start
      · rename_i at'
        exact ⟨_, _, at', rfl⟩
      · cases start

/-- A witness is kept by a store, and root types, that agree at the roots of
what it selects, where the activation's references are kept. -/
theorem witness_kept (hw : w.Witness tc val act G s rt b h) (out : w.Outside) (resolved : Joins.Resolved w.loc)
    (suffix : w.loc.suffixResolved) (wf : rangesWellFormed s = true) (refs : RefsKept s u act)
    (same : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → u.root? q.root = s.root? q.root)
    (types : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → rt' q.root = rt q.root) :
    w.Witness tc val act G u rt' b h := by
  obtain ⟨z, start⟩ := start_known hw resolved wf
  exact witness_on hw out resolved suffix wf same types
    ((refs.keep _ _ _ hw.1.1 hw.1.2.1).trans hw.1.1.symm) ((rootSel_kept refs start).trans start.symm)

/-- A place a reference selects nothing strictly inside of, at a typed
address, protects the reference's targets and the slots of its range's base. -/
theorem protected_of_clear {q : Place} {v : Held} {ts : List Place}
    (targets : v.targets = some ts) (qualified : v.qualified tc s rt b h = true)
    (address : ∃ t, RowEdit.addressTy tc s rt q = some t) (clear : v.selectsInside q = false) :
    (∀ p ∈ ts, RowKept.Protected q p) ∧
      ∀ b' ∈ v.base, RowKept.Protected q (b'.below [Layout.slots]) := by
  cases v with
  | owned x => cases targets
  | ref p _ =>
    cases targets
    refine ⟨fun p' mem => ?_, fun b' mem => by cases mem⟩
    rw [List.mem_singleton.mp mem]
    refine RowKept.protect fun cover => ?_
    have no : (q.covers p && p != q) = false := clear
    rw [cover, Bool.true_and] at no
    have same : p = q := by simpa using no
    rw [same]
    exact Nat.le_refl _
  | range c es _ =>
    have away : q.covers c = false := clear
    cases targets
    obtain ⟨t, z, _, sel, placed⟩ := qualified_placed qualified
    cases sel
    rw [selectionPlaced_elems] at placed
    simp only [RowEdit.selectionTyped, Bool.and_eq_true] at placed
    obtain ⟨storage, ranges⟩ := placed
    have slots := (ov_range_ok (r := c.root) (keys := []) ranges).1
    have untyped : q ≠ c.below [Layout.slots] := by
      intro eq
      cases stored : RowEdit.storageAt tc s rt c with
      | none => simp [stored] at storage
      | some T =>
        obtain ⟨at', _, e, el⟩ := RowEdit.storage_facts stored
        obtain ⟨t', typed⟩ := address
        rw [eq, RowHeldFit.slots_untyped at' el] at typed
        cases typed
    have base : RowKept.Protected q (c.below [Layout.slots]) := by
      refine RowKept.protect fun cover => ?_
      rcases cover_one cover with above | place
      · rw [away] at above; cases above
      · exact (untyped place).elim
    refine ⟨fun p mem => ?_, fun b' mem => ?_⟩
    · obtain ⟨k, rfl⟩ := slots p mem
      refine RowKept.protect fun cover => ?_
      have split : c.below [Layout.slots, k] = (c.below [Layout.slots]).below [k] := by
        simp [Place.below]
      rw [split] at cover ⊢
      rcases cover_one cover with above | place
      · rcases cover_one above with above | place
        · rw [away] at above; cases above
        · exact (untyped place).elim
      · rw [place]
        exact Nat.le_refl _
    · have eq : c = b' := Option.some.inj mem
      rw [← eq]
      exact base

/-- What a put at `q` keeps: the places it is not strictly above. -/
def putLimits (q : Place) : StoreEdits.Limits :=
  { kept := RowKept.Protected q, apart := fun z => q.overlaps z = false, under := [q] }

theorem put_step (closed : RowEdit.ClosedTypes rt) (wf : rangesWellFormed s = true) {q : Place} {x : Option Held} (put : s.put q x = some u)
    (fixed : ∀ c, q.root ≠ .constant c) (nf : q.root.isFrozen = false) {T : Ty} (typed : typedAt tc s rt T q = true) :
    StoreEdits.Step (putLimits q) tc rt s q u where
  edit := .inr ⟨x, put⟩
  wf := wf
  fixed := fixed
  protect _ kept := kept
  clear _ away := away
  under _ _ _ := ⟨q, List.mem_singleton_self q, ov_covers_refl q, T, typed⟩
  form := .inr (.inl ⟨T, CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed nf typed) typed⟩)
  closed := closed
  unfrozen := nf

/-- A witness is kept by a put at a typed place its reference selects nothing
strictly inside of, in no binding that holds a reference. -/
theorem witness_put (closed : RowEdit.ClosedTypes rt) (law : LawfulCells tc) (hw : w.Witness tc val act G s rt b h)
    (resolved : Joins.Resolved w.loc) (suffix : w.loc.suffixResolved) (wf : rangesWellFormed s = true)
    {q : Place} {x : Option Held} (put : s.put q x = some u) (fixed : ∀ c, q.root ≠ .constant c)
    (nf : q.root.isFrozen = false) {T : Ty}
    (typed : typedAt tc s rt T q = true) (clear : w.held.selectsInside q = false)
    (free : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → q.root ≠ .binding act n) :
    w.Witness tc val act G u rt b h := by
  obtain ⟨targets, base⟩ :=
    protected_of_clear hw.1.2.1 hw.1.2.2.2.2.1 ⟨T, CallFill.address_of_typed fixed (RowEdit.typedAt_some fixed nf typed) typed⟩ clear
  refine (StoreEdits.Chain.refl.step (put_step closed wf put fixed nf typed)).witness law (fun m => resolved _ m rfl) suffix ?_
    targets base hw
  intro n mem
  obtain ⟨v, ts, root, held⟩ := reads_refs hw resolved wf n mem
  exact .inl (ov_overlaps_of_root (free n v ts root held))

/-! ## The key sets of one reference -/

/-- What `frameShared` says of one reference variable: it reads below its
target, and the analysis holds the key sets it depends on or they are an
argument's. -/
def HolderShared (tc : TypeCells Ty) (val : Valuation) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId)
    (G : TargetMap) (h : Holder Ty) : Prop :=
  (HeldFrozen s act b h ∨ ∃ w : RowSelection Ty, w.Witness tc val act G s rt b h) ∧ HolderKeys tc val s rt b act G h

theorem frame_of_holders {a : AState Ty}
    (all : ∀ h ∈ a.holders, h.invalid = none → HolderShared tc val s rt b act G h)
    (apart : entryKeysApart s b act) : frameShared tc val s rt b act G a :=
  ⟨shared_of_witnesses fun h mem valid => (all h mem valid).1, fun h mem valid => (all h mem valid).2, apart⟩

theorem holder_of_frame {a : AState Ty} (shared : frameShared tc val s rt b act G a) (mem : h ∈ a.holders)
    (valid : h.invalid = none) : HolderShared tc val s rt b act G h :=
  ⟨witness_of_shared shared.1 mem valid, shared.2.1 h mem valid⟩

omit [DecidableEq Ty] in
theorem key_kept (refs : RefsKept s u act) {q : Place} (entry : EntryKey s b act q) : EntryKey u b act q := by
  obtain ⟨x, hx, e, root, hq⟩ := entry
  obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hq
  exact ⟨x, hx, e, refs.keep _ e ts root targets, hq⟩

/-- What the references of an activation's machine bindings reach is what
they reached. -/
theorem places_back (refs : RefsKept s u act) {n : String} (machine : machineName n = true) {path : RowPath} {p : Place}
    (hp : p ∈ heldRowPlaces path (u.root? (.binding act n))) : p ∈ heldRowPlaces path (s.root? (.binding act n)) := by
  cases root : u.root? (.binding act n) with
  | none =>
    rw [root, heldRowPlaces_none] at hp
    cases hp
  | some v =>
    cases targets : v.targets with
    | none =>
      cases v with
      | owned o =>
        rw [root, heldRowPlaces_owned] at hp
        cases hp
      | ref q ks => cases targets
      | range q es ks => cases targets
    | some ts =>
      rw [refs.back n v ts machine root targets, ← root]
      exact hp

omit [DecidableEq Ty] in
/-- What an activation may write stays apart from the key sets its arguments
were passed with where its references are kept. -/
theorem apart_kept (refs : RefsKept s u act) (apart : entryKeysApart s b act) : entryKeysApart u b act := by
  rintro q ⟨x, hx, e, root, hq⟩
  obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hq
  obtain ⟨out, clear⟩ := apart q ⟨x, hx, e, refs.back _ e ts (Creation.entry_machine x.1) root targets, hq⟩
  exact ⟨out, fun e he writes p hp => clear e he writes p (places_back refs (Creation.entry_machine _) hp)⟩

omit [DecidableEq Ty] in
/-- `apart_kept` where the store agrees at the entry bindings. -/
theorem apart_same (same : ∀ n, u.root? (.binding act (entryName n)) = s.root? (.binding act (entryName n)))
    (apart : entryKeysApart s b act) : entryKeysApart u b act := by
  rintro q ⟨x, hx, e, root, hq⟩
  rw [same] at root
  obtain ⟨out, clear⟩ := apart q ⟨x, hx, e, root, hq⟩
  exact ⟨out, fun e he writes p hp => clear e he writes p (by rw [← same]; exact hp)⟩

/-- The key sets and handles of a reference the store keeps, where each
location that selected one selects it after and each handle keeps its value. -/
theorem HolderKeys.moved (keys : HolderKeys tc val s rt b act G h) {v0 : Held} {ts : List Place}
    (root : s.root? (.binding act h.name) = some v0) (targets : v0.targets = some ts) (refs : RefsKept s u act)
    (wf : rangesWellFormed s = true) (frozen : FrozenBindings.FrozenKept s u act)
    (nd : ∀ l ∈ h.targets, .deref ∉ l.known.steps)
    (step : ∀ k ∈ h.supports, k.stateIn b → ∀ q ∈ v0.selectors, ∀ v, KeyVals val v →
      KeySets.Reads tc v s rt act G q k → KeySets.Reads tc v u rt' act G q k ∧
        ((RowEdit.addressTy tc s rt q).any tc.handle = true →
          (RowEdit.addressTy tc u rt' q).any tc.handle = true ∧ u.get? q = s.get? q)) :
    HolderKeys tc val u rt' b act G h := by
  intro held now
  obtain rfl : v0 = held := Option.some.inj ((refs.keep _ v0 ts root targets).symm.trans now)
  exact FrozenBindings.keysOf_kept wf frozen (param_kept refs) nd (fun q _ => key_kept refs) step (keys v0 root)

/-- What `HolderShared` says of a reference is of one its binding holds. -/
theorem HolderShared.held (shared : HolderShared tc val s rt b act G h) :
    ∃ v ts, s.root? (.binding act h.name) = some v ∧ v.targets = some ts := by
  rcases shared.1 with ⟨v, root, inside, _⟩ | ⟨w, hw⟩
  · cases v with
    | owned => cases inside
    | ref p ks => exact ⟨_, _, root, rfl⟩
    | range c es ks => exact ⟨_, _, root, rfl⟩
  · exact ⟨_, _, hw.1.1, hw.1.2.1⟩

/-- A reference into a frozen value stays one where the references are kept. -/
theorem frozen_held (refs : RefsKept s u act) (old : HeldFrozen s act b h) : HeldFrozen u act b h := by
  obtain ⟨v, root, inside, ref⟩ := old
  cases v with
  | owned => cases inside
  | ref p ks => exact ⟨_, refs.keep _ _ _ root rfl, inside, ref⟩
  | range c es ks => exact ⟨_, refs.keep _ _ _ root rfl, inside, ref⟩

/-- A key set lies in the root its location starts in. -/
theorem reads_start {v : Valuation} {q : Place} {l : Loc Ty} (wf : rangesWellFormed s = true)
    (reads : KeySets.Reads tc v s rt act G q l) : ∃ z, rootSel s act l.known.root = some z ∧
      (q.root.isFrozen = false → q.root = selRoot z) := by
  obtain ⟨z, start, roots⟩ := known_start (RowKeyEdits.deref_free reads.known) (fun _ hz => start_rooted wf hz)
    reads.selects (q0 := q) (.inl (List.mem_singleton_self q))
  exact ⟨z, start, roots q (.inl (List.mem_singleton_self q))⟩

/-- A location selects the key set it did where the activation's references
are kept and the store and the root types agree at the key set's root. -/
theorem reads_kept {v : Valuation} {q : Place} {l : Loc Ty} (nf : q.root.isFrozen = false)
    (wf : rangesWellFormed s = true) (refs : RefsKept s u act) (same : u.root? q.root = s.root? q.root) (types : rt' q.root = rt q.root)
    (reads : KeySets.Reads tc v s rt act G q l) : KeySets.Reads tc v u rt' act G q l := by
  obtain ⟨z, start, _⟩ := reads_start wf reads
  exact RowKeyEdits.reads_on wf nf same types ((rootSel_kept refs start).trans start.symm) reads

/-- A reference reads as it did where the store and the root types agree at
every root it names outside frozen values, and the store has the frozen values
handles name. -/
theorem HolderShared.kept (shared : HolderShared tc val s rt b act G h) (closed : RowEdit.ClosedTypes rt)
    (paths : ∀ l ∈ h.targets, Joins.Resolved l ∧ l.suffixResolved) (wf : rangesWellFormed s = true)
    (refs : RefsKept s u act) (frozen : FrozenBindings.FrozenKept s u act)
    (same : ∀ r, r.isFrozen = false → ExitHistory.RootPoints s act h.name r → u.root? r = s.root? r)
    (types : ∀ r, ExitHistory.RootPoints s act h.name r → (∃ T, rt r = some T) → rt' r = rt r) :
    HolderShared tc val u rt' b act G h := by
  obtain ⟨v0, ts, root, targets⟩ := shared.held
  refine ⟨shared.1.imp (frozen_held refs) fun ⟨w, hw⟩ => ⟨w, ?_⟩,
    HolderKeys.moved shared.2 root targets refs wf frozen (fun l hl m => (paths l hl).1 _ m rfl)
      fun k _ _ q hq v _ reads => ?_⟩
  case refine_2 =>
    have point : ExitHistory.RootPoints s act h.name q.root := ⟨v0, ts, root, targets, .inr ⟨q, hq, rfl⟩⟩
    obtain ⟨T, address, _⟩ := RowKeyEdits.reads_typed reads
    have nf := closed.outside address
    have here := same _ nf point
    have type := types _ point (rooted_type address)
    refine ⟨reads_kept nf wf refs here type reads, fun handle => ⟨?_, RowOperands.get_congr here⟩⟩
    rw [RowOperands.addressTy_congr here type]
    exact handle
  obtain ⟨resolved, suffix⟩ := paths w.loc hw.1.2.2.1
  obtain ⟨t, z, _, sel, typed⟩ := qualified_placed hw.1.2.2.2.2.1
  have points : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → ExitHistory.Selects w.targets w.held.base q.root :=
    fun q hq => hq.elim (fun mem => .inl ⟨q, mem, rfl⟩) fun eq =>
      have ⟨b, hb, same⟩ := Option.map_eq_some_iff.mp eq
      .inr ⟨b, hb, congrArg Place.root same⟩
  have named : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → ExitHistory.RootPoints s act h.name q.root :=
    fun q hq => ⟨w.held, w.targets, hw.1.1, hw.1.2.1, .inl (points q hq)⟩
  have out := RowEdit.known_outside hw.1 closed
  have outside : ∀ q, (q ∈ w.targets ∨ w.held.basePlace = some q) → q.root.isFrozen = false := by
    rintro q (mem | eq)
    · exact out.1 q mem
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact out.2 c hc
  exact witness_kept hw out resolved suffix wf refs (fun q hq => same _ (outside q hq) (named q hq))
    fun q hq => types _ (named q hq) (selects_typed hw.1.2.1 sel typed (points q hq))

/-- A reference reads as it did after a put at a typed place that it selects
nothing strictly inside of and that covers no typed key set of it, in no
binding that holds a reference. -/
theorem HolderShared.put (shared : HolderShared tc val s rt b act G h) (closed : RowEdit.ClosedTypes rt)
    (law : LawfulCells tc)
    (paths : ∀ l ∈ h.targets, Joins.Resolved l ∧ l.suffixResolved) (wf : rangesWellFormed s = true)
    {q : Place} {x : Option Held} (put : s.put q x = some u) (plain : ∀ y, x = some y → y.targets = none)
    (fixed : ∀ c, q.root ≠ .constant c) (nf : q.root.isFrozen = false) {T : Ty} (typed : typedAt tc s rt T q = true)
    (clear : ∀ held, s.root? (.binding act h.name) = some held → held.selectsInside q = false)
    (missed : ∀ held, s.root? (.binding act h.name) = some held → ∀ k ∈ held.selectors,
      (∃ T, RowEdit.addressTy tc s rt k = some T ∧ tc.selects T = true) → q.covers k = false)
    (free : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → q.root ≠ .binding act n) :
    HolderShared tc val u rt b act G h := by
  obtain ⟨v0, ts, root, targets⟩ := shared.held
  have refs : RefsKept s u act := .of_put put plain free
  refine ⟨shared.1.imp (frozen_held refs) fun ⟨w, hw⟩ =>
    have ⟨resolved, suffix⟩ := paths w.loc hw.1.2.2.1
    ⟨w, witness_put closed law hw resolved suffix wf put fixed nf typed (clear _ hw.1.1) free⟩,
    HolderKeys.moved shared.2 root targets refs wf (.of_all (RowEdit.frozen_root (RowEdit.frozen_put nf put)))
      (fun l hl m => (paths l hl).1 _ m rfl) fun k _ _ p hp v _ reads => ?_⟩
  have miss := missed _ root p hp (RowKeyEdits.reads_typed reads)
  obtain ⟨z, start, _⟩ := reads_start wf reads
  have st := put_step closed wf put fixed nf typed
  have kept : (putLimits q).kept (p.below [Layout.slots]) := by
    refine RowKept.protect fun cover => ?_
    rcases cover_one cover with above | place
    · rw [miss] at above
      cases above
    · rw [place]
      exact Nat.le_refl _
  exact ⟨KeySets.step_reads law st kept ((rootSel_kept refs start).trans start.symm) reads,
    KeySets.step_handle st kept⟩

end Witness

/-! ## One frame -/

section Frames
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {v : Valuation} {u w : Store} {frames frames' : List (Frame P)} {f g : Frame P}

/-- `Realized.AllShare` of frame `g` alone, under the valuation `v`, in the
store `u` and of the stack `frames`. -/
def Keeps (R : Realized C P Ty) (v : Valuation) (u : Store) (frames : List (Frame P)) (g : Frame P) : Prop :=
  ∃ fn j b a G, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    frameShared R.tc v u (R.rootTy frames u) b g.act G a

/-- The names of the references the state on entry to a frame's node reads. -/
def Reads (R : Realized C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b a, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    ∃ z ∈ a.holders, z.invalid = none ∧ x = z.name

/-- The roots what those references hold in `u` lies in, the key sets they
depend on included. -/
def Named (R : Realized C P Ty) (u : Store) (g : Frame P) (r : Root) : Prop :=
  ∃ x held ts, u.root? (.binding g.act x) = some held ∧ held.targets = some ts ∧
    (ExitHistory.Selects ts held.base r ∨ ∃ q ∈ held.selectors, q.root = r) ∧ Reads R g x

omit [Code C P] in
theorem Keeps.types (eq : R.rootTy frames' u = R.rootTy frames u) (keeps : Keeps R v u frames g) :
    Keeps R v u frames' g := by
  unfold Keeps at keeps ⊢
  rw [eq]
  exact keeps

omit [Code C P] in
/-- What `Keeps` says of the frame at another place of its activation's
record: only its point and activation count. -/
theorem Keeps.frame (point : f.point = g.point) (act : f.act = g.act) (keeps : Keeps R v u frames g) :
    Keeps R v u frames f := by
  unfold Keeps at keeps ⊢
  rw [point, act]
  exact keeps

omit [Code C P] [DecidableEq Ty] in
/-- The declared types of a stack's roots read the frames' bindings alone. -/
theorem rootTy_same (same : ∀ g ∈ frames, ∀ n, w.root? (.binding g.act n) = u.root? (.binding g.act n)) :
    R.rootTy frames w = R.rootTy frames u := by
  funext r
  cases r <;> try rfl
  case state o =>
    simp only [Realized.rootTy, stackRootTy]
    refine Kernel.findSome?_congr_mem fun g mem => ?_
    simp only [same g mem]

/-- A frame keeps its shared targets where the store changes at no root its
references name outside frozen values and keeps the frozen values handles name,
and the root types change at no typed root. -/
theorem Keeps.kept (reach : R.Reached m) (wf : rangesWellFormed u = true) (refs : RefsKept u w g.act)
    (frozen : FrozenBindings.FrozenKept u w g.act)
    (same : ∀ r, r.isFrozen = false → Named R u g r → w.root? r = u.root? r)
    (types : ∀ r, Named R u g r → (∃ T, R.rootTy frames u r = some T) → R.rootTy frames' w r = R.rootTy frames u r)
    (keeps : Keeps R v u frames g) : Keeps R v w frames' g := by
  obtain ⟨fn, j, b, a, G, point, body, state, held⟩ := keeps
  have paths := WaitingKept.state_paths reach body state
  refine ⟨fn, j, b, a, G, point, body, state, frame_of_holders (fun z mem valid => ?_) (apart_kept refs held.2.2)⟩
  have named : ∀ r, ExitHistory.RootPoints u g.act z.name r → Named R u g r := by
    rintro r ⟨x, ts, root, targets, sel⟩
    exact ⟨z.name, x, ts, root, targets, sel, fn, j, b, a, point, body, state, z, mem, valid, rfl⟩
  exact (holder_of_frame held mem valid).kept (fun _ => rfl) (paths z mem) wf refs frozen
    (fun r nf points => same r nf (named r points))
    fun r points => types r (named r points)

/-- A frame keeps its shared targets where a plain value is put at a typed
place that no reference of it selects something strictly inside of and that
covers none of their key sets. -/
theorem Keeps.put (reach : R.Reached m) (law : LawfulCells R.tc) (wf : rangesWellFormed u = true) {q : Place}
    {x : Option Held} (put : u.put q x = some w) (plain : ∀ y, x = some y → y.targets = none)
    (fixed : ∀ c, q.root ≠ .constant c) (nf : q.root.isFrozen = false) {T : Ty} (typed : typedAt R.tc u (R.rootTy frames u) T q = true)
    (types : R.rootTy frames w = R.rootTy frames u)
    (free : ∀ n held ts, u.root? (.binding g.act n) = some held → held.targets = some ts →
      q.root ≠ .binding g.act n)
    (clear : ∀ y held, Reads R g y → u.root? (.binding g.act y) = some held → held.selectsInside q = false)
    (missed : ∀ y held, Reads R g y → u.root? (.binding g.act y) = some held → ∀ k ∈ held.selectors,
      (∃ T, RowEdit.addressTy R.tc u (R.rootTy frames u) k = some T ∧ R.tc.selects T = true) → q.covers k = false)
    (keeps : Keeps R v u frames g) : Keeps R v w frames g := by
  obtain ⟨fn, j, b, a, G, point, body, state, held⟩ := keeps
  have paths := WaitingKept.state_paths reach body state
  have refs : RefsKept u w g.act := .of_put put plain free
  refine ⟨fn, j, b, a, G, point, body, state, frame_of_holders (fun z mem valid => ?_) (apart_kept refs held.2.2)⟩
  have reads : Reads R g z.name := ⟨fn, j, b, a, point, body, state, z, mem, valid, rfl⟩
  rw [types]
  exact (holder_of_frame held mem valid).put (fun _ => rfl) law (paths z mem) wf put plain fixed nf typed (fun x => clear z.name x reads)
    (fun x => missed z.name x reads) free

/-! ## What a frame names at a reached machine -/

/-- What a frame's references name are the roots its activation reaches, and
the states its strand holds. -/
theorem named_at (reach : R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (mem : g ∈ st.frames) {r : Root} (named : Named R m.store g r) :
    ExitFacts.accessible g.act r ∧ ExitFacts.stateHeld st.holding r := by
  obtain ⟨x, held, ts, root, targets, sel, fn, j, b, a, point, body, state, reads⟩ := named
  have states := (stateRootsHeld C P Ty R m s st reach live hs g mem).2 fn j b a point body state
  have inside : ExitFacts.selectionHeld m.store st.holding g.act x := by
    obtain ⟨z, hz, valid, rfl⟩ := reads
    exact states.1 z hz valid
  exact ⟨of_points (StackOrder.targetsAt reach root targets) sel, of_points (inside held ts root targets) sel⟩

omit [Code C P] in
/-- The store of a reached machine whose strand has a frame holds only range
references with distinct slots of their base. -/
theorem ranges_at (live : m.ended = none) (agree : R.AllAgree m) (hs : m.strand? s = some st)
    (mem : g ∈ st.frames) : rangesWellFormed m.store = true := by
  have all := agree.2 live s st hs
  cases stack : st.frames with
  | nil => rw [stack] at mem; cases mem
  | cons f rest =>
    rw [stack] at all
    obtain ⟨⟨_, _, _, _, _, _, _, held⟩, _⟩ := all
    exact ExitOthers.rangesWellFormed_of_frameAgrees held

/-! ## The valuation after a step -/

theorem named_body (reach : R.Reached m) {fn : Nat} {b : Body Ty} (body : R.prog[fn]? = some b) :
    SelectorIdentities.BodyNamed b := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
  exact SelectorIdentities.bodyNamed names (List.mem_of_getElem? body)

/-- A frame that stays at its node keeps its shared targets under a valuation
that carries the one before, or under the same. -/
theorem Keeps.land (reach : R.Reached m) (wf : rangesWellFormed u = true) {v' : Valuation}
    (carry : (∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
        (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
        CapturesCarried R.tc (reboundAt b j) a v v' u g.act ∧
          HeaderLayouts R.tc b (reboundAt b j) a v' u (stackRootTy R.prog R.nodeOf frames u) g.act) ∨ v' = v)
    (keeps : Keeps R v u frames g) : Keeps R v' u frames g := by
  rcases carry with carry | rfl
  · obtain ⟨fn, j, b, a, G, point, body, state, held⟩ := keeps
    have ins := Realized.ins_of_stateAt body state
    obtain ⟨carried, layouts⟩ := carry fn j b a point body ins
    exact ⟨fn, j, b, a, _, point, body, state,
      Joins.shares_stay (TargetIdentities.analysis_input ins).2 carried wf layouts held.1,
      KeySets.stay_keys (KeySets.analysis_keyed ins) (TargetIdentities.analysis_input ins).2
        (SelectorIdentities.analysis_separate (named_body reach body) ins)
        (fun x hx l hl => (WaitingKept.state_paths reach body state x hx l hl).1) carried layouts held.2.1, held.2.2⟩
  · exact keeps

/-- The valuation of a frame that is on one stack before and after the step,
first on both or waiting on both. -/
theorem carried_at (reach : R.Reached m) {src : StepSource} (goes : src ≠ .terminate)
    (step : stepAt R.code R.env m src = some m') {t t' : StrandId}
    {o o' : Strand P} {g' f0 f1 : Frame P} {rest rest' : List (Frame P)} (ho : m.strand? t = some o)
    (ho' : m'.strand? t' = some o') (before : o.frames = f0 :: rest) (after : o'.frames = f1 :: rest')
    (act : g'.act = g.act) (place : (g = f0 ∧ g' = f1) ∨ (g ∈ rest ∧ g' ∈ rest')) :
    (∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
        (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
          HeaderLayouts R.tc b (reboundAt b j) a (R.val m' g') m'.store
            (stackRootTy R.prog R.nodeOf o'.frames m'.store) g'.act) ∨ R.val m' g' = R.val m g := by
  have mem : g ∈ o.frames := by
    rw [before]
    rcases place with ⟨rfl, _⟩ | ⟨mem, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ mem
  have kept := capturesKept_of_realizes reach.1 m m' src t t' o o' g g' reach.2.2.1 goes step ho mem ho' act
  rcases place with ⟨rfl, rfl⟩ | ⟨mem, mem'⟩
  · exact .inl (kept.1 rest' after)
  · exact .inr (kept.2.2 f0 rest f1 rest' before mem after mem')

/-- `carried_at` at a step of a strand. -/
theorem carried (reach : R.Reached m) (step : stepBy R.code R.env m s = some m') {t t' : StrandId}
    {o o' : Strand P} {g' f0 f1 : Frame P} {rest rest' : List (Frame P)} (ho : m.strand? t = some o)
    (ho' : m'.strand? t' = some o') (before : o.frames = f0 :: rest) (after : o'.frames = f1 :: rest')
    (act : g'.act = g.act) (place : (g = f0 ∧ g' = f1) ∨ (g ∈ rest ∧ g' ∈ rest')) :
    (∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
        (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
          HeaderLayouts R.tc b (reboundAt b j) a (R.val m' g') m'.store
            (stackRootTy R.prog R.nodeOf o'.frames m'.store) g'.act) ∨ R.val m' g' = R.val m g :=
  carried_at reach (src := .strand s) (fun h => nomatch h) step ho ho' before after act place

/-- Every frame of a strand whose stack the step leaves keeps what `AllShare`
says of it, where the store agrees at every root the strand reads. -/
theorem others_keep_at (reach : R.Reached m) {src : StepSource} (goes : src ≠ .terminate)
    (step : stepAt R.code R.env m src = some m') (live : m.ended = none)
    (agree : R.AllAgree m) (shares : R.AllShare m) {t : StrandId} {o o' : Strand P}
    (ho : m.strand? t = some o) (ho' : m'.strand? t = some o') (stack : o'.frames = o.frames)
    (wf' : rangesWellFormed m'.store = true)
    (same : ∀ r, StrandLocal.Readable t o.holding r → m'.store.root? r = m.store.root? r)
    (frozen : ∀ g ∈ o.frames, FrozenBindings.FrozenKept m.store m'.store g.act) :
    ∀ g ∈ o'.frames, R.SharesAt m' o'.frames g := by
  intro g mem'
  have mem : g ∈ o.frames := by rw [← stack]; exact mem'
  have memO : o ∈ m.strands := List.mem_of_find?_eq_some ho
  have ids : ∀ g ∈ o.frames, g.act.1 = t :=
    fun g hg => (ExitHistory.frame_ids reach live memO g hg).trans (ExitOthers.strand_id ho)
  have bindings : ∀ g ∈ o.frames, ∀ n, m'.store.root? (.binding g.act n) = m.store.root? (.binding g.act n) :=
    fun g hg _ => same _ (ids g hg)
  have types : R.rootTy o'.frames m'.store = R.rootTy o.frames m.store := by
    rw [stack]
    exact rootTy_same bindings
  have keeps : Keeps R (R.val m g) m'.store o'.frames g :=
    Keeps.kept reach (ranges_at live agree ho mem) (.of_same (bindings g mem)) (frozen g mem)
      (fun r nf named => by
        obtain ⟨reached, held⟩ := named_at reach live ho mem named
        exact same r (StrandLocal.readable_of_accessible (ids g mem) r nf reached held))
      (fun r _ _ => congrFun types r) (shares live t o ho g mem)
  cases before : o.frames with
  | nil => rw [before] at mem; cases mem
  | cons f0 rest =>
    have after : o'.frames = f0 :: rest := stack.trans before
    refine keeps.land reach wf' (carried_at reach goes step ho ho' before after rfl ?_)
    rw [before] at mem
    rcases List.mem_cons.mp mem with rfl | hg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hg, hg⟩

/-- `others_keep_at` at a step of a strand. -/
theorem others_keep (reach : R.Reached m) (step : stepBy R.code R.env m s = some m') (live : m.ended = none)
    (agree : R.AllAgree m) (shares : R.AllShare m) {t : StrandId} {o o' : Strand P}
    (ho : m.strand? t = some o) (ho' : m'.strand? t = some o') (stack : o'.frames = o.frames)
    (wf' : rangesWellFormed m'.store = true)
    (same : ∀ r, StrandLocal.Readable t o.holding r → m'.store.root? r = m.store.root? r)
    (frozen : ∀ g ∈ o.frames, FrozenBindings.FrozenKept m.store m'.store g.act) :
    ∀ g ∈ o'.frames, R.SharesAt m' o'.frames g :=
  others_keep_at reach (src := .strand s) (fun h => nomatch h) step live agree shares ho ho' stack wf' same frozen

/-! ## A control edge -/

/-- The frame at the end of an edge, first on the stack after the step or
left waiting there by a call, has its targets shared, where those of the
node's output state that stay valid across it are. -/
theorem edge_lands (reach : R.Reached m) (step : stepBy R.code R.env m s = some m') {t t' : StrandId}
    {o o' : Strand P} {f' : Frame P} {callers : List (Frame P)} (ho : m.strand? t = some o)
    (ho' : m'.strand? t' = some o') (before : o.frames = f :: callers)
    (after : (∃ rest, o'.frames = f' :: rest) ∨ ∃ g0 rest, o'.frames = g0 :: rest ∧ f' ∈ rest)
    (act : f'.act = f.act) {fn j k : Nat} {b : Body Ty} {node : Node Ty} {out : AState Ty} {G : TargetMap}
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) (left : R.outAt fn j = some out)
    (next : R.nodeOf f'.point = some (fn, k)) (edge : k ∈ node.succ ∨ node.back = some k)
    (wf : rangesWellFormed m'.store = true)
    (shared : ∀ a, R.stateAt fn k = some a → ∀ y ∈ out.holders, y.invalid = none →
      (∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
      HolderShared R.tc (R.val m f) m'.store (R.rootTy o'.frames m'.store) b f.act G y)
    (apart : entryKeysApart m'.store b f.act) : R.SharesAt m' o'.frames f' := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have inside := ExitHistory.edge_lt (R := R) reach.1.2.1 body atNode edge
  obtain ⟨a, state⟩ : ∃ a, R.stateAt fn k = some a :=
    ⟨_, Realized.stateAt_of (R := R) body (pass.atNode inside).before⟩
  have mem : f ∈ o.frames := by rw [before]; exact List.mem_cons_self
  have kept := capturesKept_step reach.1 m m' s t t' o o' f f' reach.2.2.1 step ho mem ho' act
  have ins := Realized.ins_of_stateAt body state
  obtain ⟨carry, layouts⟩ :
      CapturesCarried R.tc (reboundAt b k) a (R.val m f) (R.val m' f') m'.store f'.act ∧
        HeaderLayouts R.tc b (reboundAt b k) a (R.val m' f') m'.store
          (stackRootTy R.prog R.nodeOf o'.frames m'.store) f'.act := by
    rcases after with ⟨rest, after⟩ | ⟨g0, rest, after, waits⟩
    · exact kept.1 rest after fn k b a next body ins
    · exact kept.2.1 callers g0 rest before after waits fn k b a next body ins
  rw [← act] at shared apart
  refine ⟨fn, k, b, a, TargetIdentities.renew k m'.store f'.act G, next, body, state, ?_, ?_, apart⟩
  · refine TargetIdentities.edge_shares reach.1.1 reach.1.2.1 body atNode edge left state carry wf layouts
      fun y hy valid kept => shared_of_witnesses fun y' mem' _ => ?_
    rw [List.mem_singleton.mp mem']
    exact (shared a state y hy valid kept).1
  · intro x hx valid
    simp only [Realized.outAt, Realized.analysis, body, Option.map_some, Option.bind_some] at left
    have tr := Joins.edge_transfer pass reach.1.2.1 body atNode edge left ins
    have good := pass.outGood (List.getElem?_eq_some_iff.mp atNode).1 left
    obtain ⟨y, hy, name, yvalid, keep⟩ := KeySets.edge_keys (rt := R.rootTy o'.frames m'.store) (G := G) tr
      (TargetIdentities.analysis_input ins).2 (SelectorIdentities.analysis_separate (named_body reach body) ins)
      (fun y hy l hl step mem eq => (good.holders.paths y hy l hl).known step mem eq) carry layouts hx valid
    exact keep (shared a state y hy yvalid ⟨x, hx, valid, name.symm⟩).2

/-! ## The arrival at a function's first node -/

/-- A head keeps the location a parameter has on entry. -/
theorem entry_location {k : Nat} {rb : List String} {y : Holder Ty} {x : String}
    (targets : y.targets = [.path ⟨.refParam x, []⟩]) :
    (Loc.path ⟨.refParam x, []⟩ : Loc Ty) ∈ (Holder.atHeader k rb y).targets := by
  unfold Holder.atHeader
  split
  · exact List.mem_eraseDups.mpr (by simp [targets, Loc.atHeader, RPlace.atHeader, headerSteps])
  · simp [targets]

/-- A location shortened to a cover starts where it did. -/
theorem stable_inside {tc : TypeCells Ty} {act : ActId} {ts : List Place} {base : Option RunBase} {t : Nat × String} :
    Joins.StableAt t (fun l : Loc Ty => (Joins.Resolved l ∧ locHolds tc v u act l ts base = true) ∧
      ∃ z, rootSel u act l.known.root = some z ∧ (z.capture []).intoFrozen = true) := by
  intro l p crossed ⟨holds, z, root, inside⟩ hr hp hc
  exact ⟨Joins.stable_holds tc v u act ts base holds hr hp hc, z,
    by rw [show (Loc.cover p t [] crossed).known.root = l.known.root from hr]; exact root, inside⟩

/-- A frame at its function's first node has its targets shared where each
reference parameter and its entry copy hold one reference the parameter may
receive, whose key sets the function writes no place at or above. The valuation may be any: the head node zero may be gives each parameter
the location its entry copy is. -/
theorem entry_shares (reach : R.Reached m) {fn : Nat} {b : Body Ty} (body : R.prog[fn]? = some b)
    (start : 0 < b.nodes.length) {rt : Root → Option Ty} {act : ActId} (wf : rangesWellFormed u = true)
    (refs : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∃ held z, u.root? (.binding act x) = some held ∧
      u.root? (.binding act (entryName x)) = some held ∧ held.sel? = some z ∧
      argPlaced R.tc u rt b x t z = true) (apart : entryKeysApart u b act) :
    ∃ a G, R.stateAt fn 0 = some a ∧ frameShared R.tc v u rt b act G a := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  obtain ⟨a, state⟩ : ∃ a, R.stateAt fn 0 = some a :=
    ⟨_, Realized.stateAt_of (R := R) body (pass.atNode start).before⟩
  have ins := Realized.ins_of_stateAt body state
  have tr := Joins.entry_transfer start ins
  have first : ∀ y ∈ (entryState b).holders, ∃ held ts, u.root? (.binding act y.name) = some held ∧
      held.targets = some ts ∧ (held.intoFrozen = true ∨ held.qualified R.tc u rt b y = true) ∧
      y.targets = [.path ⟨.refParam y.name, []⟩] ∧
      locHolds R.tc v u act (.path ⟨.refParam y.name, []⟩) ts held.base = true ∧ b.isRef y.name = true ∧
      ∃ z, rootSel u act (.refParam y.name) = some z ∧ (z.capture []).intoFrozen = held.intoFrozen := by
    intro y mem
    obtain ⟨t, param, targets⟩ := NodeEntry.entry_holder b y mem
    obtain ⟨held, z, root, entry, sel, typed⟩ := refs y.name t param
    obtain ⟨ts, ht⟩ := sel_targets sel
    have decl := StructuralRow.param_decl (StateRuns.names_nodup reach body) param
    refine ⟨held, ts, root, ht, ?_, targets, ?_, by simp [Body.isRef, decl], ?_⟩
    · refine (Bool.or_eq_true_iff.mp typed).imp (fun inside => ?_) fun typed => ?_
      · cases held <;> cases sel <;> exact inside
      refine qualified_iff.mpr ⟨t, z, decl, sel, (Bool.or_eq_true_iff.mp typed).imp id fun word => ?_⟩
      obtain ⟨unwritten, placed⟩ := Bool.and_eq_true_iff.mp word
      refine ⟨?_, placed⟩
      rw [targets]
      simpa [Loc.mayWord, Loc.throughMeasure, Loc.known] using unwritten
    · cases held <;> simp [Held.targets] at ht
      all_goals
        subst ts
        simp [locHolds, locSelects, Sel.matchesCapture, concretize, rootSel, entry, Held.base,
          Loc.boundedAt, Loc.known, boundedIn, shapedAlong]
    · cases held with
      | owned => cases sel
      | ref p ks => exact ⟨.one p, by simp [rootSel, entry], rfl⟩
      | range c es ks => exact ⟨.elems c es, by simp [rootSel, entry], rfl⟩
  have plain : ∀ x, (Loc.path ⟨.refParam x, []⟩ : Loc Ty).knownTyped R.tc v u rt act = true := by
    intro x
    simp [Loc.knownTyped, Loc.known, basesTyped]
  have located : ∀ x ∈ a.holders, x.invalid = none → holderLocated R.tc v u rt act x = true := by
    intro x hx valid
    obtain ⟨y', hy', name, _, keeps⟩ := tr.refs x hx valid
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [Holder.atHeader_name] at name
    obtain ⟨held, ts, root, ht, _, targets, holds, _⟩ := first y hy
    have mem := entry_location (k := 0) (rb := reboundAt b 0) targets
    obtain ⟨l, hl, _, hit⟩ := keeps.1 (TargetIdentities.stable_known R.tc v u rt act ts held.base)
      ⟨_, mem, fun _ hs => by simp [Loc.known] at hs, Bool.and_eq_true_iff.mpr ⟨holds, plain _⟩⟩
    unfold holderLocated
    rw [← name, root]
    simp only [ht]
    exact List.any_eq_true.mpr ⟨l, hl, hit⟩
  -- a reference passed into a frozen value is selected through its parameter
  have inside : ∀ x ∈ a.holders, x.invalid = none → ∀ held, u.root? (.binding act x.name) = some held →
      held.intoFrozen = true → ∃ l ∈ x.targets, locHolds R.tc v u act l (held.targets.getD []) held.base = true ∧
        ∃ z, rootSel u act l.known.root = some z ∧ (z.capture []).intoFrozen = true := by
    intro x hx valid held at' frozen
    obtain ⟨y', hy', name, _, keeps⟩ := tr.refs x hx valid
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [Holder.atHeader_name] at name
    obtain ⟨held', ts, root, ht, _, targets, holds, _, z, start, eq⟩ := first y hy
    obtain rfl : held' = held := Option.some.inj (root.symm.trans (by rw [name]; exact at'))
    obtain ⟨l, hl, ⟨_, hit⟩, more⟩ := keeps.1 (stable_inside (tc := R.tc) (v := v) (u := u) (act := act)
      (ts := held'.targets.getD []) (base := held'.base))
      ⟨_, entry_location targets, ⟨fun _ hs => by simp [Loc.known] at hs, by rw [ht]; exact holds⟩,
        z, start, eq.trans frozen⟩
    exact ⟨l, hl, hit, more⟩
  have entries : ∀ x ∈ a.holders, x.invalid = none → ∀ held, u.root? (.binding act x.name) = some held →
      ∀ q ∈ held.selectors, EntryKey u b act q := by
    intro x hx valid held root q hq
    obtain ⟨y', hy', name, _, _⟩ := tr.refs x hx valid
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [Holder.atHeader_name] at name
    obtain ⟨t, param, _⟩ := NodeEntry.entry_holder b y hy
    obtain ⟨held', _, root', entry, _⟩ := refs y.name t param
    rw [← name, root'] at root
    rw [← Option.some.inj root] at hq
    exact ⟨_, param, held', entry, hq⟩
  refine ⟨a, _, state, tr.shares (val := v) (G := fun _ => none)
    (Joins.entry_good (allow := fun _ => True) b fun _ => trivial) (TargetIdentities.analysis_input ins).2
    ?_ wf ?_ ?_, ?_, apart⟩
  · intro x hx valid
    refine ⟨fun _ _ => ?_, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
    have hit := located x hx valid
    unfold holderLocated at hit
    unfold holderSelected
    cases root : u.root? (.binding act x.name) with
    | none => simp [root] at hit
    | some held =>
      cases ht : held.targets with
      | none => simp [root, ht] at hit
      | some ts =>
        simp only [root, ht] at hit ⊢
        obtain ⟨l, hl, both⟩ := List.any_eq_true.mp hit
        exact List.any_eq_true.mpr ⟨l, hl, (Bool.and_eq_true_iff.mp both).1⟩
  · refine fun x hx valid _ => ⟨fun _ => located x hx valid, fun ⟨w, hit⟩ => ?_, fun held root q hq _ _ =>
      .inl (entries x hx valid held root q hq)⟩
    obtain ⟨held, root, both⟩ := (Option.any_eq_true _ _).mp hit
    have frozen := (Bool.and_eq_true_iff.mp both).1
    obtain ⟨l, hl, holds, z, start, into⟩ := inside x hx valid held root frozen
    refine (Option.any_eq_true _ _).mpr ⟨held, root, Bool.and_eq_true_iff.mpr ⟨frozen, List.any_eq_true.mpr ⟨l, hl,
      Bool.and_eq_true_iff.mpr ⟨holds, Bool.or_eq_true_iff.mpr (.inl ?_)⟩⟩⟩⟩
    exact (Option.any_eq_true _ _).mpr ⟨z, start, into⟩
  · intro y hy _ _
    obtain ⟨held, ts, root, ht, placed, targets, holds, ref, _⟩ := first y hy
    refine shared_of_witnesses fun y' hy' _ => ?_
    rw [List.mem_singleton.mp hy']
    rcases placed with frozen | qualified
    · exact .inl ⟨held, root, frozen, ref⟩
    refine .inr ⟨⟨held, ts, .path ⟨.refParam y.name, []⟩⟩,
      ⟨root, ht, ?_, holds, qualified, plain _⟩, by simp [Loc.typedBelow, Loc.readsBelow]⟩
    rw [targets]
    exact List.mem_singleton_self _
  · refine fun x hx valid held root => ⟨fun q hq => .inl (entries x hx valid held root q hq), fun frozen _ => ?_⟩
    obtain ⟨l, hl, holds, start⟩ := inside x hx valid held root frozen
    exact ⟨l, hl, holds, .inl start⟩

end Frames

/-! ## A row -/

section Row
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a row keeps of a frame that waits below it. -/
structure Below (d : RowDone C P Ty) (g : Frame P) : Prop where
  keeps : Keeps d.R (d.R.val d.m g) d.store d.st.frames g
  refs : RefsKept d.m.store d.store g.act

theorem ranges_after (d : RowDone C P Ty) : rangesWellFormed d.store = true :=
  (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2

theorem here_below {d : RowDone C P Ty} {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat}
    {b : Body Ty} {a : AState Ty} (h : WaitingKept.Here d callers above g rest fn r b a)
    (shares : d.R.AllShare d.m) (begins : d.node.beginsAtomic = true → d.st.holding = []) : Below d g := by
  have mem : g ∈ d.st.frames := h.suf.subset List.mem_cons_self
  have refs : RefsKept d.m.store d.store g.act :=
    ⟨fun n v ts root targets => (h.same (h.ref_dead (WaitingWrites.reference_name d.reached d.running h.suf
      h.waits.point h.waits.body root targets))).trans root,
      fun n _ _ machine root _ => (h.same (h.machine_dead machine)).symm.trans root⟩
  refine ⟨?_, refs⟩
  obtain ⟨fn', r', b', a', G, point, body, state, held⟩ :=
    shares d.running.2.1 d.strand d.st d.running.2.2.1 g mem
  rw [h.waits.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [h.waits.body] at body
  obtain rfl := Option.some.inj body
  rw [h.waits.state] at state
  obtain rfl := Option.some.inj state
  refine ⟨fn, r, b, a, G, h.waits.point, h.waits.body, h.waits.state,
    frame_of_holders (fun z hz valid => ?_) (apart_kept refs held.2.2)⟩
  have share := holder_of_frame held hz valid
  obtain ⟨v0, ts, root, targets⟩ := share.held
  obtain ⟨witness, keys⟩ := share
  constructor
  · refine witness.imp (frozen_held refs) fun ⟨w, hw⟩ => ?_
    obtain ⟨resolved, suffix⟩ := h.paths hz hw.1.2.2.1
    obtain ⟨keptTargets, keptBase⟩ := h.holder_kept hz valid hw.1
    have moved := (WaitingKept.chain d).witness (RowEdits.lawful d.toRowWhole) (fun bad => resolved _ bad rfl) suffix
      (h.still_read hz hw.1) keptTargets keptBase hw
    refine ⟨w, witness_root moved (RowEdit.known_outside moved.1 fun _ => rfl) resolved suffix (fun _ start => start_rooted (ranges_after d) start)
      fun q hq => ?_⟩
    by_cases stateful : ∃ o, q.root = .state o
    · obtain ⟨o, root⟩ := stateful
      have quiet := h.holder_no_begin hz valid hw.1.1 (by rw [hw.1.2.1]; exact hq) root
      exact congrFun (boundary_types d.toRowContext quiet d.finalBoundary) _
    · exact rootTy_off_state d.R d.st.frames d.m.store d.store fun o eq => stateful ⟨o, eq⟩
  · refine keys.moved root targets refs h.start_ranges
      (.of_all (RowEdit.frozen_root (KeySets.chain_frozen (WaitingKept.chain d))))
      (fun l hl m => (h.paths hz hl).1 _ m rfl) fun k _ inside q hq v _ reads => ?_
    have moved := KeySets.chain_reads (RowEdits.lawful d.toRowWhole) (WaitingKept.chain d)
      (h.key_kept hz valid root targets held hq)
      (fun n => ⟨fun _ => h.still (h.machine_dead (Creation.entry_machine n)), fun eq => by
        obtain ⟨t, decl⟩ := Guards.binder_ref d.reached.1.2.2.2.1 h.waits.body (inside n eq)
        exact h.still (h.ref_dead (.inl ⟨t, decl⟩))⟩) reads
    suffices type : d.R.rootTy d.st.frames d.store q.root = d.R.rootTy d.st.frames d.m.store q.root by
      refine ⟨RowKeyEdits.reads_retype (fun _ start => start_rooted (ranges_after d) start)
        ((RowKeyEdits.reads_outside moved fun _ => rfl).1 q List.mem_cons_self) type moved, fun handle => ?_⟩
      have now := KeySets.chain_handle (WaitingKept.chain d) (h.key_kept hz valid root targets held hq) handle
      refine ⟨?_, now.2⟩
      rw [RowOperands.addressTy_congr rfl type]
      exact now.1
    by_cases stateful : ∃ o, q.root = .state o
    · -- a statement begins only while the strand holds no state
      obtain ⟨o, atState⟩ := stateful
      have quiet : d.node.beginsAtomic = false := Bool.eq_false_iff.mpr fun now => by
        have named : Named d.R d.m.store g q.root := ⟨z.name, v0, ts, root, targets, .inr ⟨q, hq, rfl⟩,
          fn, r, b, a, h.waits.point, h.waits.body, h.waits.state, z, hz, valid, rfl⟩
        have inside := (named_at d.reached d.running.2.1 d.running.2.2.1 mem named).2
        rw [atState, begins now] at inside
        exact List.not_mem_nil (show o ∈ ([] : List ObjId) from inside)
      exact congrFun (boundary_types d.toRowContext quiet d.finalBoundary) _
    · exact rootTy_off_state d.R d.st.frames d.m.store d.store fun o eq => stateful ⟨o, eq⟩

/-- A row keeps the shared targets of every frame that waits. -/
theorem below (d : RowDone C P Ty) {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers)
    (shares : d.R.AllShare d.m) (begins : d.node.beginsAtomic = true → d.st.holding = []) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      (∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above rest p) →
      (∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (WaitingWrites.parts d.R) above rest p) →
      (∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c) →
      d.R.SuspendedAgree d.m d.st.frames holes above rest → ∀ g ∈ rest, Below d g
  | [], _, _, _, _, _, _, _ => fun g mem => by cases mem
  | g :: rest, holes, above, suffix, apart, structural, writes, old => by
    simp only [Realized.SuspendedAgree] at old
    obtain ⟨_, waiting, _, older⟩ := old
    obtain ⟨fn, r, b, a, waits⟩ := WaitingWrites.waits_of d.reached waiting
    have here : WaitingKept.Here d callers above g rest fn r b a := ⟨stack, suffix, waits, apart, structural, writes⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact here_below here shares begins
    · exact below d stack shares begins rest (holes ++ above.dests) g ((List.suffix_cons above _).trans suffix)
        (fun p entry => (apart p entry).down waits (fun w hw => (waits.allows w hw).1) here.order)
        (fun p entry => (structural p entry).down waits (fun w hw => (waits.structural w hw).1) here.order)
        writes older x hx

/-- Each key set a reference depends on at a row's end is an argument's or is
selected by a dependency the node leaves, where the node begins no statement
(`RowKeySets.boundaries_keyed`). -/
theorem keys_after (d : RowDone C P Ty) {G : TargetMap}
    (shared : frameShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G d.input)
    (quiet : d.node.beginsAtomic = false) :
    keysShared d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act G d.output := by
  have noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
    intro e he n p guard eq
    subst eq
    have begins : d.node.beginsAtomic = true := List.any_eq_true.mpr ⟨_, he, rfl⟩
    rw [quiet] at begins
    cases begins
  have keyed := RowKeySets.boundaries_keyed d.toRowContext shared noBegin d.node.evs d.store _ d.finalBoundary
  rw [← (d.capturePositions d.node.evs).2.2.1.trans d.output_after.symm]
  intro h hh valid held root
  exact ⟨fun q hq => ((keyed h hh valid held root).1 q hq).imp
    (fun ⟨x, hx, e, saved, mem⟩ => ⟨x, hx, e, (KeySetCalls.entries_same d _).trans saved, mem⟩) id,
    (keyed h hh valid held root).2⟩

end Row

/-! ## The machine a row's step leaves -/

section Step
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P}

theorem live_of (hfrom : R.StepFrom m s st m') : m.ended = none := by
  obtain ⟨_, _, hu⟩ := stepBy_next hfrom.2.2.2.1
  exact (stepStrand_next_shape hu).1

theorem running_of (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) : RunningFrame R.code R.env m s st f :=
  ⟨hfrom.1.2.2.1, live_of hfrom, hfrom.2.2.1, hp, hm, callers, hfr⟩

/-- The node a realized row runs, its states and what the step's checks say of
it. -/
structure At (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (store : Store)
    (evs : List RowEvent) (ctl : Control P) (fn j : Nat) (b : Body Ty) (node : Node Ty) (a out : AState Ty) :
    Prop where
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  atNode : b.nodes[j]? = some node
  state : R.stateAt fn j = some a
  left : R.outAt fn j = some out
  output : out = (passEvents (ctxAt R.tc (R.pr fn) b j) a node.evs).1
  formed : nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true
  acts : stepActs (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf st.frames (R.val m f) m.store f.act
    (rowStoreBefore R.code m st f) a node store evs ctl = true
  leaves : stepLeaves (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) m.store f.act
    (rowStoreBefore R.code m st f) a node store evs ctl = true

theorem At.control {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out) :
    controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs store f.act ctl = true := by
  have acts := at'.acts
  simp only [stepActs, Bool.and_eq_true] at acts
  exact acts.2

theorem at_of (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store evs ctl) : ∃ fn j b node a out, At R m st f store evs ctl fn j b node a out := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b, body, ins, atNode, rfl⟩ := nodeAt?_some hat
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have inside := (List.getElem?_eq_some_iff.mp atNode).1
  have left := (pass.atNode inside).after
  have input := Option.some.inj (Option.some.inj ((pass.atNode inside).before.symm.trans ins))
  simp only [Joins.output, input, atNode, Option.getD_some] at left
  exact ⟨fn, j, b, node, a, _, point, body, atNode, Realized.stateAt_of (R := R) body ins,
    Realized.outAt_of (R := R) body left, rfl, formed, acts, leaves⟩

/-- A node that begins an atomic statement has no other event. -/
theorem begin_only {c : Ctx Ty} {a : AState Ty} {node : Node Ty} (formed : nodeFormed c a node.evs = true)
    (begins : node.beginsAtomic = true) : ∃ y p guard, node.evs = [.atomicBegin y p guard] := by
  unfold Node.beginsAtomic at begins
  obtain ⟨e, he, is⟩ := List.any_eq_true.mp begins
  obtain ⟨y, p, guard, rfl⟩ : ∃ y p guard, e = .atomicBegin y p guard := by
    cases e
    case atomicBegin y p guard => exact ⟨y, p, guard, rfl⟩
    all_goals simp at is
  have any : node.evs.any Ev.standsAlone = true := List.any_eq_true.mpr ⟨_, he, rfl⟩
  simp only [nodeFormed, Bool.and_eq_true, any, Bool.not_true, Bool.false_or, beq_iff_eq] at formed
  obtain ⟨x, eq⟩ := List.length_eq_one_iff.mp formed.1.1.2
  rw [eq] at he
  exact ⟨y, p, guard, by rw [eq, List.mem_singleton.mp he]⟩

/-- A control other than a begin ends no node that begins a statement. -/
theorem At.no_begin {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out) (other : ∀ o hd n, ctl ≠ .atomicBegin o hd n) :
    node.beginsAtomic = false := by
  refine Bool.eq_false_iff.mpr fun begins => ?_
  obtain ⟨y, p, guard, only⟩ := begin_only at'.formed begins
  have control := at'.control
  rw [only] at control
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a [Ev.atomicBegin y p guard] = pair at control
  obtain ⟨rels, ends⟩ := pair
  cases ctl with
  | atomicBegin o hd n => exact other o hd n rfl
  | create kind w v dest n => cases kind <;> simp at control
  | _ => simp [Ev.goesOn, Ev.endsStep] at control

/-- What `after_row` asks of a node that begins a statement holds of a control
other than a begin. -/
theorem At.unbegun {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out) (other : ∀ o hd n, ctl ≠ .atomicBegin o hd n) :
    node.beginsAtomic = true → st.holding = [] := by
  intro begins
  rw [at'.no_begin other] at begins
  cases begins

/-- The machine's agreement of the running frame, where its strand owes no
release. -/
theorem agrees_top (agree : R.AllAgree m) (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) :
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true ∧
      R.SuspendedAgree m st.frames [] f callers := by
  have all := agree.2 run.2.1 s st run.2.2.1
  rw [Strand.awaited_run run.2.2.2.2.1, run.2.2.2.1, hfr] at all
  obtain ⟨⟨fn', j', b', a', point', body', state', held⟩, waiting⟩ := all
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  rw [body] at body'
  obtain rfl := Option.some.inj body'
  rw [state] at state'
  obtain rfl := Option.some.inj state'
  rw [hfr]
  exact ⟨held, waiting⟩

/-- What a row leaves of what `AllShare` says of the strand's frames: of the
running one, what its node's output state reads, under the map the frame had.
A node that begins a statement writes the statement's binding, which no
reference held on entry is, so its key sets are left to its own step. -/
structure After (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (b : Body Ty) (node : Node Ty) (out : AState Ty) : Prop where
  ranges : rangesWellFormed store = true
  top : ∃ G, targetsShared R.tc (R.val m f) store (R.rootTy st.frames store) b f.act G out = true ∧
    (node.beginsAtomic = false → keysShared R.tc (R.val m f) store (R.rootTy st.frames store) b f.act G out)
  apart : entryKeysApart store b f.act
  keeps : ∀ g ∈ callers, Keeps R (R.val m g) store st.frames g
  refs : ∀ g ∈ callers, RefsKept m.store store g.act

theorem roots_nodup (reach : R.Reached m) (res : R.result m st f = .ok store evs ctl) :
    (store.roots.map (·.1)).Nodup := by
  have wf := reachableWellFormed C P R.code R.env m reach.2.2.1
  have exec := res
  unfold Realized.result at exec
  exact (Reachability.Clean.row _ ⟨wf.2.1, activationIds_nodup reach.2.2.1⟩ exec).1

/-- The node's run and its machine's agreement as one context. -/
def contextOf (reach : R.Reached m) (history : R.AgreedRun m)
    (run : RunningFrame R.code R.env m s st f) (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out) :
    RowDone C P Ty :=
  StepRowContext.done
  { R, m, strand := s, st, f, fn, j, b, node, input := a, output := out, store, events := evs, ctl
    reached := reach, running := run, point := at'.point, body := at'.body, atNode := at'.atNode
    state := at'.state, out := at'.left, result := res
    agrees := (agrees_top history.agree run hfr at'.point at'.body at'.state).1
    shared := Realized.shares_of_running history.share run at'.point at'.body at'.state, history }

theorem after_row (reach : R.Reached m) (history : R.AgreedRun m)
    (run : RunningFrame R.code R.env m s st f) (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out)
    (begins : node.beginsAtomic = true → st.holding = []) : After R m st f callers store b node out := by
  let d : RowDone C P Ty := contextOf reach history run hfr res at'
  have old := (agrees_top history.agree run hfr at'.point at'.body at'.state).2
  have all : ∀ g ∈ callers, Below d g :=
    below d hfr history.share begins callers [] f ⟨[], hfr.symm⟩
      (fun _ entry => .inl (WaitingWrites.entry_writes (view := id) entry))
      (fun _ entry => .inl (WaitingWrites.entry_writes (view := WaitingWrites.parts d.R) entry))
      (WaitingWrites.entry_not_constant d hfr old) old
  obtain ⟨G, shared⟩ := d.shared
  exact ⟨ranges_after d, ⟨G, rowKeepsSharing C P Ty d G shared.1, keys_after d shared⟩,
    apart_same (KeySetCalls.entries_same d) shared.2.2, fun g mem => (all g mem).keeps,
    fun g mem => (all g mem).refs⟩

omit [Code C P] in
/-- What the running frame shares after a row that begins no statement. -/
theorem After.frame {b : Body Ty} {node : Node Ty} {out : AState Ty} (after : After R m st f callers store b node out)
    (quiet : node.beginsAtomic = false) :
    ∃ G, frameShared R.tc (R.val m f) store (R.rootTy st.frames store) b f.act G out := by
  obtain ⟨G, targets, keys⟩ := after.top
  exact ⟨G, targets, keys quiet, after.apart⟩

/-- The row of the step leaves what another strand reads as it was. -/
theorem row_unread (reach : R.Reached m) (agree : R.AllAgree m) (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) {t : StrandId} {o : Strand P}
    (ne : t ≠ s) (ho : m.strand? t = some o) :
    StrandLocal.SameOn (StrandLocal.Readable t o.holding) m.store store := by
  have hs := run.2.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have id : st.id = s := ExitOthers.strand_id hs
  have fid : f.act.1 = s :=
    (ExitHistory.frame_ids reach run.2.1 mem f (by rw [hfr]; exact List.mem_cons_self)).trans id
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).within
  obtain ⟨_, _, apart⟩ := atomicStackHolds C P Ty R m s st reach run.2.1 hs
  obtain ⟨fn, j, b, _, a, _, at'⟩ := at_of reach run res
  exact (ExitSeparate.row_apart res (ExitSeparate.exit_writes_apart reach run res
    ⟨fn, j, b, a, at'.point, at'.body, at'.state, (agrees_top agree run hfr at'.point at'.body at'.state).1⟩
    fid within ne (apart t o ne ho))).1

/-- The strands of a machine that replaces one record. -/
theorem strand_after {X : Strand P} (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s)
    {t : StrandId} {o : Strand P} (ho : m'.strand? t = some o) :
    (t = s ∧ o = X) ∨ (t ≠ s ∧ m.strand? t = some o) := by
  have eq : Strands.strandAt (Strands.setL m.strands X) t = some o := by
    rw [← strands]
    exact ho
  rw [Strands.strandAt_setL] at eq
  obtain ⟨y, hy, eq⟩ := Option.map_eq_some_iff.mp eq
  have eq : (if (y.id == X.id) = true then X else y) = o := eq
  have idy : y.id = t := (Strands.strandAt_some hy).2
  by_cases same : t = s
  · refine .inl ⟨same, ?_⟩
    have yes : (y.id == X.id) = true := by rw [idy, id, same]; exact beq_self_eq_true _
    rw [ite_eq_left yes] at eq
    exact eq.symm
  · refine .inr ⟨same, ?_⟩
    have no : ¬ (y.id == X.id) = true := by
      rw [idy, id]
      simpa using same
    rw [ite_eq_right no] at eq
    rw [← eq]
    exact hy

/-- The step's strand has the record that replaced its own. -/
theorem own_strand (hfrom : R.StepFrom m s st m') {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s) : m'.strand? s = some X := by
  have eq := Strands.strandAt_setL_self (xs := m.strands) (st := X) (i := s) hfrom.2.2.1
    ((ExitOthers.strand_id hfrom.2.2.1).trans id.symm)
  rw [← strands] at eq
  exact eq

/-- The invariant at the next machine: the step's own strand, and each other
one whose record it leaves, at whose roots the store agrees and whose frozen
values it keeps. -/
theorem allShare_step (hfrom : R.StepFrom m s st m') {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s) (wf : rangesWellFormed m'.store = true)
    (unread : ∀ t o, t ≠ s → m.strand? t = some o → o.frames ≠ [] →
      ∀ r, StrandLocal.Readable t o.holding r → m'.store.root? r = m.store.root? r)
    (frozen : ∀ t o, t ≠ s → m.strand? t = some o → ∀ g ∈ o.frames,
      FrozenBindings.FrozenKept m.store m'.store g.act)
    (own : ∀ g ∈ X.frames, Keeps R (R.val m' g) m'.store X.frames g) : R.AllShare m' := by
  intro _ t o ho g mem
  rcases strand_after strands id ho with ⟨_, rfl⟩ | ⟨ne, before⟩
  · exact own g mem
  · exact others_keep hfrom.1 hfrom.2.2.2.1 (live_of hfrom) hfrom.2.1 hfrom.2.2.2.2.1 before ho rfl wf
      (unread t o ne before fun empty => by rw [empty] at mem; cases mem) (frozen t o ne before) g mem

/-- A frame that waits before and after the step, in a stack of the same
types, keeps its shared targets at the next machine. -/
theorem waiting_lands (hfrom : R.StepFrom m s st m') (hfr : st.frames = f :: callers) {o : Strand P} {t : StrandId}
    (ho : m'.strand? t = some o) {f' : Frame P} {rest : List (Frame P)} (after : o.frames = f' :: rest)
    {g : Frame P} (mem : g ∈ callers) (mem' : g ∈ rest) (wf : rangesWellFormed m'.store = true)
    (keeps : Keeps R (R.val m g) m'.store o.frames g) : Keeps R (R.val m' g) m'.store o.frames g :=
  keeps.land hfrom.1 wf (carried hfrom.1 hfrom.2.2.2.1 hfrom.2.2.1 ho hfr after rfl (.inr ⟨mem, mem'⟩))

/-- A row writes no frozen value [SHARE-1]. -/
theorem row_frozen (reach : R.Reached m) (history : R.AgreedRun m) (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) :
    store.frozenRoots = m.store.frozenRoots := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run res
  exact KeySets.chain_frozen (WaitingKept.chain (contextOf reach history run hfr res at'))

/-- A row whose control leaves the store and moves the running frame
along an edge keeps the invariant. -/
theorem allShare_moved (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl) {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a out : AState Ty} (at' : At R m st f store evs ctl fn j b node a out)
    (stored : m'.store = store) {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s) {n : P}
    (stack : X.frames = { f with point := n } :: callers) (next : R.nodeOf n = some (fn, k))
    (edge : k ∈ node.succ ∨ node.back = some k) (other : ∀ o hd n, ctl ≠ .atomicBegin o hd n) : R.AllShare m' := by
  have reach := hfrom.1
  have run := running_of hfrom hp hm hfr
  have after := after_row reach hfrom.2.2.2.2.2.1 run hfr hres at' (at'.unbegun other)
  have wf : rangesWellFormed m'.store = true := by rw [stored]; exact after.ranges
  have own : m'.strand? s = some X := own_strand hfrom strands id
  have types : R.rootTy X.frames = R.rootTy st.frames := by
    funext u
    simp only [Realized.rootTy, stack, hfr]
    rw [stackRootTy_point at'.point next]
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_)
    (fun _ _ _ _ _ _ => .of_all (RowEdit.frozen_root (by rw [stored]; exact row_frozen reach hfrom.2.2.2.2.2.1 run hfr hres)))
    fun g mem => ?_
  · rw [stored]
    exact (row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads
  · have mem' := mem
    rw [stack] at mem'
    rcases List.mem_cons.mp mem' with rfl | hg
    · obtain ⟨G, shared⟩ := after.frame (at'.no_begin other)
      refine edge_lands (G := G) reach hfrom.2.2.2.1 hfrom.2.2.1 own hfr (.inl ⟨callers, stack⟩) rfl at'.body
        at'.atNode at'.left next edge wf (fun _ _ y hy valid _ => ?_) ?_
      · rw [stored, types]
        exact holder_of_frame shared hy valid
      · rw [stored]
        exact shared.2.2
    · refine waiting_lands hfrom hfr own stack hg hg wf ?_
      rw [stored]
      exact (after.keeps g hg).types (congrFun types store)

end Step

end SharesKept
end Kernel
