module

public import Whitefoot.OwnProofs.ArgumentWords
public import Whitefoot.OwnProofs.KeySetEdits
public import Whitefoot.OwnProofs.KeySetHeads
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.OwnProofs.RowKeySets
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.RowPrefixPositions
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.TargetIdentities

/-!
# What a store keeps of the shared targets of one frame

`Keeps` is `Realized.AllShare` of one frame under a valuation, a store and a
stack chosen apart. A frame keeps it where the store changes no root its
references name (`Keeps.kept`) and where a plain value is put at a typed place
no reference of it selects something inside of (`Keeps.put`). Then the
location that leads a reference into a frozen value through the handle it
records still does (`Keeps.lands`) [SHARE-1, REF-1].

Each of these carries, for one reference at a time (`HolderShared`), what the
reference selects and the key sets it depends on [PRE-1]. A key set an
argument was passed with is known by the parameter's entry binding, which no
step of the frame writes, and what the frame may write stays apart from it
(`apart_kept`).
-/

@[expose] public section


namespace Kernel

namespace WaitingKept

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The locations of the state on entry to a node have no referent step in
their known paths or below their targets. -/
theorem state_paths {now : Prop} {K : Machine P → Prop} {R : SeqRun C P Ty} {m : Machine P} {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (reach : R.ReachedOver now K m) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) :
    ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l ∧ l.suffixResolved := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have ins := Realized.ins_of_stateAt body state
  have inside := (TargetIdentities.analysis_input ins).1
  rw [(pass.atNode inside).before] at ins
  have here := (pass.goodAt inside).1
  rw [Option.some.inj (Option.some.inj ins)] at here
  exact fun z mem l hl => ⟨(here.holders.paths z mem l hl).known, (here.holders.paths z mem l hl).suffix⟩

end

end WaitingKept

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
  unfold argPlaced argSelection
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

omit [DecidableEq Ty] in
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
  refine ⟨shared.1.imp (frozen_held refs) fun ⟨w, hw⟩ => ⟨w, ?wit⟩,
    HolderKeys.moved shared.2 root targets refs wf frozen (fun l hl m => (paths l hl).1 _ m rfl)
      fun k _ _ q hq v _ reads => ?key⟩
  case key =>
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

/-- A location of a shared reference leads it into the frozen value it names
[SHARE-1]. -/
theorem HolderShared.lands (shared : HolderShared tc val s rt b act G h) (closed : RowEdit.ClosedTypes rt) {held : Held}
    (root : s.root? (.binding act h.name) = some held) (inside : held.intoFrozen = true) :
    ∃ l ∈ h.targets, locHolds tc val s act l (held.targets.getD []) held.base = true := by
  have ref : b.isRef h.name = true := by
    rcases shared.1 with ⟨_, _, _, ref⟩ | ⟨w, hw⟩
    · exact ref
    · have out := RowEdit.known_outside hw.1 closed
      have eq : w.held = held := Option.some.inj (hw.1.1.symm.trans root)
      have targets := hw.1.2.1
      rw [eq] at targets
      cases held with
      | owned => cases inside
      | ref p ks =>
        have := out.1 p (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p)
        rw [show p.root.isFrozen = true from inside] at this
        cases this
      | range c es ks =>
        have := out.2 c (by rw [eq]; rfl)
        rw [show c.root.isFrozen = true from inside] at this
        cases this
  obtain ⟨l, hl, holds, _⟩ := (shared.2 held root).2 inside ref
  exact ⟨l, hl, holds⟩

end Witness

/-! ## One frame -/

section Frames
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {v : Valuation} {u w : Store} {frames frames' : List (Frame P)} {f g : Frame P}

/-- `Realized.AllShare` of frame `g` alone, under the valuation `v`, in the
store `u` and of the stack `frames`. -/
def Keeps (R : SeqRun C P Ty) (v : Valuation) (u : Store) (frames : List (Frame P)) (g : Frame P) : Prop :=
  ∃ fn j b a G, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    frameShared R.tc v u (R.rootTy frames u) b g.act G a

/-- The names of the references the state on entry to a frame's node reads. -/
def Reads (R : SeqRun C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b a, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    ∃ z ∈ a.holders, z.invalid = none ∧ x = z.name

/-- The roots what those references hold in `u` lies in, the key sets they
depend on included. -/
def Named (R : SeqRun C P Ty) (u : Store) (g : Frame P) (r : Root) : Prop :=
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
    simp only [SeqRun.rootTy, stackRootTy]
    refine Kernel.findSome?_congr_mem fun g mem => ?_
    simp only [same g mem]

/-- A frame keeps its shared targets where the store changes at no root its
references name outside frozen values and keeps the frozen values handles name,
and the root types change at no typed root. -/
theorem Keeps.kept {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (wf : rangesWellFormed u = true) (refs : RefsKept u w g.act)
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

/-- Where a location of each valid reference of frame `g` into a frozen value,
which store `s` holds, leads it to the same places in store `u`. -/
def FrozenLands (R : SeqRun C P Ty) (v : Valuation) (s u : Store) (g : Frame P) : Prop :=
  ∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → R.stateAt fn j = some a →
    ∀ h ∈ a.holders, h.invalid = none → ∀ held, s.root? (.binding g.act h.name) = some held →
      held.intoFrozen = true →
      ∃ l ∈ h.targets, locHolds R.tc v u g.act l (held.targets.getD []) held.base = true

/-- A frame that keeps its shared targets keeps where its references into
frozen values lead. -/
theorem Keeps.lands (reach : R.Reached m) (wf : rangesWellFormed u = true) (refs : RefsKept u w g.act)
    (frozen : FrozenBindings.FrozenKept u w g.act)
    (same : ∀ r, r.isFrozen = false → Named R u g r → w.root? r = u.root? r)
    (types : ∀ r, Named R u g r → (∃ T, R.rootTy frames u r = some T) → R.rootTy frames' w r = R.rootTy frames u r)
    (keeps : Keeps R v u frames g) : FrozenLands R v u w g := by
  intro fn j b a point body state h mem valid held root inside
  obtain ⟨fn', j', b', a', G, point', body', state', shared⟩ := keeps.kept reach wf refs frozen same types
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point'.symm.trans point))
  obtain rfl := Option.some.inj (body'.symm.trans body)
  obtain rfl := Option.some.inj (state'.symm.trans state)
  have targets : ∃ ts, held.targets = some ts := by
    cases held with
    | owned => cases inside
    | ref | range => exact ⟨_, rfl⟩
  obtain ⟨ts, targets⟩ := targets
  exact (holder_of_frame shared mem valid).lands (fun _ => rfl) (refs.keep _ _ ts root targets) inside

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

end Frames

end SharesKept
end Kernel
