import Whitefoot.OwnProofs.ExitControlSame
import Whitefoot.OwnProofs.ExitHolding
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.RowHeldFit
import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowTailSelections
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
-/

namespace Kernel
namespace SharesKept

open RowShares

/-! ## One reference -/

section Witness
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {s t u : Store}
  {rt rt' : Root → Option Ty} {b : Body Ty} {act : ActId} {G : TargetMap} {h : Holder Ty} {w : RowSelection Ty}

/-- The references activation `act` held in `s` are held in `u`, and its
argument temporaries hold no other in `u`. -/
structure RefsKept (s u : Store) (act : ActId) : Prop where
  keep : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → u.root? (.binding act n) = some v
  prepared : ∀ i v ts, u.root? (.binding act (tempName "arg" i)) = some v → v.targets = some ts →
    s.root? (.binding act (tempName "arg" i)) = some v

theorem RefsKept.of_same (same : ∀ n, u.root? (.binding act n) = s.root? (.binding act n)) :
    RefsKept s u act :=
  ⟨fun n _ _ root _ => (same n).trans root, fun _ _ _ root _ => (same _).symm.trans root⟩

theorem RefsKept.trans (one : RefsKept s t act) (two : RefsKept t u act) : RefsKept s u act :=
  ⟨fun n v ts root targets => two.keep n v ts (one.keep n v ts root targets) targets,
    fun i v ts root targets => one.prepared i v ts (two.prepared i v ts root targets) targets⟩

/-- A plain value put outside every binding that holds a reference keeps the
references. -/
theorem RefsKept.of_put {q : Place} {x : Option Held} (put : s.put q x = some u)
    (plain : ∀ y, x = some y → y.targets = none)
    (free : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → q.root ≠ .binding act n) :
    RefsKept s u act := by
  refine ⟨fun n v ts root targets => ?_, fun i v ts root targets => ?_⟩
  · exact (StoreEdits.edit_root (.inr ⟨x, put⟩) (free n v ts root targets)).trans root
  · by_cases same : q.root = .binding act (tempName "arg" i)
    · exfalso
      obtain ⟨r, path⟩ := q
      have same : r = .binding act (tempName "arg" i) := same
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
  | ref p => exact ⟨_, rfl⟩
  | range b es => exact ⟨_, rfl⟩

theorem targets_sel {v : Held} {ts : List Place} (targets : v.targets = some ts) : ∃ z, v.sel? = some z := by
  cases v with
  | owned x => cases targets
  | ref p => exact ⟨_, rfl⟩
  | range b es => exact ⟨_, rfl⟩

/-- The root of a held selection is one the reference names. -/
theorem sel_selects {v : Held} {z : Sel} {ts : List Place} (targets : v.targets = some ts)
    (sel : v.sel? = some z) : ExitHistory.Selects ts v.base (selRoot z) := by
  cases v with
  | owned x => cases sel
  | ref p =>
    cases sel
    cases targets
    exact .inl ⟨p, List.mem_singleton_self p, rfl⟩
  | range b es =>
    cases sel
    exact .inr ⟨b, rfl, rfl⟩

theorem of_selects {Z : Root → Prop} {ts : List Place} {base : Option Place} {r : Root}
    (all : ExitFacts.rootsOf ts base Z) (sel : ExitHistory.Selects ts base r) : Z r := by
  rcases sel with ⟨q, mem, rfl⟩ | ⟨q, eq, rfl⟩
  · exact all.1 q mem
  · exact all.2 q eq

/-- A witness selects a place or, where its range is empty, has a base. -/
theorem some_target (hw : w.Witness tc val act G s rt b h) : ∃ q, q ∈ w.targets ∨ w.held.base = some q := by
  have targets := hw.1.2.1
  cases hh : w.held with
  | owned v => rw [hh] at targets; cases targets
  | ref p =>
    rw [hh] at targets
    exact ⟨p, .inl (by rw [← Option.some.inj targets]; exact List.mem_singleton_self p)⟩
  | range b' es => exact ⟨b', .inr rfl⟩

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
    · rename_i p eq
      rw [refs.keep _ _ _ eq rfl]
      exact start
    · rename_i b es eq
      rw [refs.keep _ _ _ eq rfl]
      exact start
    · cases start
  | state x =>
    simp only [rootSel] at start ⊢
    split at start
    · rename_i o eq
      rw [refs.keep _ _ _ eq rfl]
      exact start
    · cases start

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
      · rename_i p at'
        exact ⟨_, _, at', rfl⟩
      · rename_i b' es at'
        exact ⟨_, _, at', rfl⟩
      · cases start
  | state x =>
    simp only [root, StoreEdits.readThrough, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact own
    · rw [root] at start
      simp only [rootSel] at start
      split at start
      · rename_i o at'
        exact ⟨_, _, at', rfl⟩
      · cases start

/-- A witness is kept by a store, and root types, that agree at the roots of
what it selects, where the activation's references are kept. -/
theorem witness_kept (hw : w.Witness tc val act G s rt b h) (resolved : Joins.Resolved w.loc)
    (suffix : w.loc.suffixResolved) (wf : rangesWellFormed s = true) (refs : RefsKept s u act)
    (same : ∀ q, (q ∈ w.targets ∨ w.held.base = some q) → u.root? q.root = s.root? q.root)
    (types : ∀ q, (q ∈ w.targets ∨ w.held.base = some q) → rt' q.root = rt q.root) :
    w.Witness tc val act G u rt' b h := by
  obtain ⟨z, start⟩ := start_known hw resolved wf
  exact witness_on hw resolved suffix wf same types
    ((refs.keep _ _ _ hw.1.1 hw.1.2.1).trans hw.1.1.symm) ((rootSel_kept refs start).trans start.symm)

/-- A place a reference selects nothing strictly inside of, at a typed
address, protects the reference's targets and the slots of its range's base. -/
theorem protected_of_clear {q : Place} {v : Held} {ts : List Place} {name : String}
    (targets : v.targets = some ts) (qualified : v.qualified tc s rt b name = true)
    (address : ∃ t, RowEdit.addressTy tc s rt q = some t) (clear : v.selectsInside q = false) :
    (∀ p ∈ ts, RowKept.Protected q p) ∧
      ∀ b' ∈ v.base, RowKept.Protected q (b'.below [Layout.slots]) := by
  cases v with
  | owned x => cases targets
  | ref p =>
    cases targets
    refine ⟨fun p' mem => ?_, fun b' mem => by cases mem⟩
    rw [List.mem_singleton.mp mem]
    refine RowKept.protect fun cover => ?_
    have no : (q.covers p && p != q) = false := clear
    rw [cover, Bool.true_and] at no
    have same : p = q := by simpa using no
    rw [same]
    exact Nat.le_refl _
  | range c es =>
    have away : q.covers c = false := clear
    cases targets
    unfold Held.qualified at qualified
    cases decl : b.decl? name with
    | none => simp [decl, Held.sel?] at qualified
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode with
      | own => simp [decl, Held.sel?] at qualified
      | ref =>
        simp only [decl, Held.sel?, RowEdit.selectionTyped, Bool.and_eq_true] at qualified
        obtain ⟨storage, ranges⟩ := qualified
        have slots := (ov_range_ok ranges).1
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
          rcases EntryOccupancy.cover_one cover with above | place
          · rw [away] at above; cases above
          · exact (untyped place).elim
        refine ⟨fun p mem => ?_, fun b' mem => ?_⟩
        · obtain ⟨k, rfl⟩ := slots p mem
          refine RowKept.protect fun cover => ?_
          have split : c.below [Layout.slots, k] = (c.below [Layout.slots]).below [k] := by
            simp [Place.below]
          rw [split] at cover ⊢
          rcases EntryOccupancy.cover_one cover with above | place
          · rcases EntryOccupancy.cover_one above with above | place
            · rw [away] at above; cases above
            · exact (untyped place).elim
          · rw [place]
            exact Nat.le_refl _
        · have eq : c = b' := Option.some.inj mem
          rw [← eq]
          exact base

/-- A witness is kept by a put at a typed place its reference selects nothing
strictly inside of, in no binding that holds a reference. -/
theorem witness_put (law : LawfulCells tc) (hw : w.Witness tc val act G s rt b h)
    (resolved : Joins.Resolved w.loc) (suffix : w.loc.suffixResolved) (wf : rangesWellFormed s = true)
    {q : Place} {x : Option Held} (put : s.put q x = some u) (fixed : ∀ c, q.root ≠ .constant c) {T : Ty}
    (typed : typedAt tc s rt T q = true) (clear : w.held.selectsInside q = false)
    (free : ∀ n v ts, s.root? (.binding act n) = some v → v.targets = some ts → q.root ≠ .binding act n) :
    w.Witness tc val act G u rt b h := by
  have address := CallFill.address_of_typed fixed typed
  obtain ⟨targets, base⟩ := protected_of_clear hw.1.2.1 hw.1.2.2.2.2.1 ⟨T, address⟩ clear
  let k : StoreEdits.Limits :=
    { kept := RowKept.Protected q, apart := fun z => q.overlaps z = false, under := [q] }
  have step : StoreEdits.Step k tc rt s q u :=
    { edit := .inr ⟨x, put⟩, wf, fixed, protect := fun _ kept => kept, clear := fun _ away => away
      under := fun _ _ _ => ⟨q, List.mem_singleton_self q, ov_covers_refl q, T, typed⟩
      form := .inr (.inl ⟨T, address⟩) }
  refine (StoreEdits.Chain.refl.step step).witness law (fun m => resolved _ m rfl) suffix ?_ targets base hw
  intro n mem
  obtain ⟨v, ts, root, held⟩ := reads_refs hw resolved wf n mem
  exact .inl (ov_overlaps_of_root (free n v ts root held))

end Witness

/-! ## One frame -/

section Frames
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {v : Valuation} {u w : Store} {frames frames' : List (Frame P)} {f g : Frame P}

/-- `Realized.AllShare` of frame `g` alone, under the valuation `v`, in the
store `u` and of the stack `frames`. -/
def Keeps (R : Realized C P Ty) (v : Valuation) (u : Store) (frames : List (Frame P)) (g : Frame P) : Prop :=
  (∃ fn j b a G, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    targetsShared R.tc v u (R.rootTy frames u) b g.act G a = true) ∧ R.PreparedAt u frames g

/-- The names of the references the state on entry to a frame's node reads,
and of its argument temporaries. -/
def Reads (R : Realized C P Ty) (g : Frame P) (x : String) : Prop :=
  ∃ fn j b a, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ R.stateAt fn j = some a ∧
    ((∃ z ∈ a.holders, z.invalid = none ∧ x = z.name) ∨
      ∃ (i : Nat) (y : String) (t : Ty), b.params[i]? = some (y, t, .ref) ∧ x = tempName "arg" i)

/-- The roots what those references hold in `u` lies in. -/
def Named (R : Realized C P Ty) (u : Store) (g : Frame P) (r : Root) : Prop :=
  ∃ x held ts, u.root? (.binding g.act x) = some held ∧ held.targets = some ts ∧
    ExitHistory.Selects ts held.base r ∧ Reads R g x

/-- No argument temporary of the activation holds a reference. -/
def Idle (u : Store) (act : ActId) : Prop :=
  ∀ i held, u.root? (.binding act (tempName "arg" i)) = some held → held.targets = none

theorem Idle.of_empty {act : ActId} (empty : noPreparedRefs u act = true) : Idle u act := by
  intro i held root
  have ok := List.all_eq_true.mp empty _ (ov_root?_mem root)
  cases held with
  | owned v => rfl
  | ref q => simp [Held.targets, Creation.argument_name] at ok
  | range b es => simp [Held.targets, Creation.argument_name] at ok

omit [Code C P] in
theorem Idle.prepared (idle : Idle u g.act) : R.PreparedAt u frames g := by
  intro _ _ _ _ _ i _ _ _ held z root sel
  obtain ⟨ts, targets⟩ := sel_targets sel
  rw [idle i held root] at targets
  cases targets

theorem Idle.kept {act : ActId} (idle : Idle u act) (refs : RefsKept u w act) : Idle w act := by
  intro i held root
  cases targets : held.targets with
  | none => rfl
  | some ts =>
    have before := refs.prepared i held ts root targets
    rw [idle i held before] at targets
    cases targets

omit [Code C P] in
theorem Keeps.types (eq : R.rootTy frames' u = R.rootTy frames u) (keeps : Keeps R v u frames g) :
    Keeps R v u frames' g := by
  unfold Keeps Realized.PreparedAt at keeps ⊢
  rw [eq]
  exact keeps

omit [Code C P] in
/-- What `Keeps` says of the frame at another place of its activation's
record: only its point and activation count. -/
theorem Keeps.frame (point : f.point = g.point) (act : f.act = g.act) (keeps : Keeps R v u frames g) :
    Keeps R v u frames f := by
  unfold Keeps Realized.PreparedAt at keeps ⊢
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

/-- A frame keeps its shared targets where the store and the root types change
at no root its references name. -/
theorem Keeps.kept (reach : R.Reached m) (wf : rangesWellFormed u = true) (refs : RefsKept u w g.act)
    (same : ∀ r, Named R u g r → w.root? r = u.root? r)
    (types : ∀ r, Named R u g r → R.rootTy frames' w r = R.rootTy frames u r)
    (keeps : Keeps R v u frames g) : Keeps R v w frames' g := by
  obtain ⟨⟨fn, j, b, a, G, point, body, state, held⟩, prepared⟩ := keeps
  have paths := WaitingKept.state_paths reach body state
  refine ⟨⟨fn, j, b, a, G, point, body, state, shared_of_witnesses fun z mem valid => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := witness_of_shared held mem valid
    obtain ⟨resolved, suffix⟩ := paths z mem x.loc hx.1.2.2.1
    have named : ∀ q, (q ∈ x.targets ∨ x.held.base = some q) → Named R u g q.root := fun q hq =>
      ⟨z.name, x.held, x.targets, hx.1.1, hx.1.2.1,
        hq.elim (fun mem => .inl ⟨q, mem, rfl⟩) (fun eq => .inr ⟨q, eq, rfl⟩),
        fn, j, b, a, point, body, state, .inl ⟨z, mem, valid, rfl⟩⟩
    exact ⟨x, witness_kept hx resolved suffix wf refs (fun q hq => same _ (named q hq))
      fun q hq => types _ (named q hq)⟩
  · intro fn' j' b' point' body' i x t param x' z root sel
    obtain ⟨ts, targets⟩ := sel_targets sel
    have before := refs.prepared i x' ts root targets
    have at' := point'
    have in' := body'
    rw [point] at at'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at')
    rw [body] at in'
    obtain rfl := Option.some.inj in'
    have named : Named R u g (selRoot z) := ⟨_, x', ts, before, targets, sel_selects targets sel,
      fn, j, b, a, point, body, state, .inr ⟨i, x, t, param, rfl⟩⟩
    rw [selectionTyped_rt (types _ named) t,
      RowTail.typed_congr (s := w) (u := u) (by cases z <;> exact same _ named)]
    exact prepared fn j b point body i x t param x' z before sel

/-- A frame keeps its shared targets where a plain value is put at a typed
place no reference of it selects something strictly inside of. -/
theorem Keeps.put (reach : R.Reached m) (law : LawfulCells R.tc) (wf : rangesWellFormed u = true) {q : Place}
    {x : Option Held} (put : u.put q x = some w) (plain : ∀ y, x = some y → y.targets = none)
    (fixed : ∀ c, q.root ≠ .constant c) {T : Ty} (typed : typedAt R.tc u (R.rootTy frames u) T q = true)
    (types : R.rootTy frames w = R.rootTy frames u)
    (free : ∀ n held ts, u.root? (.binding g.act n) = some held → held.targets = some ts →
      q.root ≠ .binding g.act n)
    (clear : ∀ y held, Reads R g y → u.root? (.binding g.act y) = some held → held.selectsInside q = false)
    (idle : Idle u g.act) (keeps : Keeps R v u frames g) : Keeps R v w frames g := by
  obtain ⟨⟨fn, j, b, a, G, point, body, state, held⟩, _⟩ := keeps
  have paths := WaitingKept.state_paths reach body state
  refine ⟨⟨fn, j, b, a, G, point, body, state, shared_of_witnesses fun z mem valid => ?_⟩,
    (idle.kept (.of_put put plain free)).prepared⟩
  obtain ⟨y, hy⟩ := witness_of_shared held mem valid
  obtain ⟨resolved, suffix⟩ := paths z mem y.loc hy.1.2.2.1
  rw [types]
  exact ⟨y, witness_put law hy resolved suffix wf put fixed typed
    (clear z.name y.held ⟨fn, j, b, a, point, body, state, .inl ⟨z, mem, valid, rfl⟩⟩ hy.1.1) free⟩

/-! ## What a frame names at a reached machine -/

/-- What a frame's references name are the roots its activation reaches, and
the states its strand holds. -/
theorem named_at (reach : R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (mem : g ∈ st.frames) {r : Root} (named : Named R m.store g r) :
    ExitFacts.accessible g.act r ∧ ExitFacts.stateHeld st.holding r := by
  obtain ⟨x, held, ts, root, targets, sel, fn, j, b, a, point, body, state, reads⟩ := named
  have states := (stateRootsHeld C P Ty R m s st reach live hs g mem).2 fn j b a point body state
  have inside : ExitFacts.selectionHeld m.store st.holding g.act x := by
    rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨i, y, t, param, rfl⟩
    · exact states.1 z hz valid
    · exact (states.2 i y t param).2
  exact ⟨of_selects (StackOrder.targetsAt reach root targets) sel, of_selects (inside held ts root targets) sel⟩

/-- Dropping an activation keeps the range references well formed. -/
theorem dropped_ranges {s : Store} {act : ActId} (wf : rangesWellFormed s = true) :
    rangesWellFormed (s.dropActivation act) = true :=
  List.all_eq_true.mpr fun z hz => List.all_eq_true.mp wf z (List.mem_filter.mp hz).1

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

/-- A frame that stays at its node keeps its shared targets under a valuation
that carries the one before, or under the same. -/
theorem Keeps.land (reach : R.Reached m) (wf : rangesWellFormed u = true) {v' : Valuation}
    (carry : (∀ fn j b a, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b →
        (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
        CapturesCarried R.tc (reboundAt b j) a v v' u g.act ∧
          HeaderLayouts R.tc (reboundAt b j) a v' u (stackRootTy R.prog R.nodeOf frames u) g.act) ∨ v' = v)
    (keeps : Keeps R v u frames g) : Keeps R v' u frames g := by
  rcases carry with carry | rfl
  · obtain ⟨⟨fn, j, b, a, G, point, body, state, held⟩, prepared⟩ := keeps
    have ins := Realized.ins_of_stateAt body state
    obtain ⟨carried, layouts⟩ := carry fn j b a point body ins
    exact ⟨⟨fn, j, b, a, _, point, body, state,
      Joins.shares_stay (TargetIdentities.analysis_input ins).2 carried wf layouts held⟩, prepared⟩
  · exact keeps

/-- The valuation of a frame that is on one stack before and after the step,
first on both or waiting on both. -/
theorem carried (reach : R.Reached m) (step : stepBy R.code R.env m s = some m') {t t' : StrandId}
    {o o' : Strand P} {g' f0 f1 : Frame P} {rest rest' : List (Frame P)} (ho : m.strand? t = some o)
    (ho' : m'.strand? t' = some o') (before : o.frames = f0 :: rest) (after : o'.frames = f1 :: rest')
    (act : g'.act = g.act) (place : (g = f0 ∧ g' = f1) ∨ (g ∈ rest ∧ g' ∈ rest')) :
    (∀ fn j b a, R.nodeOf g'.point = some (fn, j) → R.prog[fn]? = some b →
        (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) →
        CapturesCarried R.tc (reboundAt b j) a (R.val m g) (R.val m' g') m'.store g'.act ∧
          HeaderLayouts R.tc (reboundAt b j) a (R.val m' g') m'.store
            (stackRootTy R.prog R.nodeOf o'.frames m'.store) g'.act) ∨ R.val m' g' = R.val m g := by
  have mem : g ∈ o.frames := by
    rw [before]
    rcases place with ⟨rfl, _⟩ | ⟨mem, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ mem
  have kept := capturesKept_of_realizes reach.1 m m' s t t' o o' g g' reach.2.2.1 step ho mem ho' act
  rcases place with ⟨rfl, rfl⟩ | ⟨mem, mem'⟩
  · exact .inl (kept.1 rest' after)
  · exact .inr (kept.2.2 f0 rest f1 rest' before mem after mem')

/-- Every frame of a strand whose stack the step leaves keeps what `AllShare`
says of it, where the store agrees at every root the strand reads. -/
theorem others_keep (reach : R.Reached m) (step : stepBy R.code R.env m s = some m') (live : m.ended = none)
    (agree : R.AllAgree m) (shares : R.AllShare m) {t : StrandId} {o o' : Strand P}
    (ho : m.strand? t = some o) (ho' : m'.strand? t = some o') (stack : o'.frames = o.frames)
    (wf' : rangesWellFormed m'.store = true)
    (same : ∀ r, StrandLocal.Readable t o.holding r → m'.store.root? r = m.store.root? r) :
    ∀ g ∈ o'.frames, R.SharesAt m' o'.frames g ∧ R.PreparedAt m'.store o'.frames g := by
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
    Keeps.kept reach (ranges_at live agree ho mem) (.of_same (bindings g mem))
      (fun r named => by
        obtain ⟨reached, held⟩ := named_at reach live ho mem named
        exact same r (StrandLocal.readable_of_accessible (ids g mem) r reached held))
      (fun r _ => congrFun types r) (shares live t o ho g mem)
  cases before : o.frames with
  | nil => rw [before] at mem; cases mem
  | cons f0 rest =>
    have after : o'.frames = f0 :: rest := stack.trans before
    refine keeps.land reach wf' (carried reach step ho ho' before after rfl ?_)
    rw [before] at mem
    rcases List.mem_cons.mp mem with rfl | hg
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hg, hg⟩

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
      targetsShared R.tc (R.val m f) m'.store (R.rootTy o'.frames m'.store) b f.act G
        { holders := [y] } = true) : R.SharesAt m' o'.frames f' := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have inside := ExitHistory.edge_lt (R := R) reach.1.2.1 body atNode edge
  obtain ⟨a, state⟩ : ∃ a, R.stateAt fn k = some a :=
    ⟨_, Realized.stateAt_of (R := R) body (pass.atNode inside).before⟩
  have mem : f ∈ o.frames := by rw [before]; exact List.mem_cons_self
  have kept := capturesKept_of_realizes reach.1 m m' s t t' o o' f f' reach.2.2.1 step ho mem ho' act
  have ins := Realized.ins_of_stateAt body state
  obtain ⟨carry, layouts⟩ :
      CapturesCarried R.tc (reboundAt b k) a (R.val m f) (R.val m' f') m'.store f'.act ∧
        HeaderLayouts R.tc (reboundAt b k) a (R.val m' f') m'.store
          (stackRootTy R.prog R.nodeOf o'.frames m'.store) f'.act := by
    rcases after with ⟨rest, after⟩ | ⟨g0, rest, after, waits⟩
    · exact kept.1 rest after fn k b a next body ins
    · exact kept.2.1 callers g0 rest before after waits fn k b a next body ins
  refine ⟨fn, k, b, a, TargetIdentities.renew k m'.store f'.act G, next, body, state, ?_⟩
  exact TargetIdentities.edge_shares reach.1.1 reach.1.2.1 body atNode edge left state carry wf layouts
    (by rw [act]; exact shared a state)

omit [Code C P] in
/-- A state's targets shared as a whole are shared one holder at a time. -/
theorem each_shared {b : Body Ty} {act : ActId} {G : TargetMap} {out : AState Ty} {rt : Root → Option Ty}
    {fn k : Nat} (shared : targetsShared R.tc v u rt b act G out = true) :
    ∀ a, R.stateAt fn k = some a → ∀ y ∈ out.holders, y.invalid = none →
      (∃ x ∈ a.holders, x.invalid = none ∧ x.name = y.name) →
      targetsShared R.tc v u rt b act G { holders := [y] } = true :=
  fun _ _ _ mem _ _ => Joins.shares_holder shared mem

/-! ## The arrival at a function's first node -/

/-- A frame at its function's first node has its targets shared where each
reference parameter and its entry copy hold one reference of the parameter's
type. The valuation may be any: the head node zero may be gives each parameter
the location its entry copy is. -/
theorem entry_shares (reach : R.Reached m) {fn : Nat} {b : Body Ty} (body : R.prog[fn]? = some b)
    (start : 0 < b.nodes.length) {rt : Root → Option Ty} {act : ActId} (wf : rangesWellFormed u = true)
    (refs : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∃ held z, u.root? (.binding act x) = some held ∧
      u.root? (.binding act (entryName x)) = some held ∧ held.sel? = some z ∧
      RowEdit.selectionTyped R.tc u rt t z = true) :
    ∃ a G, R.stateAt fn 0 = some a ∧ targetsShared R.tc v u rt b act G a = true := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  obtain ⟨a, state⟩ : ∃ a, R.stateAt fn 0 = some a :=
    ⟨_, Realized.stateAt_of (R := R) body (pass.atNode start).before⟩
  have ins := Realized.ins_of_stateAt body state
  have tr := Joins.entry_transfer start ins
  have first : ∀ y ∈ (entryState b).holders, ∃ held ts, u.root? (.binding act y.name) = some held ∧
      held.targets = some ts ∧ held.qualified R.tc u rt b y.name = true ∧
      y.targets = [.path ⟨.refParam y.name, []⟩] ∧
      locHolds R.tc v u act (.path ⟨.refParam y.name, []⟩) ts held.base = true := by
    intro y mem
    obtain ⟨t, param, targets⟩ := SelfTransfer.entry_holder b y mem
    obtain ⟨held, z, root, entry, sel, typed⟩ := refs y.name t param
    obtain ⟨ts, ht⟩ := sel_targets sel
    refine ⟨held, ts, root, ht, ?_, targets, ?_⟩
    · have decl := StructuralRow.param_decl (StateRuns.names_nodup reach body) param
      simp only [Held.qualified, decl, sel]
      exact typed
    · cases held <;> simp [Held.targets] at ht
      all_goals
        subst ts
        simp [locHolds, locSelects, Sel.matchesCapture, concretize, rootSel, entry, Held.base,
          Loc.boundedAt, Loc.known, boundedIn, shapedAlong]
  have plain : ∀ x, (Loc.path ⟨.refParam x, []⟩ : Loc Ty).knownTyped R.tc v u rt act = true := by
    intro x
    simp [Loc.knownTyped, Loc.known, basesTyped]
  have located : ∀ x ∈ a.holders, x.invalid = none → holderLocated R.tc v u rt act x = true := by
    intro x hx valid
    obtain ⟨y', hy', name, _, keeps⟩ := tr.refs x hx valid
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [Holder.atHeader_name] at name
    obtain ⟨held, ts, root, ht, _, targets, holds⟩ := first y hy
    have mem : (Loc.path ⟨.refParam y.name, []⟩ : Loc Ty) ∈
        (Holder.atHeader 0 (reboundAt b 0) y).targets := by
      unfold Holder.atHeader
      split
      · exact List.mem_eraseDups.mpr (by simp [targets, Loc.atHeader, RPlace.atHeader, headerSteps])
      · simp [targets]
    obtain ⟨l, hl, _, hit⟩ := keeps (TargetIdentities.stable_known R.tc v u rt act ts held.base)
      ⟨_, mem, fun _ hs => by simp [Loc.known] at hs, Bool.and_eq_true_iff.mpr ⟨holds, plain _⟩⟩
    unfold holderLocated
    rw [← name, root]
    simp only [ht]
    exact List.any_eq_true.mpr ⟨l, hl, hit⟩
  refine ⟨a, _, state, tr.shares (val := v) (G := fun _ => none)
    (Joins.entry_good (allow := fun _ => True) b fun _ => trivial) (TargetIdentities.analysis_input ins).2
    ?_ wf ?_ ?_⟩
  · intro x hx valid
    refine ⟨fun _ _ => ?_, fun _ _ _ _ _ => rfl⟩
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
  · exact fun x hx valid _ _ => located x hx valid
  · intro y hy _ _
    obtain ⟨held, ts, root, ht, qualified, targets, holds⟩ := first y hy
    refine shared_of_witnesses fun y' hy' _ => ?_
    rw [List.mem_singleton.mp hy']
    refine ⟨⟨held, ts, .path ⟨.refParam y.name, []⟩⟩,
      ⟨root, ht, ?_, holds, qualified, plain _⟩, by simp [Loc.typedBelow, Loc.readsBelow]⟩
    rw [targets]
    exact List.mem_singleton_self _

end Frames

/-! ## An ordinary row -/

section Row
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What an ordinary row keeps of a frame that waits below it. -/
structure Below (d : RowContext C P Ty) (g : Frame P) : Prop where
  keeps : Keeps d.R (d.R.val d.m g) d.store d.st.frames g
  before : Idle d.m.store g.act
  refs : RefsKept d.m.store d.store g.act

theorem ranges_after (d : RowContext C P Ty) : rangesWellFormed d.store = true :=
  (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2

theorem here_below {d : RowContext C P Ty} {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat}
    {b : Body Ty} {a : AState Ty} (h : WaitingKept.Here d callers above g rest fn r b a)
    (shares : d.R.AllShare d.m) (nd : (d.store.roots.map (·.1)).Nodup) : Below d g := by
  have mem : g ∈ d.st.frames := h.suf.subset List.mem_cons_self
  have after : Idle d.store g.act :=
    .of_empty (WaitingKept.unprepared_same h.machine nd h.waits.unprepared)
  refine ⟨⟨?_, after.prepared⟩, .of_empty h.waits.unprepared,
    ⟨fun n v ts root targets => (h.same (h.ref_dead (WaitingWrites.reference_name d.reached d.running h.suf
      h.waits.point h.waits.body root targets))).trans root,
      fun i _ _ root _ => (h.same (h.machine_dead (Creation.argument_machine i))).symm.trans root⟩⟩
  obtain ⟨fn', r', b', a', G, point, body, state, held⟩ :=
    (shares d.running.2.1 d.strand d.st d.running.2.2.1 g mem).1
  rw [h.waits.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [h.waits.body] at body
  obtain rfl := Option.some.inj body
  rw [h.waits.state] at state
  obtain rfl := Option.some.inj state
  refine ⟨fn, r, b, a, G, h.waits.point, h.waits.body, h.waits.state, shared_of_witnesses fun z hz valid => ?_⟩
  obtain ⟨w, hw⟩ := witness_of_shared held hz valid
  obtain ⟨resolved, suffix⟩ := h.paths hz hw.1.2.2.1
  obtain ⟨keptTargets, keptBase⟩ := h.holder_kept hz valid hw.1
  have moved := (WaitingKept.chain d).witness (RowEdits.lawful d.toRowRun) (fun bad => resolved _ bad rfl) suffix
    (h.still_read hz hw.1) keptTargets keptBase hw
  refine ⟨w, witness_root moved resolved suffix (fun _ start => start_rooted (ranges_after d) start)
    fun q hq => ?_⟩
  by_cases stateful : ∃ o, q.root = .state o
  · obtain ⟨o, root⟩ := stateful
    have quiet := h.holder_no_begin hz valid hw.1.1 (by rw [hw.1.2.1]; exact hq) root
    exact congrFun (boundary_types d quiet d.finalBoundary) _
  · exact rootTy_off_state d.R d.st.frames d.m.store d.store fun o eq => stateful ⟨o, eq⟩

/-- An ordinary row keeps the shared targets of every frame that waits. -/
theorem below (d : RowContext C P Ty) {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers)
    (shares : d.R.AllShare d.m) (nd : (d.store.roots.map (·.1)).Nodup) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      (∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above rest p) →
      (∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (WaitingWrites.parts d.R) above rest p) →
      d.R.SuspendedAgree d.m d.st.frames holes above rest → ∀ g ∈ rest, Below d g
  | [], _, _, _, _, _, _ => fun g mem => by cases mem
  | g :: rest, holes, above, suffix, apart, structural, old => by
    simp only [Realized.SuspendedAgree] at old
    obtain ⟨_, waiting, _, older⟩ := old
    obtain ⟨fn, r, b, a, waits⟩ := WaitingWrites.waits_of d.reached waiting
    have here : WaitingKept.Here d callers above g rest fn r b a := ⟨stack, suffix, waits, apart, structural⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact here_below here shares nd
    · exact below d stack shares nd rest (holes ++ above.dests) g ((List.suffix_cons above _).trans suffix)
        (fun p entry => (apart p entry).down waits (fun w hw => (waits.allows w hw).1) here.order)
        (fun p entry => (structural p entry).down waits (fun w hw => (waits.structural w hw).1) here.order)
        older x hx

/-- What the running frame's argument temporaries hold after its row has the
parameters' types. -/
theorem top_prepared (d : RowContext C P Ty) : d.R.PreparedAt d.store d.st.frames d.f := by
  cases tail : d.node.evs.any Ev.isTailCall with
  | false => exact (Idle.of_empty (d.noPreparedRefs_of_noTail tail)).prepared
  | true =>
    intro fn j b point body i x t param held z root sel
    rw [d.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [d.body] at body
    obtain rfl := Option.some.inj body
    obtain ⟨e, mem, call⟩ := List.any_eq_true.mp tail
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    obtain ⟨f', args, writes, dest, rfl⟩ : ∃ f' args writes dest, e = .call f' args writes dest true := by
      cases e
      case call f' args writes dest tl =>
        cases tl
        · simp [Ev.isTailCall] at call
        · exact ⟨_, _, _, _, rfl⟩
      all_goals simp [Ev.isTailCall] at call
    obtain ⟨u, prior, cut⟩ := (rowPrefixPositions C P Ty d).1 pre ⟨_, split.symm⟩
    obtain ⟨_, all⟩ := rowTailSelections C P Ty d pre f' args writes dest post u prior split cut
    obtain ⟨_, held', z', _, root', sel', _, _, _, typed, _⟩ := all i x t param
    rw [root'] at root
    obtain rfl := Option.some.inj root
    rw [sel'] at sel
    obtain rfl := Option.some.inj sel
    exact typed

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

/-- A node whose last event is no transfer runs an ordinary row. -/
theorem ordinary_of (reach : R.Reached m) {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {a out : AState Ty} (at' : At R m st f store evs ctl fn j b node a out)
    (last : ∀ callee n, node.evs.getLast? ≠ some (.transfer callee n)) : node.transfers = false := by
  cases kind : node.transfers with
  | false => rfl
  | true =>
    have single := SelfTransfer.singleton reach.1.2.2.2.1 at'.body at'.atNode at'.formed kind
    exact (last fn b.params.length (by rw [single]; rfl)).elim

/-- The machine's agreement of the running frame, where its strand owes no
release. -/
theorem agrees_top (agree : R.AllAgree m) (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) :
    frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true ∧
      R.SuspendedAgree m st.frames [] f callers := by
  have all := agree.2 run.2.1 s st run.2.2.1
  rw [run.2.2.2.1, hfr] at all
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
running one, the targets its node's output state reads. -/
structure After (R : Realized C P Ty) (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (b : Body Ty) (out : AState Ty) : Prop where
  ranges : rangesWellFormed store = true
  top : ∃ G, targetsShared R.tc (R.val m f) store (R.rootTy st.frames store) b f.act G out = true
  prepared : R.PreparedAt store st.frames f
  keeps : ∀ g ∈ callers, Keeps R (R.val m g) store st.frames g
  before : ∀ g ∈ callers, Idle m.store g.act
  refs : ∀ g ∈ callers, RefsKept m.store store g.act

theorem roots_nodup (reach : R.Reached m) (res : R.result m st f = .ok store evs ctl) :
    (store.roots.map (·.1)).Nodup := by
  have wf := reachableWellFormed C P R.code R.env m reach.2.2.1
  have exec := res
  unfold Realized.result at exec
  exact (Reachability.Clean.row _ ⟨wf.2.1, activationIds_nodup reach.2.2.1⟩ exec).1

/-- The node's run and its machine's agreement as one context. -/
def contextOf (reach : R.Reached m) (agree : R.AllAgree m) (shares : R.AllShare m)
    (run : RunningFrame R.code R.env m s st f) (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out) (ordinary : node.transfers = false) :
    RowContext C P Ty :=
  { R, m, strand := s, st, f, fn, j, b, node, input := a, output := out, store, events := evs, ctl
    reached := reach, running := run, point := at'.point, body := at'.body, atNode := at'.atNode, ordinary
    state := at'.state, out := at'.left, result := res
    agrees := (agrees_top agree run hfr at'.point at'.body at'.state).1
    shares := Realized.shares_of_running shares run at'.point at'.body at'.state }

theorem after_row (reach : R.Reached m) (agree : R.AllAgree m) (shares : R.AllShare m)
    (run : RunningFrame R.code R.env m s st f) (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {fn j : Nat} {b : Body Ty} {node : Node Ty} {a out : AState Ty}
    (at' : At R m st f store evs ctl fn j b node a out) (ordinary : node.transfers = false) :
    After R m st f callers store b out := by
  let d : RowContext C P Ty := contextOf reach agree shares run hfr res at' ordinary
  have old := (agrees_top agree run hfr at'.point at'.body at'.state).2
  have all : ∀ g ∈ callers, Below d g :=
    below d hfr shares (roots_nodup reach res) callers [] f ⟨[], hfr.symm⟩
      (fun _ entry => .inl (WaitingWrites.entry_writes (view := id) entry))
      (fun _ entry => .inl (WaitingWrites.entry_writes (view := WaitingWrites.parts d.R) entry)) old
  obtain ⟨G, shared⟩ := d.shares
  exact ⟨ranges_after d, ⟨G, rowKeepsSharing C P Ty d G shared⟩, top_prepared d, fun g mem => (all g mem).keeps,
    fun g mem => (all g mem).before, fun g mem => (all g mem).refs⟩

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
one whose record it leaves, at whose roots the store agrees. -/
theorem allShare_step (hfrom : R.StepFrom m s st m') {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s) (wf : rangesWellFormed m'.store = true)
    (unread : ∀ t o, t ≠ s → m.strand? t = some o → o.frames ≠ [] →
      ∀ r, StrandLocal.Readable t o.holding r → m'.store.root? r = m.store.root? r)
    (own : ∀ g ∈ X.frames, Keeps R (R.val m' g) m'.store X.frames g) : R.AllShare m' := by
  intro _ t o ho g mem
  rcases strand_after strands id ho with ⟨_, rfl⟩ | ⟨ne, before⟩
  · exact own g mem
  · exact others_keep hfrom.1 hfrom.2.2.2.1 (live_of hfrom) hfrom.2.1 hfrom.2.2.2.2 before ho rfl wf
      (unread t o ne before fun empty => by rw [empty] at mem; cases mem) g mem

/-- A frame that waits before and after the step, in a stack of the same
types, keeps its shared targets at the next machine. -/
theorem waiting_lands (hfrom : R.StepFrom m s st m') (hfr : st.frames = f :: callers) {o : Strand P} {t : StrandId}
    (ho : m'.strand? t = some o) {f' : Frame P} {rest : List (Frame P)} (after : o.frames = f' :: rest)
    {g : Frame P} (mem : g ∈ callers) (mem' : g ∈ rest) (wf : rangesWellFormed m'.store = true)
    (keeps : Keeps R (R.val m g) m'.store o.frames g) : Keeps R (R.val m' g) m'.store o.frames g :=
  keeps.land hfrom.1 wf (carried hfrom.1 hfrom.2.2.2.1 hfrom.2.2.1 ho hfr after rfl (.inr ⟨mem, mem'⟩))

/-- An ordinary row whose control leaves the store and moves the running frame
along an edge keeps the invariant. -/
theorem allShare_moved (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs ctl) {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a out : AState Ty} (at' : At R m st f store evs ctl fn j b node a out)
    (ordinary : node.transfers = false) (stored : m'.store = store) {X : Strand P}
    (strands : m'.strands = Strands.setL m.strands X) (id : X.id = s) {n : P}
    (stack : X.frames = { f with point := n } :: callers) (next : R.nodeOf n = some (fn, k))
    (edge : k ∈ node.succ ∨ node.back = some k) : R.AllShare m' := by
  have reach := hfrom.1
  have run := running_of hfrom hp hm hfr
  have after := after_row reach hfrom.2.1 hfrom.2.2.2.2 run hfr hres at' ordinary
  have wf : rangesWellFormed m'.store = true := by rw [stored]; exact after.ranges
  have own : m'.strand? s = some X := own_strand hfrom strands id
  have types : R.rootTy X.frames = R.rootTy st.frames := by
    funext u
    simp only [Realized.rootTy, stack, hfr]
    rw [stackRootTy_point at'.point next]
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_) fun g mem => ?_
  · rw [stored]
    exact (row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads
  · have mem' := mem
    rw [stack] at mem'
    rcases List.mem_cons.mp mem' with rfl | hg
    · obtain ⟨G, shared⟩ := after.top
      refine ⟨edge_lands (G := G) reach hfrom.2.2.2.1 hfrom.2.2.1 own hfr (.inl ⟨callers, stack⟩) rfl at'.body
        at'.atNode at'.left next edge wf (each_shared ?_), ?_⟩
      · rw [stored, types]
        exact shared
      · intro fn' j' b' point body i x t param held z root sel
        have point : R.nodeOf n = some (fn', j') := point
        rw [next] at point
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
        rw [stored] at root ⊢
        rw [types]
        exact after.prepared fn j b' at'.point body i x t param held z root sel
    · refine waiting_lands hfrom hfr own stack hg hg wf ?_
      rw [stored]
      exact (after.keeps g hg).types (congrFun types store)

end Step

end SharesKept
end Kernel
