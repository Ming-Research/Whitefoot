module

public import Whitefoot.OwnProofs.EntryAnchors
public import Whitefoot.OwnProofs.RowEntries
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.OwnProofs.WrittenRoots

/-!
# Part L4, block D, part 4d (#1573): typed positions after a row

An entry target keeps its typed position because no write of the row
replaces one of its proper ancestors, and the declared type of its root
does not change:

* a write in another activation lies under a `writes` entry's selection
  (`RowRun.write_cover`). On the same parameter it is at or below a target,
  whose slots all have one depth. On another parameter the caller's
  comparison (`rowsApartHeld`) excludes a strict ancestor
  (`rowApartFrom_protected`);
* a write in this activation has another root, since entry targets lie
  outside it (`passedRefsOutside`);
* a write at a state's place reaches it through a parameter, or through a
  statement's binding, which names no state an entry names
  (`StatesApart.at_access`);
* a stack binding's or a constant's declared type does not read the store.
  A state's does, through statement bindings. A row that reaches an entry's
  state begins no statement (`RowInput.no_begin_of_state`), and such a row writes no
  statement binding of any frame (`RowShares.access_types`), so the types
  are the entry's at each event boundary.
-/

@[expose] public section


namespace Kernel
namespace EntriesTyped

section Store
variable {Ty : Type} [DecidableEq Ty]

/-- A place under another root is no ancestor of `z`. -/
theorem protect_apart {p z : Place} (h : p.root ≠ z.root) : RowKept.Protected p z := by
  intro r hr _ hp
  exact h ((ov_covers_iff.mp hp).1.symm.trans (ov_covers_iff.mp hr).1.symm)

/-- Every place a held reference selects lies at one depth. -/
theorem target_length {s : Store} {act : ActId} {x : String} {v : Held}
    (wf : heldWellFormed s act = true) (saved : s.root? (.binding act (entryName x)) = some v)
    {q z : Place} (hz : z ∈ v.targets.getD []) (hq : q ∈ v.targets.getD []) :
    z.path.length = q.path.length := by
  cases v with
  | owned => simp [Held.targets] at hq
  | ref y =>
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at hq hz
    subst hq
    subst hz
    rfl
  | range b es =>
    simp only [heldWellFormed, rangesWellFormed, Bool.and_eq_true] at wf
    obtain ⟨slots, _⟩ := ov_range_ok (List.all_eq_true.mp wf.2 _ (ov_root?_mem saved))
    simp only [Held.targets, Option.getD_some] at hq hz
    obtain ⟨k, rfl⟩ := slots q hq
    obtain ⟨k', rfl⟩ := slots z hz
    simp [Place.below]

/-- The typed position reads the root's declared type only. -/
theorem typedAt_root {tc : TypeCells Ty} {s : Store} {rt rt' : Root → Option Ty}
    {ty : Ty} {q : Place} (h : rt' q.root = rt q.root) :
    typedAt tc s rt' ty q = typedAt tc s rt ty q := by
  unfold typedAt
  revert h
  cases q.root <;> intro h <;> simp only [h]

/-- So do the readings of a descriptor word. -/
theorem placeTyped_root {tc : TypeCells Ty} {s : Store} {rt rt' : Root → Option Ty}
    {ty : Ty} {q : Place} (h : rt' q.root = rt q.root) :
    placeTyped tc s rt' ty q = placeTyped tc s rt ty q := by
  unfold placeTyped
  rw [typedAt_root h, wordTyped_congr h rfl]

/-- A value below a place lies in a value held at it. -/
theorem get_owned_of_below {s : Store} {a : Place} {l : Path} {w : Owned} (hl : l ≠ [])
    (hw : s.get? (a.below l) = some (.owned w)) : ∃ v, s.get? a = some (.owned v) := by
  obtain ⟨r, path⟩ := a
  have root : ∃ v0, s.root? r = some (.owned v0) ∧ v0.at? (path ++ l) = some w := by
    have ne : path ++ l ≠ [] := by simp [hl]
    revert hw
    simp only [Store.get?, Place.below]
    cases hp : path ++ l with
    | nil => exact absurd hp ne
    | cons k ks =>
      cases hr : s.root? r with
      | none => simp
      | some x =>
        cases x with
        | owned v0 => intro hw; exact ⟨v0, rfl, by simpa using hw⟩
        | ref _ => simp
        | range _ _ => simp
  obtain ⟨v0, hr, hat⟩ := root
  rw [ov_at?_append] at hat
  cases path with
  | nil => exact ⟨v0, by simp [Store.get?, hr]⟩
  | cons k ks =>
    cases hv : v0.at? (k :: ks) with
    | none => simp [hv] at hat
    | some v1 => exact ⟨v1, by simp [Store.get?, hr, hv]⟩

omit [DecidableEq Ty] in
/-- Where the place an address ends at holds a value, the address type is
the type read along the path from the value at its start. -/
theorem route_walk {tc : TypeCells Ty} {s : Store} (l : Path) (a : Place) (u t : Ty)
    (h : RowEdit.route tc s a u l = some t) (occ : ∃ w, s.get? (a.below l) = some (.owned w)) :
    RowKept.walk tc s a u l = some t := by
  cases l with
  | nil =>
    simp only [RowEdit.route, Option.some.injEq] at h
    subst h
    simp [RowKept.walk]
  | cons i rest =>
    rw [RowEdit.route] at h
    split at h
    · contradiction
    · rename_i data
      have steps : (tc.primitive u || tc.handle u) = false := Bool.eq_false_iff.mpr data
      cases el : tc.elem u with
      | none =>
        simp only [el] at h
        split at h
        · rename_i v hv
          cases f : partTy tc u v i with
          | none => simp [f] at h
          | some c =>
            simp only [f, Option.bind_some] at h
            rw [RowKept.walk_field el]
            simp only [RowKept.fieldType, steps, Bool.false_eq_true, ↓reduceIte, hv, f, Option.bind_some]
            exact route_walk rest (a.below [i]) c t h (by simpa [Place.below] using occ)
        · contradiction
      | some e =>
        cases rest with
        | nil => simp [el] at h
        | cons j tail =>
          by_cases hi : i == Layout.slots
          · simp only [el, hi, ite_true] at h
            obtain ⟨w, hw⟩ := occ
            rw [RowKept.walk_slot el, ite_eq_left ⟨beq_iff_eq.mp hi, steps, get_owned_of_below (by simp) hw⟩]
            exact route_walk tail (a.below [i, j]) e t h ⟨w, by simpa [Place.below] using hw⟩
          · simp [el, hi] at h
termination_by l.length

/-- A typed physical path restarts at the particular frozen occurrence
that supplied its root. The endpoint may be vacant. -/
def SupportedRoute (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (q : Place) (t : Ty) : Prop :=
  ∃ a, (rt q.root = some a ∨ ∃ x, q.root = .frozen x ∧ RowEdit.FrozenOccurrence tc s rt x a) ∧
    RowEdit.route tc s ⟨q.root, []⟩ a q.path = some t

section
variable {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place} {t u : Ty}

omit [DecidableEq Ty] in
theorem SupportedRoute.of_lookup {hs : List Place}
    (typed : RowEdit.addressTy tc s (RowEdit.reachTy tc s rt hs) q = some t) :
    SupportedRoute tc s rt q t := by
  unfold RowEdit.addressTy at typed
  obtain ⟨a, root, path⟩ := Option.bind_eq_some_iff.mp typed
  refine ⟨a, ?_, path⟩
  cases eq : q.root <;> rw [eq] at root
  case frozen x => exact .inr ⟨x, rfl, .of_reachTy root⟩
  all_goals exact .inl root

omit [DecidableEq Ty] in
theorem SupportedRoute.extend {l : Path} (origin : SupportedRoute tc s rt q t)
    (step : RowEdit.route tc s q t l = some u) : SupportedRoute tc s rt (q.below l) u := by
  obtain ⟨a, root, path⟩ := origin
  exact ⟨a, root, (RowEdit.route_append path l).trans step⟩

omit [DecidableEq Ty] in
theorem SupportedRoute.cross {y : ObjId} (origin : SupportedRoute tc s rt q t)
    (fit : FrozenFits tc rt s) (get : s.get? q = some (.owned (.handle y)))
    (kind : tc.frozenType t = some u) : RowEdit.FrozenOccurrence tc s rt y u := by
  obtain ⟨r, l⟩ := q
  obtain ⟨a, source, path⟩ := origin
  rcases source with declared | ⟨x, eq, parent⟩
  · have address : RowEdit.addressTy tc s rt ⟨r, l⟩ = some t := by
      change rt r = some a at declared
      simp only [RowEdit.addressTy, declared, Option.bind_some]
      exact path
    exact .head (q := ⟨r, l⟩) (by simp only [RowEdit.handleHead, get, address, Option.bind_some, kind])
  · change r = .frozen x at eq
    subst r
    obtain ⟨v, root, _⟩ := fit x a parent
    have top : s.get? ⟨.frozen x, []⟩ = some (.owned v) := root
    have atPath : v.at? l = some (.handle y) := by
      have found := (ov_get_path top l).symm.trans get
      obtain ⟨w, here, same⟩ := Option.map_eq_some_iff.mp found
      exact (Held.owned.inj same) ▸ here
    have typed := route_walk l ⟨.frozen x, []⟩ a t path ⟨_, get⟩
    rw [RowKept.walk_owned top] at typed
    exact .nested parent root atPath typed kind

omit [DecidableEq Ty] in
/-- The type of a successful content step comes from the handle just read.
The new physical path starts at the child, ready for another crossing. -/
theorem SupportedRoute.content {val : Valuation} {out : Sel} (origin : SupportedRoute tc s rt q t)
    (fit : FrozenFits tc rt s) (kind : tc.frozenType t = some u)
    (step : selStep tc val s (.one q) .content = some out) :
    ∃ p v, out = .one p ∧ SupportedRoute tc s rt p u ∧
      s.get? p = some (.owned v) ∧ fitsTy tc u v = true := by
  simp only [selStep] at step
  split at step
  · rename_i y get
    cases step
    have found := origin.cross fit get kind
    obtain ⟨v, root, ok⟩ := fit y u found
    exact ⟨⟨.frozen y, []⟩, v, rfl, ⟨u, .inr ⟨y, rfl, found⟩, rfl⟩, root, ok⟩
  · cases step

end

/-- An address type at an occupied place is its typed position. -/
theorem typed_of_address {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}
    (addr : RowEdit.addressTy tc s rt q = some t) (occ : ∃ v, s.get? q = some (.owned v)) :
    typedAt tc s rt t q = true := by
  unfold RowEdit.addressTy at addr
  cases hr : rt q.root with
  | none => simp [hr] at addr
  | some u =>
    simp only [hr, Option.bind_some] at addr
    have eq : (⟨q.root, []⟩ : Place).below q.path = q := by cases q; simp [Place.below]
    have walk := route_walk q.path ⟨q.root, []⟩ u t addr (by rw [eq]; exact occ)
    have tu : typeUnder tc s u ⟨q.root, []⟩ q = some t := by rw [RowKept.walk_root]; exact walk
    unfold typedAt
    revert hr tu
    cases q.root <;> intro hr tu <;> simp [hr, tu]

omit [DecidableEq Ty] in
/-- A fit with no exempt place needs a value at the place. -/
theorem occupied {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc s t q [] = true) : ∃ v, s.get? q = some (.owned v) := by
  unfold holdsFitExcept at h
  cases hg : s.get? q with
  | none => simp [hg, exemptUnder] at h
  | some x =>
    cases x with
    | owned v => exact ⟨v, rfl⟩
    | ref _ => simp [hg, exemptUnder] at h
    | range _ _ => simp [hg, exemptUnder] at h

omit [DecidableEq Ty] in
theorem elem_of_rangeElem {tc : TypeCells Ty} {t e : Ty} (h : tc.rangeElem? t = some e) :
    tc.elem t = some e := by
  unfold TypeCells.rangeElem? at h
  split at h
  · cases h
  · exact h

/-- The physical typing carried onward from a formation. A descriptor
word keeps its parent's route. Even an empty range has a typed base. -/
def SupportedPosition (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (t : Ty) : Sel → Prop
  | .one q => SupportedRoute tc s rt q t ∨
      t = tc.word ∧ ∃ n u, n < q.path.length ∧
        SupportedRoute tc s rt ⟨q.root, q.path.take n⟩ u ∧ wordPath tc u (q.path.drop n) = true
  | .elems base es => ∃ a e, SupportedRoute tc s rt base a ∧ tc.elem a = some e ∧
      tc.rangeElem? t = some e ∧ ∀ q ∈ es, SupportedRoute tc s rt q e

/-- The source place, object and declared type stay fixed while a
selection is forwarded. Its permission to survive a step is separate. -/
structure PositionAt (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (q : Place) (k : ObjId) (a t : Ty) (z : Sel) : Prop where
  head : RowEdit.handleHead tc s rt q = some (k, a)
  replay : ∀ u rt', Anchors.Along q s u → RowEdit.handleHead tc u rt' q = some (k, a) →
    SupportedPosition tc u rt' t z

section
variable {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty}
  {q : Place} {k : ObjId} {a t : Ty} {z : Sel}

omit [DecidableEq Ty] in
theorem PositionAt.current (h : PositionAt tc s rt q k a t z) : SupportedPosition tc s rt t z :=
  h.replay s rt .refl h.head

omit [DecidableEq Ty] in
theorem PositionAt.moved (h : PositionAt tc s rt q k a t z) (kept : Anchors.ValuesKept s u)
    (same : u.get? q = s.get? q) (typed : RowEdit.handleHead tc u rt' q = some (k, a)) :
    PositionAt tc u rt' q k a t z :=
  ⟨typed, fun v types next => h.replay v types ((Anchors.Along.of_kept (q := q) kept).trans same next)⟩

omit [DecidableEq Ty] in
/-- A sibling edit can change the root value. Protect the selected handle
and its address through the edit, then replay the nested path from it. -/
theorem PositionAt.edited {p : Place} (h : PositionAt tc s rt q k a t z)
    (kept : Anchors.ValuesKept s u) (edit : RowKept.Edit s u p)
    (clear : p.covers q ≠ true) (decl : rt' q.root = rt q.root) :
    u.get? q = s.get? q ∧ PositionAt tc u rt' q k a t z := by
  have same : u.get? q = s.get? q := by
    have head := h.head
    unfold RowEdit.handleHead at head
    split at head
    · rename_i x v get addr
      exact ((edit.head clear).handle get).trans get.symm
    · cases head
  have safe := RowKept.protect (p := p) (q := q) (fun hit => (clear hit).elim)
  exact ⟨same, h.moved kept same ((RowEdit.handleHead_kept same (edit.address safe decl)).trans h.head)⟩

omit [DecidableEq Ty] in
theorem PositionAt.kept_root (h : PositionAt tc s rt q k a t z) (kept : Anchors.ValuesKept s u)
    (root : u.root? q.root = s.root? q.root) (decl : rt' q.root = rt q.root) :
    PositionAt tc u rt' q k a t z :=
  h.moved kept (RowOperands.get_congr root) ((RowEdit.handleHead_root root decl).trans h.head)

end

/-- The selected frozen value and every value reached through it remain
unchanged. The handle used to type the selection need not itself be the
handle kept alive by the caller. -/
structure FrozenTree (s u : Store) (r : Root) : Prop where
  root : u.root? r = s.root? r
  below : Anchors.Along ⟨r, []⟩ s u

section
variable {s u v : Store} {r : Root} {q : Place} {o : ObjId}

theorem FrozenTree.of_same (same : ∀ i, u.root? (.frozen i) = s.root? (.frozen i))
    (frozen : r.isFrozen = true) : FrozenTree s u r := by
  refine ⟨?_, .of_kept (.of_all same)⟩
  cases r <;> first | exact same _ | cases frozen

theorem FrozenTree.trans (first : FrozenTree s u r) (next : FrozenTree u v r) : FrozenTree s v r :=
  ⟨next.root.trans first.root, first.below.trans (RowOperands.get_congr first.root) next.below⟩

theorem FrozenTree.child (tree : FrozenTree s u q.root)
    (handle : s.get? q = some (.owned (.handle o))) {w : Owned}
    (value : s.root? (.frozen o) = some (.owned w)) : FrozenTree s u (.frozen o) := by
  have inside : HandleIn s ⟨q.root, []⟩ o :=
    (Anchors.handle_in handle).above (ov_covers_iff.mpr ⟨rfl, by simp⟩)
  refine ⟨(tree.below o w value ⟨[], .last inside⟩).trans value.symm, ?_⟩
  rintro i a root ⟨xs, path⟩
  exact tree.below i a root ⟨o :: xs, .past inside path⟩

/-- Liveness comes from the reference's own selectors or its loan.
Even a range without elements names its storage. -/
theorem FrozenTree.of_live {lent : ObjId → Bool} {held : Held} {z : Sel}
    (caller : Anchors.LentIn lent s) (live : selectorRootsLive lent s held = true)
    (sel : held.sel? = some z) (inside : z.inFrozen = true) (kept : HandlesKept s u) :
    FrozenTree s u z.storage.root := by
  have named : z.storage ∈ held.named := by
    cases held with
    | owned => cases sel
    | ref => cases sel; simp [Held.named, Held.targets, Sel.storage]
    | range => cases sel; simp [Held.named, Held.basePlace, Held.base, Sel.storage]
  obtain ⟨i, root⟩ : ∃ i, z.storage.root = .frozen i := by
    change z.storage.root.isFrozen = true at inside
    cases hr : z.storage.root <;> simp [hr, Root.isFrozen] at inside
    exact ⟨_, rfl⟩
  obtain ⟨p, handle⟩ := Anchors.object_held caller live named root
  rw [root]
  exact ⟨kept p i handle, .of_kept (.of_handles kept)⟩

end

/-- Keep the typed position at the cut that formed the selection and
agreement on the selection's frozen tree. Later reads can consult that cut's
fit without assuming that a lookup through some other handle has the same
type. -/
def RetainedPosition (tc : TypeCells Ty) (u : Store) (t : Ty) (z : Sel) : Prop :=
  ∃ s rt, FrozenFits tc rt s ∧ SupportedPosition tc s rt t z ∧ FrozenTree s u z.storage.root

omit [DecidableEq Ty] in
theorem RetainedPosition.moved {tc : TypeCells Ty} {s u : Store} {t : Ty} {z : Sel}
    (old : RetainedPosition tc s t z) (tree : FrozenTree s u z.storage.root) :
    RetainedPosition tc u t z := by
  obtain ⟨_, _, fits, position, before⟩ := old
  exact ⟨_, _, fits, position, before.trans tree⟩

/-- A reference the store holds at `x` into frozen storage is typed at the cut
that formed it. -/
def RetainedBinding (tc : TypeCells Ty) (st : Store) (act : ActId) (x : String) (t : Ty) : Prop :=
  ∀ h z, st.root? (.binding act x) = some h → h.sel? = some z → z.inFrozen = true → RetainedPosition tc st t z

/-- Both a live holder and a used entry copy need the actual position
when their referent is in frozen storage. -/
def FrozenBinding (tc : TypeCells Ty) (st : Store) (rt : Root → Option Ty)
    (act : ActId) (x : String) (t : Ty) : Prop :=
  ∀ h, st.root? (.binding act x) = some h →
    match h with
    | .ref q _ => q.root.isFrozen = true → SupportedPosition tc st rt t (.one q)
    | .range base es _ => (base.root.isFrozen = true ∨ ∃ q ∈ es, q.root.isFrozen = true) →
        SupportedPosition tc st rt t (.elems base es)
    | _ => True

/-- The occupants consulted by a path start. Invalid holders and unused
saved copies impose no requirement on a current frozen address. -/
def BindingsAt (b : Body Ty) (a : AState Ty) (check : String → Ty → Prop) : Prop :=
  ∀ x u, ((∃ h ∈ a.holders, h.invalid = none ∧ h.name = x ∧ b.decl? x = some (u, .ref)) ∨
    ∃ y, x = entryName y ∧ (y, u, BindMode.ref) ∈ b.params ∧ b.inRow y = true) →
    check x u

def FrameBindings (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (a : AState Ty) : Prop :=
  BindingsAt b a (FrozenBinding tc s rt act)

/-- Retain the head used at formation for replay after an edit. Empty
ranges use their base. The head need not be a machine selector. -/
def BindingPosition (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (act : ActId) (x : String) (t : Ty) : Prop :=
  ∃ h z, s.root? (.binding act x) = some h ∧ h.sel? = some z ∧ z.wellFormed = true ∧
    (z.inFrozen = true → ∃ q k a, PositionAt tc s rt q k a t z)

def FramePositions (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty)
    (b : Body Ty) (act : ActId) (a : AState Ty) : Prop :=
  BindingsAt b a (BindingPosition tc s rt act)

omit [DecidableEq Ty] in
theorem FrozenBinding.of_selection {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {act : ActId} {x : String} {t : Ty} {h : Held} {z : Sel}
    (get : s.root? (.binding act x) = some h) (sel : h.sel? = some z)
    (shape : z.wellFormed = true)
    (support : z.inFrozen = true → SupportedPosition tc s rt t z) :
    FrozenBinding tc s rt act x t := by
  intro v found
  have eq := Option.some.inj (found.symm.trans get)
  subst h
  cases v with
  | owned => cases sel
  | ref => cases sel; exact support
  | range base es ks =>
    cases sel
    intro inside
    apply support
    rcases inside with frozen | ⟨q, mem, frozen⟩
    · exact frozen
    obtain ⟨_, eq⟩ := (ov_range_ok (r := base.root) (b := base) (es := es) (keys := []) shape).1 q mem
    rw [eq] at frozen
    exact frozen

section
variable {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty}
  {act : ActId} {b : Body Ty} {a : AState Ty} {x : String} {t : Ty}

omit [DecidableEq Ty] in
theorem BindingPosition.binding (pos : BindingPosition tc s rt act x t) :
    FrozenBinding tc s rt act x t := by
  obtain ⟨_, _, get, sel, shape, replay⟩ := pos
  apply FrozenBinding.of_selection get sel shape
  intro frozen
  obtain ⟨_, _, _, head⟩ := replay frozen
  exact head.current

omit [DecidableEq Ty] in
theorem FramePositions.bindings (pos : FramePositions tc s rt b act a) :
    FrameBindings tc s rt b act a :=
  fun _ _ needed => BindingPosition.binding (pos _ _ needed)

omit [DecidableEq Ty] in
/-- A sibling edit must spare the particular supporting head, even if
another handle names the same object. -/
theorem PositionAt.binding_after_edit {p q : Place} {k : ObjId} {v : Ty} {z : Sel}
    (head : PositionAt tc s rt q k v t z)
    (kept : Anchors.ValuesKept s u) (edit : RowKept.Edit s u p)
    (clear : p.covers q ≠ true) (decl : rt' q.root = rt q.root)
    {h : Held} (get : u.root? (.binding act x) = some h) (sel : h.sel? = some z)
    (shape : z.wellFormed = true) : BindingPosition tc u rt' act x t :=
  ⟨h, z, get, sel, shape, fun _ => ⟨q, k, v, (head.edited kept edit clear decl).2⟩⟩

end

theorem SupportedPosition.of_addresses {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {fromStore : Store} {source : Root → Option Ty} {t : Ty} {z : Sel}
    (project : ∀ q : Place, q.root = z.storage.root →
      ∀ a, RowEdit.addressTy tc fromStore source q = some a → SupportedRoute tc s rt q a)
    (placed : RowEdit.selectionPlaced tc fromStore source t z = true) :
    SupportedPosition tc s rt t z := by
  cases z with
  | one q =>
    simp only [RowEdit.selectionPlaced, RowEdit.selectionTyped, RowEdit.wordPos, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq] at placed
    rcases placed with addr | ⟨word, parent⟩
    · exact .inl (project q rfl _ addr)
    obtain ⟨n, mem, found⟩ := List.any_eq_true.mp parent
    cases addr : RowEdit.addressTy tc fromStore source ⟨q.root, q.path.take n⟩ with
    | none => simp [addr] at found
    | some u =>
      exact .inr ⟨word, n, u, List.mem_range.mp mem, project ⟨q.root, q.path.take n⟩ rfl _ addr, by simpa [addr] using found⟩
  | elems base es =>
    have typed : RowEdit.selectionTyped tc fromStore source t (.elems base es) = true := by
      simpa only [RowEdit.selectionPlaced, Bool.or_false] using placed
    obtain ⟨a, e, storage, elem, decl, _, slots⟩ := RowEdit.range_types typed
    have positions := (ov_range_ok (Bool.and_eq_true_iff.mp typed).2).1
    refine ⟨a, e, project base rfl _ (RowEdit.storage_facts storage).1, elem, decl,
      fun q mem => project q ?_ _ (slots q mem)⟩
    obtain ⟨_, eq⟩ := positions q mem
    exact (congrArg Place.root eq).trans rfl

theorem SupportedPosition.of_placed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {hs : List Place} {t : Ty} {z : Sel}
    (placed : RowEdit.selectionPlaced tc s (RowEdit.reachTy tc s rt hs) t z = true) :
    SupportedPosition tc s rt t z :=
  .of_addresses (fun _ _ _ addr => .of_lookup addr) placed

/-- What `bindingTyped` asks of an entry binding, read from its selection. -/
def selTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (t : Ty) : Option Sel → Bool
  | some (.one q) => typedAt tc s rt t q
  | some (.elems _ es) =>
    match tc.elem t with
    | some e => es.all (typedAt tc s rt e)
    | none => false
  | none => true

private theorem entry_selTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (act : ActId)
    (t : Ty) (x : String) :
    bindingTyped tc s rt act t (entryName x) = selTyped tc s rt t (rootSel s act (.refParam x)) := by
  unfold bindingTyped
  simp only [rootSel]
  cases s.root? (.binding act (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

private theorem entry_selWord {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {act : ActId}
    {t : Ty} {x : String} : bindingWord tc s rt act t (entryName x) = true ↔
      ∃ q, rootSel s act (.refParam x) = some (.one q) ∧ wordTyped tc s rt t q = true := by
  unfold bindingWord
  simp only [rootSel]
  cases s.root? (.binding act (entryName x)) with
  | none => simp
  | some h => cases h <;> simp

end Store

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The incoming frame's separation, typed positions and well-formed held
references. -/
theorem inputFacts (d : RowInput C P Ty) :
    rowsApartHeld d.m.store d.b d.f.act = true ∧
      entriesTyped d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act = true ∧
      heldWellFormed d.m.store d.f.act = true := by
  have agree := d.agrees
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
  exact ⟨agree.1.2.1.1, agree.1.2.1.2.1, agree.1.2.2⟩

/-- A name the row reaches is a reference parameter [EFF-1]. -/
private theorem row_param (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) :
    ∃ t, (x, t, .ref) ∈ d.b.params := by
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  obtain ⟨e, he, eq⟩ := List.any_eq_true.mp row
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b (List.mem_of_getElem? d.body)) e he
  obtain ⟨⟨name, t, m⟩, hm, both⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at both eq
  obtain ⟨rfl, rfl⟩ := both
  exact ⟨t, eq ▸ hm⟩

/-- An access of the row keeps the declared type of an entry target's root. -/
theorem rootTy_step (d : RowInput C P Ty) (a : RowAccess d.toRowRun) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) :
    d.R.rootTy d.st.frames a.after z.root = d.R.rootTy d.st.frames a.before z.root := by
  cases hr : z.root with
  | state o =>
    obtain ⟨t, param⟩ := row_param d row
    have noBegin := d.no_begin_of_state param saved (.inl (.inl hz)) hr
    exact congrFun (RowShares.access_types d noBegin a) _
  | binding a n => rfl
  | constant c => rfl
  | frozen o => rfl
  | word o => rfl

/-- The declared type of an entry target's root at an event boundary is the
one at the row's start. -/
theorem rootTy_kept (d : RowInput C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) :
    d.R.rootTy d.st.frames s z.root = d.R.rootTy d.st.frames d.m.store z.root :=
  d.toRowRun.boundary_invariant
    (Q := fun u => d.R.rootTy d.st.frames u z.root = d.R.rootTy d.st.frames d.m.store z.root) rfl
    (fun a before => (rootTy_step d a row saved hz).trans before) cut

omit [DecidableEq Ty] in
/-- In a frame whose entries are apart where one writes (`rowsApartHeld`), a
place under one a `writes` entry selects replaces no proper ancestor of an
entry target. -/
theorem entry_protected {b : Body Ty} {s : Store} {act : ActId} (apart : rowsApartHeld s b act = true)
    (wf : heldWellFormed s act = true) {x : String} (row : b.inRow x = true) {v : Held}
    (saved : s.root? (.binding act (entryName x)) = some v) {z : Place} (hz : z ∈ v.targets.getD [])
    {e : RowEntry} (he : e ∈ b.row) (hcat : e.cat = .writes) {r p : Place}
    (hr : r ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param))))
    (cover : r.covers p = true) (nf : p.root.isFrozen = false) : RowKept.Protected p z := by
  by_cases hp : e.path.param = x
  · rw [hp, saved] at hr
    obtain ⟨q, hq, rfl⟩ := heldRowPlaces_target hr
    have qp : q.covers p = true := ov_covers_trans (ov_covers_below q _) cover
    apply RowKept.protect
    intro _
    rw [target_length wf saved hz hq]
    exact (ov_covers_iff.mp qp).2.length_le
  · obtain ⟨e', he', hx'⟩ := List.any_eq_true.mp row
    have hx : e'.path.param = x := beq_iff_eq.mp hx'
    simp only [rowsApartHeld] at apart
    have h1 := List.all_eq_true.mp apart e he
    rw [hcat] at h1
    have h2 := (Bool.or_eq_true_iff.mp h1).resolve_left (by decide)
    have h3 := List.all_eq_true.mp h2 e' he'
    have h4 := (Bool.or_eq_true_iff.mp h3).resolve_left (by rw [hx, beq_iff_eq]; exact fun h => hp h.symm)
    have h6 : rowApartFrom r (s.root? (.binding act (entryName e'.path.param))) e'.path = true :=
      List.all_eq_true.mp h4 r hr
    rw [hx, saved] at h6
    exact rowApartFrom_protected h6 cover nf hz

/-- A write the row check places under a `writes` entry replaces no proper
ancestor of an entry target. -/
theorem covered_protected (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {e : RowEntry} (he : e ∈ d.b.row) (hcat : e.cat = .writes) {r p : Place}
    (hr : r ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
    (cover : r.covers p = true) (nf : p.root.isFrozen = false) : RowKept.Protected p z :=
  entry_protected (inputFacts d).1 (inputFacts d).2.2 row saved hz he hcat hr cover nf

/-- No write of the row replaces a proper ancestor of an entry target. -/
theorem protected_write (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : placeTyped d.R.tc d.m.store (RowKept.startTy d) ty z = true)
    (w : RowAccess d.toRowRun) (wr : w.access.writes = true) (nc : ∀ c, w.access.place.root ≠ .constant c) :
    RowKept.Protected w.access.place z := by
  by_cases same : w.access.place.root = z.root
  · have mem := RowKept.access_mem w
    have wf := (inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at wf
    cases hr : z.root with
    | binding a n =>
      by_cases ha : a = d.f.act
      · subst ha
        exact absurd hr (ov_entry_outside wf.1 x saved z hz n)
      · obtain ⟨e, he, hcat, r, hrr, cover⟩ :=
          d.toRowRun.write_cover mem wr ⟨a, n, same.trans hr, ha⟩
        exact covered_protected d row saved hz he hcat hrr cover (w.unfrozen (Access.not_read wr))
    | state o =>
      obtain ⟨⟨pre, ev, sa, at'⟩, facts⟩ := w.positions
      obtain ⟨_, matched, _, _⟩ := facts pre ev sa at'
      have static := List.mem_of_getElem? (w.static_at at')
      have kind := (matched_kind matched).1
      have found := matched_storage matched (matched_off matched (Access.off_word fun o' eq => by
        rw [same, hr] at eq
        cases eq))
      simp only [Bool.and_eq_true, List.any_eq_true] at found
      obtain ⟨l, loc, _, _, stored⟩ := found
      have nonread : sa.kind ≠ .read := by
        rw [← kind]
        intro read
        simp [Access.writes, read] at wr
      have stored := (Bool.or_eq_true_iff.mp stored).resolve_left (by rw [kind]; simpa using nonread)
      obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
      have under := List.all_eq_true.mp
        (List.all_eq_true.mp (d.toRowRun.accessesUnderRow rowsCovered) sa static) l loc
      rw [show (sa.kind != .read) = true by simpa using nonread] at under
      rcases WriteSource.location_source d.toRowRun under stored
          (fun name eq => by rw [eq]; exact RowOperands.rootSel_formationStore _ _ _ _) with
        ⟨e, he, hcat, r, hrr, cover⟩ | ⟨y, _, own⟩ | ⟨y, o', root, proot, ks, bound⟩
      · exact covered_protected d row saved hz he hcat hrr cover (w.unfrozen (Access.not_read wr))
      · rw [same, hr] at own
        cases own
      · obtain ⟨t, param⟩ := row_param d row
        obtain ⟨post, left, right, events, inside, _⟩ := at'
        have binder := WriteSource.written_state d events (show sa ∈ _ by rw [inside]; simp) nonread loc root
        obtain rfl : o' = o := Root.state.inj (proot.symm.trans (same.trans hr))
        rw [root] at bound
        exact absurd hr ((StatesApart.at_access d w).1 x t y o' ks v z param binder bound saved (.inl hz))
    | constant c => exact absurd (same.trans hr) (nc c)
    | frozen o =>
      have nf := w.unfrozen (Access.not_read wr)
      rw [same, hr] at nf
      cases nf
    | word o => simp [placeTyped, wordTyped, typedAt, hr, RowKept.startTy, SeqRun.rootTy, stackRootTy] at typed
  · exact protect_apart same

/-- What an edit of no proper ancestor of an entry target keeps holds in the
store the row leaves. -/
private theorem target_kept (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : placeTyped d.R.tc d.m.store (RowKept.startTy d) ty z = true)
    (Q : Store → Prop) (keep : ∀ s t p, RowKept.Edit s t p → RowKept.Protected p z → Q s → Q t)
    (start : Q d.m.store) : Q d.store := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result (fun s _ => Q s) start ?_
  intro row' s acc a added next t path step rest ih
  rcases RowKept.edit_of_advance step with eq | ⟨wr, edit, nc⟩
  · rw [← eq]; exact ih
  · exact keep _ _ _ edit (protected_write d row saved hz typed
      (⟨row', s, acc, a, added, next, t, path, step, rest⟩ : RowAccess d.toRowRun) wr nc) ih

/-- An entry target's typed position under the incoming root types holds in
the store the row leaves. -/
theorem typed_kept (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    typedAt d.R.tc d.store (RowKept.startTy d) ty z = true :=
  target_kept d row saved hz (placeTyped_of_typed typed)
    (fun s => typedAt d.R.tc s (RowKept.startTy d) ty z = true) (fun _ _ _ edit safe => edit.typed safe) typed

/-- An entry target typed on entry is typed after the row. -/
theorem transfer (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty z = true := by
  rw [typedAt_root (rootTy_kept d d.finalBoundary row saved hz)]
  exact typed_kept d row saved hz typed

/-- A descriptor word a parameter selects on entry is one after the row. -/
theorem transfer_word (d : RowInput C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (word : wordTyped d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    wordTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty z = true :=
  (wordTyped_congr (rootTy_kept d d.finalBoundary row saved hz) rfl).trans
    (target_kept d row saved hz (placeTyped_of_word word)
      (fun s => wordTyped d.R.tc s (RowKept.startTy d) ty z = true) (fun _ _ _ edit safe => edit.word safe) word)

/-- A reached entry is typed after the row. -/
theorem entry_after (d : RowInput C P Ty) {k : Nat} {x : String} {t : Ty}
    (param : d.b.params[k]? = some (x, t, .ref)) (row : d.b.inRow x = true) :
    argTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act x t (entryName x) = true := by
  obtain ⟨_, entries, _⟩ := inputFacts d
  have before := List.all_eq_true.mp entries k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp param).1)
  simp only [param, row, Bool.not_true, Bool.false_or] at before
  have same := (rowPrefixReferencesFromInput C P Ty d d.toRowRun.source_records).2.1 x
  rcases Bool.or_eq_true_iff.mp before with b0 | word
  case inr =>
    obtain ⟨unwritten, word⟩ := Bool.and_eq_true_iff.mp word
    obtain ⟨q, sel, word⟩ := entry_selWord.mp word
    refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
      ⟨unwritten, entry_selWord.mpr ⟨q, same.trans sel, ?_⟩⟩))
    obtain ⟨v, saved, held⟩ := Option.bind_eq_some_iff.mp
      (show (d.m.store.root? (.binding d.f.act (entryName x))).bind Held.sel? = some (.one q) by
        rw [← sel]
        simp only [rootSel]
        cases d.m.store.root? (.binding d.f.act (entryName x)) with
        | none => rfl
        | some h => cases h <;> rfl)
    have target : q ∈ v.targets.getD [] := by
      cases v <;> simp [Held.sel?] at held
      subst held
      simp [Held.targets]
    exact transfer_word d row saved target word
  refine Bool.or_eq_true_iff.mpr (.inl ?_)
  rw [entry_selTyped] at b0 ⊢
  rw [same]
  cases hm : d.m.store.root? (.binding d.f.act (entryName x)) with
  | none => simp [rootSel, hm, selTyped]
  | some v =>
    cases v with
    | owned o => simp [rootSel, hm, selTyped]
    | ref q =>
      simp only [rootSel, hm, selTyped] at b0 ⊢
      exact transfer d row hm (by simp [Held.targets]) b0
    | range b es =>
      simp only [rootSel, hm, selTyped] at b0 ⊢
      cases he : d.R.tc.elem t with
      | none => simp [he] at b0
      | some e =>
        simp only [he] at b0 ⊢
        exact List.all_eq_true.mpr fun q hq =>
          transfer d row hm (by simpa [Held.targets] using hq) (List.all_eq_true.mp b0 q hq)

/-- The entry part of `entriesTyped` after the row. -/
theorem entry_or (d : RowInput C P Ty) {k : Nat} {x : String} {t : Ty} (param : d.b.params[k]? = some (x, t, .ref)) :
    (!d.b.inRow x || argTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act x t (entryName x)) =
      true := by
  cases row : d.b.inRow x with
  | false => rfl
  | true => rw [Bool.not_true, Bool.false_or]; exact entry_after d param row

end Run
end EntriesTyped

namespace EntryAnchors

variable {Ty : Type} {b : Body Ty} {start : EntryStart} {s : Store}

/-- An inherited selection retains its original formal through aliases.
The caller place supplying the type is also the place supplying liveness. -/
def TypedSelection (tc : TypeCells Ty) (b : Body Ty) (start : EntryStart) (x : String)
    (s : Store) (rt : Root → Option Ty) (t : Ty) (z : Sel) : Prop :=
  z.inFrozen = true → ∃ q k a,
    Source start (if b.inRow x then startWrites b start else []) q k ∧
    Live s q k z.storage ∧ EntriesTyped.PositionAt tc s rt q k a t z

variable {tc : TypeCells Ty} {rt : Root → Option Ty} {x : String} {t : Ty} {z : Sel}

theorem TypedSelection.binding {act : ActId} {name : String} {h : Held}
    (typed : TypedSelection tc b start x s rt t z)
    (get : s.root? (.binding act name) = some h) (sel : h.sel? = some z)
    (shape : z.wellFormed = true) : EntriesTyped.FrozenBinding tc s rt act name t := by
  refine .of_selection get sel shape ?_
  intro frozen
  obtain ⟨_, _, _, _, _, position⟩ := typed frozen
  exact position.current

theorem TypedSelection.moved {u : Store} {rt' : Root → Option Ty}
    (typed : TypedSelection tc b start x s rt t z) (values : Anchors.ValuesKept s u)
    (keep : ∀ q k a, Source start (if b.inRow x then startWrites b start else []) q k →
      Live s q k z.storage → RowEdit.handleHead tc s rt q = some (k, a) →
      u.get? q = s.get? q ∧ RowEdit.handleHead tc u rt' q = some (k, a)) :
    TypedSelection tc b start x u rt' t z := by
  intro frozen
  obtain ⟨q, k, a, source, live, position⟩ := typed frozen
  obtain ⟨same, current⟩ := keep q k a source live position.head
  exact ⟨q, k, a, source, live.moved values same, position.moved values same current⟩

/-- Only a used original formal gives protection against the entry writes.
Preservation of its address type is still required independently. -/
theorem TypedSelection.used {u : Store} {rt' : Root → Option Ty}
    (typed : TypedSelection tc b start x s rt t z) (read : b.inRow x = true)
    (values : Anchors.ValuesKept s u)
    (spared : ∀ q k, Source start (startWrites b start) q k →
      s.get? q = some (.owned (.handle k)) → u.get? q = some (.owned (.handle k)))
    (address : ∀ q k, ProtectedBy b start x s q k z.storage →
      RowEdit.addressTy tc u rt' q = RowEdit.addressTy tc s rt q) :
    TypedSelection tc b start x u rt' t z := by
  apply typed.moved values
  intro q k a source live head
  rw [ite_eq_left read] at source
  have same := (spared q k source live.handle).trans live.handle.symm
  exact ⟨same, (RowEdit.handleHead_kept same (address q k ⟨read, source, live⟩)).trans head⟩

end EntryAnchors

/-- Part 4d (#1573), `RowEntriesTyped`: reached entry references select parts
of their declared types after the row. The proof reads the incoming frame
only, never the row's output separation. -/
theorem rowEntriesTyped : RowEntriesTyped := by
  intro C P Ty _ _ d
  apply List.all_eq_true.mpr
  intro k _
  cases param : d.b.params[k]? with
  | none => rfl
  | some entry =>
    obtain ⟨x, t, mode⟩ := entry
    cases mode with
    | own => rfl
    | ref => exact EntriesTyped.entry_or d.toRowContext.toInput param

end Kernel
