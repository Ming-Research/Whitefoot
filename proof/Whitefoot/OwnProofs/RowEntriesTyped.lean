import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowTailSelections
import Whitefoot.OwnProofs.WrittenRoots
import Whitefoot.OwnProofs.ArgumentWords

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
  state begins no statement (`RowContext.no_begin_of_state`), and such a row writes no
  statement binding of any frame (`RowShares.access_types`), so the types
  are the entry's at each event boundary.

An argument temporary of a self-tail call has the address type
`RowTailSelections` gives in the final store. Its fit with no pending
destination makes its place hold a value, so each parent on the way is
occupied and the address type is the type read from the root's value. A node
with no self-tail call leaves no prepared reference (`noPreparedRefs`).
-/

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

/-- The temporary of argument `k` is found at index `k`. -/
theorem find_arg {n k : Nat} (hk : k < n) :
    (List.range n).find? (fun i => tempName "arg" i == tempName "arg" k) = some k := by
  cases h : (List.range n).find? (fun i => tempName "arg" i == tempName "arg" k) with
  | none =>
    have := List.find?_eq_none.mp h k (List.mem_range.mpr hk)
    simp at this
  | some j =>
    have hj := List.find?_some h
    simp only [beq_iff_eq] at hj
    rw [ReleaseOwners.arg_inj hj]

/-- What `bindingTyped` asks of an entry binding, read from its selection. -/
private def selTyped (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (t : Ty) : Option Sel → Bool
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

/-- A word position which holds a value is a word of its root. -/
theorem word_of_occupied {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {q : Place}
    (word : RowEdit.wordPos tc s rt q = true) (occ : ∃ v, s.get? q = some (.owned v)) :
    wordTyped tc s rt tc.word q = true := by
  obtain ⟨z, ws, t, rfl, path, addr⟩ := wordPos_iff.mp word
  obtain ⟨v, here⟩ := occ
  have above : ∃ w, s.get? z = some (.owned w) := get_owned_of_below (wordPath_ne path) here
  unfold RowEdit.addressTy at addr
  obtain ⟨T, root, route⟩ := Option.bind_eq_some_iff.mp addr
  have eq : (⟨z.root, []⟩ : Place).below z.path = z := by cases z; simp [Place.below]
  have walk := route_walk z.path ⟨z.root, []⟩ T t route (by rw [eq]; exact above)
  exact wordTyped_iff.mpr ⟨z, ws, T, t, rfl, path, rfl, root, by rw [RowKept.walk_root]; exact walk⟩

/-- A prepared temporary of a reference parameter whose selection is one the
parameter may receive is typed, its fit giving the values on the way. -/
theorem temp_typed {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {b : Body Ty} {act : ActId}
    {k : Nat} {x : String} {t : Ty} (closed : ∀ o, rt (.frozen o) = none) (wf : rangesWellFormed s = true)
    (param : b.params[k]? = some (x, t, .ref))
    (fit : temporariesFit tc s b act [] = true) {v : Held} {sel : Sel}
    (stored : s.root? (.binding act (tempName "arg" k)) = some v) (held : v.sel? = some sel)
    (placed : argPlaced tc s rt b x t sel = true) :
    argTyped tc s rt b act x t (tempName "arg" k) = true := by
  have idx : k < b.params.length := (List.getElem?_eq_some_iff.mp param).1
  have mem : Root.binding act (tempName "arg" k) ∈ s.activationRoots act :=
    List.mem_filterMap.mpr ⟨_, ov_root?_mem stored, by simp⟩
  have ok := List.all_eq_true.mp fit _ mem
  simp only [Creation.argument_name, Bool.not_true, Bool.false_or, find_arg idx, stored] at ok
  have sibs := RowComparison.stored_sibs wf (show (s.root? _).bind Held.sel? = some sel by rw [stored]; exact held)
  cases side : sel.inFrozen with
  | true =>
    -- a place in a frozen value is a typed position
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    cases v with
    | owned o => simp [Held.sel?] at held
    | ref q =>
      obtain rfl := Option.some.inj held
      simp only [bindingTyped, stored]
      exact RowEdit.typedAt_frozen closed side
    | range base es =>
      obtain rfl := Option.some.inj held
      simp only [param, selFitsExcept, Held.sel?, Bool.and_eq_true] at ok
      cases he : tc.rangeElem? t with
      | none => simp [he] at ok
      | some e =>
        simp only [bindingTyped, stored, elem_of_rangeElem he]
        exact List.all_eq_true.mpr fun q hq =>
          RowEdit.typedAt_frozen closed ((ov_place_frozen sibs (sel := .elems base es) hq).trans side)
  | false =>
  have placed := (Bool.or_eq_true_iff.mp placed).resolve_left (by rw [side]; exact Bool.false_ne_true)
  cases v with
  | owned o => simp [Held.sel?] at held
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at held
    subst held
    simp only [param, selFitsExcept, Held.sel?, Bool.and_eq_true] at ok
    have part (typed : RowEdit.addressTy tc s rt q = some t) :
        argTyped tc s rt b act x t (tempName "arg" k) = true := by
      refine Bool.or_eq_true_iff.mpr (.inl ?_)
      simp only [bindingTyped, stored]
      exact typed_of_address typed (occupied ok.1)
    rcases Bool.or_eq_true_iff.mp placed with typed | word
    · exact part (by simpa only [RowEdit.selectionTyped, beq_iff_eq] using typed)
    · obtain ⟨unwritten, placed⟩ := Bool.and_eq_true_iff.mp word
      rcases selectionPlaced_one.mp placed with typed | ⟨rfl, position⟩
      · exact part typed
      · refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨unwritten, ?_⟩))
        exact bindingWord_iff.mpr ⟨q, _, stored, word_of_occupied position (occupied ok.1)⟩
  | range base es =>
    simp only [Held.sel?, Option.some.injEq] at held
    subst held
    have typed : RowEdit.selectionTyped tc s rt t (.elems base es) = true := by
      rcases Bool.or_eq_true_iff.mp placed with typed | word
      · exact typed
      · rw [← selectionPlaced_elems]
        exact (Bool.and_eq_true_iff.mp word).2
    obtain ⟨_, e, _, _, he, _, addr⟩ := RowEdit.range_types typed
    simp only [param, selFitsExcept, Held.sel?, he, Bool.and_eq_true] at ok
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    simp only [bindingTyped, stored, elem_of_rangeElem he]
    exact List.all_eq_true.mpr fun q hq =>
      typed_of_address (addr q hq) (occupied (List.all_eq_true.mp ok.1 q hq))

/-- With no prepared reference, an argument temporary selects nothing. -/
theorem temp_unprepared {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {act : ActId} {t : Ty}
    {k : Nat} (empty : noPreparedRefs s act = true) :
    bindingTyped tc s rt act t (tempName "arg" k) = true := by
  unfold bindingTyped
  cases hr : s.root? (.binding act (tempName "arg" k)) with
  | none => rfl
  | some h =>
    have ok := List.all_eq_true.mp empty _ (ov_root?_mem hr)
    cases h with
    | owned o => rfl
    | ref q => simp [Held.targets, Creation.argument_name] at ok
    | range b es => simp [Held.targets, Creation.argument_name] at ok

end Store

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The incoming frame's separation, typed positions and well-formed held
references. -/
theorem inputFacts (d : RowContext C P Ty) :
    rowsApartHeld d.m.store d.b d.f.act = true ∧
      entriesTyped d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act = true ∧
      heldWellFormed d.m.store d.f.act = true := by
  have agree := d.agrees
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
  exact ⟨agree.1.2.1.1, agree.1.2.1.2.1, agree.1.2.2⟩

/-- A name the row reaches is a reference parameter [EFF-1]. -/
private theorem row_param (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) :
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
theorem rootTy_step (d : RowContext C P Ty) (a : RowAccess d.toRowRun) {x : String} (row : d.b.inRow x = true) {v : Held}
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
theorem rootTy_kept (d : RowContext C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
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
    have h5 := List.all_eq_true.mp h4 (entryName e.path.param, entryName e'.path.param) (by simp)
    have h6 : rowApartFrom r (s.root? (.binding act (entryName e'.path.param))) e'.path = true :=
      List.all_eq_true.mp h5 r hr
    rw [hx, saved] at h6
    exact rowApartFrom_protected h6 cover nf hz

/-- A write the row check places under a `writes` entry replaces no proper
ancestor of an entry target. -/
theorem covered_protected (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {e : RowEntry} (he : e ∈ d.b.row) (hcat : e.cat = .writes) {r p : Place}
    (hr : r ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
    (cover : r.covers p = true) (nf : p.root.isFrozen = false) : RowKept.Protected p z :=
  entry_protected (inputFacts d).1 (inputFacts d).2.2 row saved hz he hcat hr cover nf

/-- No write of the row replaces a proper ancestor of an entry target. -/
theorem protected_write (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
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
      simp only [accessMatches, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at matched
      obtain ⟨⟨⟨kind, _⟩, _⟩, l, loc, _, _, stored⟩ := matched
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
          (fun name eq => by rw [eq]; exact RowTail.rootSel_formationStore _ _ _ _) with
        ⟨e, he, hcat, r, hrr, cover⟩ | ⟨y, _, own⟩ | ⟨y, o', root, proot, ks, bound⟩
      · exact covered_protected d row saved hz he hcat hrr cover (w.unfrozen (Access.not_read wr))
      · rw [same, hr] at own
        cases own
      · obtain ⟨t, param⟩ := row_param d row
        obtain ⟨post, left, right, events, inside, _⟩ := at'
        have binder := WriteSource.written_state d events (show sa ∈ _ by rw [inside]; simp) nonread loc root
        obtain rfl : o' = o := Root.state.inj (proot.symm.trans (same.trans hr))
        rw [root] at bound
        exact absurd hr (StatesApart.at_access d w x t y o' ks v z param binder bound saved (.inl hz))
    | constant c => exact absurd (same.trans hr) (nc c)
    | frozen o =>
      have nf := w.unfrozen (Access.not_read wr)
      rw [same, hr] at nf
      cases nf
    | word o => simp [placeTyped, wordTyped, typedAt, hr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
  · exact protect_apart same

/-- What an edit of no proper ancestor of an entry target keeps holds in the
store the row leaves. -/
private theorem target_kept (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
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
theorem typed_kept (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    typedAt d.R.tc d.store (RowKept.startTy d) ty z = true :=
  target_kept d row saved hz (placeTyped_of_typed typed)
    (fun s => typedAt d.R.tc s (RowKept.startTy d) ty z = true) (fun _ _ _ edit safe => edit.typed safe) typed

/-- An entry target typed on entry is typed after the row. -/
theorem transfer (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (typed : typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty z = true := by
  rw [typedAt_root (rootTy_kept d d.finalBoundary row saved hz)]
  exact typed_kept d row saved hz typed

/-- A descriptor word a parameter selects on entry is one after the row. -/
theorem transfer_word (d : RowContext C P Ty) {x : String} (row : d.b.inRow x = true) {v : Held}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) {z : Place}
    (hz : z ∈ v.targets.getD []) {ty : Ty} (word : wordTyped d.R.tc d.m.store (RowKept.startTy d) ty z = true) :
    wordTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty z = true :=
  (wordTyped_congr (rootTy_kept d d.finalBoundary row saved hz) rfl).trans
    (target_kept d row saved hz (placeTyped_of_word word)
      (fun s => wordTyped d.R.tc s (RowKept.startTy d) ty z = true) (fun _ _ _ edit safe => edit.word safe) word)

/-- A reached entry is typed after the row. -/
theorem entry_after (d : RowContext C P Ty) {k : Nat} {x : String} {t : Ty}
    (param : d.b.params[k]? = some (x, t, .ref)) (row : d.b.inRow x = true) :
    argTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act x t (entryName x) = true := by
  obtain ⟨_, entries, _⟩ := inputFacts d
  have before := List.all_eq_true.mp entries k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp param).1)
  simp only [param, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at before
  have same := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1 x
  rcases Bool.or_eq_true_iff.mp before.1 with b0 | word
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
theorem entry_or (d : RowContext C P Ty) {k : Nat} {x : String} {t : Ty} (param : d.b.params[k]? = some (x, t, .ref)) :
    (!d.b.inRow x || argTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act x t (entryName x)) =
      true := by
  cases row : d.b.inRow x with
  | false => rfl
  | true => rw [Bool.not_true, Bool.false_or]; exact entry_after d param row

/-- An argument temporary is typed after the row. -/
theorem temp_after (d : RowDone C P Ty) (tails : RowTailSelections) {k : Nat} {x : String} {t : Ty}
    (param : d.b.params[k]? = some (x, t, .ref)) :
    argTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act x t (tempName "arg" k) = true := by
  cases tail : d.node.evs.any Ev.isTailCall with
  | true =>
    obtain ⟨e, he, isTail⟩ := List.any_eq_true.mp tail
    obtain ⟨fn, args, writes, dest, rfl⟩ : ∃ fn args writes dest, e = .call fn args writes dest true := by
      cases e with
      | call fn args writes dest tl =>
        cases tl with
        | true => exact ⟨fn, args, writes, dest, rfl⟩
        | false => simp [Ev.isTailCall] at isTail
      | _ => simp [Ev.isTailCall] at isTail
    obtain ⟨pre, post, split⟩ := List.append_of_mem he
    obtain ⟨s, prior, cut⟩ := (rowPrefixPositions C P Ty d).1 pre ⟨_, split.symm⟩
    obtain ⟨fit, _⟩ := d.tailTypingInput tails split cut
    obtain ⟨v, sel, stored, held, placed⟩ := d.tailArgumentPlaced split cut param
    have ranges := (rowPrefixReferences C P Ty d.toRowContext (rowPrefixBindings C P Ty d.toRowContext).1).2.2
    exact temp_typed (fun _ => rfl) (Bool.and_eq_true_iff.mp
      (show (passedRefsOutside d.store d.f.act && rangesWellFormed d.store) = true from ranges)).2
      param fit stored held placed
  | false =>
    have empty := (stepLeaves_parts d.stepChecks.2).noPreparedRefs
    rw [tail, Bool.false_or] at empty
    exact Bool.or_eq_true_iff.mpr (.inl (temp_unprepared empty))

end Run
end EntriesTyped

/-- Part 4d (#1573): reached entry references and reference argument
temporaries select parts of their declared types after the row, given the
self-call's argument selections (#1572's `RowTailSelections`). The proof
reads the incoming frame only, never the row's output separation. -/
theorem rowEntriesTyped_of_tails (tails : RowTailSelections) : RowEntriesTyped := by
  intro C P Ty _ _ d
  apply List.all_eq_true.mpr
  intro k _
  cases param : d.b.params[k]? with
  | none => rfl
  | some entry =>
    obtain ⟨x, t, mode⟩ := entry
    cases mode with
    | own => rfl
    | ref =>
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · exact EntriesTyped.entry_or d.toRowContext param
      · exact EntriesTyped.temp_after d tails param

/-- Part 4d (#1573): `RowEntriesTyped`. -/
theorem rowEntriesTyped : RowEntriesTyped := rowEntriesTyped_of_tails rowTailSelections

end Kernel
