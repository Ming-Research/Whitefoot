import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.WriteSource
import Whitefoot.OwnProofs.RowFormed
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.SlotOfFit

/-!
# Part L4, block D, part 4c (#1636): a filled entry slot stays filled

At each event boundary of a row a reached entry target outside the activation
that was a filled slot when the row started is still one
(`entryOccupancyKept`). The window at `p`, whose slot `t` is an entry target,
keeps its storage type and its descriptor through every access of the row
(`occupancy_kept`):

* no write replaces `p` or a place above it, which would replace a proper
  ancestor of an entry target (`EntriesTyped.protected_write`);
* a write of a word of `p` can only be the length write of an end take whose
  window is `p` (`word_write`). The row covers the slot that take consumes,
  and a row entry's path stops before a window part (`RowStep`), so the entry
  is over the window (`WriteSource.take_origin`) and its selection covers `p`. A
  `writes` entry's selection covers no proper ancestor of an entry target
  (`EntriesTyped.covered_protected`), so no such take runs (`no_take`);
* the declared type of `t`'s root is the one the row started with
  (`EntriesTyped.rootTy_step`).

If a row entry's path could end in a window part, an entry for `t` beside one
for the window's `len` could cover the take of another slot of the same
window, and the second clause would need the two slots compared.

Each reached entry target strictly under another is a filled slot when the row
starts: the target above it fits its type with no exempt place, so the window
between the two has the shape of [WIN-1] and counts the slots that hold a
value (`filled_of_fit`). With the first result it is one at every boundary
(`entryInnerFilled`).
-/

namespace Kernel
namespace EntryOccupancy

section Places
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}

theorem place_below {t p : Place} {l : Path} (hr : t.root = p.root) (hp : t.path = p.path ++ l) :
    t = p.below l := by
  cases t
  cases p
  simp only [Place.below, Place.mk.injEq]
  exact ⟨hr, hp⟩

/-- A place covering a grandchild of `p` covers `p`, or is the child or the
grandchild on the way. -/
theorem cover_two {t p : Place} {a b : Nat} (h : t.covers (p.below [a, b]) = true) :
    t.covers p = true ∨ t = p.below [a] ∨ t = p.below [a, b] := by
  obtain ⟨hr, r, hl⟩ := ov_covers_iff.mp h
  have hr' : t.root = p.root := hr.symm
  change t.path ++ r = p.path ++ [a, b] at hl
  rcases List.append_eq_append_iff.mp hl with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, a', h1.symm⟩)
  · rcases c' with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, [], by simp [h1]⟩)
    · obtain ⟨hx, _⟩ := List.cons.inj h2
      exact .inr (.inl (place_below hr' (by rw [h1, ← hx])))
    · obtain ⟨hx, h3⟩ := List.cons.inj h2
      obtain ⟨hy, _⟩ := List.cons.inj h3
      exact .inr (.inr (place_below hr' (by rw [h1, ← hx, ← hy])))
    · simp at h2

omit [DecidableEq Ty] in
theorem slotFilled_none {s : Store} {rt : Root → Option Ty} {p : Place} {j : Nat}
    (base : RowEdit.storageAt tc s rt p = none) :
    slotFilled tc s rt (p.below [Layout.slots, j]) = true := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base]

omit [DecidableEq Ty] in
/-- Two stores with the same storage at `p` and, where there is one, the
same descriptor count the same slots of `p` as filled. -/
theorem slotFilled_same {s u : Store} {rt rt' : Root → Option Ty} {p : Place} {j : Nat}
    (hs : RowEdit.storageAt tc u rt' p = RowEdit.storageAt tc s rt p)
    (hd : ∀ T, RowEdit.storageAt tc s rt p = some T → descriptor u p = descriptor s p) :
    slotFilled tc u rt' (p.below [Layout.slots, j]) = slotFilled tc s rt (p.below [Layout.slots, j]) := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, hs]
  cases h : RowEdit.storageAt tc s rt p with
  | none => rfl
  | some T => rw [hd T h]

omit [DecidableEq Ty] in
/-- A place that is no slot of a storage counts as filled in every store. -/
theorem slot_cases (e : Place) :
    (∀ (s : Store) (rt : Root → Option Ty), slotFilled tc s rt e = true) ∨
      ∃ (p : Place) (j : Nat), e = p.below [Layout.slots, j] := by
  cases path : e.path.reverse with
  | nil => exact .inl fun s rt => by simp [slotFilled, path]
  | cons j rest =>
    cases rest with
    | nil => exact .inl fun s rt => by simp [slotFilled, path]
    | cons k tail =>
      by_cases eq : k = Layout.slots
      · subst eq
        refine .inr ⟨⟨e.root, tail.reverse⟩, j, place_below rfl ?_⟩
        have rev := congrArg List.reverse path
        rw [List.reverse_reverse] at rev
        rw [rev]
        simp
      · exact .inl fun s rt => by simp [slotFilled, path, eq]

/-- A path the holes list under `z` that starts `l` comes from a hole that
covers the place at `l` under `z`. -/
theorem exempt_covers {L : List Place} {z : Place} {p l : Path} (mem : p ∈ exemptUnder z L) (pre : p <+: l) :
    ∃ h ∈ L, h.covers (z.below l) = true := by
  unfold exemptUnder at mem
  obtain ⟨h, hh, eq⟩ := List.mem_filterMap.mp mem
  refine ⟨h, hh, ?_⟩
  by_cases below : z.covers h = true
  · rw [ite_eq_left below] at eq
    obtain ⟨root, t, ht⟩ := ov_covers_iff.mp below
    rw [← ht, List.drop_left, Option.some.injEq] at eq
    subst eq
    obtain ⟨r, hr⟩ := pre
    exact ov_covers_iff.mpr ⟨root.symm, r, by rw [← ht, ← hr]; simp [Place.below]⟩
  · rw [ite_eq_right below] at eq
    by_cases above : h.covers z = true
    · exact ov_covers_trans above (ov_covers_below z l)
    · rw [ite_eq_right above] at eq
      cases eq

omit [DecidableEq Ty] in
/-- Under a place whose value fits its type but at the holes `L`, a slot that
holds a value and that no hole covers is counted as filled [WIN-1]
(`slotOfFit`). -/
theorem filled_of_fit {s : Store} {rt : Root → Option Ty} {z x : Place} {U : Ty} {L : List Place}
    (address : RowEdit.addressTy tc s rt z = some U) (fit : holdsFitExcept tc s U z L = true)
    (free : ∀ h ∈ L, h.covers x = false) (cover : z.covers x = true) (ne : z ≠ x)
    (occ : ∃ w, s.get? x = some (.owned w)) : slotFilled tc s rt x = true := by
  rcases slot_cases (tc := tc) x with always | ⟨p, j, rfl⟩
  · exact always s rt
  cases hT : RowEdit.storageAt tc s rt p with
  | none => exact slotFilled_none hT
  | some T =>
    obtain ⟨atP, _, el, hel⟩ := RowEdit.storage_facts hT
    have root : p.root = z.root := (ov_covers_iff.mp cover).1
    have cut : ∀ {a b : Place} {l : Path} {A B : Ty}, b = a.below l → RowEdit.addressTy tc s rt a = some A →
        RowEdit.addressTy tc s rt b = some B → RowEdit.route tc s a A l = some B := by
      intro a b l A B eq ha hb
      subst eq
      unfold RowEdit.addressTy at ha hb
      cases hR : rt a.root with
      | none => simp [hR] at ha
      | some R =>
        have short : RowEdit.route tc s ⟨a.root, []⟩ R a.path = some A := by simpa [hR] using ha
        have long : RowEdit.route tc s ⟨a.root, []⟩ R (a.path ++ l) = some B := by
          simpa [Place.below, hR] using hb
        have step := RowEdit.route_cut short long
        have self : (⟨a.root, []⟩ : Place).below a.path = a := by cases a; simp [Place.below]
        rwa [self] at step
    rcases cover_two cover with zp | z1 | z2
    · obtain ⟨_, l, hl⟩ := ov_covers_iff.mp zp
      obtain rfl : p = z.below l := place_below root hl.symm
      have deep : (z.below l).below [Layout.slots, j] = z.below (l ++ [Layout.slots, j]) := by
        simp [Place.below]
      rw [deep] at occ free ⊢
      have top : (exemptUnder z L).contains [] = false := by
        refine Bool.eq_false_iff.mpr fun bad => ?_
        obtain ⟨h, hh, c⟩ := exempt_covers (l := l ++ [Layout.slots, j]) (List.contains_iff_mem.mp bad) List.nil_prefix
        rw [free h hh] at c
        cases c
      unfold holdsFitExcept at fit
      simp only [top, Bool.false_or] at fit
      split at fit
      · rename_i v hv
        obtain ⟨w, hw⟩ := occ
        refine slotOfFit l hv fit (fun p mem pre => ?_) address (cut rfl address atP) hT ?_
        · obtain ⟨h, hh, c⟩ := exempt_covers mem pre
          rw [free h hh] at c
          cases c
        · rw [ov_get_path hv] at hw
          cases at' : v.at? (l ++ [Layout.slots, j]) with
          | none => simp [at'] at hw
          | some _ => rfl
      · cases fit
    · have bad := cut z1 atP address
      simp [RowEdit.route, hel] at bad
    · exact absurd z2 ne

theorem word_head {s t : Store} {p : Place} {i : Nat}
    (h : RowKept.SameHead (s.get? (p.below [i])) (t.get? (p.below [i]))) :
    wordAt s p i = wordAt t p i := by
  unfold wordAt
  generalize s.get? (p.below [i]) = x at h ⊢
  generalize t.get? (p.below [i]) = y at h ⊢
  cases h <;> rfl

omit [DecidableEq Ty] in
theorem storageAt_root {s : Store} {rt rt' : Root → Option Ty} {q : Place} (h : rt' q.root = rt q.root) :
    RowEdit.storageAt tc s rt' q = RowEdit.storageAt tc s rt q := by
  unfold RowEdit.storageAt RowEdit.addressTy
  rw [h]

end Places

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- A place an entry target of an activation's reached parameters names. -/
theorem hole_parts {entry : Store} {b : Body Ty} {act : ActId} {e : Place} (he : e ∈ rowHoles entry b act []) :
    ∃ x u v, (x, u, BindMode.ref) ∈ b.params ∧ b.inRow x = true ∧
      entry.root? (.binding act (entryName x)) = some v ∧ e ∈ v.targets.getD [] := by
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at he
  obtain ⟨⟨x, t, mode⟩, hp, target⟩ := he
  change e ∈ (if mode == .ref && b.inRow x then heldTargets entry (.binding act (entryName x)) else []) at target
  split at target
  · rename_i reached
    obtain ⟨hm, row⟩ := Bool.and_eq_true_iff.mp reached
    have hmode : mode = .ref := by simpa using hm
    subst hmode
    cases saved : entry.root? (.binding act (entryName x)) with
    | none => simp [heldTargets, saved] at target
    | some v => exact ⟨x, t, v, hp, row, saved, by simpa [heldTargets, saved] using target⟩
  · simp at target

/-- The same of a row. -/
theorem entry_parts (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ x u v, (x, u, BindMode.ref) ∈ d.b.params ∧ d.b.inRow x = true ∧
      d.m.store.root? (.binding d.f.act (entryName x)) = some v ∧ e ∈ v.targets.getD [] :=
  hole_parts he

/-- An entry target is a part of a type or a descriptor word. -/
theorem entry_typed (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ ty, placeTyped d.R.tc d.m.store (RowKept.startTy d) ty e = true := by
  obtain ⟨x, u, v, hp, row, saved, hz⟩ := entry_parts d he
  have target : e ∈ heldTargets d.m.store (.binding d.f.act (entryName x)) := by simpa [heldTargets, saved] using hz
  obtain ⟨ty, typed | ⟨_, word⟩⟩ := RowKept.entry_placed (EntriesTyped.inputFacts d).2.1 hp row target
  · exact ⟨ty, placeTyped_of_typed typed⟩
  · exact ⟨ty, placeTyped_of_word word⟩

/-- A target of a reference binding that is typed and fits with no exempt
place is typed and fits at one type. -/
theorem target_fit {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {act : ActId} {u : Ty} {n : String}
    {held : Held} (saved : s.root? (.binding act n) = some held)
    (typed : bindingTyped tc s rt act u n = true ∨ bindingWord tc s rt act u n = true)
    (fits : selFitsExcept tc s [] u held.sel? = true) {t : Place} (ht : t ∈ held.targets.getD []) :
    ∃ U, placeTyped tc s rt U t = true ∧ holdsFitExcept tc s U t [] = true := by
  rcases typed with typed | word
  case inr =>
    obtain ⟨q, _, here, word⟩ := bindingWord_iff.mp word
    rw [saved] at here
    cases here
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at ht
    subst ht
    exact ⟨u, placeTyped_of_word word, by simpa [Held.sel?, selFitsExcept] using fits⟩
  simp only [bindingTyped, saved] at typed
  cases held with
  | owned => simp [Held.targets] at ht
  | ref q =>
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at ht
    subst ht
    exact ⟨u, placeTyped_of_typed typed, by simpa [Held.sel?, selFitsExcept] using fits⟩
  | range b es =>
    simp only [Held.targets, Option.getD_some] at ht
    cases hre : tc.rangeElem? u with
    | none => simp [Held.sel?, selFitsExcept, hre] at fits
    | some el =>
      have elem := EntriesTyped.elem_of_rangeElem hre
      simp only [Held.sel?, selFitsExcept, hre, elem, List.all_eq_true] at typed fits
      exact ⟨el, placeTyped_of_typed (typed t ht), fits t ht⟩

/-- An entry target is typed when the row starts and fits there with no exempt
place. -/
theorem entry_fit (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ U, placeTyped d.R.tc d.m.store (RowKept.startTy d) U e = true ∧
      holdsFitExcept d.R.tc d.m.store U e [] = true := by
  obtain ⟨x, u, v, hp, row, saved, hz⟩ := entry_parts d he
  have agree := d.agrees
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agree
  have fit : selFitsExcept d.R.tc d.m.store [] u (rootSel d.m.store d.f.act (.refParam x)) = true := by
    have h := List.all_eq_true.mp agree.1.1.1.1.2 _ hp
    simpa [row] using h
  have sel : rootSel d.m.store d.f.act (.refParam x) = v.sel? := by
    simp only [rootSel, saved]
    cases v <;> rfl
  rw [sel] at fit
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have ok := List.all_eq_true.mp (EntriesTyped.inputFacts d).2.1 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ok
  exact target_fit saved ((Bool.or_eq_true_iff.mp ok.1).imp id fun word => (Bool.and_eq_true_iff.mp word).2) fit hz

/-- An entry target holds a value when the row starts. -/
theorem entry_present (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ w, d.m.store.get? e = some (.owned w) := by
  obtain ⟨_, _, fit⟩ := entry_fit d he
  exact EntriesTyped.occupied fit

omit [DecidableEq Ty] in
/-- A value of the shape of a descriptor word has no value below it. -/
theorem word_leaf {tc : TypeCells Ty} (law : LawfulCells tc) {s : Store} {q z : Place}
    (fit : holdsFitExcept tc s tc.word z [] = true) (cover : z.covers q = true) (ne : z ≠ q)
    (occ : ∃ w, s.get? q = some (.owned w)) : False := by
  have prim := law.word_primitive
  obtain ⟨v, value, fits⟩ := holdsFit_get fit (by simp [exemptUnder])
  obtain ⟨root, l, path⟩ := ov_covers_iff.mp cover
  obtain rfl := place_below root path.symm
  obtain ⟨w, below⟩ := occ
  rw [ov_get_path value] at below
  cases l with
  | nil => exact ne (by cases z; simp [Place.below])
  | cons i l =>
    cases v with
    | agg | keyed => simp [fitsF, exemptUnder, prim] at fits
    | _ => simp [Owned.at?] at below

/-- A position that is typed, fits and covers another that holds a value is a
part of a type. -/
theorem typed_above {tc : TypeCells Ty} (law : LawfulCells tc) {s : Store} {rt : Root → Option Ty} {q z : Place}
    {U : Ty} (typed : placeTyped tc s rt U z = true) (fit : holdsFitExcept tc s U z [] = true)
    (cover : z.covers q = true) (ne : z ≠ q) (occ : ∃ w, s.get? q = some (.owned w)) :
    typedAt tc s rt U z = true := by
  rcases Bool.or_eq_true_iff.mp typed with typed | word
  · exact typed
  · rw [wordTyped_ty word] at fit
    exact (word_leaf law fit cover ne occ).elim

/-- An entry target that covers another place that holds a value is a part of
a type and fits it when the row starts. -/
theorem entry_above (d : RowContext C P Ty) {q z : Place} (hz : z ∈ rowHoles d.m.store d.b d.f.act [])
    (cover : z.covers q = true) (ne : z ≠ q) (occ : ∃ w, d.m.store.get? q = some (.owned w)) :
    ∃ U, typedAt d.R.tc d.m.store (RowKept.startTy d) U z = true ∧
      holdsFitExcept d.R.tc d.m.store U z [] = true := by
  obtain ⟨U, typed, fit⟩ := entry_fit d hz
  exact ⟨U, typed_above (RowEditAccess.lawful d) typed fit cover ne occ, fit⟩

/-- A target of a parameter a body's row reaches is an entry target of it. -/
theorem hole_of {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    (formed : programFormed tc pr prog = true) {b : Body Ty} (mem : b ∈ prog) {entry : Store} {act : ActId} {name : String}
    (inRow : b.inRow name = true) {q : Place} (hq : q ∈ heldTargets entry (.binding act (entryName name))) :
    q ∈ rowHoles entry b act [] := by
  have rows : rowsOnRefParams prog = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  obtain ⟨e, he, named⟩ := List.any_eq_true.mp inRow
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows b mem) e he
  obtain ⟨⟨x, u, m⟩, hm, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq named
  obtain ⟨rfl, rfl⟩ := eq
  subst named
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_, hm, by simpa [inRow] using hq⟩

/-- The same of a row. -/
theorem target_hole (d : RowContext C P Ty) {name : String} (inRow : d.b.inRow name = true) {q : Place}
    (hq : q ∈ heldTargets d.m.store (.binding d.f.act (entryName name))) :
    q ∈ rowHoles d.m.store d.b d.f.act [] :=
  hole_of d.reached.1.2.1 (List.mem_of_getElem? d.body) inRow hq

theorem rootSel_targets {st : Store} {act : ActId} {y : String} {x : Sel}
    (h : rootSel st act (.refParam y) = some x) :
    ∀ q ∈ x.places, q ∈ heldTargets st (.binding act (entryName y)) := by
  intro q hq
  simp only [rootSel] at h
  unfold heldTargets
  cases hr : st.root? (.binding act (entryName y)) with
  | none => simp [hr] at h
  | some v =>
    rw [hr] at h
    cases v with
    | owned _ => simp at h
    | ref q' =>
      simp only [Option.some.injEq] at h
      subst h
      simpa [Held.targets, Sel.places] using hq
    | range b es =>
      simp only [Option.some.injEq] at h
      subst h
      simpa [Held.targets, Sel.places] using hq

/-! ## A window that has an entry target as a slot -/

/-- No end take of the row has a window with an entry target below it. The row
covers the consumed slot, so a `writes` entry covers the window, and what a
`writes` entry selects covers no proper ancestor of an entry target. -/
theorem no_take (d : RowContext C P Ty) {p : Place} {l : Path} (below : l ≠ [])
    (he : p.below l ∈ rowHoles d.m.store d.b d.f.act [])
    {pre post : List (Ev Ty)} {op : RPlace Ty} {dest : String} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop op dest :: post) (boundary : d.boundary pre s prior)
    (k : d.toRowRun.TakeAccesses pre op dest s prior) (window : k.window = p) : False := by
  obtain ⟨x, _, v, _, row, saved, hz⟩ := entry_parts d he
  subst window
  cases WriteSource.take_origin d events boundary k with
  | entry e mem writes q hq cover =>
    refine EntriesTyped.covered_protected d row saved hz mem writes hq cover (RowPop.window_unfrozen k) k.window (ov_covers_below _ l) ?_
      (ov_covers_refl _)
    have pos := List.length_pos_iff.mpr below
    simp only [Place.below, List.length_append]
    omega
  | own y root =>
    have wf := (EntriesTyped.inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at wf
    exact ov_entry_outside wf.1 x saved _ hz y root
  | statement y binder o root bound =>
    have apart := (d.entry_state he root).1
    have no := List.all_eq_true.mp apart y binder
    obtain ⟨ks, bound⟩ := bound
    simp [bound] at no

/-- A word of a storage that is not its slots is written by nothing but the
length write of an end take whose window is the storage: every other access
that is no read is at a typed address or a whole binding. The access is one
of that take's event. -/
theorem word_write (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) p = some T)
    (word : i ≠ Layout.slots) (place : x.access.place = p.below [i]) :
    ∃ pre op dest post s prior, d.node.evs = pre ++ .pop op dest :: post ∧ d.boundary pre s prior ∧
      (∃ k : d.toRowRun.TakeAccesses pre op dest s prior, k.window = p) ∧
      ∃ sa, x.atEvent pre (.pop op dest) sa ∧ sa.kind ≠ .read ∧ sa.place ≠ none := by
  have untyped : ∀ {t : Ty},
      RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t → False := by
    intro t typed
    have apart := RowEditAccess.word_apart storage word typed
    rw [place, ov_covers_refl] at apart
    cases apart
  rcases RowEditAccess.access_place x nr with
    ⟨_, _, ⟨t, typed⟩ | ⟨y, whole, _⟩⟩ | ⟨pre, op, dest, post, sa, events, atEvent, nonread, written⟩
  · exact (untyped typed).elim
  · have path := congrArg Place.path (place.symm.trans whole)
    simp [Place.below, Place.binding] at path
  · obtain ⟨s, prior, boundary⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
    obtain ⟨k⟩ := d.toRowRun.take_accesses pre op dest post events s prior boundary
    refine ⟨pre, op, dest, post, s, prior, events, boundary, ⟨k, ?_⟩, sa, atEvent, nonread, written⟩
    rcases k.accesses x sa atEvent nonread written with take | shorten
    · obtain ⟨before, access⟩ := RowPop.matching_access (take.trans k.takeIndex.symm)
      obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (op.extend [.part k.windowTy .last]) rfl
      obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
        (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
      replace typed := (k.take.edit_address (by rw [k.takeKind]; decide) _).symm.trans typed
      rw [← before, ← access] at typed
      exact (untyped typed).elim
    · obtain ⟨_, access⟩ := RowPop.matching_access (shorten.trans k.shortenIndex.symm)
      have eq : k.window.below [Layout.len] = p.below [i] :=
        ((congrArg Access.place access).trans k.shortenPlace).symm.trans place
      have root := congrArg Place.root eq
      have path := congrArg Place.path eq
      change k.window.root = p.root at root
      change k.window.path ++ [Layout.len] = p.path ++ [i] at path
      have path' := (List.append_inj' path rfl).1
      have same := place_below (l := []) root (by rw [path', List.append_nil])
      exact same.trans (by cases p; simp [Place.below])

/-- The storage at `p` in store `s` is the one the row started with: the
declared type of its root, its type, and where there is one the words of its
descriptor. -/
private structure WindowKept (d : RowContext C P Ty) (p : Place) (s : Store) : Prop where
  root : d.R.rootTy d.st.frames s p.root = RowKept.startTy d p.root
  storage : RowEdit.storageAt d.R.tc s (RowKept.startTy d) p =
    RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p
  words : ∀ T, RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p = some T →
    ∀ i, i ≠ Layout.slots → wordAt s p i = wordAt d.m.store p i

private theorem window_step (d : RowContext C P Ty) {p : Place} {j : Nat}
    (he : p.below [Layout.slots, j] ∈ rowHoles d.m.store d.b d.f.act [])
    (x : RowAccess d.toRowRun) (before : WindowKept d p x.before) : WindowKept d p x.after := by
  obtain ⟨rootEq, storage, words⟩ := before
  obtain ⟨name, _, v, _, row, saved, hz⟩ := entry_parts d he
  have root' : d.R.rootTy d.st.frames x.after p.root = RowKept.startTy d p.root :=
    (EntriesTyped.rootTy_step d x row saved hz).trans rootEq
  rcases RowKept.edit_of_advance x.advance with same | ⟨wr, edit, nc⟩
  · rw [← same]
    exact ⟨rootEq, storage, words⟩
  obtain ⟨ty, typed⟩ := entry_typed d he
  have notP : x.access.place.covers p ≠ true :=
    EntriesTyped.protected_write d row saved hz typed x wr nc p (ov_covers_below p _)
      (by simp [Place.below])
  refine ⟨root', ?_, ?_⟩
  · rcases edit with same | ⟨w, put⟩
    · rw [← same]
      exact storage
    · rw [RowEdit.storageAt_put put (fun c => absurd c notP)]
      exact storage
  · intro T hT i word
    have notWord : x.access.place.covers (p.below [i]) ≠ true := by
      intro cover
      rcases cover_one cover with above | place
      · exact notP above
      have nr : x.access.kind ≠ .read := by
        intro read
        simp [Access.writes, read] at wr
      obtain ⟨pre, op, dest, post, s, prior, events, boundary, ⟨k, window⟩, _⟩ :=
        word_write d x nr (by rw [storageAt_root rootEq, storage]; exact hT) word place
      exact no_take d (by simp) he events boundary k window
    exact (word_head (edit.head notWord)).symm.trans (words T hT i word)

/-- At each event boundary a reached entry target is counted as a filled slot
exactly where it was when the row started. -/
theorem occupancy_kept (d : RowContext C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {t : Place} (ht : t ∈ rowHoles d.m.store d.b d.f.act []) :
    slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = slotFilled d.R.tc d.m.store (RowKept.startTy d) t := by
  rcases slot_cases (tc := d.R.tc) t with filled | ⟨p, j, rfl⟩
  · rw [filled, filled]
  · obtain ⟨rootEq, storage, words⟩ := d.toRowRun.boundary_invariant (Q := WindowKept d p)
      ⟨rfl, rfl, fun _ _ _ _ => rfl⟩ (window_step d ht) cut
    apply slotFilled_same
    · rw [storageAt_root rootEq]
      exact storage
    · intro T hT
      simp only [descriptor, words T hT _ RowEditClass.len_ne_slots, words T hT _ RowEditClass.head_ne_slots,
        words T hT _ RowEditClass.cap_ne_slots]

/-! ## Entry targets under a value that fits -/

/-- A slot of a constant that holds a value is a filled slot when the row
starts: a constant fits its type. -/
theorem filled_constant (d : RowContext C P Ty) {q : Place} {c : String} (root : q.root = .constant c)
    (occ : ∃ w, d.m.store.get? q = some (.owned w)) :
    slotFilled d.R.tc d.m.store (RowKept.startTy d) q = true := by
  rcases slot_cases (tc := d.R.tc) q with filled | ⟨p, j, rfl⟩
  · exact filled _ _
  have proot : p.root = .constant c := root
  cases hu : RowKept.startTy d (.constant c) with
  | none =>
    apply slotFilled_none
    simp [RowEdit.storageAt, RowEdit.addressTy, proot, hu]
  | some u =>
    refine filled_of_fit (z := ⟨.constant c, []⟩) (U := u) (L := []) ?_
      (constantsHeld_fit (constantsHeld_reached d.reached.2.2.2.1 d.reached.2.2.1) hu) (by simp)
      (ov_covers_iff.mpr ⟨root, List.nil_prefix⟩) ?_ occ
    · simp [RowEdit.addressTy, hu, RowEdit.route]
    · intro eq
      have path := congrArg Place.path eq
      simp [Place.below] at path

/-- A slot of a frozen value has no declared type to be a slot of. -/
theorem filled_frozen (d : RowContext C P Ty) {s : Store} {q : Place} (frozen : q.root.isFrozen = true) :
    slotFilled d.R.tc s (d.R.rootTy d.st.frames s) q = true := by
  rcases slot_cases (tc := d.R.tc) q with filled | ⟨p, j, rfl⟩
  · exact filled _ _
  apply slotFilled_none
  cases hp : p.root with
  | frozen o => simp [RowEdit.storageAt, RowEdit.addressTy, hp, Realized.rootTy, stackRootTy]
  | _ =>
    have frozen : p.root.isFrozen = true := frozen
    rw [hp] at frozen
    cases frozen

/-- A reached entry target strictly under another is a filled slot when the
row starts: the target above it fits its type with no exempt place. -/
theorem inner_filled (d : RowContext C P Ty) {q z : Place} (hq : q ∈ rowHoles d.m.store d.b d.f.act [])
    (hz : z ∈ rowHoles d.m.store d.b d.f.act []) (cover : z.covers q = true) (ne : z ≠ q) :
    slotFilled d.R.tc d.m.store (RowKept.startTy d) q = true := by
  by_cases const : ∃ c, z.root = .constant c
  · obtain ⟨c, hc⟩ := const
    exact filled_constant d ((ov_covers_iff.mp cover).1.trans hc) (entry_present d hq)
  cases frozen : z.root.isFrozen with
  | true => exact filled_frozen d (by rw [(ov_covers_iff.mp cover).1]; exact frozen)
  | false =>
    obtain ⟨U, typed, fit⟩ := entry_above d hz cover ne (entry_present d hq)
    have nc : ∀ c, z.root ≠ .constant c := fun c h => const ⟨c, h⟩
    exact filled_of_fit (CallFill.address_of_typed nc (RowEdit.typedAt_some nc frozen typed) typed) fit (by simp)
      cover ne (entry_present d hq)

end Run
end EntryOccupancy

open EntryOccupancy in
/-- Part 4c (#1636): at each event boundary a reached entry target outside the
activation, or the state of the statement open on entry, that was a filled
slot when the row started is still one. -/
theorem entryOccupancyKept : EntryOccupancyKept := by
  intro C P Ty _ _ d pre s prior cut t ht _ filled
  rcases List.mem_append.mp ht with hole | opened
  · rw [occupancy_kept d cut hole]
    exact filled
  · have found : d.b.openState d.j d.m.store d.f.act = some t := by simpa using opened
    obtain ⟨x, _, bound⟩ := Option.bind_eq_some_iff.mp found
    unfold boundState at bound
    split at bound
    · obtain rfl := Option.some.inj bound
      rfl
    · cases bound

open EntryOccupancy in
/-- Part 4c (#1636): at each event boundary each place of a reached
parameter's entry target that lies strictly under another reached entry target
or the open statement's state is a filled slot. -/
theorem entryInnerFilled {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) :
    RowOccupied.EntryInnerFilled d s := by
  intro name x inRow sel q hq qualifies
  rw [(d.comparisonAt cut).2 name] at sel
  have hole := target_hole d inRow (rootSel_targets sel q hq)
  obtain ⟨n, _, v, _, _, saved, hz⟩ := entry_parts d hole
  rcases qualifies with inside | ⟨t, ht, cover, ne⟩
  · have wf := (EntriesTyped.inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at wf
    unfold outsideAct at inside
    split at inside
    · rename_i a y root
      have same : a = d.f.act := by simpa using inside
      subst same
      exact absurd root (ov_entry_outside wf.1 n saved q hz y)
    · cases inside
  · rw [occupancy_kept d cut hole]
    rcases List.mem_append.mp ht with above | opened
    · exact inner_filled d hole above cover ne
    · exfalso
      have found : d.b.openState d.j d.m.store d.f.act = some t := by simpa using opened
      obtain ⟨y, binder, bound⟩ := Option.bind_eq_some_iff.mp found
      unfold boundState at bound
      split at bound
      · rename_i o held
        obtain rfl := Option.some.inj bound
        have apart := (d.entry_state hole (ov_covers_iff.mp cover).1).1
        have label : (d.b.opensOnEntry[d.j]?).bind id = some (some y) := by
          unfold Body.openBinder at binder
          cases h : d.b.opensOnEntry[d.j]? with
          | none => simp [h] at binder
          | some o =>
            cases o with
            | none => simp [h] at binder
            | some b => cases b <;> simp_all
        have mem := BinderSet.label_binder d.j (List.getElem?_eq_some_iff.mp d.atWhole).1 y label
        have no := List.all_eq_true.mp apart y mem
        simp [held] at no
      · cases bound

end Kernel
