import Whitefoot.OwnProofs.AccessAdmission
import Whitefoot.OwnProofs.ReturnWrites

/-!
# A write under the row at a map's entry (part L4)

A map's entry takes only a value of the form its entries have (`Sparse.pack`),
and a value that fits an entry's type has it (`ReturnWrites.pack_of_fits`). So
a write there succeeds where the entry's type is one (`ReturnWrites.Entry`).
That follows from the fit of a value above the map (`below_entry`), which a
boundary gives of a live binding, of a reached entry target and of the open
statement's state (`entry_write`).

Where the written entry is an entry target itself, the map lies outside
everything the row says is whole. It is then a part of a value of a caller, or
of a state a caller has a statement open on, which fits where the row starts
but at the results the frames above it wait for, none of which covers the
entry (`writtenRoot`). The row keeps the map a map and the entry its type
(`target_entry`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Values
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}

/-- A part of a map that lies in a whole value has an entry's type, and the map
is no table of numbers. -/
theorem below_entry {q W : Place} {T u : Ty} {m : Sparse} (fixed : ∀ c, W.root ≠ .constant c)
    (top : (rt W.root).isSome = true)
    (typed : typedAt tc s rt T q = true) (fit : holdsFitExcept tc s T q [] = true)
    (part : typedAt tc s rt u W = true) (above : q.covers W = true) (ne : q ≠ W)
    (parent : s.get? ⟨W.root, W.path.dropLast⟩ = some (.owned (.keyed m))) :
    m.numbers = false ∧ ReturnWrites.Entry tc u := by
  obtain ⟨same, l, path⟩ := ov_covers_iff.mp above
  obtain ⟨U, declared, walkW⟩ := RowKept.typed_walk part fixed top
  obtain ⟨U', declared', walkq⟩ := RowKept.typed_walk typed (fun c eq => fixed c (same.trans eq)) (by rw [← same]; exact top)
  rw [same, declared'] at declared
  obtain rfl := Option.some.inj declared
  rcases rel_nil_or_snoc l with rfl | ⟨l, i, rfl⟩
  · refine (ne ?_).elim
    obtain ⟨_, _⟩ := q
    obtain ⟨_, _⟩ := W
    simp only [List.append_nil] at path same
    rw [path, same]
  have self : (⟨q.root, []⟩ : Place).below q.path = q := by simp [Place.below]
  rw [← path, same, RowKept.walk_suffix _ _ walkq, self] at walkW
  have here : (⟨W.root, W.path.dropLast⟩ : Place) = q.below l := by
    rw [same, ← path, ← List.append_assoc, (rel_snoc_last _ i).2]
    rfl
  rw [here] at parent
  exact ReturnWrites.entry_of_walk fit (fun _ hh => by cases hh) walkW parent

/-- The same where the whole value is a root. -/
theorem root_entry {W : Place} {T u : Ty} {m : Sparse} (fixed : ∀ c, W.root ≠ .constant c)
    (top : rt W.root = some T) (fit : holdsFitExcept tc s T ⟨W.root, []⟩ [] = true)
    (part : typedAt tc s rt u W = true) (deep : W.path ≠ [])
    (parent : s.get? ⟨W.root, W.path.dropLast⟩ = some (.owned (.keyed m))) :
    m.numbers = false ∧ ReturnWrites.Entry tc u := by
  refine below_entry (q := ⟨W.root, []⟩) fixed (by rw [top]; rfl) ?_ fit part (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩) (fun eq => ?_)
    parent
  · exact EntriesTyped.typed_of_address (by simp [RowEdit.addressTy, top, RowEdit.route]) (EntriesTyped.occupied fit)
  · exact deep (congrArg Place.path eq).symm

end Values

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowPart C P Ty} {pre : List (Ev Ty)}

/-- The strand holds the object of a state an entry binding selects a place
of. -/
theorem target_holding (d : RowPart C P Ty) {x : String} {v : Held} {l : Place} {o : ObjId}
    (saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v) (mem : l ∈ v.targets.getD [])
    (root : l.root = .state o) : o ∈ d.st.holding := by
  obtain ⟨ts, targets⟩ : ∃ ts, v.targets = some ts := by
    cases h : v.targets with
    | none => simp [h] at mem
    | some ts => exact ⟨ts, rfl⟩
  rw [targets, Option.getD_some] at mem
  obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt d.reached _ v ts saved targets
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  exact StateHeld.named_held atomicStackHolds d.reached d.running.2.1 d.running.2.2.1 d.f
    (by rw [stack]; exact List.mem_cons_self) o (.inl ⟨x, k, ts, _, last, .inl (.inl ⟨l, mem, root⟩)⟩)

/-- An entry target that is a part of a map and that a `writes` entry covers
has an entry's type at a boundary. -/
theorem target_entry (S : CutRow.Standing d pre) {l z : Place} (hole : l ∈ rowHoles d.m.store d.b d.f.act [])
    (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (cover : z.covers l = true) {u : Ty}
    (address : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) l = some u) {m : Sparse}
    (deep : l.path ≠ []) (parent : d.store.get? ⟨l.root, l.path.dropLast⟩ = some (.owned (.keyed m))) :
    m.numbers = false ∧ ReturnWrites.Entry d.R.tc u := by
  have fixed : ∀ c, l.root ≠ .constant c :=
    fun c eq => not_constant d write c ((ov_covers_iff.mp cover).1.symm.trans eq)
  have same : S.store.root? l.root = d.store.root? l.root :=
    S.kept.stores.root _ (CutRow.Standing.outside_lasting (RowHeldFit.entry_outside S.row (List.mem_append_left _ hole)))
  obtain ⟨_, whole, _⟩ := S.entry_at hole
  have part := EntriesTyped.typed_of_address address (EntriesTyped.occupied whole)
  obtain ⟨x, t0, v, param, row, saved, target⟩ := EntryOccupancy.entry_parts S.row hole
  have saved : d.m.store.root? (.binding d.f.act (entryName x)) = some v := saved
  obtain ⟨r, path⟩ := l
  rcases rel_nil_or_snoc path with rfl | ⟨q, i, rfl⟩
  · exact (deep rfl).elim
  simp only [(rel_snoc_last q i).2] at parent
  have over : (⟨r, q⟩ : Place).covers ⟨r, q ++ [i]⟩ = true := ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩
  -- the type it had on entry
  obtain ⟨t, start⟩ := RowKept.entry_placed (EntriesTyped.inputFacts S.row).2.1 param row
    (q := ⟨r, q ++ [i]⟩) (by
      show _ ∈ heldTargets d.m.store (.binding d.f.act (entryName x))
      unfold heldTargets
      rw [saved]
      exact target)
  have placed : placeTyped d.R.tc d.m.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true :=
    start.elim placeTyped_of_typed fun word => placeTyped_of_word word.2
  -- the row keeps it, and keeps the map a map
  obtain ⟨types, words, back⟩ :
      (typedAt d.R.tc d.m.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true →
        typedAt d.R.tc S.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true) ∧
      (wordTyped d.R.tc d.m.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true →
        wordTyped d.R.tc S.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true) ∧
      ((∃ x, S.store.get? ⟨r, q⟩ = some (.owned (.keyed x)) ∧ x.numbers = m.numbers) →
        ∃ x, d.m.store.get? ⟨r, q⟩ = some (.owned (.keyed x)) ∧ x.numbers = m.numbers) := by
    refine S.row.toRowRun.boundary_invariant (Q := fun w =>
      (typedAt d.R.tc d.m.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true →
        typedAt d.R.tc w (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true) ∧
      (wordTyped d.R.tc d.m.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true →
        wordTyped d.R.tc w (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true) ∧
      ((∃ x, w.get? ⟨r, q⟩ = some (.owned (.keyed x)) ∧ x.numbers = m.numbers) →
        ∃ x, d.m.store.get? ⟨r, q⟩ = some (.owned (.keyed x)) ∧ x.numbers = m.numbers)) ⟨id, id, id⟩ (fun a before => ?_) S.row.finalBoundary
    rcases RowKept.edit_of_advance a.advance with eq | ⟨wr, edit, nc⟩
    · rw [← eq]
      exact before
    · have safe := EntriesTyped.protected_write S.row row saved target placed a wr nc
      refine ⟨fun h => edit.typed safe (before.1 h), fun h => edit.word safe (before.2.1 h), fun ⟨x, keyed, num⟩ =>
        before.2.2 ?_⟩
      have head := edit.head (q := ⟨r, q⟩) (safe _ over (by simp))
      rw [keyed] at head
      generalize a.before.get? ⟨r, q⟩ = held at head ⊢
      cases head with
      | same => exact ⟨x, rfl, num⟩
      | keyed kept => exact ⟨_, rfl, kept.symm.trans num⟩
  have rooted : d.R.rootTy d.st.frames d.store = RowKept.startTy S.row :=
    S.types.symm.trans
      (RowFormedStep.before_none S.no_holes S.row.finalBoundary S.begins_nothing S.sound.shaped).types
  have typed : typedAt d.R.tc d.m.store (RowKept.startTy S.row) t ⟨r, q ++ [i]⟩ = true ∧ t = u := by
    rcases start with typed | ⟨_, word⟩
    · have now : typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t ⟨r, q ++ [i]⟩ = true := by
        rw [rooted]
        exact (CallFill.typed_root same).symm.trans (types typed)
      exact ⟨typed, Option.some.inj ((CallFill.address_of_typed fixed (RowEdit.address_some rfl address) now).symm.trans address)⟩
    · have now : wordTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) t ⟨r, q ++ [i]⟩ = true := by
        rw [rooted]
        exact (wordTyped_congr rfl (RowTail.get_congr (p := ⟨r, []⟩) same)).symm.trans (words word)
      exact (RowKept.word_apart fixed now part (ov_covers_refl _)).elim
  obtain ⟨typed, rfl⟩ := typed
  -- the value of a caller it is a part of
  obtain ⟨m0, keyed, num⟩ := back ⟨m, (RowTail.get_congr (p := ⟨r, q⟩) same).trans parent, rfl⟩
  have some_ : (RowKept.startTy S.row (⟨r, q ++ [i]⟩ : Place).root).isSome = true := by
    rw [← rooted]
    exact RowEdit.address_some rfl address
  obtain ⟨T, top, walk⟩ := RowKept.typed_walk typed fixed some_
  have parts : d.R.tc.primitive T = false := by
    cases prim : d.R.tc.primitive T with
    | false => rfl
    | true =>
      obtain ⟨T', top', route⟩ := Option.bind_eq_some_iff.mp (CallFill.address_of_typed fixed some_ typed)
      obtain rfl := Option.some.inj (top.symm.trans top')
      have nil := RowEdit.primitive_leaf prim route
      simp at nil
  obtain ⟨T', holes, top', fit, clear⟩ := writtenRoot d.reached d.history.agree d.history d.running d.point d.body
    top parts (fun o eq => target_holding d saved target eq) write cover
  obtain rfl := Option.some.inj (top.symm.trans top')
  refine And.imp_left num.symm.trans
    (ReturnWrites.entry_of_walk (Z := ⟨r, []⟩) fit (fun h hh => Bool.eq_false_iff.mpr fun c => ?_) walk keyed)
  have bad := ov_covers_trans (show h.covers ⟨r, q⟩ = true from c) over
  rw [clear h hh] at bad
  cases bad

/-- The object of a statement's binding, in a state the activation has an
origin for, is that of the statement open at the node. -/
theorem state_open (S : CutRow.Standing d pre) {o : ObjId} {ts : List (Loc Ty)} {ds : List (SelectionDep Ty)}
    (src : StateLanding.Src S.row.toRowRun ts ds o) {y : String} {ks : List Place} (binder : y ∈ d.b.atomicBinders)
    (start : d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks)) :
    (⟨.state o, []⟩ : Place) ∈ (d.b.openState d.j d.m.store d.f.act).toList := by
  rcases src with named | ⟨x, label, held, _⟩
  · exact (OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
      ⟨_, [⟨.state o, []⟩], start, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ (.inl named)).elim
  · have held : o ∈ d.st.holding := held
    have opens := openBinder_of_label label
    have inside := BinderSet.label_binder d.j (Pr.label_lt label) x label
    have holds := (Hold.hold_inv d.reached).sh d.st (List.mem_of_find?_eq_some d.running.2.2.1)
    obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
    rw [stack] at holds
    obtain ⟨o', objects, saved, _⟩ := OpenStates.holding_split [] holds
      ⟨d.fn, d.j, d.b, d.point, d.body, StateLanding.atomic_of_binder inside, label⟩
    rw [objects] at held
    obtain rfl := List.mem_singleton.mp held
    have here : d.b.openState d.j d.m.store d.f.act = some ⟨.state o, []⟩ := by
      unfold Body.openState
      rw [opens]
      show boundState d.m.store d.f.act x = _
      unfold boundState
      rw [saved]
    rw [here]
    exact List.mem_singleton_self _

/-- At a boundary, a part of a map that a location under the row names for a
write has an entry's type. The write is matched in a store `now` after the
boundary, which still binds what the boundary bound to a reference variable. -/
theorem entry_write (S : CutRow.Standing d pre) (B : d.Boundary pre) {now : Store}
    (refs : ∀ x, d.b.isRef x = true → now.root? (.binding d.f.act x) = d.store.root? (.binding d.f.act x)) {l : Loc Ty}
    (binder : ∀ y, l.known.root = .state y → y ∈ d.b.atomicBinders)
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {W : Place}
    (stores : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store now d.f.act l.known.root) d.f.act W = true)
    (live : ∀ y, W.root = .binding d.f.act y → y ∈ (d.after pre).live)
    (src : ∀ o, W.root = .state o → ∃ ts, StateLanding.Src S.row.toRowRun ts [] o) {u : Ty}
    (address : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) W = some u)
    (full : ∃ w, d.store.get? W = some (.owned w)) {m : Sparse} (deep : W.path ≠ [])
    (parent : d.store.get? ⟨W.root, W.path.dropLast⟩ = some (.owned (.keyed m))) :
    m.numbers = false ∧ ReturnWrites.Entry d.R.tc u := by
  have part := EntriesTyped.typed_of_address address full
  rcases WriteSource.location_source S.row.toRowRun
    (st := formationStore d.m.store now d.f.act l.known.root) under stores
    (fun name eq => by rw [eq]; exact RowTail.rootSel_formationStore _ _ _ _) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, known, root, ks, bound⟩
  · have write := WriteSource.entry_place mem writes hz
    have fixed : ∀ c, W.root ≠ .constant c :=
      fun c eq => not_constant d write c ((ov_covers_iff.mp cover).1.symm.trans eq)
    obtain ⟨q, hole, above, _⟩ := RowKept.entry_covered S.row mem writes hz cover
    by_cases eq : q = W
    · subst eq
      exact target_entry S hole write cover address deep parent
    · obtain ⟨T, fit, placed⟩ := S.entry_at hole
      rcases Bool.or_eq_true_iff.mp placed with typed | word
      · exact below_entry fixed (RowEdit.address_some rfl address) typed fit part above eq parent
      · exact (RowKept.word_apart (fun c h => fixed c ((ov_covers_iff.mp above).1.trans h)) word part above).elim
  · obtain ⟨T, top, _⟩ := Option.bind_eq_some_iff.mp address
    have own := CutRow.own_of_type (d := d) (root ▸ top)
    refine root_entry (fun c eq => by rw [root] at eq; cases eq) top ?_ part deep parent
    rw [root]
    exact live_fit B.live (live y root) own
  · rw [known] at bound
    have bound : now.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) := bound
    obtain ⟨_, src⟩ := src o root
    have opened := state_open S src (binder y known)
      (binder_before S (binder y known) ((refs y (binder_ref d (binder y known))).symm.trans bound))
    obtain ⟨T, _, _, top, fit⟩ := S.open_at opened
    refine root_entry (fun c eq => by rw [root] at eq; cases eq) (by rw [root]; exact top) ?_ part deep parent
    rw [root]
    exact fit

end EventCut
end Kernel
