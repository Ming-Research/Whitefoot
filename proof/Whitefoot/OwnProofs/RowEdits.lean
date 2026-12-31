module

public import Whitefoot.OwnProofs.ExitTrace
public import Whitefoot.OwnProofs.StoreEdits
public import Whitefoot.OwnProofs.WriteSource

/-!
# The edits a row makes

The store a row leaves is reached from the one it started with by a chain of
edits (`StoreEdits.Chain`), one for each write of the row (`row_chain`). The
places the chain keeps and those it stays apart from are named by the caller,
who shows what the row check cannot see: that they lie in no binding of the
activation and in the state of no statement it opened, and what the places
the row's `writes` entries select leave of them (`Respects`).

A kept place with a type of its own asks nothing about a write at a primitive
type, because nothing lies below such a place. A caller may therefore answer
for the structural entries only: the other writes and the windows of end
takes lie under those (`WriteSource.write_structural`,
`WriteSource.take_structural`).
-/

@[expose] public section


namespace Kernel
namespace RowEdits

open RowKept StoreEdits
open Creation (appendEvents append_nil append_cons append_more last_push)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {k : Limits} {s : Store} {p z : Place}

/-- A place under one that a `writes` entry among `row` selects from the
target its parameter was passed. -/
def EntryIn (d : RowDone C P Ty) (row : List RowEntry) (p : Place) : Prop :=
  ∃ e ∈ row, e.cat = .writes ∧
    ∃ q ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))), q.covers p = true

/-- A place under an entry of the row. -/
abbrev Entry (d : RowDone C P Ty) (p : Place) : Prop := EntryIn d d.b.row p

/-- A place under a structural entry of the row. -/
abbrev Structural (d : RowDone C P Ty) (p : Place) : Prop := EntryIn d (d.b.structuralRow d.R.tc).row p

/-- A root that is no binding of the running activation, no cell's word and no
state of a statement whose binding it holds. -/
structure Outside (d : RowDone C P Ty) (r : Root) : Prop where
  own : ∀ y, r ≠ .binding d.f.act y
  word : ∀ o, r ≠ .word o
  statement : ∀ y ∈ d.b.atomicBinders, ∀ o ks,
    d.m.store.root? (.binding d.f.act y) = some (.ref ⟨.state o, []⟩ ks) → r ≠ .state o

/-- A place in such a root with an origin lies under an entry. -/
theorem Outside.entry {row : List RowEntry} (h : Outside d p.root) (origin : WriteSource.OriginIn d.toRowRun row p) :
    EntryIn d row p := by
  cases origin with
  | entry e mem writes q selected cover => exact ⟨e, mem, writes, q, selected, cover⟩
  | own y root => exact (h.own y root).elim
  | statement y binder o root bound =>
    obtain ⟨ks, bound⟩ := bound
    exact (h.statement y binder o ks bound root).elim

/-- The entry targets have in store `s` the types they had when the row
started. -/
def TargetsTyped (d : RowDone C P Ty) (s : Store) : Prop :=
  ∀ a ∈ rowHoles d.m.store d.b d.f.act [], ∀ ty,
    typedAt d.R.tc d.m.store (startTy d.toRowContext.toInput) ty a = true → typedAt d.R.tc s (startTy d.toRowContext.toInput) ty a = true

/-- A place with an address type when the row starts, or a component of a
storage, or the slots of a key set [PRE-1] or of a frozen object's handle
[SHARE-1], or a descriptor word. A key set or a handle is named through a place
below it, so that a write of the whole of it does not keep it. -/
def Shaped (d : RowDone C P Ty) (z : Place) : Prop :=
  (∃ t, RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext.toInput) z = some t) ∨
    (∃ b i t, z = b.below [i] ∧ RowEdit.storageAt d.R.tc d.m.store (startTy d.toRowContext.toInput) b = some t) ∨
    (∃ y t, z = y.below [Layout.slots] ∧ RowEdit.addressTy d.R.tc d.m.store (startTy d.toRowContext.toInput) y = some t ∧
      d.R.tc.selects t = true) ∨
    RowEdit.wordPos d.R.tc d.m.store (startTy d.toRowContext.toInput) z = true

/-- What the limits of a chain need for the edits of the row to respect them. -/
structure Respects (d : RowDone C P Ty) (k : Limits) : Prop where
  under : ∀ a ∈ rowHoles d.m.store d.b d.f.act [], a ∈ k.under
  outside : ∀ z, k.kept z ∨ k.apart z → Outside d z.root
  kept : ∀ z, k.kept z →
    (∀ p, Entry d p → (∀ c, p.root ≠ .constant c) → Protected p z) ∨
    Shaped d z ∧ ∀ p, Structural d p → (∀ c, p.root ≠ .constant c) → Protected p z
  apart : ∀ z, k.apart z → ∀ p, Entry d p → (∀ c, p.root ≠ .constant c) → p.overlaps z = false

/-- An access of the row keeps the types of the entry targets. -/
theorem targets_step (x : RowAccess d.toRowRun) (typed : TargetsTyped d x.before) : TargetsTyped d x.after := by
  intro a mem ty start
  obtain ⟨n, _, v, _, row, saved, hz⟩ := EntryOccupancy.entry_parts d.toRowContext.toInput mem
  rcases edit_of_advance x.advance with same | ⟨wr, edit, nc⟩
  · rw [← same]
    exact typed a mem ty start
  · exact edit.typed (EntriesTyped.protected_write d.toRowContext.toInput row saved hz (placeTyped_of_typed start) x wr nc) (typed a mem ty start)

/-- A place with an origin among the structural entries covers no proper
ancestor of a kept place. -/
theorem structural_protected (respects : Respects d k) (kept : k.kept z)
    (origin : WriteSource.OriginIn d.toRowRun (d.b.structuralRow d.R.tc).row p) (nc : ∀ c, p.root ≠ .constant c) :
    Protected p z := by
  by_cases root : p.root = z.root
  · have outside : Outside d p.root := by
      rw [root]
      exact respects.outside z (.inl kept)
    have entry := outside.entry origin
    rcases respects.kept z kept with all | ⟨_, some⟩
    · obtain ⟨e, mem, rest⟩ := entry
      exact all p ⟨e, (List.mem_filter.mp mem).1, rest⟩ nc
    · exact some p entry nc
  · exact EntriesTyped.protect_apart root

/-- A write at a typed address replaces no proper ancestor of a kept place. -/
theorem address_protected (respects : Respects d k)
    (chain : Chain k d.R.tc (startTy d.toRowContext.toInput) d.m.store s) (kept : k.kept z) (origin : WriteSource.Origin d.toRowRun p)
    (nc : ∀ c, p.root ≠ .constant c) {t : Ty} (address : RowEdit.addressTy d.R.tc s (startTy d.toRowContext.toInput) p = some t)
    (parts : d.R.tc.primitive t = false → WriteSource.OriginIn d.toRowRun (d.b.structuralRow d.R.tc).row p) :
    Protected p z := by
  cases prim : d.R.tc.primitive t with
  | false => exact structural_protected respects kept (parts prim) nc
  | true =>
    by_cases root : p.root = z.root
    · have outside : Outside d p.root := by
        rw [root]
        exact respects.outside z (.inl kept)
      rcases respects.kept z kept with all | ⟨shape, _⟩
      · exact all p (outside.entry origin) nc
      refine protect fun cover => Nat.le_of_not_lt fun lt => ?_
      rcases shape with ⟨tz, start⟩ | ⟨b, _, tb, rfl, start⟩ | ⟨y, ty, rfl, start, key⟩ | word
      · have no := RowEditAccess.primitive_no_proper prim address ((chain.address kept).trans start)
        rw [RowEditClass.proper_of_prefix root lt (ov_covers_iff.mp cover).2] at no
        cases no
      · have no := RowEditAccess.primitive_no_cover prim address ((chain.storage (l := []) kept).trans start)
        rcases cover_one cover with above | same
        · rw [no] at above
          cases above
        · rw [same] at lt
          exact Nat.lt_irrefl _ lt
      · have no := RowEditClass.primitive_no_selects (RowEditAccess.lawful d.toRowContext.toInput) prim address
          ((chain.part (l := []) kept).trans start) key
        rcases cover_one cover with above | same
        · rw [no] at above
          cases above
        · rw [same] at lt
          exact Nat.lt_irrefl _ lt
      · obtain ⟨b, ws, tb, rfl, path, start⟩ := wordPos_iff.mp word
        obtain ⟨i, rest, eq, _⟩ := wordPath_head path
        have base : RowEdit.addressTy d.R.tc s (startTy d.toRowContext.toInput) b = some tb :=
          (chain.part (i := i) (l := rest) (by rw [← eq]; exact kept)).trans start
        have no := RowEditAccess.primitive_no_placed prim address
          (.inr (wordPos_iff.mpr ⟨b, ws, tb, rfl, path, base⟩))
        rw [RowEditClass.proper_of_prefix root lt (ov_covers_iff.mp cover).2] at no
        cases no
    · exact EntriesTyped.protect_apart root

/-- A place below one that replaces no proper ancestor replaces none. -/
private theorem protected_below {q : Place} (h : Protected q z) (cover : q.covers p = true) : Protected p z :=
  fun r above lt hit => h r above lt (ov_covers_trans cover hit)

/-- The invariant of the row's run: outside a begin the root types are those
at the start, the entry targets keep their types, and the edits so far form a
chain. -/
structure Reach (d : RowDone C P Ty) (k : Limits) (u : Store) : Prop where
  types : d.node.beginsAtomic = false → d.R.rootTy d.st.frames u = startTy d.toRowContext.toInput
  typed : TargetsTyped d u
  chain : Chain k d.R.tc (startTy d.toRowContext.toInput) d.m.store u

/-- An access of the row that is no read is one step of the chain. -/
private theorem step_at (respects : Respects d k) (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    (reach : Reach d k x.before) : Step k d.R.tc (startTy d.toRowContext.toInput) x.before x.access.place x.after := by
  obtain ⟨types, typed, chain⟩ := reach
  obtain ⟨wr, edit, nc⟩ := nonread_edit x.advance nr
  have wf : rangesWellFormed x.before = true :=
    (Bool.and_eq_true_iff.mp
      (show (passedRefsOutside x.before d.f.act && rangesWellFormed x.before) = true from
        ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 x).2)).2
  have under : ∀ z, k.kept z → x.access.place.root = z.root →
      ∃ a ∈ k.under, a.covers x.access.place = true ∧ ∃ ty, typedAt d.R.tc x.before (startTy d.toRowContext.toInput) ty a = true := by
    intro z kept root
    have outside : Outside d x.access.place.root := by
      rw [root]
      exact respects.outside z (.inl kept)
    obtain ⟨e, he, writes, r, hr, cover⟩ := outside.entry (WriteSource.write_origin d.toRowContext.toInput x wr (Access.off_word outside.word))
    obtain ⟨a, mem, rfl, ty, start⟩ := entry_hole d.toRowContext.toInput he writes hr []
    exact ⟨a, respects.under a mem, ov_covers_trans (ov_covers_below _ _) cover, ty, typed a mem ty start⟩
  have clear : ∀ z, k.apart z → x.access.place.overlaps z = false := by
    intro z apart
    by_cases root : x.access.place.root = z.root
    · have outside : Outside d x.access.place.root := by
        rw [root]
        exact respects.outside z (.inr apart)
      exact respects.apart z apart _ (outside.entry (WriteSource.write_origin d.toRowContext.toInput x wr (Access.off_word outside.word))) nc
    · exact ov_overlaps_of_root root
  have whole : ∀ y, x.access.place = Place.binding d.f.act y →
      Step k d.R.tc (startTy d.toRowContext.toInput) x.before x.access.place x.after := fun y place =>
    ⟨edit, wf, nc, fun z kept => EntriesTyped.protect_apart fun root =>
      (respects.outside z (.inl kept)).own y (by rw [← root, place]; rfl), clear, under, .inl (by rw [place]; rfl), fun _ => rfl, x.unfrozen nr⟩
  by_cases word : x.access.atWord = true
  · obtain ⟨o, place⟩ := Access.word_of word
    exact ⟨edit, wf, nc, fun z kept => EntriesTyped.protect_apart fun root =>
      (respects.outside z (.inl kept)).word o (by rw [← root, place]), clear, under, .inl (by rw [place]), fun _ => rfl, x.unfrozen nr⟩
  have off : x.access.atWord = false := Bool.eq_false_iff.mpr word
  cases begins : d.node.beginsAtomic with
  | true =>
    obtain ⟨e, mem, isBegin⟩ := List.any_eq_true.mp begins
    cases e with
    | atomicBegin n h guard =>
      obtain ⟨y, _, place, _⟩ := RowBegins.begin_record (d := d.toRowContext.toInput) (d.toRowRun.atomic_only mem) x nr
      exact whole y place
    | _ => simp at isBegin
  | false =>
    have same := types begins
    have address : ∀ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place =
        some t → Step k d.R.tc (startTy d.toRowContext.toInput) x.before x.access.place x.after := by
      intro t address
      have parts := WriteSource.write_structural d.toRowContext.toInput x nr address
      rw [same] at address
      exact ⟨edit, wf, nc, fun z kept => address_protected respects chain kept
          (WriteSource.write_origin d.toRowContext.toInput x wr off) nc address parts,
        clear, under, .inr (.inl ⟨t, address⟩), fun _ => rfl, x.unfrozen nr⟩
    rcases RowEditAccess.access_place_run x nr off with
      ⟨_, _, ⟨t, at'⟩ | ⟨y, place, _⟩⟩ | ⟨pre, op, dest, post, sa, events, atEvent, nonread, written⟩
    · exact address t at'
    · exact whole y place
    · obtain ⟨s, prior, boundary⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
      obtain ⟨take⟩ := d.toRowRun.take_accesses pre op dest post events s prior boundary
      rcases take.accesses x sa atEvent nonread written with slot | length
      · obtain ⟨before, access⟩ := RowPop.matching_access_run (slot.trans take.takeIndex.symm)
        obtain ⟨_, _, _, _, operand⟩ := take.takeOperand (op.extend [.part take.windowTy .last]) rfl
        obtain ⟨t, _, at'⟩ := RowEditClass.typed_address operand
          (by rw [take.takeKind]; decide) (by intro write; rw [take.takeKind] at write; cases write)
        replace at' := (take.take.edit_address (by rw [take.takeKind]; decide) _).symm.trans at'
        rw [← before, ← access] at at'
        exact address t at'
      · obtain ⟨before, access⟩ := RowPop.matching_access_run (length.trans take.shortenIndex.symm)
        have place : x.access.place = take.window.below [Layout.len] := by
          rw [access]
          exact take.shortenPlace
        obtain ⟨t, storage⟩ := RowPop.shorten_storage (d := d.toRowContext.toInput) take
        rw [← before, same] at storage
        have fixed : ∀ c, take.window.root ≠ .constant c := fun c eq => nc c (by rw [place]; exact eq)
        have away : ∀ z, k.kept z → Protected take.window z := fun z kept =>
          structural_protected respects kept (WriteSource.take_structural d.toRowContext.toInput events boundary take) fixed
        exact ⟨edit, wf, nc,
          fun z kept => protected_below (away z kept) (by rw [place]; exact ov_covers_below _ _), clear, under,
          .inr (.inr ⟨take.window, t, place, storage, away⟩), fun _ => rfl, x.unfrozen nr⟩

theorem Reach.start : Reach d k d.m.store := ⟨fun _ => rfl, fun _ _ _ typed => typed, .refl⟩

theorem Reach.advance (respects : Respects d k) (x : RowAccess d.toRowRun) (reach : Reach d k x.before) :
    Reach d k x.after := by
  refine ⟨fun noBegin => (RowShares.access_types d.toRowContext.toInput noBegin x).trans (reach.types noBegin),
    targets_step x reach.typed, ?_⟩
  by_cases read : x.access.kind = .read
  · rw [x.advance.read_store read]
    exact reach.chain
  · exact .step reach.chain (step_at respects x read reach)

/-- The store at an event boundary of a row is reached from the one the row
started with by edits within any limits the row respects. -/
theorem row_chain (respects : Respects d k) {pre : List (Ev Ty)} {prior : List RowEvent}
    (cut : d.boundary pre s prior) : Chain k d.R.tc (startTy d.toRowContext.toInput) d.m.store s :=
  (d.toRowRun.boundary_invariant (Q := Reach d k) .start (Reach.advance respects) cut).chain

/-- The store a row leaves is reached so. -/
theorem final_chain (respects : Respects d k) : Chain k d.R.tc (startTy d.toRowContext.toInput) d.m.store d.store :=
  row_chain respects d.finalBoundary

/-! ## References stay valid

A reference is ended by a write at a proper ancestor of what it selects and by
a consumption of what it selects or an ancestor of it [REF-2], and by either
at a key set it depends on or an ancestor of one [PRE-1]. The chain has
no such write. A row consumes parts of the activation's own bindings and slots
of a window it takes from, and a kept place below the window would lie under
a write of the window (`WriteSource.consume_origin`). -/

/-- Events that bind nothing into a root leave its last binding. -/
private theorem last_unbound {r : Root} {id origin : StrandId} {es : List RowEvent} (h : ¬ BindsRoot r es) :
    ∀ {t : History}, lastBind (appendEvents t id origin (es.map RowEvent.toEvKind)) r = lastBind t r := by
  induction es with
  | nil => intro t; simp
  | cons e es ih =>
    intro t
    have rest : ¬ BindsRoot r es := fun ⟨ts, base, mem⟩ => h ⟨ts, base, List.mem_cons_of_mem _ mem⟩
    rw [List.map_cons, append_cons, ih rest, last_push]
    cases e with
    | access a v => rfl
    | refBind q ts base =>
      have ne : q ≠ r := fun eq => h ⟨ts, base, by rw [eq]; exact List.mem_cons_self⟩
      simp [RowEvent.toEvKind, ne]

/-- An access that takes a value away takes it from a binding of the activation
or from a slot of a window, so it covers no kept place. -/
private theorem takes_none (respects : Respects d k) (x : RowAccess d.toRowRun)
    (step : Step k d.R.tc (startTy d.toRowContext.toInput) x.before x.access.place x.after) (kind : x.access.kind = .consume)
    (mark : x.access.updateTarget = false) {q : Place} (kept : k.kept q) : x.access.place.covers q = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  have root := (ov_covers_iff.mp hit).1
  rcases WriteSource.consume_origin d.toRowContext.toInput x kind mark with
    ⟨y, own⟩ | ⟨pre, op, dest, post, s, prior, events, boundary, take, i, place⟩
  · exact (respects.outside q (.inl kept)).own y (root.trans own)
  · have fixed : ∀ c, take.window.root ≠ .constant c := fun c eq => step.fixed c (by rw [place]; exact eq)
    have window : Protected take.window q :=
      structural_protected respects kept (WriteSource.take_structural d.toRowContext.toInput events boundary take) fixed
    rw [place] at hit
    have lt : take.window.path.length < q.path.length :=
      Nat.lt_of_lt_of_le below_lt (ov_covers_iff.mp hit).2.length_le
    exact window _ (ov_covers_trans (ov_covers_below _ _) hit) lt (ov_covers_refl _)

/-- Retain the prefix and the edit together, so that both addresses
in a comparison can be interpreted at the access itself. -/
theorem access_step (respects : Respects d k) (x : RowAccess d.toRowRun) (read : x.access.kind ≠ .read) :
    Chain k d.R.tc (startTy d.toRowContext.toInput) d.m.store x.before ∧
      Step k d.R.tc (startTy d.toRowContext.toInput) x.before x.access.place x.after := by
  have inside : (RowEvent.accesses x.prior).length ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨more, whole⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
    rw [whole]
    simp only [RowEvent.accesses, List.filterMap_append, List.length_append]
    omega
  have reach := d.toRowRun.prefix_invariant (Q := Reach d k) .start (Reach.advance respects) _ inside x.path rfl
  exact ⟨reach.chain, step_at respects x read reach⟩

/-- An access of the row that is no read replaces no proper ancestor of a kept
place, and one that takes a value away covers none. -/
theorem access_keeps (respects : Respects d k) (x : RowAccess d.toRowRun) (read : x.access.kind ≠ .read) {q : Place}
    (kept : k.kept q) : Protected x.access.place q ∧
      (x.access.kind = .consume → x.access.updateTarget = false → x.access.place.covers q = false) := by
  have step := (access_step respects x read).2
  exact ⟨step.protect q kept, fun kind mark => takes_none respects x step kind mark kept⟩

/-- An access of the row takes no kept target of a reference nor its kept
base: the tests of its path (`keepsPathTests`). -/
private theorem keeps_path (respects : Respects d k) (x : RowAccess d.toRowRun) (read : x.access.kind ≠ .read)
    (reach : Reach d k x.before) {w : RowSelection Ty} (targets : ∀ q ∈ w.targets, k.kept q)
    (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots])) (strand origin : StrandId) :
    keepsPathTests strand origin x.access w = true := by
  have step := step_at respects x read reach
  have noBase : w.held.base.any (fun b => x.access.place.covers b.toPlace) = false := by
    cases hb : w.held.base with
    | none => rfl
    | some q =>
      exact not_covers (step.protect _ (base q (by simp [hb]))) (ov_covers_below q _) below_lt
  have proper : w.targets.any (machineRel.properPrefix x.access.place) = false := by
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨q, mem, hit⟩ := List.any_eq_true.mp bad
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hit
    exact step.protect q (targets q mem) _ (ov_covers_iff.mpr ⟨hit.1.1.symm, hit.2⟩) hit.1.2 (ov_covers_refl _)
  by_cases marked : x.access.kind = .consume ∧ x.access.updateTarget = false
  · obtain ⟨kind, mark⟩ := marked
    have clear : w.targets.any x.access.place.covers = false :=
      List.any_eq_false.mpr fun q mem hit => by
        rw [takes_none respects x step kind mark (targets q mem)] at hit
        cases hit
    simp only [keepsPathTests, invEvOf, kind, mark, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨clear, noBase⟩
  · have write : keepsPathTests strand origin x.access w =
        (!(w.targets.any (machineRel.properPrefix x.access.place)) && !(w.held.base.any (fun b => x.access.place.covers b.toPlace))) := by
      cases kind : x.access.kind with
      | read => exact (read kind).elim
      | write =>
        unfold keepsPathTests invEvOf
        first | (simp only [kind]; done) | (simp only [kind]; rfl)
      | consume =>
        cases mark : x.access.updateTarget with
        | false => exact (marked ⟨kind, mark⟩).elim
        | true =>
          unfold keepsPathTests invEvOf
          first | (simp only [kind, mark, ↓reduceIte]; done) | (simp only [kind, mark, ↓reduceIte]; rfl)
    simp only [write, proper, noBase, Bool.not_false, Bool.and_self]

/-- An access of the row does not end a reference to kept places that depends
on kept key sets. -/
private theorem keeps (respects : Respects d k) (x : RowAccess d.toRowRun) (reach : Reach d k x.before)
    {w : RowSelection Ty} (targets : ∀ q ∈ w.targets, k.kept q)
    (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (sets : ∀ y ∈ w.held.selectors, k.kept (y.below [Layout.slots])) (strand origin : StrandId) :
    keepsTests strand origin x.access w = true := by
  by_cases read : x.access.kind = .read
  · simp [keepsTests, invEvOf, read]
  have step := step_at respects x read reach
  have noSet : w.held.selectors.any x.access.place.covers = false := by
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨y, mem, hit⟩ := List.any_eq_true.mp bad
    rw [not_covers (step.protect _ (sets y mem)) (ov_covers_below y _) below_lt] at hit
    cases hit
  have path := keeps_path respects x read reach targets base strand origin
  cases hk : x.access.kind with
  | read => exact (read hk).elim
  | write | consume =>
    cases hu : x.access.updateTarget <;> cases hb : w.held.base <;>
      simpa [keepsTests, keepsPathTests, invEvOf, hk, hu, RefSupport.endedBy,
        RefSupport.places, Held.support, hb, List.any_append,
        show rangePathEnds (.write x.access.place) = x.access.place.covers from rfl,
        show rangePathEnds (.consume x.access.place) = x.access.place.covers from rfl, noSet] using path

private theorem bind_root {reach : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    {r : Root} {ts : List Place} {base : RefSupport} (adv : RowAdvance reach row s a added next t)
    (mem : RowEvent.refBind r ts base ∈ added) : a.kind ≠ .read ∧ a.place.root = r := by
  cases adv with
  | write ha =>
    unfold RowEvent.ofWrite at mem
    split at mem
    · simp only [List.mem_cons, reduceCtorEq, RowEvent.refBind.injEq, List.not_mem_nil, or_false, false_or] at mem
      exact ⟨by rw [ha]; simp, mem.1.symm⟩
    · simp at mem
  | _ => simp at mem

/-- The row binds no reference into a root its limits keep still. -/
private theorem unbound (respects : Respects d k) (x : RowAccess d.toRowRun) {r : Root} (reach : Reach d k x.before)
    (still : k.still r) : ¬ BindsRoot r x.added := by
  rintro ⟨ts, base, mem⟩
  have at' := bind_root x.advance mem
  exact (step_at respects x at'.1 reach).root still at'.2

/-- A valid reference in a root the limits keep still, to kept places and
dependent on kept key sets, is valid after the row. -/
theorem row_valid (respects : Respects d k) {r : Root} (still : k.still r)
    {w : RowSelection Ty} (targets : ∀ q ∈ w.targets, k.kept q)
    (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (sets : ∀ y ∈ w.held.selectors, k.kept (y.below [Layout.slots])) {i : Nat}
    (last : lastBind d.m.trace r = some (i, w.targets, w.held.support)) (valid : refValid d.m.trace r = true) :
    refValid (d.m.afterRow d.strand d.store d.events).trace r = true := by
  rw [trace_after _ (ExitHistory.recording d.reached)]
  let trace := fun es : List RowEvent =>
    appendEvents d.m.trace d.strand (d.m.originOf d.strand) (es.map RowEvent.toEvKind)
  refine (execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result (fun s es => Reach d k s ∧
      lastBind (trace es) r = some (i, w.targets, w.held.support) ∧ refValid (trace es) r = true)
    ⟨.start, by simpa [trace] using last, by simpa [trace] using valid⟩ ?_).2.2
  intro row s acc a added next t path adv rest ih
  let x : RowAccess d.toRowRun := ⟨row, s, acc, a, added, next, t, path, adv, rest⟩
  obtain ⟨reach, last, valid⟩ := ih
  have no : ¬ BindsRoot r added := unbound respects x reach still
  have more : trace (acc ++ added) =
      appendEvents (trace acc) d.strand (d.m.originOf d.strand) (added.map RowEvent.toEvKind) := by
    simp only [trace, List.map_append, append_more]
  refine ⟨Reach.advance respects x reach, ?_, ?_⟩
  · rw [more, last_unbound no]
    exact last
  · rw [more]
    exact valid_advance last valid (keeps respects x reach targets base sets _ _) adv no

end RowEdits
end Kernel
