module

public import Whitefoot.OwnProofs.EntryOccupancy

/-!
# What a chain of edits keeps of the places it protects

Two stores are compared by the edits that lead from one to the other. Each
edit replaces no proper ancestor of a kept place, and writes the root of a
kept place only at or under a typed place of a fixed list. It is at a whole
root, at a typed address, or at the length word of a storage of which no kept
place is a part. Such a chain leaves these facts of a kept place as they
were: that it exists, its typed position, whether its storage counts it
filled, the selection a reference to it was formed by and what that selection
reads below, and the shape of its value but at the listed places
(`Chain.existsAt`, `Chain.typed`, `Chain.filled`, `Chain.known`,
`Chain.witness`, `Chain.fit`). A place apart from every edit
keeps its value (`Chain.value`), and so does a root that is apart, or kept
and holds no listed place (`Limits.still`, `Chain.root`).

The comparison reads two stores only. Who made the edits, and why each one
meets the conditions, is for its user to show.
-/

@[expose] public section


namespace Kernel
namespace StoreEdits

open RowKept

variable {Ty : Type} [DecidableEq Ty]

/-- What the edits of a chain respect: the places they keep, the places they
stay apart from, and the typed places under which they may write the root of
a kept place. The base of a range is kept through its slots component, and so
is a key set a reference depends on. -/
structure Limits where
  kept : Place → Prop
  apart : Place → Prop
  under : List Place

/-- No edit within the limits is in root `r`: they stay apart from it, or
they keep it and list no place in it. -/
def Limits.still (k : Limits) (r : Root) : Prop :=
  k.apart ⟨r, []⟩ ∨ k.kept ⟨r, []⟩ ∧ ∀ a ∈ k.under, a.root ≠ r

/-- One edit at `p` within the limits, from the store `s` to `t`. -/
structure Step (k : Limits) (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store) (p : Place)
    (t : Store) : Prop where
  edit : Edit s t p
  wf : rangesWellFormed s = true
  fixed : ∀ c, p.root ≠ .constant c
  protect : ∀ z, k.kept z → Protected p z
  clear : ∀ z, k.apart z → p.overlaps z = false
  under : ∀ z, k.kept z → p.root = z.root →
    ∃ a ∈ k.under, a.covers p = true ∧ ∃ ty, typedAt tc s rt ty a = true
  form : p.path = [] ∨ (∃ t, RowEdit.addressTy tc s rt p = some t) ∨
    ∃ q t, p = q.below [Layout.len] ∧ RowEdit.storageAt tc s rt q = some t ∧ ∀ z, k.kept z → Protected q z
  closed : RowEdit.ClosedTypes rt
  unfrozen : p.root.isFrozen = false

/-- Finitely many edits within the limits. -/
inductive Chain (k : Limits) (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store) : Store → Prop
  | refl : Chain k tc rt s s
  | step {t u : Store} {p : Place} : Chain k tc rt s t → Step k tc rt t p u → Chain k tc rt s u

variable {k : Limits} {tc : TypeCells Ty} {rt : Root → Option Ty} {s t : Store} {p z : Place}

omit [DecidableEq Ty] in
theorem not_covers (h : Protected p z) {q : Place} (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : p.covers q = false :=
  Bool.eq_false_iff.mpr (h q above lt)

omit [DecidableEq Ty] in
theorem below_lt {q : Place} {i : Nat} {l : Path} : q.path.length < (q.below (i :: l)).path.length := by
  simp only [Place.below, List.length_append, List.length_cons]
  omega

theorem edit_root {r : Root} (h : Edit s t p) (hr : p.root ≠ r) : t.root? r = s.root? r := by
  rcases h with rfl | ⟨w, put⟩
  · rfl
  · obtain ⟨x, rfl, _⟩ := FrameStep.put_root put
    exact Store.root?_setRoot_other _ _ (Ne.symm hr)

/-! ## One edit -/

theorem Step.root {r : Root} (h : Step k tc rt s p t) (still : k.still r) : p.root ≠ r := by
  intro eq
  rcases still with away | ⟨kept, free⟩
  · have no := h.clear _ away
    simp only [Place.overlaps, Bool.or_eq_false_iff] at no
    have cover : (⟨r, []⟩ : Place).covers p = true := ov_covers_iff.mpr ⟨eq, List.nil_prefix⟩
    rw [cover] at no
    cases no.2
  obtain ⟨a, mem, cover, _⟩ := h.under _ kept eq
  exact free a mem ((ov_covers_iff.mp cover).1.symm.trans eq)

omit [DecidableEq Ty] in
private theorem no_shorter (h : Protected p z) (above : p.covers z = true) : z.path.length ≤ p.path.length :=
  Nat.le_of_not_lt fun lt => h p above lt (ov_covers_refl p)

/-- A kept place keeps its address type. -/
theorem Step.address (h : Step k tc rt s p t) (kept : k.kept z) :
    RowEdit.addressTy tc t rt z = RowEdit.addressTy tc s rt z := by
  rcases h.edit with rfl | ⟨w, put⟩
  · rfl
  · exact RowEdit.addressTy_put put (no_shorter (h.protect z kept))

/-- A place a part of which is kept keeps its address type. -/
theorem Step.part (h : Step k tc rt s p t) {q : Place} {i : Nat} {l : Path} (kept : k.kept (q.below (i :: l))) :
    RowEdit.addressTy tc t rt q = RowEdit.addressTy tc s rt q := by
  rcases h.edit with rfl | ⟨w, put⟩
  · rfl
  · refine RowEdit.addressTy_put put fun cover => ?_
    rw [not_covers (h.protect _ kept) (ov_covers_below q _) below_lt] at cover
    cases cover

/-- A storage of which a kept place is a part keeps its type. -/
theorem Step.storage (h : Step k tc rt s p t) {q : Place} {i : Nat} {l : Path} (kept : k.kept (q.below (i :: l))) :
    RowEdit.storageAt tc t rt q = RowEdit.storageAt tc s rt q := by
  rcases h.edit with rfl | ⟨w, put⟩
  · rfl
  · refine RowEdit.storageAt_put put fun cover => ?_
    rw [not_covers (h.protect _ kept) (ov_covers_below q _) below_lt] at cover
    cases cover

/-- An edit covers no word of a storage of which a kept place is a part. -/
theorem Step.word (h : Step k tc rt s p t) {q : Place} {i : Nat} {l : Path} {T : Ty}
    (kept : k.kept (q.below (i :: l))) (storage : RowEdit.storageAt tc s rt q = some T)
    {j : Nat} (word : j ≠ Layout.slots) : p.covers (q.below [j]) ≠ true := by
  intro cover
  have notQ := not_covers (h.protect _ kept) (ov_covers_below q (i :: l)) below_lt
  rcases cover_one cover with above | place
  · rw [notQ] at above; cases above
  rcases h.form with whole | ⟨ty, typed⟩ | ⟨q', T', len, _, away⟩
  · rw [place] at whole
    simp [Place.below] at whole
  · have apart := RowEditAccess.word_apart storage word typed
    rw [place, ov_covers_refl] at apart
    cases apart
  · have eq : q' = q := by
      have same := len.symm.trans place
      obtain ⟨r, path⟩ := q
      obtain ⟨r', path'⟩ := q'
      simp only [Place.below, Place.mk.injEq] at same ⊢
      exact ⟨same.1, (List.append_inj' same.2 rfl).1⟩
    subst eq
    exact away _ kept q' (ov_covers_below q' (i :: l)) below_lt (ov_covers_refl q')

/-- An edit leaves a kept slot filled exactly where it was. -/
theorem Step.filled (h : Step k tc rt s p t) (kept : k.kept z) :
    slotFilled tc t rt z = slotFilled tc s rt z := by
  rcases EntryOccupancy.slot_cases (tc := tc) z with always | ⟨q, j, rfl⟩
  · rw [always, always]
  have notQ := not_covers (h.protect _ kept) (ov_covers_below q _) below_lt
  apply EntryOccupancy.slotFilled_same
  · rcases h.edit with rfl | ⟨w, put⟩
    · rfl
    · exact RowEdit.storageAt_put put (fun c => by rw [notQ] at c; cases c)
  · intro T storage
    have words : ∀ i, i ≠ Layout.slots → wordAt t q i = wordAt s q i := fun i word =>
      (EntryOccupancy.word_head (h.edit.head (h.word kept storage word))).symm
    simp only [descriptor, words _ RowEditClass.len_ne_slots, words _ RowEditClass.head_ne_slots,
      words _ RowEditClass.cap_ne_slots]

/-- An edit leaves each proper ancestor of a kept place as present as it was. -/
theorem Step.above (h : Step k tc rt s p t) (kept : k.kept z) {q : Place} (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : t.holds q = s.holds q :=
  (h.edit.head (h.protect z kept q above lt)).present.symm

/-- An edit passes the tests of a reference whose targets, and the slots of
whose range's base, it keeps. -/
theorem Step.tests {w : RowSelection Ty} (st : Step k tc rt s p t)
    (targets : ∀ q ∈ w.targets, k.kept q) (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots])) :
    keepsPathTests ([] : StrandId) ([] : StrandId) { kind := .write, place := p } w = true := by
  simp only [keepsPathTests, invEvOf, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨q, mem, hit⟩ := List.any_eq_true.mp bad
    simp only [invalidates, machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at hit
    exact st.protect q (targets q mem) p (ov_covers_iff.mpr ⟨hit.1.1.symm, hit.2⟩) hit.1.2
      (ov_covers_refl p)
  · cases hb : w.held.base with
    | none => rfl
    | some q =>
      exact not_covers (st.protect _ (base q (by simp [hb]))) (ov_covers_below q _) below_lt

omit [DecidableEq Ty] in
/-- A storage no kept place is a part of is none a kept selection is read through. -/
private theorem no_storage {w : RowSelection Ty} {q : Place} (away : ∀ z, k.kept z → Protected q z)
    (held : w.held.targets = some w.targets) (targets : ∀ q ∈ w.targets, k.kept q)
    (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (above : ∀ p ∈ w.targets, q.covers p = true ∧ q.path.length < p.path.length)
    (aboveBase : ∀ b ∈ w.held.base, q.covers b = true) : False := by
  have none_ : ∀ x ∈ w.targets, False := fun x mem =>
    away x (targets x mem) q (above x mem).1 (above x mem).2 (ov_covers_refl q)
  have noBase : ∀ x ∈ w.held.base, False := fun x mem => by
    have cover := aboveBase x mem
    have lt : q.path.length < (x.below [Layout.slots]).path.length :=
      Nat.lt_of_le_of_lt (ov_covers_iff.mp cover).2.length_le below_lt
    exact away _ (base x mem) q (ov_covers_trans cover (ov_covers_below x _)) lt (ov_covers_refl q)
  cases hh : w.held with
  | owned => simp [hh, Held.targets] at held
  | ref x _ => exact none_ x (by simp [hh, Held.targets] at held; simp [← held])
  | range x _ _ => exact noBase x (by simp [hh, Held.base])

/-- An edit as `RowEdit` reads the effect of a write. -/
theorem Step.effect (st : Step k tc rt s p t) :
    t = s ∨ ∃ v, s.put p v = some t ∧ AccessKind.write ≠ .read := by
  rcases st.edit with rfl | ⟨v, put⟩
  · exact .inl rfl
  · exact .inr ⟨v, put, by decide⟩

private theorem no_known_storage {b : Body Ty} {h : Holder Ty} {act : ActId} {val : Valuation}
    {w : RowSelection Ty} {q : Place} (out : w.Outside) (away : ∀ z, k.kept z → Protected q z)
    (hd : .deref ∉ w.loc.known.steps) (targets : ∀ q ∈ w.targets, k.kept q)
    (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots])) (old : w.Known tc val act s rt b h)
    (a : StepR Ty) : ¬ w.loc.knownStorageStep tc val s act q a := by
  rintro ⟨_, n, hn, hq⟩
  obtain ⟨_, held, _, holds, _⟩ := old
  have enclose := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at enclose hq
  obtain ⟨above, aboveBase⟩ := RowEdit.projected_encloses (val := val) hd out enclose held hn hq
  exact no_storage away held targets base above aboveBase

/-- An edit is none the selection's own storages are read through. -/
theorem Step.known {b : Body Ty} {h : Holder Ty} {act : ActId} {val : Valuation} {w : RowSelection Ty}
    (law : LawfulCells tc) (st : Step k tc rt s p t) (hd : .deref ∉ w.loc.known.steps)
    (binds : RowEdit.bindingsKept act h.name w.loc.root { kind := .write, place := p })
    (targets : ∀ q ∈ w.targets, k.kept q) (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (old : w.Known tc val act s rt b h) : w.Known tc val act t rt b h := by
  have out := RowEdit.known_outside old st.closed
  have form : RowEdit.classified tc s rt { kind := .write, place := p }
      (w.loc.knownStorageStep tc val s act) := by
    rcases st.form with whole | typed | ⟨q, T, len, storage, away⟩
    · exact .inr (.inl whole)
    · exact .inr (.inr (.inl typed))
    · exact .inr (.inr (.inr ⟨q, T, rfl, len, storage, no_known_storage out away hd targets base old⟩))
  exact (RowEdit.known_kept (a := { kind := .write, place := p }) law st.wf hd binds
    (st.tests targets base) out old st.effect form (fun _ _ h => h)).2.2

/-- An edit is none the storages of the selection's anchor or suffix are read through. -/
theorem Step.witness {b : Body Ty} {h : Holder Ty} {act : ActId} {val : Valuation} {w : RowSelection Ty}
    {G : TargetMap} (law : LawfulCells tc) (st : Step k tc rt s p t) (hd : .deref ∉ w.loc.known.steps)
    (suffix : w.loc.suffixResolved)
    (binds : RowEdit.bindingsKept act h.name w.loc.root { kind := .write, place := p })
    (targets : ∀ q ∈ w.targets, k.kept q) (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (old : w.Witness tc val act G s rt b h) : w.Witness tc val act G t rt b h := by
  have out := RowEdit.known_outside old.1 st.closed
  have form : RowEdit.classified tc s rt { kind := .write, place := p }
      (w.loc.storageStep tc val s act G) := by
    rcases st.form with whole | typed | ⟨q, T, len, storage, away⟩
    · exact .inr (.inl whole)
    · exact .inr (.inr (.inl typed))
    · refine .inr (.inr (.inr ⟨q, T, rfl, len, storage, ?_⟩))
      rintro a (known | ⟨_, r, id, ss, _, start, n, loc, mapped, step, atStep⟩)
      · exact no_known_storage out away hd targets base old.1 a known
      · obtain ⟨above, aboveBase⟩ := RowEdit.suffix_encloses old.1.2.1 out suffix old.2 loc mapped step atStep
        exact no_storage away old.1.2.1 targets base above aboveBase
  exact (RowEdit.witness_kept (a := { kind := .write, place := p }) law st.wf hd suffix binds
    (st.tests targets base) out old st.effect form).2.2

/-! ## The chain -/

theorem Chain.acts (h : Chain k tc rt s t) : t.acts = s.acts := by
  induction h with
  | refl => rfl
  | step _ st ih => exact st.edit.acts.symm.trans ih

theorem Chain.root (h : Chain k tc rt s t) {r : Root} (still : k.still r) : t.root? r = s.root? r := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (edit_root st.edit (st.root still)).trans ih

/-- A place apart from every edit keeps its value. -/
theorem Chain.value (h : Chain k tc rt s t) (away : k.apart z) : t.get? z = s.get? z := by
  induction h with
  | refl => rfl
  | step _ st ih =>
    rcases st.edit with rfl | ⟨w, put⟩
    · exact ih
    · exact (FrameStep.get?_put_apart put (st.clear z away)).trans ih

/-- A kept place no listed place is above keeps a value that has no parts. -/
theorem Chain.leaf (h : Chain k tc rt s t) (kept : k.kept z) (free : ∀ a ∈ k.under, a.covers z = false)
    {v : Owned} (value : s.get? z = some (.owned v))
    (plain : ∀ b, SameHead (some (.owned v)) b → b = some (.owned v)) : t.get? z = some (.owned v) := by
  induction h with
  | refl => exact value
  | @step _ _ p _ st ih =>
    have off : p.covers z ≠ true := fun cover => by
      obtain ⟨a, mem, top, _⟩ := st.under z kept (ov_covers_iff.mp cover).1.symm
      have no := free a mem
      rw [ov_covers_trans top cover] at no
      cases no
    have head := st.edit.head off
    rw [ih] at head
    exact plain _ head

theorem Chain.existsAt (h : Chain k tc rt s t) (kept : k.kept z) (old : s.placeExists z = true) :
    t.placeExists z = true := by
  induction h with
  | refl => exact old
  | step _ st ih => exact st.edit.existsAt (st.protect z kept) ih

theorem Chain.above (h : Chain k tc rt s t) (kept : k.kept z) {q : Place} (above : q.covers z = true)
    (lt : q.path.length < z.path.length) : t.holds q = s.holds q := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (st.above kept above lt).trans ih

/-- What values of one head share, a proper ancestor of a kept place keeps. -/
theorem Chain.sameHead (h : Chain k tc rt s t) (kept : k.kept z) {q : Place} (above : q.covers z = true)
    (lt : q.path.length < z.path.length) {Q : Option Held → Prop} (same : ∀ {a b}, SameHead a b → Q a → Q b)
    (old : Q (s.get? q)) : Q (t.get? q) := by
  induction h with
  | refl => exact old
  | step _ st ih => exact same (st.edit.head (st.protect z kept q above lt)) ih

/-- A kept place has its typed position under any declared types of the
roots. -/
theorem Chain.typed (h : Chain k tc rt s t) (kept : k.kept z) {rt' : Root → Option Ty} {ty : Ty}
    (old : typedAt tc s rt' ty z = true) : typedAt tc t rt' ty z = true := by
  induction h with
  | refl => exact old
  | step _ st ih => exact st.edit.typed (st.protect z kept) ih

/-- So does a kept descriptor word. -/
theorem Chain.word (h : Chain k tc rt s t) (kept : k.kept z) {rt' : Root → Option Ty} {ty : Ty}
    (old : wordTyped tc s rt' ty z = true) : wordTyped tc t rt' ty z = true := by
  induction h with
  | refl => exact old
  | step _ st ih => exact st.edit.word (st.protect z kept) ih

theorem Chain.address (h : Chain k tc rt s t) (kept : k.kept z) :
    RowEdit.addressTy tc t rt z = RowEdit.addressTy tc s rt z := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (st.address kept).trans ih

theorem Chain.part (h : Chain k tc rt s t) {q : Place} {i : Nat} {l : Path} (kept : k.kept (q.below (i :: l))) :
    RowEdit.addressTy tc t rt q = RowEdit.addressTy tc s rt q := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (st.part kept).trans ih

theorem Chain.storage (h : Chain k tc rt s t) {q : Place} {i : Nat} {l : Path} (kept : k.kept (q.below (i :: l))) :
    RowEdit.storageAt tc t rt q = RowEdit.storageAt tc s rt q := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (st.storage kept).trans ih

theorem Chain.last (h : Chain k tc rt s t) (kept : k.kept z) : lastPart t z = lastPart s z := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (st.edit.last (st.protect z kept)).trans ih

theorem Chain.filled (h : Chain k tc rt s t) (kept : k.kept z) :
    slotFilled tc t rt z = slotFilled tc s rt z := by
  induction h with
  | refl => rfl
  | step _ st ih => exact (st.filled kept).trans ih

/-- The value at a kept place keeps its type's shape but at the listed
places. -/
theorem Chain.fit (h : Chain k tc rt s t) (kept : k.kept z) {ty : Ty} (typed : typedAt tc s rt ty z = true)
    {holes : List Place} (sub : ∀ a ∈ k.under, a ∈ holes) (old : holdsFitExcept tc s ty z holes = true) :
    holdsFitExcept tc t ty z holes = true := by
  induction h with
  | refl => exact old
  | step before st ih =>
    refine st.edit.fit st.fixed st.unfrozen (fun root => ?_) (placeTyped_of_typed (before.typed kept typed)) ih
    obtain ⟨a, mem, cover, typedA⟩ := st.under z kept root
    exact ⟨a, sub a mem, cover, typedA⟩

/-- The bindings of its activation a reference variable `name` with a location
at root `r` is read through: its own, and the one the root names. -/
def readThrough (name : String) : SRoot → List String
  | .refParam x => [name, entryName x]
  | .state x => [name, x]
  | _ => [name]

/-- An edit is in none of the bindings a reference is read through, where they
are still. -/
theorem Step.binds {name : String} {act : ActId} {r : SRoot} (st : Step k tc rt s p t)
    (still : ∀ n ∈ readThrough name r, k.still (.binding act n)) :
    RowEdit.bindingsKept act name r { kind := .write, place := p } := by
  have off : ∀ n ∈ readThrough name r, p.root ≠ .binding act n := fun n mem => st.root (still n mem)
  right
  cases r with
  | binding x => exact ⟨off _ (by simp [readThrough]), trivial⟩
  | constant c => exact ⟨off _ (by simp [readThrough]), trivial⟩
  | refParam x => exact ⟨off _ (by simp [readThrough]), off _ (by simp [readThrough])⟩
  | state x => exact ⟨off _ (by simp [readThrough]), off _ (by simp [readThrough])⟩

/-- A reference read through bindings no edit is in still selects its
targets, where the edits keep them and its base. -/
theorem Chain.known {b : Body Ty} {h : Holder Ty} {act : ActId} {val : Valuation} {w : RowSelection Ty}
    (law : LawfulCells tc) (ch : Chain k tc rt s t) (hd : .deref ∉ w.loc.known.steps)
    (still : ∀ n ∈ readThrough h.name w.loc.root, k.still (.binding act n))
    (targets : ∀ q ∈ w.targets, k.kept q) (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (old : w.Known tc val act s rt b h) : w.Known tc val act t rt b h := by
  induction ch with
  | refl => exact old
  | step _ st ih => exact st.known law hd (st.binds still) targets base ih

/-- Such a reference still reads below its target, under the same map. -/
theorem Chain.witness {b : Body Ty} {h : Holder Ty} {act : ActId} {val : Valuation} {w : RowSelection Ty}
    {G : TargetMap} (law : LawfulCells tc) (ch : Chain k tc rt s t) (hd : .deref ∉ w.loc.known.steps)
    (suffix : w.loc.suffixResolved)
    (still : ∀ n ∈ readThrough h.name w.loc.root, k.still (.binding act n))
    (targets : ∀ q ∈ w.targets, k.kept q) (base : ∀ b ∈ w.held.base, k.kept (b.below [Layout.slots]))
    (old : w.Witness tc val act G s rt b h) : w.Witness tc val act G t rt b h := by
  induction ch with
  | refl => exact old
  | step _ st ih => exact st.witness law hd suffix (st.binds still) targets base ih

end StoreEdits
end Kernel
