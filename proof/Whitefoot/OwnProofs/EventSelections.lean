import Whitefoot.OwnProofs.PlaceWrites
import Whitefoot.OwnProofs.RowKeyEdits
import Whitefoot.OwnProofs.StatesApart

/-!
# What the places of an event select at the boundary before it (part L4)

The judgment compares the places an event names as locations, resolved in the
state before the event. Here a place the row resolved, where the store still
holds what the boundary before the event left, is given such a location
(`access_chosen`), so the comparison speaks of the places the accesses are at
(`Chosen`).

An access at a place of one of them that the judgment keeps equal to or apart
from the other's is above no place the other is resolved from (`not_above`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

section Geometry

/-- The elements a stored range selects are slots of its base. -/
theorem held_sibs {s : Store} (ranges : rangesWellFormed s = true) {r : Root} {held : Held} {z : Sel}
    (stored : s.root? r = some held) (sel : held.sel? = some z) : SibsO (some z) := by
  cases held with
  | owned v => cases sel
  | ref q ks => cases sel; trivial
  | range b es ks => cases sel; exact (ov_root_range ranges stored).1

theorem sibs_under {z : Sel} (sibs : SibsO (some z)) : RowTail.under (RowTail.anchor z).root z := by
  cases z with
  | one q => rfl
  | elems b es =>
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨k, rfl⟩ := sibs e he
    rfl

/-- A place strictly above one of the places a selection holds is strictly
above each of them. -/
theorem covers_sibling {z : Sel} (sibs : SibsO (some z)) {P a b : Place} (ha : a ∈ z.places) (hb : b ∈ z.places)
    (over : P.covers a = true) (strict : P.path.length < a.path.length) :
    P.covers b = true ∧ P.path.length < b.path.length := by
  cases z with
  | one q =>
    obtain rfl : a = q := List.mem_singleton.mp ha
    obtain rfl : b = a := List.mem_singleton.mp hb
    exact ⟨over, strict⟩
  | elems c es =>
    obtain ⟨i, rfl⟩ := sibs a ha
    obtain ⟨j, rfl⟩ := sibs b hb
    obtain ⟨root, inside⟩ := ov_covers_iff.mp over
    have len : ∀ k, (c.below [Layout.slots, k]).path = (c.path ++ [Layout.slots]) ++ [k] := fun k => by
      simp [Place.below]
    rw [len] at strict inside
    have small : P.path.length ≤ (c.path ++ [Layout.slots]).length := by
      simp only [List.length_append, List.length_singleton] at strict ⊢
      omega
    have base : P.path <+: c.path ++ [Layout.slots] :=
      List.prefix_of_prefix_length_le inside (List.prefix_append _ _) small
    refine ⟨ov_covers_iff.mpr ⟨root, ?_⟩, ?_⟩
    · rw [len]
      exact base.trans (List.prefix_append _ _)
    · rw [len]
      simp only [List.length_append, List.length_singleton] at small ⊢
      omega

/-- A place of no frozen value that is equal to or apart from each place selected
below those of `z` is strictly above none of the places of `z`, where it is not the row of
slots `z` is in. -/
theorem not_above {X Y z : Sel} (sibs : SibsO (some z)) (below : Joins.Encloses (some z) Y.places Y.base?)
    (each : EqOrApart (some X) (some Y)) {P Q q : Place} (hP : P ∈ X.places) (hQ : Q ∈ Y.places) (hq : q ∈ z.places)
    (nf : P.root.isFrozen = false) (outside : Q.root.isFrozen = false)
    (slots : ∀ b es, z = .elems b es → P ≠ b.below [Layout.slots]) (over : P.covers q = true) : q.path.length ≤ P.path.length := by
  refine Nat.le_of_not_lt fun strict => ?_
  obtain ⟨r, hr, above⟩ := below.1 Q hQ outside
  rcases hr with hr | ⟨b, es, n, eq, _, rfl⟩
  rotate_left
  · -- `Q` is at or under the length of the entries `z` holds
    obtain rfl := Option.some.inj eq
    obtain ⟨k, rfl⟩ := sibs q hq
    obtain ⟨root, inside⟩ := ov_covers_iff.mp over
    have inside : P.path <+: (b.path ++ [Layout.slots]) ++ [k] := by simpa [Place.below] using inside
    rcases List.prefix_concat_iff.mp inside with same | inside
    · simp [Place.below, same] at strict
    rcases List.prefix_concat_iff.mp inside with same | inside
    · refine slots b es rfl ?_
      have parts := congr (congrArg Place.mk root.symm) same
      exact parts
    have cover : P.covers (b.below [Layout.lengths, n]) = true :=
      ov_covers_iff.mpr ⟨root, inside.trans (List.prefix_append _ _)⟩
    have all := ov_covers_trans cover above
    rcases each P hP Q hQ with eq | apart
    · subst eq
      have le := (ov_covers_iff.mp above).2.length_le
      have small := inside.length_le
      simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at le
      omega
    · have apart := ov_unfrozen nf apart
      simp [Place.overlaps, all] at apart
  obtain ⟨cover, strict⟩ := covers_sibling sibs hq hr over strict
  have all := ov_covers_trans cover above
  rcases each P hP Q hQ with eq | apart
  · subst eq
    have le := (ov_covers_iff.mp above).2.length_le
    omega
  · have apart := ov_unfrozen nf apart
    simp [Place.overlaps, all] at apart

end Geometry

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held}

/-- Reads alone leave every root as it was. -/
theorem reads_roots (I : Inside d pre post e) (eq : accs d pre e = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (reads : ∀ s ∈ left, s.kind = .read) (R : Root) : d.store.root? R = I.s₁.root? R := by
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  exact roots_since (gone := []) (N := d.made) I.path₁ (fun i s low high at_ nonread =>
    absurd (reads s (I.since eq count low high at_)) nonread) d.path le (Nat.le_refl _) R fun _ h => by cases h

/-- The selection `x` is that of a location of the place `p`, resolved in the
state before the event, in the store of the row that stands for the boundary.
Where `p` goes through a reference variable, `x` lies at or below what that
variable held there. -/
def Chosen (I : Inside d pre post e) (G : TargetMap) (p : RPlace Ty) (x : Sel) : Prop :=
  (∃ l ∈ resolve (d.after pre) p, RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G l x) ∧
    ∀ r, holderOf d.context p = some r → ∃ held z, I.s₁.root? (.binding d.f.act r) = some held ∧ held.sel? = some z ∧
      SibsO (some z) ∧ Joins.Encloses (some z) x.places x.base?

/-- What the row that stands for the boundary says of the references its store
holds. -/
theorem standing_ranges (I : Inside d pre post e) :
    (∀ name, rootSel I.S.store d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name)) ∧
      heldWellFormed I.S.store d.f.act = true :=
  (rowPrefixReferences C P Ty I.S.row (rowPrefixBindings C P Ty I.S.row).1).2

/-- The steps written in the place `p` start from the selection `z` at the
boundary before the event: what the reference variable `p` goes through holds
there, or the whole binding or constant `p` is rooted at. -/
def Begins (I : Inside d pre post e) (p : RPlace Ty) (z : Sel) : Prop :=
  (∃ r held, holderOf d.context p = some r ∧ I.s₁.root? (.binding d.f.act r) = some held ∧ held.sel? = some z) ∨
    (holderOf d.context p = none ∧ ∃ R, z = .one ⟨R, []⟩ ∧
      ((∃ y, p.root = .binding y ∧ R = .binding d.f.act y) ∨ ∃ y, p.root = .constant y ∧ R = .constant y))

/-- The base of a range a valid reference variable holds at the boundary is a
storage, or lies in a frozen value. -/
theorem held_storage (I : Inside d pre post e) {r : String} (valid : FirstEvent.Valid (d.after pre).holders r) {held : Held}
    (root : I.s₁.root? (.binding d.f.act r) = some held) {b : RunBase} {es : List Place}
    (sel : held.sel? = some (.elems b es)) :
    b.root.isFrozen = true ∨ ∃ t, RowEdit.storageAt d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) b = some t := by
  obtain ⟨g, found, ok⟩ := valid
  have name : g.name = r := by simpa using List.find?_some found
  subst name
  rcases I.B.held g (List.mem_of_find?_eq_some found) ok with ⟨w, selected, qualified, _⟩ | ⟨held', stored, inside, _⟩
  rotate_left
  · have stored : I.s₁.root? (.binding d.f.act g.name) = some held' := stored
    obtain rfl := Option.some.inj (stored.symm.trans root)
    cases held' <;> simp only [Held.sel?, Option.some.injEq, Sel.elems.injEq, reduceCtorEq] at sel
    rw [← sel.1]
    exact .inl inside
  obtain ⟨stored, places, _⟩ := selectedIn_iff.mp selected
  have stored : I.s₁.root? (.binding d.f.act g.name) = some w.held := stored
  obtain rfl := Option.some.inj (stored.symm.trans root)
  exact .inr <| (RowEditAccess.targets_typed (h := g) places qualified).2 b (RowFormedStep.held_parts sel).2

theorem Begins.same {I : Inside d pre post e} {p : RPlace Ty} {z z' : Sel} (h : Begins I p z) (h' : Begins I p z') :
    z = z' := by
  rcases h with ⟨r, held, through, root, sel⟩ | ⟨none_, R, eq, hR⟩ <;>
    rcases h' with ⟨r', held', through', root', sel'⟩ | ⟨none', R', eq', hR'⟩
  · obtain rfl := Option.some.inj (through.symm.trans through')
    obtain rfl := Option.some.inj (root.symm.trans root')
    exact Option.some.inj (sel.symm.trans sel')
  · rw [through] at none'
    cases none'
  · rw [none_] at through'
    cases through'
  · rw [eq, eq']
    rcases hR with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases hR' with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩ <;>
      rw [hy] at hy' <;> cases hy' <;> rfl

/-- A range a place starts from selects slots of its base. -/
theorem Begins.sibs {I : Inside d pre post e} {p : RPlace Ty} {z : Sel} (h : Begins I p z) : SibsO (some z) := by
  rcases h with ⟨r, held, through, root, sel⟩ | ⟨_, R, rfl, _⟩
  · obtain ⟨t, decl⟩ := RowTail.isRef_decl (RowTail.holder_some through).1
    have user : machineName r = false := RowTail.decl_not_machine I.S.row.toRowRun decl
    have ranges : rangesWellFormed I.S.store = true := (Bool.and_eq_true_iff.mp (standing_ranges I).2).2
    exact held_sibs ranges ((I.S.kept.stores.root _ (CutRow.Standing.named_lasting d user)).trans root) sel
  · trivial

/-- A resolution in the event starts where the boundary has it start: each
reference variable still holds what it held. -/
theorem begins (I : Inside d pre post e) {p : RPlace Ty}
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x)) {z : Sel}
    (start : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
      (boundSoFar d.f.act d.events) p = some z) : Begins I p z := by
  cases through : holderOf d.context p with
  | none =>
    have start := start_root through start
    refine .inr ⟨through, ?_⟩
    rcases root with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy] at start
      obtain rfl : Sel.one (Place.binding d.f.act y) = z := Option.some.inj start
      exact ⟨_, rfl, .inl ⟨y, hy, rfl⟩⟩
    · rw [hy] at start
      obtain rfl : Sel.one ⟨.constant y, []⟩ = z := Option.some.inj start
      exact ⟨_, rfl, .inr ⟨y, hy, rfl⟩⟩
  | some r =>
    obtain ⟨g, found, live⟩ := valid r through
    have name : g.name = r := by simpa using List.find?_some found
    subst name
    obtain ⟨held, stored, z0, sel⟩ : ∃ held, I.s₁.root? (.binding d.f.act g.name) = some held ∧
        ∃ z0, held.sel? = some z0 := by
      rcases I.B.held g (List.mem_of_find?_eq_some found) live with ⟨w, selected, _⟩ | ⟨held, stored, inside, _⟩
      · obtain ⟨stored, places, _⟩ := selectedIn_iff.mp selected
        refine ⟨w.held, stored, ?_⟩
        cases h : w.held with
        | owned v => rw [h] at places; cases places
        | ref q ks => exact ⟨_, rfl⟩
        | range c es ks => exact ⟨_, rfl⟩
      · obtain ⟨z0, eq, _⟩ := RowBinding.frozen_start inside
        exact ⟨held, stored, z0, by rw [eq]; cases z0 <;> rfl⟩
    obtain ⟨ref, at_, _⟩ := RowTail.holder_some through
    have held : heldSel d.store d.f.act (boundSoFar d.f.act d.events) g.name = some z := by
      have s := start
      rw [at_] at s
      simp only [RowTail.startSel, through] at s
      exact s
    obtain rfl := held_chosen d ((refs _ ref).trans stored) sel held
    exact .inl ⟨_, _, through, stored, sel⟩

/-- A place a walk selects is in a frozen value where the walk enters one or
starts in one. -/
theorem walk_side {s : Store} {z x : Sel} {ss : List (StepR Ty)} (sibs : SibsO (some z)) (plain : .deref ∉ ss)
    (walk : ss.foldl (fun (o : Option Sel) a => o.bind fun y => formationStep d.R.tc (d.R.val d.m d.f) s y a) (some z) =
      some x) {W : Place} (hW : W ∈ x.places) :
    W.root.isFrozen = true ↔ .content ∈ ss ∨ (RowTail.anchor z).root.isFrozen = true := by
  rcases RowTail.fold_inside _ _ _ (sibs_under sibs) plain walk with ⟨no, under⟩ | ⟨mem, o, under⟩
  · rw [RowTail.under_places under hW]
    exact ⟨.inr, fun h => h.resolve_left no⟩
  · rw [RowTail.under_places under hW]
    exact ⟨fun _ => .inl mem, fun _ => rfl⟩

/-- The steps written in the place `p` select `x` at the boundary before the
event. -/
def Reaches (I : Inside d pre post e) (p : RPlace Ty) (x : Sel) : Prop :=
  .deref ∉ (writtenSteps d.context p).2 ∧ ∃ z, Begins I p z ∧
    stepsFrom d.R.tc (d.R.val d.m d.f) I.s₁ z (writtenSteps d.context p).2 = some x

theorem Reaches.same {I : Inside d pre post e} {p : RPlace Ty} {x x' : Sel} (h : Reaches I p x) (h' : Reaches I p x') :
    x = x' := by
  obtain ⟨_, z, start, walk⟩ := h
  obtain ⟨_, z', start', walk'⟩ := h'
  obtain rfl := start.same start'
  exact Option.some.inj (walk.symm.trans walk')

/-- What a place resolves to while the store holds at every root what the
boundary left there. -/
theorem reaches_of_fresh (I : Inside d pre post e) (same : ∀ R, d.store.root? R = I.s₁.root? R) {p : RPlace Ty}
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {rt : Root → Option Ty}
    {x : Sel} (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act
      (boundSoFar d.f.act d.events) p = some x) : Reaches I p x := by
  have plain := RowTail.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  cases start : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
      (boundSoFar d.f.act d.events) p with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z =>
    rw [start] at fresh
    refine ⟨plain, z, begins I root valid (fun x _ => same _) start, ?_⟩
    unfold stepsFrom
    exact RowTail.fold_congr _ _ _ plain (RowEdit.fresh_fold _ _ fresh) (fun _ _ _ _ => same _) (same _)

/-- A checked resolution in the event starts from a selection, and its places
are in a frozen value as that selection and the steps written say. -/
theorem fresh_side (I : Inside d pre post e) {p : RPlace Ty}
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x))
    {rt : Root → Option Ty} {x : Sel} (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act
      (boundSoFar d.f.act d.events) p = some x) {W : Place} (hW : W ∈ x.places) :
    SibsO (some x) ∧ ∃ z, Begins I p z ∧ (W.root.isFrozen = true ↔
      .content ∈ (writtenSteps d.context p).2 ∨ (RowTail.anchor z).root.isFrozen = true) := by
  have plain := RowTail.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  cases start : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
      (boundSoFar d.f.act d.events) p with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z =>
    rw [start] at fresh
    have from_ := begins I root valid refs start
    exact ⟨RowEdit.freshFold_sibs _ from_.sibs fresh, z, from_,
      walk_side from_.sibs plain (RowEdit.fresh_fold _ _ fresh) hW⟩

/-- A checked resolution to a place outside every frozen value is one at the
declared types. -/
theorem declared (I : Inside d pre post e) {p : RPlace Ty}
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x))
    {rt rt' : Root → Option Ty} (agree : ∀ r, r.isFrozen = false → rt' r = rt r) {x : Sel}
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt' d.f.act (boundSoFar d.f.act d.events) p =
      some x) {W : Place} (hW : W ∈ x.places) (nf : W.root.isFrozen = false) :
    RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act (boundSoFar d.f.act d.events) p =
      some x :=
  (RowEdit.fresh_closed agree (fun _ start => (begins I root valid refs start).sibs)
    (by rw [← ov_place_frozen (fresh_side I root valid refs fresh hW).1 hW]; exact nf) fresh).1

/-- What a place reaches at the boundary, one of its locations selects in the
row that stands for it. -/
theorem Reaches.chosen {I : Inside d pre post e} {G : TargetMap}
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) {p : RPlace Ty}
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {x : Sel}
    (reach : Reaches I p x) {W : Place} (hW : W ∈ x.places)
    (typed : (d.R.rootTy d.st.frames I.s₁ W.root).isSome = true) : Chosen I G p x := by
  obtain ⟨plain, z, start, walk⟩ := reach
  have sibs := start.sibs
  have good : Joins.Good (fun _ => True) (d.after pre) := by
    have h := RowEdit.prefix_good (d := I.S.row.toRowRun) (pre := pre) (List.prefix_refl _)
    rw [I.S.state] at h
    exact h
  have nf : W.root.isFrozen = false := by
    obtain ⟨T, top⟩ := Option.isSome_iff_exists.mp typed
    exact Realized.unfrozen_of_type top
  have started : (RowTail.anchor z).root.isFrozen = false := Bool.eq_false_iff.mpr fun inside => by
    have inside := (walk_side sibs plain walk hW).mpr (.inr inside)
    rw [nf] at inside
    cases inside
  have walk : stepsFrom d.R.tc (d.R.val d.m d.f) I.S.store z (writtenSteps d.context p).2 = some x := by
    unfold stepsFrom at walk ⊢
    have stays : .content ∉ (writtenSteps d.context p).2 := fun mem => by
      have inside := (walk_side sibs plain walk hW).mpr (.inl mem)
      rw [nf] at inside
      cases inside
    have under := RowTail.fold_under _ _ _ (sibs_under sibs) plain stays walk
    refine RowTail.fold_congr _ _ _ plain walk (fun _ at_ => absurd (List.mem_of_getElem? at_) stays) ?_
    rw [RowTail.under_anchor under, ← RowTail.under_places under hW]
    exact (I.S.typed_same typed).symm
  unfold Chosen
  rcases start with ⟨r, held, through, root, sel⟩ | ⟨none_, R, rfl, hR⟩
  · refine ⟨?_, fun y eq => ?_⟩
    · obtain ⟨h, found, live⟩ := valid r through
      have name : h.name = r := by simpa using List.find?_some found
      subst name
      have mem := List.mem_of_find?_eq_some found
      obtain ⟨ref, at_, steps, shape⟩ := RowTail.holder_some through
      obtain ⟨t, decl⟩ := RowTail.isRef_decl ref
      have user : machineName h.name = false := RowTail.decl_not_machine I.S.row.toRowRun decl
      rcases RowShares.rowBoundaryWitnesses C P Ty I.S.row G entry pre I.S.store I.S.events
        I.S.row.finalBoundary h (by rw [I.S.state]; exact mem) live with ⟨held', stored, inside, _⟩ | ⟨w, hw⟩
      · -- the reference starts outside every frozen value
        have here : I.s₁.root? (.binding d.f.act h.name) = some held' :=
          (I.S.kept.stores.root _ (CutRow.Standing.named_lasting d user)).symm.trans stored
        obtain rfl := Option.some.inj (here.symm.trans root)
        have bad : (RowTail.anchor z).root.isFrozen = true := by
          cases held' <;> simp only [Held.sel?, Option.some.injEq, reduceCtorEq] at sel
          all_goals
            subst sel
            exact inside
        rw [started] at bad
        cases bad
      obtain ⟨old, ks, stored, oldSel, selected, _⟩ := RowShares.holder_selected good mem hw
      have here : I.s₁.root? (.binding d.f.act h.name) = some (old.capture ks) :=
        (I.S.kept.stores.root _ (CutRow.Standing.named_lasting d user)).symm.trans stored
      obtain rfl := Option.some.inj (here.symm.trans root)
      obtain rfl := Option.some.inj (oldSel.symm.trans sel)
      refine ⟨w.loc.extend (writtenSteps d.context p).2, ?_, selected.extend plain walk⟩
      have below : (writtenSteps d.context p).2 = steps := by simp [writtenSteps, through, shape]
      have res : resolve (d.after pre) p = h.targets.map (·.extend steps) := by
        obtain ⟨pr, ps⟩ := p
        obtain rfl : pr = .binding h.name := at_
        obtain rfl : ps = .deref :: steps := shape
        simp [resolve, found]
      rw [below, res]
      exact List.mem_map.mpr ⟨w.loc, hw.1.2.2.1, rfl⟩
    · obtain rfl := Option.some.inj (through.symm.trans eq)
      exact ⟨held, z, root, sel, sibs, (RowComparison.encloses_steps plain walk (RowComparison.encloses_self _)).outside⟩
  · have steps : (writtenSteps d.context p).2 = p.steps := by rw [written_none none_]
    rw [steps] at plain walk
    have root : rootSel I.S.store d.f.act p.root = some (.one ⟨R, []⟩) := by
      rcases hR with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> rw [hy] <;> rfl
    refine ⟨⟨.path p, by rw [RowShares.direct_location plain]; exact List.mem_singleton_self _,
      RowComparison.direct plain ?_⟩, fun _ h => by rw [none_] at h; cases h⟩
    rw [root]
    exact walk

/-- The type at the address of a write or a consumption of a place itself. -/
theorem access_address {p : RPlace Ty} (nonread : acc.kind ≠ .read) (nf : acc.place.root.isFrozen = false) (nm : ∀ i, p.steps.getLast? ≠ some (.measure i)) {t : Ty}
    (ty : d.b.placeTy d.R.tc p = some t) {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) :
    RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = some t := by
  simp only [accessHeld] at held
  split at held
  · have typed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2
    rw [RowEdit.editTyped_root (RowEdit.writtenTy_of nf)] at typed
    unfold RowEdit.editTyped at typed
    rw [ite_eq_right (by simp [nonread])] at typed
    split at typed
    · rename_i i last
      exact absurd last (nm i)
    · obtain ⟨u, tu, at_⟩ := any_witness typed
      obtain rfl := Option.some.inj (tu.symm.trans ty)
      exact beq_iff_eq.mp at_
  · cases held

/-- The selection an access at a place itself outside every frozen value is in,
where the store holds at every root what the boundary left there. -/
theorem access_chosen (I : Inside d pre post e) {G : TargetMap}
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) (same : ∀ R, d.store.root? R = I.s₁.root? R) {p : RPlace Ty}
    (named : Named d.context (d.after pre) p)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (nf : acc.place.root.isFrozen = false) (nm : ∀ i, p.steps.getLast? ≠ some (.measure i)) {t : Ty}
    (ty : d.b.placeTy d.R.tc p = some t) {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) : ∃ x, Chosen I G p x ∧ acc.place ∈ x.places := by
  simp only [accessHeld] at held
  split at held
  · rename_i x fresh
    have within : acc.place ∈ x.places := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1
    obtain ⟨T, top⟩ := (RowShape.edit_placed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).2 nm ty).rooted
    have types := types_since (d := d) (gone := []) (by simp) fun R _ => same R
    exact ⟨x, (reaches_of_fresh I same named.root valid fresh).chosen entry valid within
      (Option.isSome_iff_exists.mpr ⟨T, by rw [RowEdit.writtenTy_of nf] at top; rwa [← types]⟩), within⟩
  · cases held

/-- An access at a place itself is in a frozen value as what the place starts
from at the boundary and the steps written say. -/
theorem access_side (I : Inside d pre post e) {p : RPlace Ty}
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (refs : ∀ x, d.b.isRef x = true → d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x))
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) :
    ∃ z, Begins I p z ∧ (acc.place.root.isFrozen = true ↔
      .content ∈ (writtenSteps d.context p).2 ∨ (RowTail.anchor z).root.isFrozen = true) := by
  simp only [accessHeld] at held
  split at held
  · rename_i x fresh
    exact (fresh_side I root valid refs fresh
      (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1)).2
  · cases held

/-- The judgment keeps an event's arguments and an exchange's targets apart. -/
theorem args_apart (I : Inside d pre post e) : argumentsApart d.context (d.after pre) e = true := by
  have args := d.reached.1.2.2.1
  unfold programArgsApart at args
  have af := List.all_eq_true.mp args d.fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp d.body).1)
  simp only [d.body] at af
  have aj := List.all_eq_true.mp af d.j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp d.atNode).1)
  simp only [Realized.ins_of_stateAt d.body d.state, d.atNode, Option.bind_some, id] at aj
  change nodeArgsApart d.context d.input d.node.evs = true at aj
  rw [I.split] at aj
  exact RowShares.nodeArgs_split d.context pre d.input e _ aj

/-- What the judgment answers of two locations holds of what they select, under
the valuation of a key set too. -/
theorem compared_under (I : Inside d pre post e) {v : Valuation} (vals : KeyVals (d.R.val d.m d.f) v) {G : TargetMap}
    {l r : Loc Ty} {x y : Sel} (hx : RowComparison.Selected d.R.tc v I.S.store d.f.act G l x)
    (hy : RowComparison.Selected d.R.tc v I.S.store d.f.act G r y) :
    RowComparison.Compares d.R.tc d.context.proves l r x y := by
  have cells : LawfulCells d.R.tc := law d
  have answers := RowKeyEdits.answers_under I.S.row vals
  have compared := (RowKeyEdits.compare_under I.S.row vals (standing_ranges I).1 (standing_ranges I).2
    (StatesApart.at_boundary I.S.row I.S.row.finalBoundary)).1
  have facts : RowComparison.Facts d.R.tc d.context.proves v d.m.store I.S.store d.f.act :=
    ⟨cells, (standing_ranges I).2, answers, fun _ _ _ _ ha hx hy =>
      compared _ _ _ _ ha (hx.comparedAt (standing_ranges I).1) (hy.comparedAt (standing_ranges I).1)⟩
  exact RowComparison.compare facts hx hy

/-- The same under the frame's own valuation. -/
theorem chosen_compared (I : Inside d pre post e) {G : TargetMap} {l r : Loc Ty} {x y : Sel}
    (hx : RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G l x)
    (hy : RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G r y) :
    RowComparison.Compares d.R.tc d.context.proves l r x y :=
  compared_under I (KeyVals.refl _) hx hy

theorem chosen_beside (I : Inside d pre post e) {G : TargetMap} {l r : Loc Ty} {x y : Sel}
    (hx : RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G l x)
    (hy : RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G r y)
    (apart : overlapsLoc d.R.tc d.context.proves l r = false) : x.beside y :=
  (chosen_compared I hx hy).2.2 apart

/-- The places an exchange's two operands select are equal or apart. -/
theorem exchange_chosen {p q : RPlace Ty} (I : Inside d pre post (.swap p q)) {G : TargetMap} {x y : Sel}
    (hx : Chosen I G p x) (hy : Chosen I G q y) : EqOrApart (some x) (some y) := by
  obtain ⟨⟨l, hl, sx⟩, _⟩ := hx
  obtain ⟨⟨r, hr, sy⟩, _⟩ := hy
  have verdict : exchangeVerdict d.context.tc d.context.proves l r ≠ .overlap := by
    have a := args_apart I
    unfold argumentsApart at a
    have k : exchangeTargetsApart d.context (d.after pre) p q = true := (Bool.and_eq_true_iff.mp a).2
    have pair := List.all_eq_true.mp k (l, r) (List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩)
    simpa [bne] using pair
  exact RowComparison.equalOrApart (chosen_beside I sx sy) (Bool.and_eq_true_iff.mp (standing_ranges I).2).2 sx sy verdict

end EventCut
end Kernel
