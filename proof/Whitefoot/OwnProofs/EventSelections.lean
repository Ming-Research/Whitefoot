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

/-- A place that is equal to or apart from each place selected below those of
`z` is strictly above none of the places of `z`. -/
theorem not_above {X Y z : Sel} (sibs : SibsO (some z)) (below : Joins.Encloses (some z) Y.places Y.base?)
    (each : EqOrApart (some X) (some Y)) {P Q q : Place} (hP : P ∈ X.places) (hQ : Q ∈ Y.places) (hq : q ∈ z.places)
    (over : P.covers q = true) : q.path.length ≤ P.path.length := by
  refine Nat.le_of_not_lt fun strict => ?_
  obtain ⟨r, hr, above⟩ := below.1 Q hQ
  obtain ⟨cover, strict⟩ := covers_sibling sibs hq hr over strict
  have all := ov_covers_trans cover above
  rcases each P hP Q hQ with eq | apart
  · subst eq
    have le := (ov_covers_iff.mp above).2.length_le
    omega
  · simp [Place.overlaps, all] at apart

end Geometry

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held}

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

/-- What a place resolves to while the store holds at every root what the
boundary left there. -/
theorem fresh_chosen (I : Inside d pre post e) {G : TargetMap}
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) (same : ∀ R, d.store.root? R = I.s₁.root? R) {p : RPlace Ty}
    (named : Named d.context (d.after pre) p)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {rt : Root → Option Ty}
    {x : Sel} (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store rt d.f.act
      (boundSoFar d.f.act d.events) p = some x) {W : Place} (hW : W ∈ x.places)
    (typed : (d.R.rootTy d.st.frames I.s₁ W.root).isSome = true) : Chosen I G p x := by
  have good : Joins.Good (fun _ => True) (d.after pre) := by
    have h := RowEdit.prefix_good (d := I.S.row.toRowRun) (pre := pre) (List.prefix_refl _)
    rw [I.S.state] at h
    exact h
  have ranges : rangesWellFormed I.S.store = true := (Bool.and_eq_true_iff.mp (standing_ranges I).2).2
  have plain := RowTail.fresh_noDeref fresh
  unfold RowEdit.fresh at fresh
  rw [RowTail.resolve_split] at fresh
  have fold := RowEdit.fresh_fold _ _ fresh
  have moved : ∀ {z : Sel}, SibsO (some z) → RowTail.startSel d.context
      (formationStore d.m.store d.store d.f.act p.root) d.f.act (boundSoFar d.f.act d.events) p = some z →
      stepsFrom d.R.tc (d.R.val d.m d.f) I.S.store z (writtenSteps d.context p).2 = some x := by
    intro z sibs start
    rw [start] at fold
    have under := RowTail.fold_under _ _ _ (sibs_under sibs) plain fold
    unfold stepsFrom
    refine RowTail.fold_congr _ _ _ plain fold ?_
    rw [RowTail.under_anchor under, ← RowTail.under_places under hW]
    exact (same _).trans (I.S.typed_same typed).symm
  unfold Chosen
  cases through : holderOf d.context p with
  | none =>
    have steps : (writtenSteps d.context p).2 = p.steps := by rw [written_none through]
    rw [steps] at plain
    obtain ⟨z, start, root, sibs⟩ : ∃ z, RowTail.startSel d.context
        (formationStore d.m.store d.store d.f.act p.root) d.f.act (boundSoFar d.f.act d.events) p = some z ∧
        rootSel I.S.store d.f.act p.root = some z ∧ SibsO (some z) := by
      have eq : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
          (boundSoFar d.f.act d.events) p = rootSel (formationStore d.m.store d.store d.f.act p.root) d.f.act p.root := by
        simp only [RowTail.startSel, through]
      rcases named.root with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨.one (Place.binding d.f.act y), by rw [eq, hy]; rfl, by rw [hy]; rfl, trivial⟩
      · exact ⟨.one ⟨.constant y, []⟩, by rw [eq, hy]; rfl, by rw [hy]; rfl, trivial⟩
    have walk := moved sibs start
    rw [steps] at walk
    refine ⟨⟨.path p, by rw [RowShares.direct_location plain]; exact List.mem_singleton_self _,
      RowComparison.direct plain ?_⟩, fun _ h => by cases h⟩
    rw [root]
    exact walk
  | some r =>
    obtain ⟨h, found, live⟩ := valid r through
    have name : h.name = r := by simpa using List.find?_some found
    subst name
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨w, hw⟩ := RowShares.rowBoundaryWitnesses C P Ty I.S.row G entry pre I.S.store I.S.events
      I.S.row.finalBoundary h (by rw [I.S.state]; exact mem) live
    obtain ⟨old, ks, stored, oldSel, selected, _⟩ := RowShares.holder_selected good mem hw
    obtain ⟨ref, root, steps, shape⟩ := RowTail.holder_some through
    obtain ⟨t, decl⟩ := RowTail.isRef_decl ref
    have user : machineName h.name = false := RowTail.decl_not_machine I.S.row.toRowRun decl
    have here : I.s₁.root? (.binding d.f.act h.name) = some (old.capture ks) :=
      (I.S.kept.stores.root _ (CutRow.Standing.named_lasting d user)).symm.trans stored
    cases start : RowTail.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
        (boundSoFar d.f.act d.events) p with
    | none =>
      rw [start, FormedFit.fold_none] at fresh
      cases fresh
    | some z =>
      have held : heldSel d.store d.f.act (boundSoFar d.f.act d.events) h.name = some z := by
        have s := start
        rw [root] at s
        simp only [RowTail.startSel, through] at s
        exact s
      obtain rfl := held_chosen d ((same _).trans here) oldSel held
      have sibs := held_sibs ranges stored oldSel
      have walk := moved sibs start
      refine ⟨⟨w.loc.extend (writtenSteps d.context p).2, ?_, selected.extend plain walk⟩, fun y eq => ?_⟩
      · have below : (writtenSteps d.context p).2 = steps := by simp [writtenSteps, through, shape]
        have res : resolve (d.after pre) p = h.targets.map (·.extend steps) := by
          obtain ⟨pr, ps⟩ := p
          obtain rfl : pr = .binding h.name := root
          obtain rfl : ps = .deref :: steps := shape
          simp [resolve, found]
        rw [below, res]
        exact List.mem_map.mpr ⟨w.loc, hw.1.2.2.1, rfl⟩
      · obtain rfl := Option.some.inj eq
        exact ⟨_, z, here, oldSel, sibs, RowComparison.encloses_steps plain walk (RowComparison.encloses_self _)⟩

/-- The type at the address of a write or a consumption of a place itself. -/
theorem access_address {p : RPlace Ty} (nonread : acc.kind ≠ .read) (nm : ∀ i, p.steps.getLast? ≠ some (.measure i)) {t : Ty}
    (ty : d.b.placeTy d.R.tc p = some t) {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) :
    RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) acc.place = some t := by
  simp only [accessHeld] at held
  split at held
  · have typed := (Bool.and_eq_true_iff.mp held).2
    unfold RowEdit.editTyped at typed
    rw [ite_eq_right (by simp [nonread])] at typed
    split at typed
    · rename_i i last
      exact absurd last (nm i)
    · obtain ⟨u, tu, at_⟩ := any_witness typed
      obtain rfl := Option.some.inj (tu.symm.trans ty)
      exact beq_iff_eq.mp at_
  · cases held

/-- The selection an access at a place itself is in, where the store holds at
every root what the boundary left there. -/
theorem access_chosen (I : Inside d pre post e) {G : TargetMap}
    (entry : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act G
      d.input = true) (same : ∀ R, d.store.root? R = I.s₁.root? R) {p : RPlace Ty}
    (named : Named d.context (d.after pre) p)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (nm : ∀ i, p.steps.getLast? ≠ some (.measure i)) {t : Ty} (ty : d.b.placeTy d.R.tc p = some t)
    {kind : AccessKind} {locs : List (Loc Ty)} {mark : Bool} {key : Option KeyRead}
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act d.events
      acc ⟨kind, locs, mark, some p, key⟩ = true) : ∃ x, Chosen I G p x ∧ acc.place ∈ x.places := by
  simp only [accessHeld] at held
  split at held
  · rename_i x fresh
    have within : acc.place ∈ x.places := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp held).1
    obtain ⟨T, top⟩ := (RowShape.edit_placed (Bool.and_eq_true_iff.mp held).2 nm ty).rooted
    refine ⟨x, fresh_chosen I entry same named valid fresh within ?_, within⟩
    have types := types_since (d := d) (gone := []) (by simp) fun R _ => same R
    rw [← types, top]
    rfl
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

/-- What the judgment answers of two locations holds of what they select. -/
theorem chosen_beside (I : Inside d pre post e) {G : TargetMap} {l r : Loc Ty} {x y : Sel}
    (hx : RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G l x)
    (hy : RowComparison.Selected d.R.tc (d.R.val d.m d.f) I.S.store d.f.act G r y)
    (apart : overlapsLoc d.R.tc d.context.proves l r = false) : x.beside y := by
  have cells : LawfulCells d.R.tc := law d
  have answers := RowKeyEdits.answers_under I.S.row (KeyVals.refl _)
  have compared := (RowKeyEdits.compare_under I.S.row (KeyVals.refl _) (standing_ranges I).1 (standing_ranges I).2
    (StatesApart.at_boundary I.S.row I.S.row.finalBoundary)).1
  have facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store I.S.store d.f.act :=
    ⟨cells, (standing_ranges I).2, answers, fun _ _ _ _ ha hx hy =>
      compared _ _ _ _ ha (hx.comparedAt (standing_ranges I).1) (hy.comparedAt (standing_ranges I).1)⟩
  exact (RowComparison.compare facts hx hy).2.2 apart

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
