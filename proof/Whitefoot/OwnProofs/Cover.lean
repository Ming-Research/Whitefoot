import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.StaticAccesses

/-!
# Part L4, block F, part 2 (#929): a step's writes lie under its row

Both statements use the same place selected by a `writes` entry in the store
before the step. A write is matched in the store before it, with a reference
parameter's root read from the store before the step, and a row path reads
no other part of the store. Resolution leaves no referent
step in the path or cover anchor, so a write in another activation must come
from a reference parameter. The row entry names a prefix of that path. What it
writes below the entry target gives `WritesUnderRow` directly, and is among
what it selects, for `EffectCover`.
-/

namespace Kernel

variable {kw : KeyWidths}

section
variable {Ty : Type} [DecidableEq Ty]

/-! ## From a recorded access to the location the row check judged -/

private def rowAllows (c : Ctx Ty) (a : SAccess Ty) : Bool :=
  a.locs.all (underRow c.tc c.proves c.body.row (a.kind != .read))

section
variable {q : SAccess Ty → Bool}

omit [DecidableEq Ty] in
private theorem allCoveredFields (fresh : ∀ x, q ⟨.write, [bindingLoc x], false, none, none⟩ = true) (k : Nat)
    (fields : List Nat) :
    (fields.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ : SAccess Ty)).all q = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact fresh _

/-- The event index names only the temporaries for a displaced value or
covered fields. Their writes are to whole bindings of this activation. -/
private theorem allAtIndex (fresh : ∀ x, q ⟨.write, [bindingLoc x], false, none, none⟩ = true) (c : Ctx Ty)
    (st : AState Ty) (e : Ev Ty) (k : Nat) : (evAccesses kw c st k e).all q = (evAccesses kw c st 0 e).all q := by
  cases e <;> try rfl
  case assign p s =>
    cases h : targetJudgment c (useLeaves c st s.leaves).1 p <;>
      simp only [evAccesses, h, List.all_append, List.all_cons, fresh] <;> rfl
  all_goals
    simp only [evAccesses, List.all_append]
    split
    · rw [allCoveredFields fresh, allCoveredFields fresh]
    · rfl

/-- The fold in `programEvsAll` and the list in `nodeAccessesFrom` visit
each event in the same state. -/
private theorem allFrom (fresh : ∀ x, q ⟨.write, [bindingLoc x], false, none, none⟩ = true) (c : Ctx Ty)
    (ok : AState Ty → Ev Ty → Bool) (allows : ∀ st e, ok st e = true → (evAccesses kw c st 0 e).all q = true)
    (es : List (Ev Ty)) (st : AState Ty) (start : Bool) (k : Nat)
    (h : (es.foldl (fun (acc : Bool × AState Ty) e =>
      (acc.1 && ok acc.2 e, (evStep c acc.2 e).1)) (start, st)).1 = true) :
    start = true ∧ (nodeAccessesFrom kw c k st es).all q = true := by
  induction es generalizing st start k with
  | nil => exact ⟨h, rfl⟩
  | cons e es ih =>
    obtain ⟨he, hrest⟩ := ih (evStep c st e).1 (start && ok st e) (k + 1) h
    obtain ⟨hs, hok⟩ := Bool.and_eq_true_iff.mp he
    refine ⟨hs, ?_⟩
    rw [nodeAccessesFrom, List.all_append, allAtIndex fresh, allows st e hok, hrest, Bool.and_true]

/-- What a check of each event of a program says of the event's accesses holds
of the node's, where it holds of a write of a whole binding. -/
theorem nodeAccesses_all (fresh : ∀ x, q ⟨.write, [bindingLoc x], false, none, none⟩ = true) {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {fn j : Nat} {c : Ctx Ty} {st : AState Ty}
    {node : Node Ty} (hn : nodeAt? tc prog pr fn j = some (c, st, node))
    {ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool} (hp : programEvsAll tc pr prog ok = true)
    (allows : ∀ s e, ok fn c.body c s e = true → (evAccesses kw c s 0 e).all q = true) :
    (nodeAccesses kw c st node.evs).all q = true := by
  obtain ⟨b, hb, hs, hj, rfl⟩ := nodeAt?_some hn
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hidx, _⟩ := List.getElem?_eq_some_iff.mp hj
  unfold programEvsAll at hp
  have hf := List.all_eq_true.mp hp fn (List.mem_range.mpr hfn)
  simp only [hb] at hf
  have he := List.all_eq_true.mp hf j (List.mem_range.mpr hidx)
  simp only [hs, hj, Option.bind_some, id] at he
  exact (allFrom fresh (ctxAt tc (pr fn) b j) (ok fn b (ctxAt tc (pr fn) b j)) allows node.evs st true 0 he).2

end

/-- Keep the order of the node's accesses when using row coverage. The row
check judges one read of each key's bytes, which stands for all of them. -/
theorem nodeAccessesUnderRow {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn j : Nat} {c : Ctx Ty} {st : AState Ty} {node : Node Ty}
    (hn : nodeAt? tc prog pr fn j = some (c, st, node)) (hr : rowsCover tc pr prog = true) :
    (nodeAccesses kw c st node.evs).all (fun a =>
      a.locs.all (underRow c.tc c.proves c.body.row (a.kind != .read))) = true := by
  unfold rowsCover at hr
  have static := nodeAccesses_all (kw := oneRead) (q := rowAllows c) (fun _ => rfl) hn (Bool.and_eq_true_iff.mp hr).2 (by
    intro s e h
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
  refine List.all_eq_true.mpr fun a ha => ?_
  obtain ⟨b, hb, kind, locs, _⟩ := nodeAccesses_listed c st node.evs a ha
  have allowed := List.all_eq_true.mp static b hb
  rw [rowAllows, kind, locs] at allowed
  exact allowed

private theorem matchedWrite {c : Ctx Ty} {val : Valuation} {entry : Store} {before : Nat → Option Store}
    {act : ActId} {dest : List Place} {as : List Access} {ss : List (SAccess Ty)}
    (hm : accessesMatch c.tc val entry before act dest as ss = true) (hr : ss.all (rowAllows c) = true)
    {a : Access} (ha : a ∈ as) (hw : a.writes = true) :
    ∃ s ∈ ss, a.kind = s.kind ∧ ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row true l = true ∧
      ∃ now, concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
        l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true := by
  induction as generalizing ss before with
  | nil => simp at ha
  | cons x xs ih =>
    cases ss with
    | nil => simp [accessesMatch] at hm
    | cons s ss =>
      simp only [accessesMatch, Bool.and_eq_true] at hm
      simp only [List.all_cons, Bool.and_eq_true] at hr
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨now, _, matched⟩ := any_witness hm.1
        simp only [accessMatches, Bool.and_eq_true] at matched
        obtain ⟨⟨⟨kind, _⟩, _⟩, locs⟩ := matched
        obtain ⟨l, hl, h⟩ := List.any_eq_true.mp locs
        have he := List.all_eq_true.mp hr.1 l hl
        unfold Access.writes at hw
        rw [← beq_iff_eq.mp kind, hw] at he
        obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp h
        have stored := (Bool.and_eq_true_iff.mp more).2
        rw [bne, Bool.not_eq_true'] at hw
        rw [hw, Bool.false_or] at stored
        exact ⟨s, .head _, beq_iff_eq.mp kind, l, hl, he, now, here, stored⟩
      · obtain ⟨t, ht, h⟩ := ih hm.2 hr.2 ha
        exact ⟨t, .tail _ ht, h⟩

/-- The same static access witnesses both the kind of a recorded write
and the row check on the location selecting its place, in the store before
the write, a reference parameter's root read from the entry store. -/
theorem matchedNodeWrite {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn j : Nat} {c : Ctx Ty} {st : AState Ty} {node : Node Ty}
    {val : Valuation} {entry : Store} {before : Nat → Option Store} {act : ActId} {dest : List Place}
    {as : List Access}
    (hn : nodeAt? tc prog pr fn j = some (c, st, node)) (hr : rowsCover tc pr prog = true)
    (hm : accessesMatch c.tc val entry before act dest as (nodeAccesses kw c st node.evs) = true)
    {a : Access} (ha : a ∈ as) (hw : a.writes = true) :
    ∃ s ∈ nodeAccesses kw c st node.evs, a.kind = s.kind ∧
      ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row true l = true ∧
        ∃ now, concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
          l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true := by
  exact matchedWrite hm (nodeAccessesUnderRow hn hr) ha hw

end

/-! ## The place selected by the row entry -/

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

/-- A place a location selects lies under one its known path reaches. For an
exact path it is the accessed place itself. -/
private theorem knownCovers {l : Loc Ty} {p : Place} (h : concretizesB tc val st act l p = true) :
    ∃ q ∈ ovReach (concretize tc val st act l.known), q.covers p = true := by
  cases l with
  | path path =>
    refine ⟨p, ov_places_reach ?_, ov_covers_refl p⟩
    rw [← ov_selPlaces]
    exact List.contains_iff_mem.mp h
  | cover anchor _ _ _ =>
    obtain ⟨x, at', holds⟩ := any_witness h
    obtain ⟨a, cell, cover⟩ := ov_holds_iff.mp holds
    obtain ⟨y, hy, above⟩ := ov_cell_reach cell
    exact ⟨y, by simpa only [Loc.known, at'] using hy, ov_covers_trans above cover⟩

/-- What a location with no referent step in its known path selects lies
under a place its root selects. -/
theorem rootCovers {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : concretizesB tc val st act l a = true) :
    ∃ r ∈ ovReach (rootSel st act l.known.root), r.covers a = true := by
  obtain ⟨q, hq, hqa⟩ := knownCovers hc
  rw [ov_conc_fold] at hq
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at nd
    exact nd hs
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd l.known.steps hnd _ q hq
  exact ⟨r, hr, ov_covers_trans hrq hqa⟩

/-- What a location may be written at lies under a place its root selects. -/
theorem storedRoot {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : l.stored tc val st act a = true) :
    ∃ r ∈ ovReach (rootSel st act l.known.root), r.covers a = true := by
  obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hc).1
  change q ∈ selPlaces tc val st act l.known at hq
  have hq := ov_places_reach (by rwa [ov_selPlaces] at hq)
  rw [ov_conc_fold] at hq
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at nd
    exact nd hs
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd l.known.steps hnd _ q hq
  exact ⟨r, hr, ov_covers_trans hrq hqa⟩

private theorem outsideRoot {r : SRoot} {q : Place} (hq : q ∈ ovReach (rootSel st act r))
    (ho : OutsideActivation act q) : ∃ x, r = .refParam x := by
  obtain ⟨a, name, he, hne⟩ := ho
  cases r with
  | refParam x => exact ⟨x, rfl⟩
  | binding x =>
    have h : q = Place.binding act x := ov_reach_one.mp hq
    simp [h, Place.binding] at he
    exact absurd he.1.symm hne
  | constant x =>
    have h : q = ⟨.constant x, []⟩ := ov_reach_one.mp hq
    rw [h] at he
    cases he
  | state x =>
    simp only [rootSel] at hq
    split at hq
    · rw [ov_reach_one.mp hq] at he
      cases he
    · exact absurd hq ov_reach_none

/-- A place rooted at a named constant is selected from a reference
parameter's entry or from that constant. -/
private theorem constantRoot {r : SRoot} {q : Place} (hq : q ∈ ovReach (rootSel st act r))
    {c : String} (ho : q.root = .constant c) : (∃ x, r = .refParam x) ∨ r = .constant c := by
  cases r with
  | refParam x => exact .inl ⟨x, rfl⟩
  | binding x =>
    have h : q = Place.binding act x := ov_reach_one.mp hq
    simp [h, Place.binding] at ho
  | constant x =>
    have h : q = ⟨.constant x, []⟩ := ov_reach_one.mp hq
    rw [h] at ho
    cases ho
    exact .inr rfl
  | state x =>
    simp only [rootSel] at hq
    split at hq
    · rw [ov_reach_one.mp hq] at ho
      cases ho
    · exact absurd hq ov_reach_none

/-- With no referent step left, the root selection covers the access.
Only an entry binding can supply a place in a different activation. -/
private theorem outsideParam {p : RPlace Ty} {q a : Place}
    (hnd : ∀ s ∈ p.steps, s ≠ .deref) (hq : q ∈ ovReach (concretize tc val st act p))
    (hqa : q.covers a = true) (ho : OutsideActivation act a) : ∃ x, p.root = .refParam x := by
  rw [ov_conc_fold] at hq
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd p.steps hnd (rootSel st act p.root) q hq
  apply outsideRoot hr
  rw [OutsideActivation, ← (ov_covers_iff.mp (ov_covers_trans hrq hqa)).1]
  exact ho

/-- A location that selects a place of another activation is rooted at a
reference parameter. -/
theorem outsideLocation {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : concretizesB tc val st act l a = true) (ho : OutsideActivation act a) :
    ∃ x, l.known.root = .refParam x := by
  obtain ⟨q, hq, hqa⟩ := knownCovers hc
  refine outsideParam ?_ hq hqa ho
  intro s hs he
  subst s
  simp [RPlace.hasDeref] at nd
  exact nd hs

/-- Follow a selection back to the prefix the judgment compared with the row
entry, over steps that take no length of selected elements. -/
private theorem prefixCovers {p : RPlace Ty} {q : Place}
    (hnd : ∀ s ∈ p.steps, s ≠ .deref) (hq : q ∈ selPlaces tc val st act p)
    (plain : takesLength tc val st (rootSel st act p.root) p.steps = false) (n : Nat) :
    (∃ r ∈ selPlaces tc val st act (p.take n), r.covers q = true) ∧
      takesLength tc val st (rootSel st act p.root) (p.steps.take n) = false := by
  rw [ov_selPlaces] at hq ⊢
  have he : p = ⟨p.root, p.steps.take n ++ p.steps.drop n⟩ := by rw [List.take_append_drop]
  rw [he, ov_conc_append] at hq
  have cut : takesLength tc val st (rootSel st act p.root) (p.steps.take n ++ p.steps.drop n) = false := by
    rw [List.take_append_drop]
    exact plain
  obtain ⟨before, after⟩ := takesLength_append cut
  exact ⟨ov_fold_stored (p.steps.drop n) (fun s h => hnd s (List.mem_of_mem_drop h))
    (concretize tc val st act (p.take n)) after q hq, before⟩

/-- What a location with no referent step in its known path may be written at
lies under a place its root selects itself. -/
theorem storedStart {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : l.stored tc val st act a = true) :
    ∃ r ∈ ovPlaces (rootSel st act l.known.root), r.covers a = true := by
  obtain ⟨covered, plain⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp covered
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at nd
    exact nd hs
  obtain ⟨⟨r, hr, hrq⟩, _⟩ := prefixCovers hnd hq (by simpa using plain) 0
  rw [ov_selPlaces, ov_conc_fold] at hr
  exact ⟨r, by simpa [RPlace.take] using hr, ov_covers_trans hrq hqa⟩

/-- A resolved write selects below what a row entry writes below its entry
target (`heldRowPlaces`), since it lands in storage a write may reach
(`Loc.stored`). A prepared
argument supplies the parameter root statically, while a write to a
different activation supplies it through the place it reached. -/
theorem selectedEntry {pr : Query Ty → Bool} {row : List RowEntry} {l : Loc Ty} {a : Place}
    (hu : underRow tc pr row true l = true) (hc : l.stored tc val st act a = true)
    (ho : OutsideActivation act a ∨ ∃ x, l.known.root = .refParam x) :
    ∃ e ∈ row, e.cat = .writes ∧ l.known.root = .refParam e.path.param ∧
      ∃ r ∈ heldRowPlaces e.path (st.root? (.binding act (entryName e.path.param))), r.covers a = true := by
  obtain ⟨under, plain⟩ := Bool.and_eq_true_iff.mp hc
  rw [Bool.not_eq_true'] at plain
  obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp under
  change q ∈ selPlaces tc val st act l.known at hq
  unfold underRow at hu
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hu
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at hd
    exact hd hs
  obtain ⟨x, hx⟩ := ho.elim (outsideParam hnd (ov_places_reach (by rwa [ov_selPlaces] at hq)) hqa) id
  have hroot : l.root = .refParam x := by cases l <;> exact hx
  rw [hroot] at hrow
  obtain ⟨e, he, hentry⟩ := List.any_eq_true.mp hrow
  simp only [entryCovers, Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hentry
  obtain ⟨⟨⟨hp, hw⟩, _⟩, hj⟩ := hentry
  refine ⟨e, he, hw, by rw [hx, hp], ?_⟩
  obtain ⟨⟨r, hr, hrq⟩, short⟩ := prefixCovers hnd hq plain (e.path.place (Ty := Ty)).steps.length
  have same := ov_judge_same hj
  rw [← same, ov_selPlaces, concretize_entry] at hr
  have steps : l.known.steps.take (e.path.place (Ty := Ty)).steps.length = e.path.steps.map RowStep.toStepR :=
    (congrArg RPlace.steps same).symm
  have root : rootSel st act l.known.root =
      (st.root? (.binding act (entryName e.path.param))).bind Held.sel? := by
    rw [hx, ← hp]
    simp only [rootSel]
    cases st.root? (.binding act (entryName e.path.param)) with
    | none => rfl
    | some h => cases h <;> rfl
  rw [steps, root] at short
  rw [rowReach_stored short] at hr
  refine ⟨r, ?_, ov_covers_trans hrq hqa⟩
  unfold heldRowPlaces
  cases s : rowSels e.path.steps ((st.root? (.binding act (entryName e.path.param))).bind Held.sel?) with
  | none => rw [s] at hr; exact absurd hr ov_mem_none
  | some z => rw [s] at hr; exact hr

/-- A written place rooted at a named constant comes through a reference
parameter: the row cover refuses a write whose location starts at the
constant itself [CONST-2]. -/
theorem constantSelected {pr : Query Ty → Bool} {row : List RowEntry} {l : Loc Ty} {a : Place}
    (hu : underRow tc pr row true l = true) (hc : concretizesB tc val st act l a = true)
    {c : String} (ho : a.root = .constant c) : ∃ x, l.known.root = .refParam x := by
  obtain ⟨q, hq, hqa⟩ := knownCovers hc
  unfold underRow at hu
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hu
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at hd
    exact hd hs
  rw [ov_conc_fold] at hq
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd l.known.steps hnd (rootSel st act l.known.root) q hq
  have rroot : r.root = .constant c := (ov_covers_iff.mp (ov_covers_trans hrq hqa)).1.symm.trans ho
  rcases constantRoot hr rroot with found | hx
  · exact found
  · have hroot : l.root = .constant c := by cases l <;> exact hx
    rw [hroot] at hrow
    simp at hrow

omit [DecidableEq Ty] in
/-- A row entry's path names no window part (`RowStep`), so an entry over the
part `w` of a window is an entry over the window. -/
theorem rowPath_part {path : RowPath} {p : RPlace Ty} {t : Ty} {w : WinPart} {n : Nat}
    (h : path.place = (p.extend [.part t w]).take n) (len : n ≤ (p.extend [.part t w]).steps.length) :
    n ≤ p.steps.length ∧ path.place = p.take n := by
  have steps : (path.place (Ty := Ty)).steps = (p.steps ++ [StepR.part t w]).take n := by
    have eq := congrArg RPlace.steps h
    exact eq
  have root : (path.place (Ty := Ty)).root = p.root := by
    have eq := congrArg RPlace.root h
    exact eq
  have short : n ≤ p.steps.length := by
    by_cases short : n ≤ p.steps.length
    · exact short
    exfalso
    change n ≤ (p.steps ++ [StepR.part t w]).length at len
    have all : (p.steps ++ [StepR.part t w]).length ≤ n := by
      simp only [List.length_append, List.length_singleton] at len ⊢
      omega
    have part : StepR.part t w ∈ (path.place (Ty := Ty)).steps := by
      rw [steps, List.take_of_length_le all]
      simp
    simp only [RowPath.place, List.mem_map] at part
    obtain ⟨step, _, eq⟩ := part
    cases step <;> cases eq
  refine ⟨short, ?_⟩
  rw [List.take_append_of_le_length short] at steps
  change (⟨(path.place (Ty := Ty)).root, (path.place (Ty := Ty)).steps⟩ : RPlace Ty) = ⟨p.root, p.steps.take n⟩
  rw [steps, root]

/-- An entry that covers a part of a window for a write covers the window. -/
theorem entryCovers_part {pr : Query Ty → Bool} {x : String} {w : Bool} {p : RPlace Ty} {t : Ty}
    {part : WinPart} {e : RowEntry} (h : entryCovers tc pr x w (p.extend [.part t part]) e = true) :
    entryCovers tc pr x w p e = true := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨named, len⟩, same⟩ := h
  obtain ⟨short, eq⟩ := rowPath_part (ov_judge_same same) len
  refine ⟨⟨named, short⟩, ?_⟩
  have cut : (p.extend [.part t part]).take (e.path.place (Ty := Ty)).steps.length =
      p.take (e.path.place (Ty := Ty)).steps.length := (ov_judge_same same).symm.trans eq
  rw [← cut]
  exact same

/-- A location whose window part the row covers for a write has its window
covered. -/
theorem underRow_part {pr : Query Ty → Bool} {row : List RowEntry} {w : Bool} {l : Loc Ty} {t : Ty}
    {part : WinPart} (h : underRow tc pr row w (l.extend [.part t part]) = true) :
    underRow tc pr row w l = true := by
  cases l with
  | cover a id ss _ => exact h
  | path p =>
    unfold underRow at h ⊢
    obtain ⟨nd, entry⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · simpa [Loc.extend, Loc.known, RPlace.extend, RPlace.hasDeref] using nd
    · change (match p.root with
        | .refParam x => row.any (entryCovers tc pr x w (p.extend [.part t part]))
        | .constant _ => !w
        | _ => true) = true at entry
      change (match p.root with
        | .refParam x => row.any (entryCovers tc pr x w p)
        | .constant _ => !w
        | _ => true) = true
      cases root : p.root with
      | refParam x =>
        simp only [root] at entry ⊢
        obtain ⟨e, mem, cover⟩ := List.any_eq_true.mp entry
        exact List.any_eq_true.mpr ⟨e, mem, entryCovers_part cover⟩
      | constant c =>
        simp only [root] at entry ⊢
        exact entry
      | _ => rfl

/-- A place of a state's storage is selected from a reference parameter's
entry or from an atomic statement's binding. -/
private theorem stateRoot {r : SRoot} {q : Place} (hq : q ∈ ovReach (rootSel st act r))
    {o : ObjId} (ho : q.root = .state o) : (∃ x, r = .refParam x) ∨ ∃ y, r = .state y := by
  cases r with
  | refParam x => exact .inl ⟨x, rfl⟩
  | state y => exact .inr ⟨y, rfl⟩
  | binding x =>
    have h : q = Place.binding act x := ov_reach_one.mp hq
    simp [h, Place.binding] at ho
  | constant x =>
    have h : q = ⟨.constant x, []⟩ := ov_reach_one.mp hq
    rw [h] at ho
    cases ho

/-- With no referent step left, a selection covering a state's place starts
at a reference parameter or at an atomic statement's binding. -/
private theorem stateParam {p : RPlace Ty} {q a : Place}
    (hnd : ∀ s ∈ p.steps, s ≠ .deref) (hq : q ∈ ovReach (concretize tc val st act p))
    (hqa : q.covers a = true) {o : ObjId} (ho : a.root = .state o) :
    (∃ x, p.root = .refParam x) ∨ ∃ y, p.root = .state y := by
  rw [ov_conc_fold] at hq
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd p.steps hnd (rootSel st act p.root) q hq
  apply stateRoot hr (o := o)
  rw [← (ov_covers_iff.mp (ov_covers_trans hrq hqa)).1]
  exact ho

/-- A location the row check admits has no referent step in its known path. -/
private theorem knownNoDeref {pr : Query Ty → Bool} {row : List RowEntry} {l : Loc Ty}
    (hu : underRow tc pr row true l = true) : ∀ s ∈ l.known.steps, s ≠ .deref := by
  unfold underRow at hu
  obtain ⟨hd, _⟩ := Bool.and_eq_true_iff.mp hu
  intro s hs he
  subst s
  simp [RPlace.hasDeref] at hd
  exact hd hs

end

/-- The step realizes the accesses of this node, whose locations have
already passed the program's row check. It needs no frame invariant. -/
theorem stepWriteCover {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hrun : RunningFrame R.code R.env m s st f) (hnode : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hres : R.result m st f = .ok store evs ctl)
    {a : Access} (ha : a ∈ RowEvent.accesses evs) (hw : a.writes = true) (ho : OutsideActivation f.act a.place) :
    ∃ e ∈ b.row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (m.store.root? (.binding f.act (entryName e.path.param))),
        q.covers a.place = true := by
  obtain ⟨fn', j', hn, hstep⟩ := realizes_at hreal hrun
  rw [hnode] at hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
  unfold Realized.result at hres
  rw [hres] at hstep
  obtain ⟨c, st0, node, hat, hacts, _⟩ := stepRealizes_ok hstep
  obtain ⟨_, _, _, _, _, hrows, _⟩ := hreal
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  obtain ⟨_, _, _, l, _, hu, now, _, hc⟩ := matchedNodeWrite hat hrows hacts.1.2 ha hw
  obtain ⟨b', hb', _, _, rfl⟩ := nodeAt?_some hat
  rw [hb] at hb'
  obtain rfl := Option.some.inj hb'
  obtain ⟨e, he, hcat, hroot, q, hq, hqa⟩ := selectedEntry hu hc (.inl ho)
  rw [hroot, formationStore, Store.root?_setRoot_self] at hq
  exact ⟨e, he, hcat, q, hq, hqa⟩

theorem writesUnderRow : WritesUnderRow := by
  intro C P Ty _ _ R m s st f fn j b a store evs ctl hr hrun hn hb _ _ hres acc ha hw ho
  obtain ⟨e, he, hcat, q, hq, hqa⟩ := stepWriteCover hr.1 hrun hn hb hres ha hw ho
  exact ⟨e, he, hcat, q, hq, hqa⟩

theorem effectCover : EffectCover := by
  intro C P Ty _ _ R m st f fn j b hr hb store evs ctl hres a ha hw ho
  obtain ⟨hp, ⟨s, hrun⟩, hn⟩ := hr
  obtain ⟨e, he, hcat, q, hq, hqa⟩ := stepWriteCover hp.1 hrun hn hb hres ha hw ho
  exact ⟨e, he, hcat, q, selPlaces_entry hq, hqa⟩

/-- A write at a place of an object's state comes from a reference
parameter's `writes` entry, whose place selected in the store before the
step covers it, or from a location of the node rooted at an atomic
statement's binding. -/
theorem stateWriteSource {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hrun : RunningFrame R.code R.env m s st f) (hnode : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hres : R.result m st f = .ok store evs ctl)
    {a : Access} (ha : a ∈ RowEvent.accesses evs) (hw : a.writes = true) {o : ObjId}
    (ho : a.place.root = .state o) :
    (∃ e ∈ b.row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (m.store.root? (.binding f.act (entryName e.path.param))),
        q.covers a.place = true) ∨
    ∃ c st0 node, nodeAt? R.tc R.prog R.pr fn j = some (c, st0, node) ∧
      ∃ sa ∈ nodeAccesses (keyWidths (R.val m f)) c st0 node.evs, ∃ l ∈ sa.locs, ∃ y, l.root = .state y := by
  obtain ⟨fn', j', hn, hstep⟩ := realizes_at hreal hrun
  rw [hnode] at hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
  unfold Realized.result at hres
  rw [hres] at hstep
  obtain ⟨c, st0, node, hat, hacts, _⟩ := stepRealizes_ok hstep
  obtain ⟨_, _, _, _, _, hrows, _⟩ := hreal
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  obtain ⟨sa, hsa, _, l, hl, hu, now, hc, stored⟩ := matchedNodeWrite hat hrows hacts.1.2 ha hw
  obtain ⟨q, hq, hqa⟩ := knownCovers hc
  rcases stateParam (knownNoDeref hu) hq hqa ho with ⟨x, hx⟩ | ⟨y, hy⟩
  · left
    obtain ⟨b', hb', _, _, rfl⟩ := nodeAt?_some hat
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    obtain ⟨e, he, hcat, hroot, r, hr, hra⟩ := selectedEntry hu stored (.inr ⟨x, hx⟩)
    rw [hroot, formationStore, Store.root?_setRoot_self] at hr
    exact ⟨e, he, hcat, r, hr, hra⟩
  · right
    exact ⟨c, st0, node, hat, sa, hsa, l, hl, y, by cases l <;> exact hy⟩

/-- What a write of the node is at: a binding of the activation, a constant,
a place a `writes` entry of the row covers, or a place of an object's state
from a location of the node rooted at an atomic statement's binding. -/
theorem outsideWriteSource {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hrun : RunningFrame R.code R.env m s st f) (hnode : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hres : R.result m st f = .ok store evs ctl)
    {a : Access} (ha : a ∈ RowEvent.accesses evs) (hw : a.writes = true) :
    (∃ x, a.place.root = .binding f.act x) ∨ (∃ c, a.place.root = .constant c) ∨
    (∃ e ∈ b.row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (m.store.root? (.binding f.act (entryName e.path.param))),
        q.covers a.place = true) ∨
    (∃ o, a.place.root = .state o) ∧
      ∃ c st0 node, nodeAt? R.tc R.prog R.pr fn j = some (c, st0, node) ∧
        ∃ sa ∈ nodeAccesses (keyWidths (R.val m f)) c st0 node.evs, ∃ l ∈ sa.locs, ∃ y, l.root = .state y := by
  obtain ⟨fn', j', hn, hstep⟩ := realizes_at hreal hrun
  rw [hnode] at hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
  unfold Realized.result at hres
  rw [hres] at hstep
  obtain ⟨c, st0, node, hat, hacts, _⟩ := stepRealizes_ok hstep
  obtain ⟨_, _, _, _, _, hrows, _⟩ := hreal
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  obtain ⟨sa, hsa, _, l, hl, hu, now, hc, stored⟩ := matchedNodeWrite hat hrows hacts.1.2 ha hw
  have nd : l.known.hasDeref = false := by
    unfold underRow at hu
    simpa using (Bool.and_eq_true_iff.mp hu).1
  obtain ⟨r, hr, hra⟩ := rootCovers nd hc
  have root : a.place.root = r.root := (ov_covers_iff.mp hra).1
  cases hx : l.known.root with
  | binding x =>
    rw [hx] at hr
    have eq : r = Place.binding f.act x := ov_reach_one.mp hr
    exact .inl ⟨x, by rw [root, eq]; rfl⟩
  | constant x =>
    rw [hx] at hr
    have eq : r = ⟨.constant x, []⟩ := ov_reach_one.mp hr
    exact .inr (.inl ⟨x, by rw [root, eq]⟩)
  | refParam x =>
    obtain ⟨b', hb', _, _, rfl⟩ := nodeAt?_some hat
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    obtain ⟨e, he, hcat, hroot, q, hq, hqa⟩ := selectedEntry hu stored (.inr ⟨x, hx⟩)
    rw [hroot, formationStore, Store.root?_setRoot_self] at hq
    exact .inr (.inr (.inl ⟨e, he, hcat, q, hq, hqa⟩))
  | state y =>
    rw [hx] at hr
    have state : ∃ o, r.root = .state o := by
      simp only [rootSel] at hr
      split at hr
      · rw [ov_reach_one.mp hr]
        exact ⟨_, rfl⟩
      · exact absurd hr ov_reach_none
    obtain ⟨o, ho⟩ := state
    exact .inr (.inr (.inr ⟨⟨o, root.trans ho⟩, c, st0, node, hat, sa, hsa, l, hl, y,
      by cases l <;> exact hx⟩))

end Kernel
