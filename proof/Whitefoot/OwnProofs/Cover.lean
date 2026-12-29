import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.Reach
import Whitefoot.OwnProofs.RowSteps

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

variable {kw : ReadWidths}

section
variable {Ty : Type} [DecidableEq Ty]

/-! ## Which static accesses are of a cell's word -/

/-- None of the accesses is of a cell's word. -/
def OffWord (l : List (SAccess Ty)) : Prop := ∀ sa ∈ l, sa.isWord = false

section
omit [DecidableEq Ty]

theorem OffWord.nil : OffWord (Ty := Ty) [] := fun _ h => by cases h

theorem OffWord.cons {a : SAccess Ty} {l : List (SAccess Ty)} (h : a.isWord = false) (t : OffWord l) : OffWord (a :: l) :=
  fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · exact t b hb

theorem OffWord.append {l r : List (SAccess Ty)} (h : OffWord l) (t : OffWord r) : OffWord (l ++ r) :=
  fun b hb => (List.mem_append.mp hb).elim (h b) (t b)

theorem OffWord.flatMap {α : Type} {f : α → List (SAccess Ty)} {xs : List α} (h : ∀ x, OffWord (f x)) :
    OffWord (xs.flatMap f) := fun b hb => by
  obtain ⟨x, _, hb⟩ := List.mem_flatMap.mp hb
  exact h x b hb

theorem OffWord.map {α : Type} {f : α → SAccess Ty} {xs : List α} (h : ∀ x, (f x).isWord = false) :
    OffWord (xs.map f) := fun b hb => by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  exact h x

/-- Resolving a place accesses no cell's word. -/
theorem OffWord.resolve {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} : OffWord (resolveAccesses kw c st p) := by
  have sym (i : Sym) : OffWord (symRead (Ty := Ty) c.body i) := by
    unfold symRead
    split
    · exact .cons rfl .nil
    · exact .nil
  have key (i : Sym) : OffWord (keyAccesses kw c.body st i) := by
    unfold keyAccesses
    split
    · exact .cons rfl (.map fun _ => rfl)
    · exact .nil
  unfold resolveAccesses
  generalize writtenSteps c p = w
  obtain ⟨d, written⟩ := w
  dsimp only
  refine .append ?_ (.flatMap fun n => ?_)
  · split
    · exact .cons rfl .nil
    · exact .cons rfl .nil
    · exact .nil
  · split
    all_goals
      repeat' first
        | exact key _
        | exact sym _
        | exact .nil
        | apply OffWord.append
        | apply OffWord.cons rfl
        | split

/-- Reading a place by value accesses no cell's word. -/
theorem OffWord.value {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} : OffWord (valueRead kw c st p) := fun sa h => by
  rw [valueRead_mem h]
  rfl

theorem OffWord.leaf {c : Ctx Ty} {st : AState Ty} (l : Leaf Ty) : OffWord (leafAccesses kw c st l) := by
  cases l with
  | lit => exact .nil
  | use p m =>
    cases m
    · exact .append .resolve .value
    · exact .append .resolve (.cons rfl .nil)

end

/-- Only a read or claim of a cell's word accesses one. -/
theorem OffWord.event {c : Ctx Ty} {st : AState Ty} {k : Nat} {e : Ev Ty} (other : ∀ h claim, e ≠ .decide h claim) :
    OffWord (evAccesses kw c st k e) := by
  cases e with
  | decide h claim => exact absurd rfl (other h claim)
  | _ =>
    simp only [evAccesses]
    repeat' first
      | exact OffWord.leaf _
      | exact OffWord.resolve
      | exact OffWord.value
      | exact OffWord.nil
      | apply OffWord.append
      | apply OffWord.cons rfl
      | (apply OffWord.map; intro x; first | rfl | (cases x; rfl))
      | (apply OffWord.flatMap; intro x; try dsimp only)
      | split

/-- The access of a cell's word is the last of the event that reads or claims
it. -/
theorem word_event {c : Ctx Ty} {st : AState Ty} {k : Nat} {e : Ev Ty} {sa : SAccess Ty}
    (mem : sa ∈ evAccesses kw c st k e) (word : sa.isWord = true) :
    ∃ h claim, e = .decide h claim ∧
      sa = ⟨if claim then .write else .read, [], false, none, some (.word h claim)⟩ := by
  by_cases made : ∃ h claim, e = .decide h claim
  · obtain ⟨h, claim, rfl⟩ := made
    refine ⟨h, claim, rfl, ?_⟩
    simp only [evAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with mem | rfl | rfl
    · rw [OffWord.resolve sa mem] at word
      cases word
    · cases word
    · rfl
  · rw [OffWord.event (fun h claim eq => made ⟨h, claim, eq⟩) sa mem] at word
    cases word

/-- An access of a written place is not of a cell's word. -/
theorem placed_plain {c : Ctx Ty} {st : AState Ty} {k : Nat} {e : Ev Ty} {sa : SAccess Ty} {p : RPlace Ty}
    (mem : sa ∈ evAccesses kw c st k e) (place : sa.place = some p) : sa.isWord = false :=
  Bool.eq_false_iff.mpr fun word => by
    obtain ⟨_, _, _, rfl⟩ := word_event mem word
    cases place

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
    have covered := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    exact List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun l hl =>
      accessUnderRow_loc (List.all_eq_true.mp covered a ha) hl)
  refine List.all_eq_true.mpr fun a ha => ?_
  obtain ⟨b, hb, kind, locs, _⟩ := nodeAccesses_listed c st node.evs a ha
  have allowed := List.all_eq_true.mp static b hb
  rw [rowAllows, kind, locs] at allowed
  exact allowed

/-- The accesses of the events made lie under the effect row
(`nodeAccessesUnderRow`). -/
theorem RowRun.accessesUnderRow {C P : Type} [Code C P] (d : RowRun C P Ty)
    (rows : rowsCover d.R.tc d.R.pr d.R.prog = true) :
    (nodeAccesses d.widths d.context d.input d.node.evs).all (fun a =>
      a.locs.all (underRow d.context.tc d.context.proves d.context.body.row (a.kind != .read))) = true :=
  List.all_eq_true.mpr fun a mem =>
    List.all_eq_true.mp (nodeAccessesUnderRow d.nodeAtRow rows) a (d.accesses_within.subset mem)

/-- A place of another activation's storage is at no cell's word. -/
theorem OutsideActivation.not_word {act : ActId} {q : Place} (h : OutsideActivation act q) (o : ObjId) :
    q.root ≠ .word o := by
  obtain ⟨a, x, root, _⟩ := h
  rw [root]
  exact fun eq => by cases eq

/-- An access of the step at storage, at its index, is matched with a static access of its
kind that has a location under the row, which selects the access's place in
the store before that access. -/
private theorem matchedAccess {c : Ctx Ty} {val : Valuation} {entry : Store} {before : Nat → Option Store}
    {act : ActId} {dest : List Place} {as : List Access} {ss : List (SAccess Ty)}
    (hm : accessesMatch c.tc val entry before act dest as ss = true) (hr : ss.all (rowAllows c) = true)
    {n : Nat} {a : Access} (ha : as[n]? = some a) (off : a.atWord = false) :
    ∃ s ∈ ss, a.kind = s.kind ∧ ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row a.writes l = true ∧
      ∃ now, before n = some now ∧
        concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
          (a.writes = true →
            l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true) := by
  induction as generalizing ss before n with
  | nil => simp at ha
  | cons x xs ih =>
    cases ss with
    | nil => simp [accessesMatch] at hm
    | cons s ss =>
      simp only [accessesMatch, Bool.and_eq_true] at hm
      simp only [List.all_cons, Bool.and_eq_true] at hr
      cases n with
      | zero =>
        have same : x = a := by simpa using ha
        subst same
        obtain ⟨now, store, matched⟩ := any_witness hm.1
        have kind := (matched_kind matched).1
        obtain ⟨l, hl, h⟩ := List.any_eq_true.mp (matched_storage matched (matched_off matched off))
        have he := List.all_eq_true.mp hr.1 l hl
        rw [← kind] at he
        obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp h
        refine ⟨s, .head _, kind, l, hl, he, now, store, here, fun hw => ?_⟩
        have stored := (Bool.and_eq_true_iff.mp more).2
        unfold Access.writes at hw
        rw [bne, Bool.not_eq_true'] at hw
        rw [hw, Bool.false_or] at stored
        exact stored
      | succ n =>
        obtain ⟨t, ht, h⟩ := ih hm.2 hr.2 (n := n) (by simpa using ha)
        exact ⟨t, .tail _ ht, h⟩

private theorem matchedWrite {c : Ctx Ty} {val : Valuation} {entry : Store} {before : Nat → Option Store}
    {act : ActId} {dest : List Place} {as : List Access} {ss : List (SAccess Ty)}
    (hm : accessesMatch c.tc val entry before act dest as ss = true) (hr : ss.all (rowAllows c) = true)
    {a : Access} (ha : a ∈ as) (hw : a.writes = true) (off : a.atWord = false) :
    ∃ s ∈ ss, a.kind = s.kind ∧ ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row true l = true ∧
      ∃ now, concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
        l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true := by
  obtain ⟨n, at'⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨s, hs, kind, l, hl, under, now, _, selects, stored⟩ := matchedAccess hm hr at' off
  rw [hw] at under
  exact ⟨s, hs, kind, l, hl, under, now, selects, stored hw⟩

/-- The same static access witnesses both the kind of a recorded access
and the row check on the location selecting its place, in the store before
the access, a reference parameter's root read from the entry store. -/
theorem matchedNodeAccess {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn j : Nat} {c : Ctx Ty} {st : AState Ty} {node : Node Ty}
    {val : Valuation} {entry : Store} {before : Nat → Option Store} {act : ActId} {dest : List Place}
    {as : List Access}
    (hn : nodeAt? tc prog pr fn j = some (c, st, node)) (hr : rowsCover tc pr prog = true)
    (hm : accessesMatch c.tc val entry before act dest as (nodeAccesses kw c st node.evs) = true)
    {n : Nat} {a : Access} (ha : as[n]? = some a) (off : a.atWord = false) :
    ∃ s ∈ nodeAccesses kw c st node.evs, a.kind = s.kind ∧
      ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row a.writes l = true ∧
        ∃ now, before n = some now ∧
          concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
            (a.writes = true →
              l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true) :=
  matchedAccess hm (nodeAccessesUnderRow hn hr) ha off

/-- `matchedNodeAccess` of a write, whatever its index. -/
theorem matchedNodeWrite {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn j : Nat} {c : Ctx Ty} {st : AState Ty} {node : Node Ty}
    {val : Valuation} {entry : Store} {before : Nat → Option Store} {act : ActId} {dest : List Place}
    {as : List Access}
    (hn : nodeAt? tc prog pr fn j = some (c, st, node)) (hr : rowsCover tc pr prog = true)
    (hm : accessesMatch c.tc val entry before act dest as (nodeAccesses kw c st node.evs) = true)
    {a : Access} (ha : a ∈ as) (hw : a.writes = true) (off : a.atWord = false) :
    ∃ s ∈ nodeAccesses kw c st node.evs, a.kind = s.kind ∧
      ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row true l = true ∧
        ∃ now, concretizesB c.tc val (formationStore entry now act l.known.root) act l a.place = true ∧
          l.stored c.tc val (formationStore entry now act l.known.root) act a.place = true := by
  exact matchedWrite hm (nodeAccessesUnderRow hn hr) ha hw off

end

/-! ## The place selected by the row entry -/

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

/-- A place a location selects outside every frozen value lies under one its
known path reaches. For an exact path it is the accessed place itself. -/
private theorem knownCovers {l : Loc Ty} {p : Place} (h : concretizesB tc val st act l p = true)
    (nf : p.root.isFrozen = false) :
    ∃ q ∈ ovReach (concretize tc val st act l.known), q.covers p = true := by
  cases l with
  | path path =>
    refine ⟨p, ov_places_reach ?_, ov_covers_refl p⟩
    rw [← ov_selPlaces]
    exact List.contains_iff_mem.mp h
  | cover anchor _ _ _ =>
    obtain ⟨x, at', holds⟩ := any_witness h
    have holds := (Bool.or_eq_true_iff.mp holds).resolve_right fun reached => by
      obtain ⟨_, _, enters⟩ := List.any_eq_true.mp reached
      rw [(entered_iff.mp enters).frozen] at nf
      cases nf
    obtain ⟨a, cell, cover⟩ := ov_holds_iff.mp holds
    obtain ⟨y, hy, above⟩ := ov_cell_reach cell
    exact ⟨y, by simpa only [Loc.known, at'] using hy, ov_covers_trans above cover⟩

/-- What a location with no referent step in its known path selects outside
every frozen value lies under a place its root selects. -/
theorem rootCovers {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : concretizesB tc val st act l a = true) (nf : a.root.isFrozen = false) :
    ∃ r ∈ ovReach (rootSel st act l.known.root), r.covers a = true := by
  obtain ⟨q, hq, hqa⟩ := knownCovers hc nf
  rw [ov_conc_fold] at hq
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at nd
    exact nd hs
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd l.known.steps hnd _ q hq (.inl (by rw [← ov_frozen_covers hqa]; exact nf))
  exact ⟨r, hr, ov_covers_trans hrq hqa⟩

/-- What a location may be written at lies under a place its root selects. -/
theorem storedRoot {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : l.stored tc val st act a = true) :
    ∃ r ∈ ovReach (rootSel st act l.known.root), r.covers a = true := by
  obtain ⟨covered, plain⟩ := Bool.and_eq_true_iff.mp hc
  rw [Bool.not_eq_true'] at plain
  obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp covered
  change q ∈ selPlaces tc val st act l.known at hq
  have hq := ov_places_reach (by rwa [ov_selPlaces] at hq)
  rw [ov_conc_fold] at hq
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at nd
    exact nd hs
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd l.known.steps hnd _ q hq (.inr (leavesStorage_content plain))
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
  have nf : q.root.isFrozen = false := by
    obtain ⟨_, _, eq, _⟩ := ho
    rw [← (ov_covers_iff.mp hqa).1, eq]
    rfl
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd p.steps hnd (rootSel st act p.root) q hq (.inl nf)
  apply outsideRoot hr
  rw [OutsideActivation, ← (ov_covers_iff.mp (ov_covers_trans hrq hqa)).1]
  exact ho

/-- A location that selects a place of another activation is rooted at a
reference parameter. -/
theorem outsideLocation {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : concretizesB tc val st act l a = true) (ho : OutsideActivation act a) :
    ∃ x, l.known.root = .refParam x := by
  obtain ⟨q, hq, hqa⟩ := knownCovers hc (by obtain ⟨_, _, eq, _⟩ := ho; rw [eq]; rfl)
  refine outsideParam ?_ hq hqa ho
  intro s hs he
  subst s
  simp [RPlace.hasDeref] at nd
  exact nd hs

/-- A place the activation was passed is of no frozen value: another
activation's binding or an object's state. -/
theorem PassedIn.unfrozen {binders : List String} {s : Store} {act : ActId} {q : Place}
    (h : PassedIn binders s act q) : q.root.isFrozen = false := by
  rcases h with ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩ <;> rw [eq] <;> rfl

/-- A location that selects a place the activation was passed (`PassedIn`) is
rooted at a reference parameter, where each root at a state is at one of the
statement bindings `binders`. -/
theorem passedLocation {l : Loc Ty} {a : Place} {entry now : Store} {binders : List String}
    (nd : l.known.hasDeref = false)
    (hc : concretizesB tc val (formationStore entry now act l.known.root) act l a = true)
    (opened : ∀ x, l.known.root = .state x → x ∈ binders) (passed : PassedIn binders now act a) :
    ∃ x, l.known.root = .refParam x := by
  rcases passed with outside | ⟨o, state, notOwn⟩
  · exact outsideLocation nd hc outside
  · obtain ⟨q, hq, covers⟩ := rootCovers nd hc (by rw [state]; rfl)
    have same : a.root = q.root := (ov_covers_iff.mp covers).1
    cases root : l.known.root with
    | refParam x => exact ⟨x, rfl⟩
    | binding x =>
      rw [root] at hq
      have eq : q = Place.binding act x := ov_reach_one.mp hq
      rw [state, eq] at same
      cases (show Root.state o = .binding act x from same)
    | constant x =>
      rw [root] at hq
      have eq : q = ⟨.constant x, []⟩ := ov_reach_one.mp hq
      rw [state, eq] at same
      cases (show Root.state o = .constant x from same)
    | state x =>
      rw [root] at hq
      simp only [formationStore, rootSel] at hq
      split at hq
      · rename_i o' ks held
        have eq : q = ⟨.state o', []⟩ := ov_reach_one.mp hq
        rw [state, eq] at same
        cases (show Root.state o = .state o' from same)
        exact (notOwn ⟨x, opened x root, ks, held⟩).elim
      · exact absurd hq ov_reach_none

/-- Follow a selection back to the prefix the judgment compared with the row
entry, over steps that stay in the storage a write may reach. -/
private theorem prefixCovers {p : RPlace Ty} {q : Place}
    (hnd : ∀ s ∈ p.steps, s ≠ .deref) (hq : q ∈ selPlaces tc val st act p)
    (plain : leavesStorage tc val st (rootSel st act p.root) p.steps = false) (n : Nat) :
    (∃ r ∈ selPlaces tc val st act (p.take n), r.covers q = true) ∧
      leavesStorage tc val st (rootSel st act p.root) (p.steps.take n) = false := by
  rw [ov_selPlaces] at hq ⊢
  have he : p = ⟨p.root, p.steps.take n ++ p.steps.drop n⟩ := by rw [List.take_append_drop]
  rw [he, ov_conc_append] at hq
  have cut : leavesStorage tc val st (rootSel st act p.root) (p.steps.take n ++ p.steps.drop n) = false := by
    rw [List.take_append_drop]
    exact plain
  obtain ⟨before, after⟩ := leavesStorage_append cut
  exact ⟨ov_fold_stored (p.steps.drop n) (fun s h => hnd s (List.mem_of_mem_drop h))
    (concretize tc val st act (p.take n)) after q hq, before⟩

/-- A place a selection holds is one an access through it may lie under. -/
theorem accessed_of_places {o : Option Sel} {q : Place} (write : Bool) (h : q ∈ (o.map Sel.places).getD []) :
    q ∈ (o.map (Sel.accessed write)).getD [] := by
  cases o with
  | none => exact h
  | some x =>
    cases write with
    | true => exact h
    | false => exact Sel.places_reach (x := x) h

/-- An access at a place a location selects outside every frozen value lies under
what each prefix of the location's known path lets it reach: for a write, landing where one may be
(`Loc.stored`), under a place the prefix selects. -/
theorem accessedPrefix {write : Bool} {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (selects : concretizesB tc val st act l a = true) (stored : write = true → l.stored tc val st act a = true)
    (nf : a.root.isFrozen = false) (n : Nat) :
    ∃ r ∈ ((concretize tc val st act (l.known.take n)).map (Sel.accessed write)).getD [], r.covers a = true := by
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at nd
    exact nd hs
  cases write with
  | true =>
    obtain ⟨under, plain⟩ := Bool.and_eq_true_iff.mp (stored rfl)
    rw [Bool.not_eq_true'] at plain
    obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp under
    change q ∈ selPlaces tc val st act l.known at hq
    obtain ⟨⟨r, hr, cover⟩, _⟩ := prefixCovers hnd hq plain n
    exact ⟨r, hr, ov_covers_trans cover hqa⟩
  | false =>
    obtain ⟨q, hq, hqa⟩ := knownCovers selects nf
    have parts : l.known = ⟨l.known.root, l.known.steps.take n ++ l.known.steps.drop n⟩ := by
      rw [List.take_append_drop]
    rw [parts, ov_conc_append] at hq
    obtain ⟨r, hr, cover⟩ := ov_fold_covers_nd (l.known.steps.drop n)
      (fun s h => hnd s (List.mem_of_mem_drop h)) _ q hq (.inl (by rw [← ov_frozen_covers hqa]; exact nf))
    refine ⟨r, ?_, ov_covers_trans cover hqa⟩
    change r ∈ ovReach (concretize tc val st act (l.known.take n)) at hr
    cases at' : concretize tc val st act (l.known.take n) with
    | none => rw [at'] at hr; exact absurd hr ov_reach_none
    | some x => rw [at'] at hr; exact hr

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
(`Loc.stored`). A write to a different activation supplies the parameter root
through the place it reached. -/
theorem selectedEntry {pr : Query Ty → Bool} {row : List RowEntry} {l : Loc Ty} {a : Place}
    (hu : underRow tc pr row true l = true) (hc : l.stored tc val st act a = true)
    (ho : OutsideActivation act a ∨ ∃ x, l.known.root = .refParam x) :
    ∃ e ∈ row, e.cat = .writes ∧ l.known.root = .refParam e.path.param ∧
      ∃ r ∈ heldRowPlaces e.path (st.root? (.binding act (entryName e.path.param))), r.covers a = true := by
  obtain ⟨under, plain⟩ := Bool.and_eq_true_iff.mp hc
  rw [Bool.not_eq_true'] at plain
  obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp under
  change q ∈ selPlaces tc val st act l.known at hq
  have checked := hu
  unfold underRow at checked
  have hd := (Bool.and_eq_true_iff.mp checked).1
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at hd
    exact hd hs
  obtain ⟨x, hx⟩ := ho.elim (outsideParam hnd (ov_places_reach (by rwa [ov_selPlaces] at hq)) hqa) id
  have hroot : l.root = .refParam x := by cases l <;> exact hx
  obtain ⟨e, he, hentry⟩ := underRow_write hu hroot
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
  have nf : a.root.isFrozen = false := by rw [ho]; rfl
  obtain ⟨q, hq, hqa⟩ := knownCovers hc nf
  have checked := hu
  unfold underRow at checked
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp checked
  have hnd : ∀ s ∈ l.known.steps, s ≠ .deref := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at hd
    exact hd hs
  rw [ov_conc_fold] at hq
  obtain ⟨r, hr, hrq⟩ := ov_fold_covers_nd l.known.steps hnd (rootSel st act l.known.root) q hq
    (.inl (by rw [← ov_frozen_covers hqa]; exact nf))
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
    have checked := h
    unfold underRow at checked
    obtain ⟨nd, entry⟩ := Bool.and_eq_true_iff.mp checked
    have nd : (Loc.path p).known.hasDeref = false := by
      simpa [Loc.extend, Loc.known, RPlace.extend, RPlace.hasDeref] using nd
    cases root : p.root with
    | refParam x =>
      have extended : ((Loc.path p).extend [.part t part]).root = .refParam x := root
      refine underRow_of nd root (.inl ?_)
      rcases underRow_param h extended with ⟨e, mem, cover⟩ | ⟨_, q, beside, _⟩
      · exact ⟨e, mem, entryCovers_part cover⟩
      · simp [Loc.extend, Loc.known, RPlace.extend, RPlace.lengthBeside] at beside
    | constant c =>
      have extended : ((Loc.path p).extend [.part t part]).root = .constant c := root
      have whole : (Loc.path p).root = .constant c := root
      rw [extended] at entry
      unfold underRow
      rw [nd, whole]
      exact entry
    | binding y =>
      have whole : (Loc.path p).root = .binding y := root
      unfold underRow
      rw [nd, whole]
      rfl
    | state y =>
      have whole : (Loc.path p).root = .state y := root
      unfold underRow
      rw [nd, whole]
      rfl

end

/-- The step realizes the accesses of this node, whose locations have
already passed the program's row check. It needs no frame invariant. -/
theorem stepWriteCover {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} {b : Body Ty}
    {store : Store} {evs : List RowEvent} {ctl : Control P}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hrun : RunningFrame R.code R.env m s st f) (hnode : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hres : R.result m st f = .ok store evs ctl)
    {a : Access} (ha : a ∈ RowEvent.accesses evs) (hw : a.writes = true) (ho : OutsideActivation f.act a.place)
    (here : Reaches R.code R.env (Machine.start R.code) m → on m := by realized_here) :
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
  obtain ⟨_, _, _, l, _, hu, now, _, hc⟩ := matchedNodeWrite hat hrows hacts.1.2 ha hw (Access.off_word ho.not_word)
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

/-- `stepWriteCover` for the accesses a row made up to its cut: the entry's
selection is read in the store the row started from. -/
theorem RowRun.write_cover {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowRun C P Ty) {a : Access}
    (ha : a ∈ RowEvent.accesses d.events) (hw : a.writes = true) (ho : OutsideActivation d.f.act a.place) :
    ∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ q ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        q.covers a.place = true := by
  obtain ⟨_, _, _, _, _, hrows, _⟩ := d.reached.1
  have checked := d.compared
  simp only [rowCompared, Bool.and_eq_true] at checked
  obtain ⟨_, _, _, l, _, hu, now, _, hc⟩ := matchedWrite checked.1.1.2 (d.accessesUnderRow hrows) ha hw (Access.off_word ho.not_word)
  obtain ⟨e, he, hcat, hroot, q, hq, hqa⟩ := selectedEntry hu hc (.inl ho)
  rw [hroot, formationStore, Store.root?_setRoot_self] at hq
  exact ⟨e, he, hcat, q, hq, hqa⟩

end Kernel
