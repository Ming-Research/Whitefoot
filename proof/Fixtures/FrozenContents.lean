import Fixtures.Examples
import Fixtures.Lowering
import Whitefoot.OwnProofs.Common
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.Store

/-!
# The value of a frozen object in the ownership analysis (#2121)

A program reads the value of a frozen object without an atomic statement
[EXEC-2, SHARE-1]. Each program below makes such a read and runs to its end on
the machine: directly, through a reference to a part of the value, and through
a second handle that lies in the value. No ownership program describes the step
that makes the read (`contents_unnamed`): every root of a chapter 7 path
(`SRoot`) selects a binding, a constant or a shared object's state, or what a
reference parameter was passed (`selected_object`), and no step crosses from a
handle into the object it names.
-/

namespace Probe.FrozenContents

open Kernel Probe

/-- The root of a frozen object's value. -/
def objectRoot : Root → Bool
  | .frozen _ => true
  | _ => false

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

/-- A location that selects a place in a frozen value starts at a
reference parameter whose entry binding holds something. -/
theorem selected_object {l : Loc Ty} {a : Place} (nd : l.known.hasDeref = false)
    (hc : concretizesB tc val st act l a = true) (ho : objectRoot a.root = true) :
    ∃ x, l.known.root = .refParam x ∧ st.root? (.binding act (entryName x)) ≠ none := by
  obtain ⟨r, hr, hra⟩ := rootCovers nd hc
  have same := (ov_covers_iff.mp hra).1
  rw [same] at ho
  generalize l.known.root = root at hr ⊢
  cases root with
  | refParam x =>
    refine ⟨x, rfl, fun none' => ?_⟩
    simp only [rootSel, none'] at hr
    exact ov_reach_none hr
  | binding x =>
    rw [ov_reach_one.mp hr] at ho
    simp [objectRoot, Place.binding] at ho
  | constant c =>
    rw [ov_reach_one.mp hr] at ho
    simp [objectRoot] at ho
  | state x =>
    simp only [rootSel] at hr
    split at hr
    · rw [ov_reach_one.mp hr] at ho
      simp [objectRoot] at ho
    · exact (ov_reach_none hr).elim

end

section
variable {C P : Type} [Code C P]

/-- Whether the root context's next row, in a store that holds no binding
passed on entry, makes an access into a frozen value. -/
def contentStep (c : C) (m : Machine P) : Bool :=
  match m.strand? [] with
  | some st =>
    match st.frames with
    | f :: _ =>
      m.store.roots.all (fun (r, _) => match r with
        | .binding _ x => x.toList.head? != some '$'
        | _ => true) &&
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ evs _ => (RowEvent.accesses evs).any fun a => objectRoot a.place.root
      | .stuck _ => false
    | [] => false
  | none => false

/-- The first machine on the root context's steps whose next row does so. -/
def contentAt (c : C) : Nat → Machine P → Option (Machine P)
  | 0, _ => none
  | k + 1, m => if contentStep c m then some m else (stepAt c {} m (.strand [])).bind (contentAt c k)

theorem noEntry {st : Store} {act : ActId}
    (h : (st.roots.all fun (r, _) => match r with
      | .binding _ x => x.toList.head? != some '$'
      | _ => true) = true) (x : String) : st.root? (.binding act (entryName x)) = none := by
  unfold Store.root?
  cases hf : st.roots.find? (·.1 == .binding act (entryName x)) with
  | none => rfl
  | some p =>
    exfalso
    have hr := List.find?_some hf
    have hm := List.all_eq_true.mp h p (List.mem_of_find?_eq_some hf)
    obtain ⟨r, w⟩ := p
    have hr : r = .binding act (entryName x) := by simpa using hr
    subst hr
    have name : entryName x = "$in" ++ x := by simp [entryName, toString]
    have first : (entryName x).toList.head? = some '$' := by
      rw [name, String.toList_append]
      rfl
    have hm : ((entryName x).toList.head? != some '$') = true := hm
    rw [first] at hm
    exact absurd hm (by decide)

/-- No node of a program whose accesses its rows cover realizes a step that
reads the value of a frozen object, under any type cells, derivation, node map and valuation. -/
theorem contents_unnamed {Ty : Type} [DecidableEq Ty] {c : C} {m : Machine P} {st : Strand P} {f : Frame P}
    {rest : List (Frame P)} (hs : m.strand? [] = some st) (hf : st.frames = f :: rest)
    (h : contentStep c m = true) (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (nodeOf : P → Option (Nat × Nat)) (val : Valuation) (fn j : Nat) (before : Nat → Option Store)
    (hr : rowsCover tc pr prog = true) :
    stepRealizes tc val prog nodeOf pr fn j m.store f.act before st.frames
      (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = false := by
  apply Bool.eq_false_iff.mpr
  intro hreal
  simp only [contentStep, hs, hf, Bool.and_eq_true] at h
  obtain ⟨hroots, h⟩ := h
  split at h
  · rename_i store evs ctl hrow
    rw [hrow] at hreal
    obtain ⟨cx, st0, node, hn, hacts, _⟩ := stepRealizes_ok hreal
    unfold stepActs at hacts
    simp only [Bool.and_eq_true] at hacts
    obtain ⟨a, ha, ho⟩ := List.any_eq_true.mp h
    obtain ⟨s, hsa, now, hmatch⟩ := BinderSet.accessesMatch_mem hacts.1.2 a ha
    unfold accessMatches at hmatch
    simp only [Bool.and_eq_true] at hmatch
    obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp hmatch.2
    have under := List.all_eq_true.mp (List.all_eq_true.mp (nodeAccessesUnderRow hn hr) s hsa) l hl
    unfold underRow at under
    have nd : l.known.hasDeref = false := by
      simpa using (Bool.and_eq_true_iff.mp under).1
    simp only [Bool.and_eq_true] at hm
    obtain ⟨x, hx, held⟩ := selected_object nd hm.1 ho
    apply held
    rw [hx]
    simp only [formationStore]
    rw [Store.root?_setRoot_self]
    exact noEntry hroots x
  · cases h

end

/-- `f = frozen_new(7); x = f.inner`: a read of the frozen value. -/
def readsFrozen : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ fun x =>
      .write (v a "x") x (.finish (.goto (0, 2)))),
    fun a => .read (v a "x") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.scopeExit ["f", "x"] [(v a "f", Owned.handles)] (0, if n == 7 then 3 else 4))
      | _ => .outside "not a u8",
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- `f = frozen_new(Pair(3, 7)); r = &f.inner.second; x = r^`: a read through a
reference to a part of the frozen value. -/
def readsThroughReference : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (.agg false 0 (.full (u8 3) (.full (u8 7) .nil))) (v a "f") (0, 1)),
    fun a => .read (v a "f") (handleOf fun o => .write (v a "r") (.ref ⟨.frozen o, [1]⟩) (.finish (.goto (0, 2)))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p fun x => .write (v a "x") x (.finish (.goto (0, 3)))
      | _ => .outside "not a reference",
    fun a => .read (v a "x") fun x =>
      .finish (.scopeExit ["f", "r", "x"] [(v a "f", Owned.handles)] (0, if x == .owned (u8 7) then 4 else 5)),
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- `g = frozen_new(7); f = frozen_new(move g); x = f.inner.inner`: a read
through a handle that lies in a frozen value. -/
def readsNested : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "g") (0, 1)),
    fun a => .consume (v a "g") fun g =>
      match g with
      | .owned g => .finish (.create .frozen Owned.handles g (v a "f") (0, 2))
      | _ => .outside "not a handle",
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ (handleOf fun i =>
      .read ⟨.frozen i, []⟩ fun x => .write (v a "x") x (.finish (.goto (0, 3))))),
    fun a => .read (v a "x") fun x =>
      .finish (.scopeExit ["g", "f", "x"] [(v a "f", Owned.handles)] (0, if x == .owned (u8 7) then 4 else 5)),
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- The contrast: the same frame reads its own binding. -/
def readsBinding : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .read (v a "x") fun _ => .finish (.goto (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

-- Each program runs to its end, and each but the contrast reaches such a step.
#guard [readsFrozen, readsThroughReference, readsNested, readsBinding].all fun c => exitOf (run c) == some 0
#guard [readsFrozen, readsThroughReference, readsNested].all fun c => (contentAt c 8 (Machine.start c)).isSome
#guard (contentAt readsBinding 8 (Machine.start readsBinding)).isNone

end Probe.FrozenContents
