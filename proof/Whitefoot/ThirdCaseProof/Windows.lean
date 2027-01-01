module

public import Whitefoot.ThirdCaseProof.Controls
public import Whitefoot.StampedRow

/-! Window records inspect the supplied parameters before a row and
the physical descriptor afterwards. Neither lookup, nor the list of
bindings in the waiting activation, depends on retained caller storage. -/

@[expose] public section

namespace Kernel.HeapCase

variable {start : EntryStart} {l : Linked} {m : M} {st : Strand Point}
  {f g : Frame Point} {stack : List (Frame Point)} {t : Store}

private theorem holders {a : ActId} (apart : Apart start a) (s : Store) :
    (retain start s).windowHolders a = s.windowHolders a := by
  simp only [Store.windowHolders, retain, List.filterMap_append]
  apply congrArg (List.map (Root.binding a))
  apply congrArg (List.mergeSort · (fun x y : String => decide (x ≤ y)))
  apply (show ∀ {xs ys : List String}, ys = [] → xs ++ ys = xs from
    fun {_ _} h => by rw [h, List.append_nil])
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨r,h⟩ mem
  cases r with
  | binding b x =>
    have ne : b ≠ a := by rintro rfl; exact apart x h mem
    simp [ne]
  | _ => rfl

def localApplication (base : Nat) (l : Linked) (s : Store) (st : Strand Point)
    (f g : Frame Point) : Bool :=
  (Code.windowEntry l.code f.point g.point).all (fun entry =>
    entry.2.1.all fun name => localRoot base (st.reached (Place.binding f.act name)).root) &&
  (windowApplication l.code s st f g).all (fun app =>
    app.2.1.all fun p => localRoot base p.root)

private theorem application_eq (args : start.args = []) {s : Store}
    (ok : localApplication start.act.2 l s st f g = true) :
    windowApplication l.code (retain start s) st f g = windowApplication l.code s st f g := by
  have names := (Bool.and_eq_true_iff.mp ok).1
  unfold windowApplication
  cases e : Code.windowEntry l.code f.point g.point with
  | none => rfl
  | some entry =>
    obtain ⟨op, xs, direct⟩ := entry
    rw [e] at names
    change xs.all (fun name => localRoot start.act.2 (st.reached (Place.binding f.act name)).root) = true at names
    have same : xs.mapM (windowOperand (retain start s) st f.act op) =
        xs.mapM (windowOperand s st f.act op) := by
      clear e
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at names
        obtain ⟨head, tail⟩ := names
        have read := local_get args (p := st.reached (Place.binding f.act x)) head s
        have one : windowOperand (retain start s) st f.act op x = windowOperand s st f.act op x := by
          simp only [windowOperand, read]
        simp only [List.mapM_cons, ih tail, one]
    simp only [Option.bind_eq_bind, Option.bind_some, same]

private theorem changes_eq (args : start.args = []) (st : Strand Point) (t : Store)
    {ps : List Place} (ok : ps.all (fun p => localRoot start.act.2 p.root) = true) :
    ps.filterMap (windowChange (retain start t) st) = ps.filterMap (windowChange t st) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have word (i : Nat) := local_get args (p := { p with path := p.path ++ [i] }) ok.1 t
    have changeEq : windowChange (retain start t) st p = windowChange t st p := by
      simp only [windowChange, Store.windowExtent, word]
    rw [List.filterMap_cons, List.filterMap_cons, changeEq, ih ok.2]

/-- The scan checks the actual stack: at most one waiting frame, both
frames on the entry strand, with no pending changes from members. -/
def localWindows (base : Nat) (l : Linked) (m : M) (st : Strand Point)
    (f : Frame Point) : List (Frame Point) → Bool
  | [] => true
  | [g] => m.memberWindows.isEmpty && st.id.isEmpty && !st.member &&
      f.origin.isEmpty && g.origin.isEmpty && decide (base ≤ g.act.2) &&
      localApplication base l m.store st f g
  | _ => false

private theorem published_eq (start : EntryStart) (m : M) (st : Strand Point)
    (t : Store) (g : Frame Point) (ctl : Control Point) (raw : Option WindowBoundary)
    (pending : m.memberWindows = []) (apart : Apart start g.act) :
    publishedWindow (extend start m).windowMember ((extend start m).liveWindows st.id)
      (retain start m.store).windowHolders m.memberWindows (windowChange (retain start t) st)
      [] [g] ctl raw =
    publishedWindow m.windowMember (m.liveWindows st.id) m.store.windowHolders m.memberWindows
      (windowChange t st) [] [g] ctl raw := by
  cases h : ctl.returnsWindow <;>
    simp [publishedWindow, h, pending, launchCallers, holders apart]

theorem extend_windows (args : start.args = [])
    (ok : localWindows start.act.2 l m st f stack = true) (t : Store) (ctl : Control Point) :
    windowBoundary l.code (retain start m.store) (retain start t) st f stack ctl =
      windowBoundary l.code m.store t st f stack ctl ∧
    rowStamp l.code (extend start m) (retain start t) st f stack ctl =
      rowStamp l.code m t st f stack ctl := by
  match stack with
  | [] => simp [windowBoundary_sole, rowStamp_sole]
  | [g] =>
    simp only [localWindows, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
      decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨pending, id⟩, member⟩, origin⟩, caller⟩, newer⟩, app⟩ := ok
    have apart := apart_of_entry args (a := g.act) newer
    have same := application_eq args app
    have operands := (Bool.and_eq_true_iff.mp app).2
    have raw : windowBoundary l.code (retain start m.store) (retain start t) st f [g] ctl =
        windowBoundary l.code m.store t st f [g] ctl := by
      have empty (s : Store) : s.windowStarter st.id st.member g.origin = none := by
        rw [id, member, caller]; rfl
      cases ha : windowApplication l.code m.store st f g with
      | none =>
        cases ctl <;> simp only [windowBoundary, same, ha, empty, holders apart,
          Option.toList_none, List.flatMap_nil]
      | some a =>
        obtain ⟨op, ps, direct⟩ := a
        rw [ha] at operands
        have changes := changes_eq args st t (ps := ps) operands
        cases ctl <;> simp only [windowBoundary, same, ha, empty, holders apart, changes,
          Option.toList_none, List.flatMap_nil]
    refine ⟨raw, ?_⟩
    unfold rowStamp
    rw [show (extend start m).store = retain start m.store from rfl, raw,
      show (extend start m).memberWindows = m.memberWindows from rfl, origin]
    dsimp only
    rw [published_eq start m st t g ctl _ pending apart]
  | _ :: _ :: _ => cases ok

end Kernel.HeapCase
