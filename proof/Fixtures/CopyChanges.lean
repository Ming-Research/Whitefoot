import Fixtures.FieldRows
import Whitefoot.ConcurrencyProof.PartSteps

/-! # Different sparse defaults and a result retained across steps -/
namespace Probe.CopyChanges
open Kernel Kernel.Varied Probe.ElementCells Probe.VacantCell

def y : StrandId := [1]
def cell := elems (.op (u8 0) add) (a := ([], 0))
def part (n : Nat) : CellPart := ⟨0, [n, 0], below h [n], .op (u8 0) add⟩
def D := copiesAt [cell] y (fun _ => byte)

theorem listed (n : Nat) : (part n).In [cell] :=
  ⟨cell, rfl, rfl, rfl, n, by simp [Elements.takes, Elements.free, Elements.decode, Elements.code], rfl, rfl⟩

theorem all_parts (x : CellPart) (hx : x.In [cell]) : ∃ n, x = part n := by
  obtain ⟨c, eq, _, family, loc⟩ := hx
  obtain ⟨i, sub, p, f⟩ := x
  change [cell][i]? = some c at eq
  cases i with
  | succ => simp at eq
  | zero =>
    cases Option.some.inj eq
    change f = cell.family at family
    subst f
    obtain ⟨n, _, path, shape⟩ := loc
    change p = _ at path
    change sub = _ at shape
    subst p sub
    exact ⟨n, rfl⟩

def fill (i : Bool) : Int := if i then 9 else 4
def start (i : Bool) : Machine Unit := { store := {
  acts := [(y, 0)], roots := [((copyPlace (y, 0) 0).root,
    .owned (.keyed (.nil (.filled (.int 8 false (fill i))))))] } }

theorem laws (x : CellPart) (hx : x.In [cell]) : x.family.Lawful byte := by
  obtain ⟨n, rfl⟩ := all_parts x hx
  exact law

theorem default_at (n : Nat) (i : Bool) :
    D.read (part n) start i = some (.owned (u8 (fill i))) := by
  have root : (start i).store.root? (copyPlace (y, 0) 0).root =
      some (.owned (.keyed (.nil (.filled (.int 8 false (fill i)))))) := rfl
  change (start i).store.get? ⟨(copyPlace (y, 0) 0).root, [n, 0]⟩ = _
  rw [CopyEntries.get_payload root]
  simp only [Sparse.get, Sparse.find?, Sparse.unpack]
  rfl

theorem initial : Progress D id false start start := by
  refine ⟨fun x hx => shared_start (laws x hx) _ ?_, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨n, rfl⟩ := all_parts x hx
  intro i
  change (part n).family.Starts byte (D.read (part n) start i)
  rw [default_at]
  cases i
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩

def write (m : Bool → Machine Unit) (n : Nat) (d : Int) (i : Bool) : Machine Unit :=
  let s := (m i).store
  let p := (part n).copy (y, 0)
  let old := match s.get? p with
    | some (.owned u) => u
    | _ => .unit
  {m i with store := (s.put p (some (.owned (add old (u8 d))))).getD s}

theorem advance {m : Bool → Machine Unit} (prev : Progress D id false start m)
    (n d : Nat) (small : d < 256)
    (can : ∀ i, (m i).store.placeExists ((part n).copy (y, 0)) = true ∧
      (m i).store.selectsEntry ((part n).copy (y, 0)) = none) :
    Progress D id false start (write m n d) := by
  let p := (part n).copy (y, 0)
  have old (i : Bool) : ∃ u, (m i).store.get? p = some (.owned u) := by
    obtain ⟨c, _, each⟩ := prev.shared _ (listed n)
    obtain ⟨u, _, _, val⟩ := each i
    exact ⟨add u c, val⟩
  obtain ⟨v, val⟩ := Classical.axiomOfChoice old
  refine prev.copyWrite laws (listed n) (w := fun i => some (.owned (add (v i) (u8 d)))) ?_
    (.add (u8 d) ⟨d, small, rfl⟩ (fun i => ⟨v i, val i, rfl⟩))
  intro i
  obtain ⟨a, put⟩ := StorePut.putDefined (x := some (add (v i) (u8 d))) (can i).1
    (by intro w _; simp [Store.takesAt, (can i).2])
  have read : (m i).store.get? ((part n).copy (y, 0)) = some (.owned (v i)) := val i
  simp only [Option.map] at put
  simp only [write, read, put]
  rfl

def once := write start 0 1
def twice := write once 2 2
def last := write twice 2 4

theorem changed : Progress D id false start last := by
  have a := advance initial 0 1 (by decide) (by intro i; cases i <;> exact ⟨rfl, rfl⟩)
  have b := advance a 2 2 (by decide) (by intro i; cases i <;> exact ⟨rfl, rfl⟩)
  exact advance b 2 4 (by decide) (by intro i; cases i <;> exact ⟨rfl, rfl⟩)

example (n : Nat) : (part n).family.Leaves byte (some (.owned (u8 4))) (some (.owned (u8 9)))
    (D.read (part n) last false) (D.read (part n) last true) := by
  have leaves := changed.leaves _ (listed n) false true
  change (part n).family.Leaves byte (D.read (part n) start false) (D.read (part n) start true)
    (D.read (part n) last false) (D.read (part n) last true) at leaves
  rw [default_at, default_at] at leaves
  exact leaves

example : D.read (part 2) last false = some (.owned (u8 10)) ∧
    D.read (part 2) last true = some (.owned (u8 15)) ∧
    D.read (part 1) last false = some (.owned (u8 4)) ∧
    D.read (part 1) last true = some (.owned (u8 9)) := ⟨rfl, rfl, rfl, rfl⟩

example : ¬ Separate (fun q => ∃ x, D.listed x ∧ q = D.addr x) (D.addr (part 2)) := by
  intro sep
  have bad := sep _ ⟨part 2, listed 2, rfl⟩
  exact Bool.noConfusion (show true = false from bad)

end Probe.CopyChanges

namespace Probe.CopyChanges
open Kernel Kernel.Varied Probe.ElementCells Probe.VacantCell

def copyRoot := (copyPlace (y, 0) 0).root

def site : MemberSite Unit := {
  before := {}, starter := {id := [], frames := []}, frame := {point := (), act := ([], 0), origin := []}
  entries := [((), [])], cells := [cell], next := (), store := {}
  start := { store := ({acts := [(y, 0)]} : Store).setRoot copyRoot cell.initialCopy } }

theorem admits (s : Store)
    (form : s = site.start.store ∨ ∃ init : Nat → Option Held, s = (List.range site.cells.length).foldl
      (fun st i => st.setRoot (copyPlace (y, 0) i).root (init i)) site.start.store)
    (v : Int) (typed : byte (u8 v)) (live : s.rootExists copyRoot = true)
    (root : s.root? copyRoot = some (.owned (.keyed (.nil (.filled (.int 8 false v)))))) :
    site.CopyStarts (fun _ => byte) y s := by
  refine ⟨form, fun x hx => ?_⟩
  obtain ⟨n, rfl⟩ := all_parts x hx
  have parent : s.get? ⟨copyRoot, [n]⟩ = some (.owned (.agg false 1 (.full (u8 v) .nil))) := by
    rw [CopyEntries.get_entry root]
    simp only [Sparse.get, Sparse.find?, Sparse.unpack]
    rfl
  have read : s.get? ((part n).copy (y, 0)) = some (.owned (u8 v)) := by
    change s.get? ⟨copyRoot, [n, 0]⟩ = _
    rw [CopyEntries.get_payload root]
    simp only [Sparse.get, Sparse.find?, Sparse.unpack]
    rfl
  dsimp only
  rw [read]
  refine ⟨typed, .inr ⟨_, rfl, typed⟩, .inr ⟨?_, ?_⟩⟩
  · exact StorePut.slotExists (i := 0) live parent (Nat.lt_succ_self 0)
  · change keyedRead (s.get? ⟨copyRoot, [n]⟩) = none
    rw [parent]
    rfl

example : site.CopyStarts (fun _ => byte) y site.start.store :=
  admits _ (.inl rfl) 0 ⟨0, by decide, rfl⟩ rfl rfl

example (i : Bool) : site.CopyStarts (fun _ => byte) y (start i).store := by
  refine admits _ (.inr ⟨fun _ => some (.owned (.keyed (.nil (.filled (.int 8 false (fill i)))))), rfl⟩)
    (fill i) ?_ rfl rfl
  cases i
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩

end Probe.CopyChanges
