import Fixtures.CellSiblings
import Fixtures.VacantCell
import Whitefoot.ConcurrencyProof.PartRows
import Whitefoot.ConcurrencyProof.OrderedMembers

/-! # The operand changes a sibling, then reads the changed value -/

namespace Probe.FieldRows
open Kernel Kernel.Varied Probe.ElementCells SiblingRead

def tmp := v ([1], 0) "old"
def varied (p : Place) := p = count ∨ p = tmp
def first : Store := { acts := [([], 0), ([1], 0)], roots := [(count.root, .owned (arr [5, 1]))] }
def starts : Bool → Store
  | false => first
  | true => (first.put count (some (.owned (u8 9)))).getD first

def operand : Row Held :=
  .write other (.owned (u8 2)) (.read other fun h => .finish (.goto h))

def log := [accessAt .write other, accessAt .read other]

theorem operand_run : execRow {} operand first [] =
    .ok ((first.put other (some (.owned (u8 2)))).getD first) log (.goto (.owned (u8 2))) := by
  unfold operand
  rw [execRow]
  change execRow {} (.read other fun h => .finish (.goto h))
    ((first.put other (some (.owned (u8 2)))).getD first) [accessAt .write other] = _
  rw [execRow]
  rfl

theorem free : ∀ a ∈ RowEvent.accesses log, Separate varied a.place := by
  intro a ha
  change a ∈ [({kind := .write, place := other} : Access), {kind := .read, place := other}] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> rintro _ (rfl | rfl) <;> rfl

def eval (left : Bool) : List Owned → Except String Owned
  | [x, y] => .ok (if left then add x y else add y x)
  | _ => .error "arity"

theorem combines_add (left : Bool) : Combines left (eval left) add (fun _ => True) := by
  refine ⟨by intros; trivial, ?_⟩
  intro u d _ _
  cases left <;> rfl

def old (i : Bool) := u8 (if i then 9 else 5)

theorem stores : PartStores varied false starts := by
  intro i
  cases i
  · exact fun _ _ => .refl _ _
  · exact Outside.changed (s := first) (p := count) (w := some (.owned (u8 9))) (.inl rfl) rfl

theorem both_orders (left : Bool) :
    ∃ out : Bool → Store, (∀ i, execRow {}
      (accRow left (eval left) count operand (displace id count tmp (.goto ()))) (starts i) [] =
        .ok (out i) (((operandEvents left count log ++ [accessAt .read count]) ++
          [accessAt .write tmp]) ++ [accessAt .write count]) (.goto ())) ∧
      PartStores varied false out ∧
      Change (fun _ => True) (.op (u8 0) add) (fun i => (starts i).get? count) (fun i => (out i).get? count) ∧
      Keeps.Holds add (fun _ => True) .varied (fun i => (out i).get? count) (fun i => (out i).get? tmp) := by
  obtain ⟨out, runs, same, changes, kept, _⟩ := stores.accumulate
    (r := {}) (e := u8 0) (u := old) (p := count) (q := tmp) (x := count) (o := tmp) (hold := id)
    (.inl rfl) (.inr rfl) rfl rfl rfl (fun _ => rfl)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (fun _ => trivial)
    (combines_add left) trivial operand_run free
    (by intro i; cases i <;> exact ⟨rfl, rfl⟩)
    (by intro i; cases i <;> exact ⟨rfl, rfl⟩) (.goto ())
  exact ⟨out, runs, same, changes, kept⟩

-- Both starts must retain the sibling update, and return the displaced
-- value to the activation that will be dropped.
def expected (i : Bool) : Store :=
  let s := ((starts i).put other (some (.owned (u8 2)))).getD first
  let t := s.setRoot tmp.root (some (.owned (old i)))
  (t.put count (some (.owned (add (old i) (u8 2))))).getD first

theorem checked (i : Bool) : execRow {}
    (accRow true (eval true) count operand (displace id count tmp (.goto ()))) (starts i) [] =
    .ok (expected i) [accessAt .read count, accessAt .write other, accessAt .read other,
      accessAt .read count, accessAt .write tmp, accessAt .write count] (.goto ()) := by
  have go : execRow {} operand (starts i) [accessAt .read count] =
      .ok (((starts i).put other (some (.owned (u8 2)))).getD first)
        (accessAt .read count :: log) (.goto (.owned (u8 2))) := by
    have put : (starts i).put other (some (.owned (u8 2))) =
        some (((starts i).put other (some (.owned (u8 2)))).getD first) := by cases i <;> rfl
    unfold operand
    rw [write_part (p := other) rfl (by cases i <;> exact ⟨rfl, rfl⟩) put, execRow]
    cases i <;> rfl
  unfold accRow
  simp only [↓reduceIte]
  rw [read_part (p := count) (v := old i) rfl (by cases i <;> rfl) (by cases i <;> rfl),
    List.nil_append, Operand.execRow_graft go, operated_run ((combines_add true).value (old i) (u8 2) trivial trivial)]
  have save (a : Store) : a.put tmp (some (.owned (old i))) = some (a.setRoot tmp.root (some (.owned (old i)))) := rfl
  unfold displace
  simp only [id_eq]
  rw [read_part (p := count) (v := old i) rfl (by cases i <;> rfl) (by cases i <;> rfl),
    write_part (p := tmp) rfl (by cases i <;> exact ⟨rfl, rfl⟩) (save _)]
  cases i <;> rw [execRow] <;> rfl

example (i : Bool) : (expected i).get? count = some (.owned (u8 (if i then 11 else 7))) ∧
    (expected i).get? other = some (.owned (u8 2)) ∧ (expected i).get? tmp = some (.owned (old i)) ∧
    ((expected i).dropActivation ([1], 0)).get? tmp = none ∧
    ((expected i).dropActivation ([1], 0)).get? count = (expected i).get? count := by
  cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example : ¬ Separate varied tmp ∧ ¬ Separate varied count := by
  exact ⟨fun h => Bool.noConfusion (show true = false from h tmp (.inr rfl)),
    fun h => Bool.noConfusion (show true = false from h count (.inl rfl))⟩

example (m : Machine Pt) (o y : StrandId) (k : Nat) :
    ¬ OrderedMember m (inOrderMembers m o (m.counts o).sites 0 []).1 o y k := by
  simp [OrderedMember.iff_entry]

example (m : Machine Pt) :
    OrderedMember m (inOrderMembers m [2] (m.counts [2]).sites 0 [((0,0), []), ((0,1), [])]).1
      [2] [2, (m.counts [2]).started + 1] 1 := by
  rw [OrderedMember.iff_entry]
  exact ⟨by decide, rfl⟩

-- Even a silent step past the first ready frame cannot supply the entry.
example {m n : Machine Pt} {s : StrandId} {st : Strand Pt} {c : Script} {env : Env}
    (ready : m.strand? s = some st) (clear : st.pending = []) (different : m ≠ n) :
    ¬ BeforeMember c env s st.frames m n := by
  intro h
  cases h with
  | here => exact different rfl
  | earlier _ _ _ _ _ above atS stack more _ _ =>
    cases Option.some.inj (ready.symm.trans atS)
    have len := congrArg List.length stack
    rw [List.length_append] at len
    have empty : above = [] := List.length_eq_zero_iff.mp (by omega)
    exact more.elim (fun h => h empty) (fun h => h clear)

end Probe.FieldRows

namespace Probe.LaterEntry
open Kernel

-- The two bodies have distinct entry points. The first returns immediately,
-- so the second frame becomes ready exactly one step after the launch.
def code : Script := ⟨[
  [fun _ => .finish (.overlap [((1, 0), []), ((2, 0), [])] [] (0, 1)),
   fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])],
  [fun _ => .finish (.ret [])]]⟩

def env := ({} : Env).inOrder
def initial : Machine Pt := Machine.start code
def launched := (stepBy code env initial []).getD initial
def ready := (stepBy code env launched []).getD launched

def first : Frame Pt := {point := (1, 0), act := ([0], 0), origin := [0]}
def second : Frame Pt := {point := (2, 0), act := ([1], 0), origin := [1]}
def caller : Frame Pt := {point := (0, 1), act := ([], 0), origin := []}

theorem second_entry :
    stepBy code env initial [] = some launched ∧
    OrderedMember initial launched [] second.origin 1 ∧
    stepBy code env launched [] = some ready ∧
    BeforeMember code env [] [second, caller] launched ready := by
  have returned : stepBy code env launched [] = some ready := rfl
  refine ⟨rfl, rfl, returned, .earlier launched ready ready (.strand [])
    {id := [], frames := [first, second, caller], steps := 1} [first]
    rfl rfl (.inl (by simp)) returned ?_⟩
  exact .here ready {id := [], frames := [second, caller], steps := 2} rfl rfl rfl rfl

end Probe.LaterEntry
