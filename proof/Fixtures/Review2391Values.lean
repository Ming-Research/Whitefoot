import Fixtures.CellWriteValues
import Whitefoot.ConcurrencyProof.SourceCopyValues

namespace Review2391
open CellWriteValues Kernel Kernel.Varied
open Kernel.CellWriteValues Kernel.CellDelivery

-- Put an unsigned byte in a 64-bit cell, then restore its original value.
def repairTail : Row Nat := .write target (value 0) (.finish (.goto 0))
def byte : Held := .owned (.int 8 false 7)
def corrupt : Row Nat := .write target byte repairTail
def midBad := initial.setRoot target.root (some byte)

example : execRow {} corrupt initial [] = .ok initial [record, record] (.goto 0) := rfl
theorem badAt : At {} corrupt initial initial [record, record] (.goto 0) 0 target (some byte) :=
  ⟨corrupt, initial, [], access, [record], repairTail, midBad, .entry, rfl,
    .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

example {F : Family} (law : F.Lawful (CellTy.Values (.int 64 false)))
    (mark : ∀ v, F = .mark v → CellTy.Values (.int 64 false) v)
    (old : F.Holds (CellTy.Values (.int 64 false)) (initial.get? target)) :
    ¬ Classifies {} corrupt initial target F (CellTy.Values (.int 64 false)) := by
  intro c
  obtain ⟨_, _, _, _, _, _, _, eq, typed⟩ := badAt.typed repeated law mark old c
  cases eq
  cases typed

-- The projection in repeatedStep admits no changes for this same execution.
example : FrameStep.Edits (fun p w => FrameStep.WrittenAt [issued, issued] p w ∧
    (p = target → ∃ v, w = some (.owned v) ∧ CellTy.Values (.int 64 false) v))
    target.root initial initial := .refl

-- An intervening refBind really costs a slot.
def refFirst : Row Nat := .write other (.ref target) second
def savedRef := initial.setRoot other.root (some (.ref target))
def wroteRef : Access := { kind := .write, place := other }
def records := RowEvent.ofWrite wroteRef other (.ref target)
def refEnd := savedRef.setRoot target.root (some (value 2))

theorem afterRef : At {} refFirst initial refEnd (records ++ [record]) (.goto 0) 2 target (some (value 2)) := by
  have first : RowAdvance {} refFirst initial wroteRef records second savedRef := .write rfl rfl rfl
  exact ⟨second, savedRef, records, access, [record], .finish (.goto 0), refEnd,
    .step .entry first, rfl, .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

example : ¬ Logged (records ++ [record]) [{issued with kind := .access wroteRef}, issued] := by
  intro log
  obtain ⟨_, _, absent, _⟩ := afterRef.logged log
  cases absent

-- Distinguish the operation row from an alternative producing identical trace and stores.
def U (v : Owned) := CellTy.Values (.int 8 false) v
def b (n : Int) : Owned := .int 8 false n
def op (x y : Owned) := (rowImax.eval .imax [] [x, y]).getD x
def ev := tableOperation "imax" []
def temp := Place.binding ([],0) "tmp"
def beforePut := operandStore.setRoot temp.root (some (.owned (b 7)))
def afterPut := beforePut.setRoot target.root (some (.owned (b 7)))
def alt : Row Held := .read other fun _ => .finish (.goto (.owned (b 2)))
def row (E : Row Held) : Row Nat := accRow true ev target E (displace id target temp (.goto 0))
def events := [accessAt .read target, accessAt .read other, accessAt .read target,
  accessAt .write temp, accessAt .write target]

theorem rule : Combines true ev op U :=
  combines_table (row := "imax") (o := .imax) (e := b 0) (t := .int 8 false) rfl rfl (fun _ => rfl) true

theorem originalRun : execRow {} (row readOther) operandStore [] = .ok afterPut events (.goto 0) := by
  simp only [row, accRow, ite_true, readOther, Operand.graft]
  rw [read_part (p := target) (v := b 7) rfl (by decide) (by decide),
      read_part (p := other) (v := b 1) rfl (by decide) (by decide)]
  change execRow {} (displace id target temp (.goto (0 : Nat)) (.owned (b 7))) operandStore
    [accessAt .read target, accessAt .read other] = _
  unfold displace
  rw [read_part (p := target) (v := b 7) rfl (by decide) (by decide)]
  rfl
example : execRow {} (row alt) operandStore [] = .ok afterPut events (.goto 0) := by
  simp only [row, accRow, ite_true, alt, Operand.graft]
  rw [read_part (p := target) (v := b 7) rfl (by decide) (by decide),
      read_part (p := other) (v := b 1) rfl (by decide) (by decide)]
  change execRow {} (displace id target temp (.goto (0 : Nat)) (.owned (b 7))) operandStore
    [accessAt .read target, accessAt .read other] = _
  unfold displace
  rw [read_part (p := target) (v := b 7) rfl (by decide) (by decide)]
  rfl

def witness (E : Row Held) (d : Owned) := Delivery {} operandStore afterPut events true ev E
  target target temp (b 7) d op U operandStore beforePut [accessAt .read other]

theorem swap : witness alt (b 2) := by
  refine ⟨?_, HasType.int _ _ _ (by decide), rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · unfold alt
    rw [read_part (p := other) (v := b 1) rfl (by decide) (by decide)]
    rfl
  · change U (b 7)
    exact HasType.int _ _ _ (by decide)
  · refine ⟨[accessAt .read target, accessAt .read other, accessAt .read target,
        accessAt .write temp], rfl, ?_⟩
    simp [RowEvent.accesses, accessAt]
    exact ⟨nofun, nofun, nofun, fun _ => by decide⟩

example : ¬ witness readOther (b 2) := fun h => wrongOperand _ _ h.operand
def assignment : Assignment := ⟨true, ev, readOther, target, target, temp, id⟩

theorem matchesOriginal : assignment.Matches {} (row readOther) (.goto 0) true ev
    readOther target target temp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

-- The same instruction premise is required by classification and by atEdit.
theorem wrongInstruction : ¬ assignment.Matches {} (row readOther) (.goto 0) true ev
    alt target target temp := by
  intro h
  apply wrongOperand operandStore [accessAt .read other]
  rw [show readOther = alt from h.1]
  exact swap.operand

-- Feeding zero to the old-value continuation distinguishes the rows
-- even though their actual executions with seven coincide.
def inspect : Row Nat → Option Held
  | .read _ k => match k (.owned (b 0)) with
    | .read _ l => match l (.owned (b 1)) with
      | .read _ j => match j (.owned (b 0)) with
        | .write _ _ (.write _ v _) => some v
        | _ => none
      | _ => none
    | _ => none
  | _ => none

theorem noSubstitution (a : Assignment) : ¬ a.Matches {} (row readOther) (.goto 0) true ev
    alt target target temp := by
  rintro ⟨_, _, _, _, _, _, _, eq⟩
  exact (by decide : some (Held.owned (b 1)) ≠ some (.owned (b 2))) (congrArg inspect eq)

theorem delivered : witness readOther (b 1) := by
  refine ⟨actualOperand, HasType.int _ _ _ (by decide), rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, swap.finalWrite, rfl⟩
  change U (b 7)
  exact HasType.int _ _ _ (by decide)

example : Classifies {} (row readOther) operandStore target (.op (b 0) op) U :=
  classifyOperation (spelling := "imax") originalRun matchesOriginal delivered rfl rule rfl

def wlast : Row Nat := .write target (.owned (b 7)) (.finish (.goto 0))
def wtemp : Row Nat := .write temp (.owned (b 7)) wlast
def reread : Row Nat := displace id target temp (.goto 0) (.owned (b 7))
def evalOther : Row Nat := Operand.graft (operated true ev (displace id target temp (.goto 0)) (.owned (b 7))) readOther
def rd (p : Place) : Access := {kind := .read, place := p}
def wr (p : Place) : Access := {kind := .write, place := p}

theorem originalAt : At {} (row readOther) operandStore afterPut events (.goto 0) 4 target (some (.owned (b 7))) := by
  have h1 : RowAdvance {} (row readOther) operandStore (rd target) [accessAt .read target] evalOther operandStore :=
    .read (v := .owned (b 7)) rfl (by decide) (by decide)
  have h2 : RowAdvance {} evalOther operandStore (rd other) [accessAt .read other] reread operandStore :=
    .read (v := .owned (b 1)) rfl (by decide) (by decide)
  have h3 : RowAdvance {} reread operandStore (rd target) [accessAt .read target] wtemp operandStore :=
    .read (v := .owned (b 7)) rfl (by decide) (by decide)
  have h4 : RowAdvance {} wtemp operandStore (wr temp) [accessAt .write temp] wlast beforePut :=
    .write rfl (by decide) rfl
  exact ⟨wlast, beforePut, _, wr target, [accessAt .write target], .finish (.goto 0), afterPut,
    .step (.step (.step (.step .entry h1) h2) h3) h4, rfl, .write rfl (by decide) rfl,
    rfl, rfl, rfl, rfl, rfl, nofun⟩

example : some (Held.owned (b 7)) = some (.owned (op (b 7) (b 2))) ∧ U (op (b 7) (b 2)) :=
  ⟨rfl, swap.resultType⟩

example : execRow {} assignment.operand operandStore [] =
    .ok operandStore [accessAt .read other] (.goto (.owned (b 1))) :=
  (Delivery.atEdit delivered matchesOriginal originalAt).2.2.2

example : ¬ ∃ mid es, execRow {} assignment.operand operandStore [] =
    .ok mid es (.goto (.owned (b 2))) := by
  rintro ⟨mid, es, run⟩
  exact wrongOperand mid es run
end Review2391
