import Fixtures.CopyChanges
import Whitefoot.ConcurrencyProof.PartActions

/-! # Values saved across assignments and a scheduled member prefix -/

namespace Probe.SavedParts
open Kernel Kernel.Varied Probe.ElementCells SiblingRead Probe.FieldRows

def field : CellPart := ⟨0, [], count, .op (u8 0) add⟩
def D := orderedAt field VacantCell.byte
def value (i : Bool) := add (old i) (u8 2)
def saved (i : Bool) := (starts i).setRoot tmp.root (some (.owned (old i)))
def computed (i : Bool) := (saved i).setRoot tmp.root (some (.owned (value i)))
def assigned (i : Bool) := ((computed i).put count ((computed i).get? tmp)).getD (computed i)

theorem save_old (i : Bool) :
    execRow {} (.read count fun a => .write tmp a (.finish (.goto ()))) (starts i) [] =
      .ok (saved i) [accessAt .read count, accessAt .write tmp] (.goto ()) := by
  rw [read_part (p := count) (v := old i) rfl (by cases i <;> rfl) (by cases i <;> rfl), execRow]
  cases i <;> rfl

example : Saved D field .old tmp saved := by
  refine ⟨rfl, u8 0, add, rfl, fun i => ?_⟩
  cases i <;> rfl

theorem compute (i : Bool) :
    execRow {} (.read tmp fun a => match a with
      | .owned u => .write tmp (.owned (add u (u8 2))) (.finish (.goto ()))
      | _ => .outside "expected old value") (saved i) [] =
      .ok (computed i) [accessAt .read tmp, accessAt .write tmp] (.goto ()) := by
  rw [read_part (p := tmp) (v := old i) rfl (by cases i <;> rfl) (by cases i <;> rfl)]
  simp only [execRow]
  cases i <;> rfl

theorem result : Saved D field .result tmp computed := by
  refine ⟨rfl, u8 0, add, rfl, u8 2, ⟨2, by decide, rfl⟩, fun i => ⟨old i, ?_, ?_, ?_⟩⟩
  · cases i
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
  · cases i <;> rfl
  · cases i <;> rfl

theorem assign (i : Bool) :
    execRow {} (.read tmp fun a => .write count a (.finish (.goto ()))) (computed i) [] =
      .ok (assigned i) [accessAt .read tmp, accessAt .write count] (.goto ()) := by
  rw [read_part (p := tmp) (v := value i) rfl (by cases i <;> rfl) (by cases i <;> rfl), execRow]
  cases i <;> rfl

example : Change VacantCell.byte field.family (fun i => (computed i).get? count)
    (fun i => (assigned i).get? count) :=
  result.write (t := assigned) (op := add) (e := u8 0) rfl (by intro i; cases i <;> rfl)

-- A result that remains after the write is only typed. Treating it as
-- another use of the original old value would apply the increment twice.
example : Saved D field .varied tmp assigned ∧ ¬ Saved D field .old tmp computed := by
  constructor
  · refine ⟨rfl, u8 0, add, rfl, fun i => ⟨value i, ?_, ?_⟩⟩
    · cases i
      · exact ⟨7, by decide, rfl⟩
      · exact ⟨11, by decide, rfl⟩
    · cases i <;> rfl
  · rintro ⟨_, e, op, eq, kept⟩
    have wrong := kept false
    change some (Held.owned (u8 7)) = some (.owned (u8 5)) at wrong
    cases wrong

example (i : Bool) : ((assigned i).dropActivation ([1], 0)).get? tmp = none ∧
    ((assigned i).dropActivation ([1], 0)).get? count = some (.owned (value i)) := by
  cases i <;> exact ⟨rfl, rfl⟩

end Probe.SavedParts

namespace Probe.ScheduledPart
open Kernel Kernel.Varied Probe.Concurrency

def whole : CellPart := ⟨0, [], v ([], 0) "mark", .mark (u8 7)⟩
def start (i : Option Bool) : Machine Pt := { strands := [VacantCell.member], store := {
  acts := [VacantCell.act, ([], 0)], roots := if i = some true then [(whole.cell.root, .owned (u8 7))] else [] } }
def code : Script := ⟨[[], [fun a => .finish (.host "read" [] false (v a "x") [] (1, 1)),
  fun _ => .outside "past the compared prefix"]]⟩
def after (i : Option Bool) :=
  match stepStrand code memberOrder.inOrder (start i) [] with
  | .next n _ => n
  | _ => start i
def inside (m : Machine Pt) : Prop := m.strands = [VacantCell.member]
def D := orderedAt whole VacantCell.byte

theorem raw (i : Option Bool) :
    stepStrand code memberOrder.inOrder (start i) [] = .next (after i) [.host] := by
  rcases i with _ | (_ | _) <;> rfl

example : stepInTurn memberOrder.inOrder (start none) [] [.host, .host] = false ∧
    stepInTurn memberOrder.inOrder (start none) [] [.host] = true ∧
    (after none).hostDone = 0 ∧ (commit (after none) [.host]).hostDone = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem prefix_run : Progress D some none start after := by
  refine (single (c := code) (env := memberOrder.inOrder) (s := []) (inside := inside)
    (D := D) (idx := some) (base := none) (start := start) (n := after)
    (by rintro _ rfl; exact True.intro) (by rintro _ rfl _; exact True.intro)
    ?_ rfl ?_ ?_ raw ?_ ?_ ?_ false rfl).2
  · exact fun _ _ eq same => eq.trans same
  · rintro (_ | (_ | _)) <;> rfl
  · intro st o hd seen next atS
    change some VacantCell.member = some st at atS
    cases atS
    intro mode
    cases mode
  · rintro (_ | (_ | _)) <;> rfl
  · intro eq
    have steps := congrArg (fun xs : List (Strand Pt) => xs.map (·.steps)) eq
    change [1] = [0] at steps
    contradiction
  · rintro _ rfl
    have same : D.read whole after = D.read whole start := by
      funext i
      rcases i with _ | (_ | _) <;> rfl
    rw [same]
    exact .same

example : whole.family.Leaves VacantCell.byte none (some (.owned (u8 7))) none (some (.owned (u8 7))) :=
  prefix_run.leaves whole rfl false true

#print axioms Kernel.Varied.Comparison.ordered
#print axioms Kernel.Varied.Comparison.solo
#print axioms Kernel.Varied.PartStores.accumulate
#print axioms Kernel.Varied.PartSteps.row
#print axioms Kernel.Varied.Progress.copyWrite
#print axioms Kernel.Varied.Outside.select
#print axioms Kernel.OrderedMember.installed
#print axioms Kernel.MemberSite.CopyStarts.put
#print axioms Kernel.Varied.RowChange.step
#print axioms Kernel.Varied.RowChange.op
#print axioms prefix_run

end Probe.ScheduledPart
