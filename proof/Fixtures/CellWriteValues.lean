import Whitefoot.ConcurrencyProof.CellReturnValues
import Whitefoot.ConcurrencyProof.CellWriteback
import Fixtures.ElementCells

/-! # Access records and the contents left by a row [EXEC-3, PAR-4] -/

namespace CellWriteValues
open Kernel

def target := Place.binding ([], 0) "s"
def value (i : Int) : Held := .owned (.int 64 false i)
def initial : Store := { acts := [([], 0)], roots := [(target.root, value 0)] }

def twice : Row Nat :=
  .write target (value 1) (.write target (value 2) (.finish (.goto 0)))

def unchanged : Row Nat := .claim target (fun _ => none) (fun _ => .finish (.goto 0))

def changed : Row Nat := .claim target (fun _ => some (value 3)) (fun _ => .finish (.goto 0))

def observe (row : Row Nat) : Option (List (Option Held) × Option Held) :=
  match execRow {} row initial [] with
  | .ok t es _ =>
    some (es.filterMap (fun
      | .access a v => if a.writes && a.place == target then some v else none
      | _ => none), t.get? target)
  | .stuck _ => none

#guard observe twice == some ([none, none], some (value 2))
#guard observe unchanged == some ([none], some (value 0))
#guard observe changed == some ([some (value 3)], some (value 3))

def after (i : Int) : Store := initial.setRoot target.root (some (value i))
def access : Access := { kind := .write, place := target }
def record : RowEvent := .access access none
def second : Row Nat := .write target (value 2) (.finish (.goto 0))

theorem claimPut : ∃ w, Kernel.CellWriteValues.Installs changed initial
    { access with claim := true } w ∧ initial.put target w = some (after 3) ∧
    w = some (value 3) := by
  have move : RowAdvance {} changed initial { access with claim := true }
      [.access { access with claim := true } (some (value 3))] (.finish (.goto 0)) (after 3) :=
    .claim (old := value 0) (value := some (value 3)) rfl rfl rfl rfl rfl
  rcases Kernel.CellWriteValues.effect move with same | ⟨w, installed, put, _⟩
  · have different : (after 3).get? target ≠ initial.get? target := by decide
    exact (different (congrArg (fun s : Store => s.get? target) same)).elim
  · refine ⟨w, installed, put, ?_⟩
    obtain ⟨_, v, _, eq, hw⟩ := installed
    exact hw.trans (show some (value 3) = some v from eq).symm

theorem firstEdit : Kernel.CellWriteValues.At {} twice initial (after 2) [record, record]
    (.goto 0) 0 target (some (value 1)) :=
  ⟨twice, initial, [], access, [record], second, after 1, .entry, rfl,
    .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem secondEdit : Kernel.CellWriteValues.At {} twice initial (after 2) [record, record]
    (.goto 0) 1 target (some (value 2)) := by
  have first : RowAdvance {} twice initial access [record] second (after 1) := .write rfl rfl rfl
  exact ⟨second, after 1, [record], access, [record], .finish (.goto 0), after 2,
    .step .entry first, rfl, .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

def issued : Event := { strand := [], origin := [], kind := .access access }

theorem repeated : Kernel.CellWriteValues.Logged [record, record] [issued, issued] :=
  ⟨⟨none, [], none⟩, [], rfl⟩

theorem missingSecond : ¬ Kernel.CellWriteValues.Logged [record, record] [issued] := by
  intro log
  obtain ⟨_, _, found, _⟩ := secondEdit.logged log
  cases found

theorem shiftedSecond :
    ¬ Kernel.CellWriteValues.Logged [record, record] [issued, { issued with kind := .scopeEnd [] }, issued] := by
  intro log
  obtain ⟨e, a, found, kind, _⟩ := secondEdit.logged log
  change some { issued with kind := .scopeEnd [] } = some e at found
  cases found
  cases kind

theorem noEdit (w : Option Held) :
    ¬ Kernel.CellWriteValues.Installs unchanged initial { access with claim := true } w := by
  rintro ⟨_, _, _, impossible, _⟩
  cases impossible

theorem directMark :
    CellDelivery.FinalWrite target [record] ∧ (after 7).get? target = some (value 7) :=
  CellDelivery.mark (r := {}) (p := target) (s := initial) (finish := Control.goto (0 : Nat))
    (ctl := .goto 0) (v := .int 64 false 7) rfl rfl

theorem twoWrites : ¬ CellDelivery.FinalWrite target [record, record] := by
  intro one
  have wrong := one.installed firstEdit
  change some (value 1) = some (value 2) at wrong
  have different : some (value 1) ≠ some (value 2) := by decide
  exact different wrong

def child : Access := { access with place := ⟨target.root, [0]⟩ }
def takeOld : Access := { access with kind := .consume }

theorem childOnly : ¬ CellDelivery.Exact target [.access child none] := by
  intro exact_
  have eq := (exact_ child (List.mem_singleton_self _) rfl rfl).1
  cases congrArg Place.path eq

theorem consumed : ¬ CellDelivery.Exact target [.access takeOld none] := by
  intro exact_
  exact (exact_ takeOld (List.mem_singleton_self _) rfl rfl).2 rfl

def marked : CellPart := ⟨0, [], target, .mark (.int 64 false 7)⟩
def childAct : ActId := ([1], 0)
def waiting : Machine Nat := { store := { initial with acts := [([], 0), childAct] } }

def written : Machine Nat :=
  { waiting with store := waiting.store.setRoot (marked.copy childAct).root (some (value 7)) }

theorem writeback {n : Machine Nat} (run : reduceCell written [] {} [childAct] marked = .ok n) :
    written.store.put target (some (value 7)) = some n.store := by
  rcases Kernel.CellWriteValues.reduced (x := marked)
      (T := fun _ v => v = .int 64 false 7) (by rfl) run with
    ⟨_, absent, _⟩ | ⟨v, rfl, put⟩
  · change true = false at absent
    cases absent
  · exact put

#guard (match reduceCell written [] {} [childAct] marked with
  | .ok n => n.store.get? target
  | .error _ => none) == some (value 7)

#guard (match reduceCell waiting [] {} [childAct] marked with
  | .ok n => n.store.get? target
  | .error _ => none) == some (value 0)

theorem wrongWidth :
    ¬ Kernel.CellWriteValues.Inputs (fun _ v => v = .int 8 false 7) {} [childAct] waiting.store marked := by
  change ¬ (Owned.int 64 false 7 = .int 8 false 7)
  decide

/-- Both instructions put the same mark. The second put is still an
edit, even though the value in the store does not change. -/
def markTail : Row Nat := .write target (value 7) (.finish (.goto 0))
def markTwice : Row Nat := .write target (value 7) markTail

private inductive Marks : Row Nat → Prop
  | done : Marks (.finish (.goto 0))
  | put {row} : Marks row → Marks (.write target (value 7) row)

private theorem remaining {row : Row Nat} {s : Store} {es : List RowEvent}
    (path : RowPrefix {} markTwice initial row s es) : Marks row := by
  induction path with
  | entry => exact .put (.put .done)
  | step _ move ih =>
    cases ih with
    | done => cases move
    | put tail => cases move; exact tail

def seven (v : Owned) : Prop := v = .int 64 false 7

theorem markClassified :
    Kernel.CellWriteValues.Classifies {} markTail initial target marked.family seven :=
  Kernel.CellWriteValues.classifyMark (ctl := .goto 0) (v := .int 64 false 7)
    (final := after 7) (events := [record]) rfl directMark.1 directMark.2

theorem markSteps : Kernel.CellWriteValues.Classifies {} markTwice initial target marked.family seven := by
  intro row s prior a added next t path move _ _
  cases remaining path with
  | done => cases move
  | put tail =>
    cases move with
    | write eq _ _ =>
      subst a
      exact ⟨rfl, nofun, fun _ installed => installed⟩

theorem secondMark : Kernel.CellWriteValues.At {} markTwice initial (after 7) [record, record]
    (.goto 0) 1 target (some (value 7)) := by
  have first : RowAdvance {} markTwice initial access [record] markTail (after 7) := .write rfl rfl rfl
  exact ⟨markTail, after 7, [record], access, [record], .finish (.goto 0), after 7,
    .step .entry first, rfl, .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem secondTyped :
    ∃ e a v, [issued, issued][1]? = some e ∧ e.kind = .access a ∧ a.place = target ∧
      a.writes = true ∧ some (value 7) = some (.owned v) ∧ seven v :=
  secondMark.typed repeated (F := marked.family) (T := seven) True.intro
    (by intro v eq; cases eq; rfl) True.intro markSteps

def other := Place.binding ([], 0) "t"
def returning : Frame Nat := { point := 0, act := childAct, origin := [1], dests := [other, target] }
def caller : Strand Nat := { id := [], frames := [returning] }
def results : List Owned := [.int 64 false 1, .int 64 false 2]

theorem secondResult :
    Kernel.CellWriteValues.Returned caller returning results target (some (value 2)) :=
  ⟨1, target, .int 64 false 2, rfl, rfl, rfl, rfl⟩

theorem wrongResult :
    ¬ Kernel.CellWriteValues.Returned caller returning results target (some (value 1)) := by
  rintro ⟨i, d, v, dest, result, place, val⟩
  have bound : i < 2 := (List.getElem?_eq_some_iff.mp dest).1
  have cases_ : i = 0 ∨ i = 1 := by omega
  rcases cases_ with rfl | rfl
  · change some other = some d at dest
    cases dest
    exact (by decide : target ≠ other) place
  · change some (.int 64 false 2 : Owned) = some v at result
    cases result
    exact (by decide : some (value 1) ≠ some (value 2)) val

/-- With maximum, two different operands can produce the same answer.
Only one is the value of the executed read. -/
def operandStore : Store :=
  (initial.setRoot target.root (some (.owned (.int 8 false 7)))).setRoot other.root
    (some (.owned (.int 8 false 1)))

def readOther : Row Held := .read other fun h => .finish (.goto h)

theorem actualOperand :
    execRow {} readOther operandStore [] =
      .ok operandStore [Varied.accessAt .read other] (.goto (.owned (.int 8 false 1))) := by
  refine (Varied.read_part (r := {}) (x := other) (p := other) (s := operandStore)
    (v := .int 8 false 1) rfl (by decide) (by decide)
    (fun h => .finish (.goto h)) []).trans ?_
  rfl

theorem equalMaximum :
    Probe.ElementCells.most (.int 8 false 7) (.int 8 false 1) =
    Probe.ElementCells.most (.int 8 false 7) (.int 8 false 2) := rfl

theorem wrongOperand (mid : Store) (events : List RowEvent) :
    execRow {} readOther operandStore [] ≠ .ok mid events (.goto (.owned (.int 8 false 2))) := by
  intro otherRun
  have same := (CellDelivery.operandUnique actualOperand otherRun).1
  exact (by decide : Owned.int 8 false 1 ≠ .int 8 false 2) same

end CellWriteValues
