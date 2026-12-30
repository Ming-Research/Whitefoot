import Whitefoot.ConcurrencyProof.CellWriteValues

/-! # Access records and the contents left by a row [EXEC-3, PAR-4] -/

namespace CellWriteValues
open Kernel

def target := Place.binding ([], 0) "s"
def value (i : Int) : Held := .owned (.int 64 false i)
def initial : Store := { acts := [([], 0)], roots := [(target.root, value 0)] }

def twice : Row Nat :=
  .write target (value 1) (.write target (value 2) (.finish (.goto 0)))

def unchanged : Row Nat := .claim target (fun _ => none) (fun _ => .finish (.goto 0))

def observe (row : Row Nat) : Option (List (Option Held) × Option Held) :=
  match execRow {} row initial [] with
  | .ok t es _ =>
    some (es.filterMap (fun
      | .access a v => if a.writes && a.place == target then some v else none
      | _ => none), t.get? target)
  | .stuck _ => none

#guard observe twice == some ([none, none], some (value 2))
#guard observe unchanged == some ([none], some (value 0))

def after (i : Int) : Store := initial.setRoot target.root (some (value i))
def access : Access := { kind := .write, place := target }
def record : RowEvent := .access access none
def second : Row Nat := .write target (value 2) (.finish (.goto 0))

theorem firstEdit : Kernel.CellWriteValues.At {} twice initial (after 2) [record, record]
    (.goto 0) 0 target (some (value 1)) :=
  ⟨twice, initial, [], access, [record], second, after 1, .entry, rfl,
    .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem secondEdit : Kernel.CellWriteValues.At {} twice initial (after 2) [record, record]
    (.goto 0) 1 target (some (value 2)) := by
  have first : RowAdvance {} twice initial access [record] second (after 1) := .write rfl rfl rfl
  exact ⟨second, after 1, [record], access, [record], .finish (.goto 0), after 2,
    .step .entry first, rfl, .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem noEdit (w : Option Held) :
    ¬ Kernel.CellWriteValues.Installs unchanged initial { access with claim := true } w := by
  rintro ⟨_, _, _, impossible, _⟩
  cases impossible

end CellWriteValues
