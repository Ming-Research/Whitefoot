import Whitefoot.RowPrefix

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

#guard observe twice == some ([some (value 1), some (value 2)], some (value 2))
#guard observe unchanged == some ([], some (value 0))

end CellWriteValues
