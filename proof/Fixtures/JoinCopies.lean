import Fixtures.ElementCells
import Whitefoot.RowReasons

namespace Probe.JoinCopies
open Kernel Probe Probe.ElementCells Probe.Concurrency
def trial := histogram (arr [5,6]) [(0,1),(1,2)]
def fault (u : Machine Pt) (root : Root) : Option String :=
  match stepStrand trial takeAll { u with store := u.store.setRoot root none } [] with
  | .stop (.stuck why) => some why
  | _ => none

#guard (after trial [[],[],[0]]).any fun u =>
  waitingAtJoin u [[0],[1]] == some [1] && waitingAtJoin u [[0],[9]] == none && (u.strand? [9]).isNone

#guard (after trial [[],[],[0],[1]]).any fun u =>
  let root := (copyPlace ([0],0) 0).root
  waitingAtJoin u [[0],[1]] == none &&
  u.store.get? ⟨root,[1,0]⟩ == some (.owned (u8 0)) &&
  fault u root == some "a member's copy holds no value" &&
  fault u (v ([],0) "h").root == some "a reduced cell that holds no value" &&
  (stepBy trial takeAll u []).any fun t => t.store.get? (v ([],0) "h") == some (.owned (arr [6,8]))

def inner := nested (fun h => [family h]) (fun h => [family h]) fun k => [k]
#guard (after inner [[],[],[0],[0,0],[0]]).any fun u =>
  u.store.get? ⟨(copyPlace ([0],0) 0).root,[0,0]⟩ == some (.owned (u8 1)) &&
  u.store.get? (v ([],0) "h") == some (.owned (arr [5,6,7]))

def mark := marks [some (u8 5),some (u8 6)] (u8 7) [0,1]
#guard (after mark [[],[],[0],[1]]).any fun u =>
  (u.store.get? ⟨(copyPlace ([0],0) 0).root,[1,0]⟩).isNone &&
  (stepBy mark takeAll u []).any fun t => t.store.get? (v ([],0) "h") == some (.owned (arr [7,7]))

end Probe.JoinCopies

namespace Probe.JoinCopies
open Kernel Probe Probe.ElementCells Probe.Concurrency

#guard (after trial [[],[],[0]]).any fun u => waitingAtJoin u [[0],[9]] == some [9]
#guard (after trial [[],[],[0],[1]]).any fun u =>
  (u.store.get? ⟨(copyPlace ([0],0) 0).root,[1,0]⟩).isNone
#guard (after trial [[],[],[0],[1]]).any fun u =>
  fault u (v ([],0) "h").root == some "a member's copy holds no value"
#guard (after mark [[],[],[0],[1]]).any fun u =>
  (u.store.get? ⟨(copyPlace ([0],0) 0).root,[1,0]⟩).isSome
#guard (after inner [[],[],[0],[0,0],[0]]).any fun u =>
  u.store.get? ⟨(copyPlace ([1],0) 0).root,[0,0]⟩ == some (.owned (u8 1))

example {C P : Type} [Code C P] {c : C} {env : Env}
    (target : NoneStuckFor c env ["a reduced cell that holds no value"]) :
    ReductionsAreDefined c env := target

end Probe.JoinCopies
