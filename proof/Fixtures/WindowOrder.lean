import Fixtures.Examples
import Whitefoot.ConcurrencyLemmas

/-!
# A window record depends on the order of steps that access nothing in common

A boundary record holds the lengths its operands have when the step makes it.
The step reads them for the record alone and shows no access for it, as the
record adds no memory access and no scheduling edge. So a started context can
write the length beside the return that records it: the two steps are taken in
either order, no two of their accesses overlap, and the record differs. The
stores, the strands and every other event agree.
-/

namespace Probe.WindowOrder

open Kernel Probe

/-- A script whose function 2 is an application of `take_back` to the window
its parameter `p` refers to. -/
structure Classified where
  script : Script

instance : Code Classified Pt where
  entry c := Code.entry c.script
  rowAt c := Code.rowAt c.script
  windowEntry _ pt resume := if pt == (2, 0) && resume == (0, 2) then some (.takeBack, ["p"], true) else none

private def word (n : Nat) : Owned := .int 64 false n

private def window (len : Nat) : Owned :=
  .agg false 0 (Parts.ofList [some (word len), some (word 2), some (word 0),
    some (.agg false 0 (Parts.ofList [some (u8 1), some (u8 2)]))])

private def w : Place := v ([], 0) "w"
private def lengthWord : Place := { w with path := [Layout.len] }

/-- The root starts a context that writes the length, and calls function 2,
whose row accesses nothing. -/
def lengthBesideReturn : Classified := ⟨⟨[
  [ fun a => .write (v a "w") (.owned (window 2)) (.finish (.start (1, 0) [] none (0, 1))),
    fun a => .finish (.call (2, 0) [("p", .ref (v a "w"))] [] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [.int 8 false 0]) ],
  [ fun _ => .write lengthWord (.owned (word 1)) (.finish (.goto (1, 1))),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩⟩

private def run (sched : List StrandId) : Option (Machine Pt) :=
  sched.foldl (fun m s => m.bind fun x => stepAt lengthBesideReturn ({} : Env).unordered x (.strand s))
    (some (Machine.start lengthBesideReturn))

private def accesses (es : List Event) : List Access :=
  es.filterMap fun e => match e.kind with
    | .access a => some a
    | _ => none

private def records (es : List Event) : List WindowBoundary :=
  es.filterMap fun e => match e.kind with
    | .window b => some b
    | _ => none

private def others (es : List Event) : List Event :=
  es.filter fun e => match e.kind with
    | .window _ => false
    | _ => true

/-- The machine before the two steps, after each and after both. -/
private def square : Option (Machine Pt × Machine Pt × Machine Pt × Machine Pt × Machine Pt) := do
  let before := [[], []]
  return (← run before, ← run (before ++ [[]]), ← run (before ++ [[0]]), ← run (before ++ [[], [0]]),
    ← run (before ++ [[0], []]))

-- The return accesses nothing, and the context writes the length alone.
#guard square.map (fun (m, ma, mb, _, _) => (accesses (stepEvents m ma), accesses (stepEvents m mb))) ==
  some ([], [({ kind := .write, place := lengthWord } : Access)])

-- The return records the length the context left where the context is first.
#guard square.map (fun (_, _, _, mab, mba) =>
    ((records mab.trace.toList).map (·.changes), (records mba.trace.toList).map (·.changes))) ==
  some ([[(⟨w, 2, 0, 2⟩ : WindowExtent)]], [[(⟨w, 1, 0, 2⟩ : WindowExtent)]])

-- Nothing else depends on the order.
#guard square.map (fun (_, _, _, mab, mba) =>
    others (strandEvents mab.trace []) == others (strandEvents mba.trace []) &&
      strandEvents mab.trace [0] == strandEvents mba.trace [0] &&
      mab.store.get? w == mba.store.get? w) == some true

end Probe.WindowOrder
