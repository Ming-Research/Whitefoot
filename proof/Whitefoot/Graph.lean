module

public import Whitefoot.Boundary

/-!
# Function completion (FN-11)

A function completes only by an edge to its return sink: on its body's
structural graph every statement is reachable and the normal exit is not.
-/

@[expose] public section


namespace Kernel

variable {T : Type}

/-- The nodes reachable from `frontier` within `fuel` rounds, `seen` already
reached. -/
def bodyReach (b : BodyView T) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, frontier, seen =>
    let next := (frontier.flatMap b.succ).filter fun n => !seen.contains n
    bodyReach b fuel next.eraseDups (seen ++ next.eraseDups)

-- spec FN-11 b01bfb65b97c903a
/-- The vertices reachable from the body's entry on its structural graph. A
round adds at least one new vertex or ends the search, so as many rounds as
the graph has vertices (`vertices`: the nodes, and the body's entry, normal
exit and return sink and each block's entry and normal exit where they are
numbered apart) reach every reachable vertex, where every vertex is numbered
below that count (`BodyView.numbered`, which `ControlCellsStructural` asks of
every body); on a view that is not numbered the search may stop short. An
unreachable statement is
rejected before any invariant of the function is judged, and only a
reachable loop header or invariant statement is judged as one [REL-6]: part
L7 reads this set. -/
def reachableVertices (b : BodyView T) : List Nat :=
  bodyReach b b.vertices [b.entry] [b.entry]

/-- Which of FN-11's two conditions fails. -/
inductive Fn11Fail where
  /-- A statement is unreachable, the first in [DIAG-4]'s traversal order. -/
  | unreachable (statement : Nat)
  /-- The body's normal exit is reachable: the function would complete with
  no written return. -/
  | normalExitReachable
  deriving DecidableEq, Repr

-- spec FN-11 1ae69fab4b8dcd5c
-- spec FN-11 44ace0894be2eba3
-- spec FN-11 06f2d0022aa66b3c
-- spec FN-11 f5548ade146e8668
/-- FN-11's judgment: every statement is reachable from the body's entry,
and the body's normal exit is not, so every function, whatever its result
type, completes by a written return and there is no implicit return. Of
several unreachable statements the first in the traversal order of [DIAG-4]
is reported; a statement after a value delivery in its block is [GIVE-1]'s
judgment, and this one adds no case for it. The rejection is at the
unreachable statement's production, or at the function's closing brace when
the normal exit is reachable. -/
def fn11Check (b : BodyView T) : Option Fn11Fail :=
  let r := reachableVertices b
  match b.statements.find? (fun s => !r.contains s) with
  | some s => some (.unreachable s)
  | none => if r.contains b.normalExit then some .normalExitReachable else none

end Kernel
