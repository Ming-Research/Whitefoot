import Fixtures.OwnershipTesting
import Fixtures.OwnershipStrands

/-!
# Several steps of one node (#1142)

A node's events run one after another in one row, and each access is made in
the store the accesses before it leave [EXEC-5]. These programs check how
the realization relation reads such a row: a node that pops a window twice,
a node that initializes a window and pops it, and lowerings that end a node
whose last event has a control of its own with a plain `goto`.
-/

namespace NodeSteps

open Kernel OwnFixture OwnCounter

/-- Two pops of a window of length 2 in one node, into two bindings. -/
def twoPops : Lowered :=
  { prog := [{
      locals := [("y", "Paged<u64>", .own), ("a", "u64", .own), ("b", "u64", .own)],
      nodes := [
        nd [.init "y" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.pop (B "y") "a", .pop (B "y") "b"] [2],
        nd [.scopeExit [["y", "a", "b"]]] [3],
        nd [retStatus 0] []] }] }

/-- A node that initializes a window and pops it. -/
def initThenPop : Lowered :=
  { prog := [{
      locals := [("y", "Paged<u64>", .own), ("a", "u64", .own)],
      nodes := [
        nd [.init "y" (.leaf (lit (full [u 1, u 2]))), .pop (B "y") "a"] [1],
        nd [.scopeExit [["y", "a"]]] [2],
        nd [retStatus 0] []] }] }

/-- `accessesHeld` and `accessesMatch` of the step at node `j`, each reading
the store the step starts from. -/
def entryPieces (L : Lowered) (j : Nat) : Option (Bool × Bool) := do
  let (m, f, .ok _ rows ctl) ← stepAt L (0, j) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  let ss := nodeAccesses c a node.evs
  return (accessesHeld c id m.store f.act rows ss,
    accessesMatch c.tc id m.store f.act ctl.pendingDest (RowEvent.accesses rows) ss)

/-- `accessMatches` of each access in the store before it. -/
def matchEach (tc : TypeCells T) (before : Nat → Option Store) (act : ActId) (dest : Option Place) :
    Nat → List Access → List (SAccess T) → Bool
  | _, [], [] => true
  | n, a :: as, s :: ss =>
    (before n).any (fun st => accessMatches tc id st act dest a s) && matchEach tc before act dest (n + 1) as ss
  | _, _, _ => false

/-- `accessHeld` of each access in the store before it. -/
def heldEach (c : Ctx T) (before : Nat → Option Store) (act : ActId) :
    Nat → List RowEvent → List RowEvent → List (SAccess T) → Bool
  | _, _, [], _ => true
  | n, prior, .refBind r ts base :: es, ss => heldEach c before act n (prior ++ [.refBind r ts base]) es ss
  | n, prior, .access a v :: es, s :: ss =>
    (before n).any (fun st => accessHeld c id st act prior a s) &&
      heldEach c before act (n + 1) (prior ++ [.access a v]) es ss
  | _, _, .access _ _ :: _, [] => true

/-- The same two checks, each access read in the store before it. -/
def eachPieces (L : Lowered) (j : Nat) : Option (Bool × Bool) := do
  let (m, f, .ok _ rows ctl) ← stepAt L (0, j) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  let ss := nodeAccesses c a node.evs
  let before := stepStoreBefore L m
  return (heldEach c before f.act 0 [] rows ss,
    matchEach c.tc before f.act ctl.pendingDest 0 (RowEvent.accesses rows) ss)

#guard OwnCounter.premisesHold twoPops && OwnCounter.premisesHold initThenPop
#eval expectEq "two pops in one node" (OwnTesting.realizesAt twoPops 1) (some false)
#eval expectEq "two pops, entry store" (entryPieces twoPops 1) (some (false, false))
#eval expectEq "two pops, store before each access" (eachPieces twoPops 1) (some (true, true))
#eval expectEq "init then pop in one node" (OwnTesting.realizesAt initThenPop 0) (some false)
#eval expectEq "init then pop, entry store" (entryPieces initThenPop 0) (some (false, false))
#eval expectEq "init then pop, store before each access" (eachPieces initThenPop 0) (some (true, true))

/-! ## A `goto` after an event with a control of its own -/

/-- F2's start at node 0 replaced by going on. -/
def skipStart : Lowered := patched f2 (0, 0) fun
  | .start _ _ _ n => .goto n
  | c => c

/-- F2's join of every strand at node 2 replaced by going on. -/
def skipJoin : Lowered := patched f2 (0, 2) fun
  | .join n => .goto n
  | c => c

/-- F1's join of `x` at node 2 replaced by going on. -/
def skipJoinOne : Lowered := patched f1 (0, 2) fun
  | .joinOne _ n => .goto n
  | c => c

/-- F1's scope exit of `z`, `x` and `y` at node 4 replaced by going on. -/
def skipScopeExit : Lowered := patched f1 (0, 4) fun
  | .scopeExit _ _ n => .goto n
  | c => c

/-- Whether the walk refuses the step at node `j` of function 0, whether it
has no finding at all, and whether every interleaving exits with 0. -/
def walkVerdict (L : Lowered) (j : Nat) : Bool × Bool × Bool :=
  let r := checkWalk L
  ((r.of "realizes").any (at_node 0 j), r.findings.isEmpty, r.exits.all (· == some 0))

#eval expectEq "skip the start" (walkVerdict skipStart 0) (false, true, true)
#eval expectEq "skip the join, refused there" (walkVerdict skipJoin 2).1 false
#eval expectEq "skip the join of x, refused there" (walkVerdict skipJoinOne 2).1 true
#eval expectEq "skip the scope exit, refused there" (walkVerdict skipScopeExit 4).1 true

/-- A scope exit of a reference variable alone, which owes no release. -/
def refScope : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [.scopeExit [["x"]]] [4],
        nd [retStatus 0] []] }] }

/-- The scope exit of `r` replaced by going on. -/
def skipRefScope : Lowered := patched refScope (0, 2) fun
  | .scopeExit _ _ n => .goto n
  | c => c

#eval expectEq "the reference's scope exit" (walkVerdict refScope 2) (false, true, true)
#eval expectEq "skip the reference's scope exit" (walkVerdict skipRefScope 2) (false, true, true)

-- The walk of the skipped join ends with the strands that were not joined and
-- no strand with a step, and refuses no step; the skipped join of `x` is
-- refused only by what its step leaves, and the skipped scope exit by its
-- actions (`stepActs`).
#eval expectEq "walk of skipJoin" ((checkWalk skipJoin).findings.eraseDups, (checkWalk skipJoin).exits)
  ([("ends", "no strand has a step")], [])
#eval expectEq "refusal of skipJoinOne" ((checkWalk skipJoinOne).of "realizes").eraseDups
  ["function 0 node 2: what it leaves"]
#eval expectEq "refusal of skipScopeExit" ((checkWalk skipScopeExit).of "realizes").eraseDups ["function 0 node 4"]

/-! ## A scope exit that ends nothing after an event with a control of its own -/

/-- F2's start at node 0 replaced by a scope exit that ends and releases nothing. -/
def emptyExitStart : Lowered := patched f2 (0, 0) fun
  | .start _ _ _ n => .scopeExit [] [] n
  | c => c

/-- F2's join of every strand at node 2 replaced by such a scope exit. -/
def emptyExitJoin : Lowered := patched f2 (0, 2) fun
  | .join n => .scopeExit [] [] n
  | c => c

#eval expectEq "start replaced by an empty scope exit" (walkVerdict emptyExitStart 0) (false, true, true)
#eval expectEq "join replaced by an empty scope exit, refused there" (walkVerdict emptyExitJoin 2).1 false

end NodeSteps
