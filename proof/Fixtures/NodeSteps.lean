import Fixtures.OwnershipTesting
import Fixtures.OwnershipStrands

/-!
# Several steps of one node (#1142)

A node's events run one after another in one row, and each access is made in
the store the accesses before it leave [EXEC-5]. These programs check how
the realization relation reads such a row: a node that pops a window twice,
a node that initializes a window and pops it, and lowerings that end a node
whose last event has a control of its own with a `goto` or a scope exit that
goes on, which the relation refuses at that node.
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

/-- `initThenPop` with the pop taking slot 0 of the window, not its last
slot, into `a`. -/
def popFirstSlot : Lowered :=
  { initThenPop with patch := [((0, 0), firstSlot)] }
where
  firstSlot : Row Pt → Row Pt
    | .read p k => .read p fun h => firstSlot (k h)
    | .consume p k mark =>
      let q := if p.path.dropLast.getLast? == some Layout.slots then { p with path := p.path.dropLast ++ [0] } else p
      .consume q (fun h => firstSlot (k h)) mark
    | .write p v next => .write p v (firstSlot next)
    | .claim p u k => .claim p u fun h => firstSlot (k h)
    | .outside why => .outside why
    | .finish c => .finish c

/-- Check the written places and the locations separately. The final
window shape alone can also rule out a pop of the wrong slot [WIN-1]. -/
def accessPieces (L : Lowered) (j : Nat)
    (stores : Lowered → Machine Pt → Nat → Option Store := stepStoreBefore) : Option (Bool × Bool) := do
  let (m, f, .ok _ rows ctl) ← stepAt L (0, j) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 j
  let before := stores L m
  let val := ownAt L (0, j)
  let ss := nodeAccesses (keyWidths val) c a node.evs
  let (st, _) ← rootFrame m
  return (accessesHeld c val m.store before (frameTypes L st.frames) f.act rows ss,
    accessesMatch c.tc val m.store before f.act ctl.pendingDest (RowEvent.accesses rows) ss)

/-- Read every access in the store the step starts from, as before #1142. -/
def entryPieces (L : Lowered) (j : Nat) : Option (Bool × Bool) :=
  accessPieces L j fun _ m _ => some m.store

#guard OwnCounter.premisesHold twoPops && OwnCounter.premisesHold initThenPop
#eval expectEq "two pops in one node" (OwnTesting.realizesAt twoPops 1) (some true)
#eval expectEq "two pops, entry store" (entryPieces twoPops 1) (some (false, false))
#eval expectEq "init then pop in one node" (OwnTesting.realizesAt initThenPop 0) (some true)
#eval expectEq "init then pop, entry store" (entryPieces initThenPop 0) (some (false, false))
#eval expectEq "init then pop of the first slot" (OwnTesting.realizesAt popFirstSlot 0) (some false)
#eval expectEq "last slot, both access checks" (accessPieces initThenPop 0) (some (true, true))
#eval expectEq "first slot, both access checks" (accessPieces popFirstSlot 0) (some (false, false))

/-- A direct check of the two stores, independent of whether a row reaches
them. Only the entry store binds the parameter root to W. At entry W has
one element at slot 1. Before the access it has two starting at slot 0.
The subscript in `entryIndex` has value `i` [REF-1, OP-4, WIN-1]. -/
def ringAccess (i slot : Nat) : Bool × Bool :=
  let c := ctxAt cells (fun _ _ => false) (entryRingBody "other") 0
  let now := (entryRingStore.setRoot (.binding oneAct (entryName "r")) none).setRoot
    (.constant "W") (some (.owned (full [u 1, u 2])))
  let p := entryIndex "Ring<u64>"
  let s : SAccess T := ⟨.read, [.path p], false, some p, none⟩
  let a : Access := { kind := .read, place := ⟨.constant "W", [Layout.slots, slot]⟩ }
  let val : Valuation := fun _ => i
  (accessHeld c val entryRingStore now (fun _ => some "Ring<u64>") oneAct [] a s,
    accessMatches cells val entryRingStore now oneAct [] a s)

#eval expectEq "entry target, current head" (ringAccess 0 0) (true, true)
#eval expectEq "entry target, stale head" (ringAccess 0 1) (false, false)
#eval expectEq "second element within the current length" (ringAccess 1 1) (true, true)
#eval expectEq "index at the current length wraps to slot zero" (ringAccess 2 0) (false, false)

/-! ## A `goto` after an event with a control of its own -/

/-- F2's start at node 0 replaced by going on. -/
def skipStart : Lowered := patched f2 (0, 0) fun
  | .start _ _ _ n _ => .goto n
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

/-- Whether the walk refuses the step at node `j` of function 0 by its
actions and control (`stepActs`), not only by what it leaves. -/
def refusedByActs (L : Lowered) (j : Nat) : Bool :=
  ((checkWalk L).of "realizes").contains s!"function 0 node {j}"

#guard refusedByActs popFirstSlot 0 && !refusedByActs initThenPop 0
#eval expectEq "skip the start, refused there" (walkVerdict skipStart 0).1 true
#eval expectEq "skip the join, refused there" (walkVerdict skipJoin 2).1 true
#eval expectEq "skip the join of x, refused there" (walkVerdict skipJoinOne 2).1 true
#eval expectEq "skip the scope exit, refused there" (walkVerdict skipScopeExit 4).1 true
#guard refusedByActs skipStart 0 && refusedByActs skipJoin 2 && refusedByActs skipJoinOne 2 &&
  refusedByActs skipScopeExit 4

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
#eval expectEq "skip the reference's scope exit, refused there" (walkVerdict skipRefScope 2).1 true
#guard refusedByActs skipRefScope 2 && !refusedByActs refScope 2

/-! ## A scope exit that ends nothing after an event with a control of its own -/

/-- F2's start at node 0 replaced by a scope exit that ends and releases nothing. -/
def emptyExitStart : Lowered := patched f2 (0, 0) fun
  | .start _ _ _ n _ => .scopeExit [] [] n
  | c => c

/-- F2's join of every strand at node 2 replaced by such a scope exit. -/
def emptyExitJoin : Lowered := patched f2 (0, 2) fun
  | .join n => .scopeExit [] [] n
  | c => c

#eval expectEq "start replaced by an empty scope exit, refused there" (walkVerdict emptyExitStart 0).1 true
#eval expectEq "join replaced by an empty scope exit, refused there" (walkVerdict emptyExitJoin 2).1 true
#guard refusedByActs emptyExitStart 0 && refusedByActs emptyExitJoin 2

end NodeSteps
