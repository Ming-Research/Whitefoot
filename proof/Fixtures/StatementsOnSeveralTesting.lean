import Fixtures.StatementsOnSeveral
import Fixtures.CleanupTransfer

/-!
# Statements on several objects under every schedule [EXEC-2, EXEC-4, SHARE-2, SHARE-3]

`StatementsOnSeveral.lean` follows one statement on two objects step by step.
The scripts here are judged at every final state of every interleaving
(`everyFinal`), against what `spec/next/kernel-spec.md` gives of them:

- statements that name the same objects in opposite orders end as one of the
  two orders of the whole statements does, and their accesses do not race
  (SHARE-3, EXEC-4);
- a statement keeps each object it names live after the block ends the last
  other handle of each, and each then has one end of life (EXEC-2);
- members of a site in the block reach the states as the block does: they may
  read the state beside the target and write the target's alone (SHARE-2);
- a target named through a read-only handle is not written either (SHARE-2);
- a guard on two states that two contexts set is met whichever sets its state
  first (SHARE-3, WAIT-2).
-/

namespace Probe.StatementsOnSeveralTesting

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
open Probe.StatementsOnSeveral (objA objB bothOf)
open Probe.CleanupTransfer (finalsOf everyFinal)

/-- The code a final machine ended with. -/
def codeOf (m : Machine Pt) : Option Int :=
  match m.ended with
  | some (.owned (.agg _ _ (.full (.int _ _ c) .nil))) => some c
  | _ => none

/-- What the state of an object holds at a machine. -/
def stateIn (m : Machine Pt) (o : ObjId) : Option String := (m.store.root? (.state o)).map renderHeld

/-- The numbers of the events of `m` that `is` picks. -/
def places (m : Machine Pt) (is : EvKind → Bool) : List Nat :=
  (m.trace.toList.zipIdx.filter fun e => is e.1.kind).map (·.2)

/-- One more than a code. -/
def next : Held → Held
  | .owned (.int b s n) => .owned (.int b s (n + 1))
  | h => h

/-- The last rows of a root that reads the states of A and B in one statement
and ends with the two as tens and units; its first point is `(0, n)`. -/
def readsBoth (n : Nat) : List (ActId → Row Pt) :=
  [ fun a => bothOf a "a" "b" fun o p => .finish (.atomicBegin o { beside := [p] } (0, n + 1)),
    fun a => .read ⟨.state objA, []⟩ fun x => .read ⟨.state objB, []⟩ fun y =>
      .write (v a "x") x (.write (v a "y") y (.finish (.atomicEnd (0, n + 2)))),
    fun a => .read (v a "x") fun x => .read (v a "y") fun y =>
      match x, y with
      | .owned (.int _ _ p), .owned (.int _ _ q) => .finish (.ret [(statusOwned (p * 10 + q))])
      | _, _ => .outside "not a code" ]

/-- The rows that make A and B, both 0, and a second handle of each. -/
def makesBoth : List (ActId → Row Pt) :=
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "b") (0, 2)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "a2") (0, 3))),
    fun a => .read (v a "b") (handleOf fun o => .finish (.share o (v a "b2") (0, 4))) ]

/-! ## Two statements on the same objects in opposite orders -/

/-- The root sets A to one more than B, naming A first; the context sets B to
one more than A, naming B first. -/
def opposite : Script := ⟨[
  makesBoth ++
  [ fun a => .consume (v a "a2") fun h => .consume (v a "b2") fun k =>
      .finish (.start (1, 0) [("a", h), ("b", k)] none (0, 5)),
    fun a => bothOf a "a" "b" fun o p => .finish (.atomicBegin o { beside := [p] } (0, 6)),
    fun _ => .read ⟨.state objB, []⟩ fun y => .write ⟨.state objA, []⟩ (next y) (.finish (.atomicEnd (0, 7))),
    fun _ => .finish (.join (0, 8)) ] ++ readsBoth 8,
  [ fun a => bothOf a "b" "a" fun o p => .finish (.atomicBegin o { beside := [p] } (1, 1)),
    fun _ => .read ⟨.state objA, []⟩ fun x => .write ⟨.state objB, []⟩ (next x) (.finish (.atomicEnd (1, 2))),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles), (v a "b", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

-- The root first gives A = 1, B = 2; the context first gives B = 1, A = 2.
-- A run that ended with 11 would have mixed the two, and one with no status
-- would have the two wait for each other.
#guard everyFinal opposite {} fun m => codeOf m == some 12 || codeOf m == some 21
#guard [12, 21].all fun n => (finalsOf opposite {}).any fun m => codeOf m == some n
#guard everyFinal opposite {} fun m => !races m.trace
-- At no machine of any interleaving do the two hold an object together, and
-- each holds both of its objects or none.
#guard ((Probe.Determinism.levels opposite {} 41 [Machine.start opposite]).flatten).all fun m =>
  (m.strands.filter fun st => !st.holding.isEmpty).length ≤ 1 &&
    m.strands.all fun st => st.holding.isEmpty || st.holding.length == 2

/-! ## The last handles end in the block -/

/-- The block ends the root's only handles of A and B and then writes A. -/
def endsInBlock : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 7) (v a "b") (0, 2)),
    fun a => bothOf a "a" "b" fun o p => .finish (.atomicBegin o { beside := [p, p] } (0, 3)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles), (v a "b", Owned.handles)] (0, 4)),
    fun a => .read ⟨.state objB, []⟩ fun y => .write ⟨.state objA, []⟩ y (.write (v a "seen") y (.finish (.goto (0, 5)))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun a => .read (v a "seen") fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
      | _ => .outside "not a code" ]
]⟩

#guard everyFinal endsInBlock {} fun m => codeOf m == some 7 && m.objects.all (!·.2.live)
-- One end of life of each object, after the statement completes on it.
#guard everyFinal endsInBlock {} fun m => [objA, objB].all fun o =>
  match places m (· == .atomicEnd o), places m (· == .endOfLife o false) with
  | [completed], [ended] => completed < ended
  | _, _ => false
-- Two ends of handles of each: the one the block released and the statement's.
#guard everyFinal endsInBlock {} fun m => [objA, objB].all fun o => (places m (· == .handleEnd o)).length == 2

/-! ## Members of a site in the block -/

/-- In a statement on A with B beside it, one member writes A's first part and
the other copies B's state to the place `target` names. -/
def members (target : Place) (readOnly : Bool := false) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (pair 0 0) (v a "a") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 7) (v a "b") (0, 2)),
    fun a => bothOf a "a" "b" fun o p => .finish (.atomicBegin o { readOnly, beside := [p] } (0, 3)),
    fun _ => .finish (.overlap
      [((1, 0), [("r", .ref ⟨.state objA, [0]⟩), ("x", .owned (u8 1))]),
       ((2, 0), [("r", .ref target), ("s", .ref ⟨.state objB, []⟩)])] [] (0, 4)),
    fun a => .read ⟨.state objA, []⟩ fun x => .write (v a "A") x (.finish (.atomicEnd (0, 5))),
    exitTens ],
  [ fun a => .read (v a "x") fun x => writeThrough a x (1, 1),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "s") fun s =>
      match s with
      | .ref q _ => .read q fun x => writeThrough a x (2, 1)
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

-- Overlapped or not, the members read B and write A.
#guard ([{}, takeAll] : List Env).all fun env => everyFinal (members ⟨.state objA, [1]⟩) env fun m =>
  codeOf m == some 17 && !races m.trace
-- A member writes no state beside the target, and writes nothing where the
-- target's handle is read-only: no run ends, and the states are as made.
#guard ([{}, takeAll] : List Env).all fun env => everyFinal (members ⟨.state objB, []⟩) env fun m =>
  codeOf m == none && stateIn m objB == some (renderHeld (.owned (u8 7)))
#guard ([{}, takeAll] : List Env).all fun env => everyFinal (members ⟨.state objA, [1]⟩ (readOnly := true)) env fun m =>
  codeOf m == none && stateIn m objA == some (renderHeld (.owned (pair 0 0)))

/-! ## A guard on states two contexts set -/

/-- True where A's state is 1 and B's is 2. -/
def bothSet : Test :=
  .read ⟨.state objA, []⟩ fun x => .read ⟨.state objB, []⟩ fun y =>
    .result (renderHeld x == renderHeld (.owned (u8 1)) && renderHeld y == renderHeld (.owned (u8 2)))

/-- One context sets A to 1 and the other B to `second`; the root's statement
on both waits for the guard. -/
def twoSetters (second : Int := 2) : Script := ⟨[
  makesBoth ++
  [ fun a => .consume (v a "a2") fun h => .finish (.start (1, 0) [("k", h), ("x", .owned (u8 1))] none (0, 5)),
    fun a => .consume (v a "b2") fun h => .finish (.start (1, 0) [("k", h), ("x", .owned (u8 second))] none (0, 6)),
    fun a => bothOf a "a" "b" fun o p => .finish (.atomicBegin o { beside := [p], test := fun _ => bothSet } (0, 7)),
    fun a => .read ⟨.state objA, []⟩ fun x => .read ⟨.state objB, []⟩ fun y =>
      .write (v a "x") x (.write (v a "y") y (.finish (.atomicEnd (0, 8)))),
    fun _ => .finish (.join (0, 9)),
    fun a => .read (v a "x") fun x => .read (v a "y") fun y =>
      match x, y with
      | .owned (.int _ _ p), .owned (.int _ _ q) => .finish (.ret [(statusOwned (p * 10 + q))])
      | _, _ => .outside "not a code" ],
  [ fun a => .read (v a "k") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "k") (handleOf fun o => .read (v a "x") fun x =>
      .write ⟨.state o, []⟩ x (.finish (.atomicEnd (1, 2)))),
    fun a => .finish (.scopeExit [] [(v a "k", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

#guard everyFinal twoSetters {} fun m => codeOf m == some 12 && !races m.trace
-- One state alone does not enable the guard: the root waits, not stuck.
#guard everyFinal (twoSetters 3) {} fun m => codeOf m == none && waitsAtomic (twoSetters 3) {} m []

end Probe.StatementsOnSeveralTesting
