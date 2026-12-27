import Fixtures.ConcurrencyCounterexamples
import Whitefoot.MachineKey

/-!
# An atomic statement that names objects beside its target [SHARE-2, SHARE-3]

A statement may name objects that settle once beside its target
(`Atomic.beside`), and one of them twice. The scripts drive the machine's own
transitions. The root context creates the objects A and B, hands a context it
starts a handle of each, and executes one statement on A that names B twice
and A again beside it. The started context executes one statement on B alone,
which sets B's state. Each `#guard` states what a sentence of
`spec/next/kernel-spec.md` gives:

- the statement counts as one handle of each object, however often it names it
  (EXEC-2), and all of these end where it completes;
- it waits while another statement executes on any object it names (SHARE-3);
- its guard reads the state of each (SHARE-2);
- it writes the state of its target alone (SHARE-2);
- it is one shared effect, so it takes one place in the total order of them
  (SHARE-3, EXEC-7).

Two machines that differ only in the objects a waiting statement names beside
its target have different keys.
-/

namespace Probe.StatementsOnSeveral

open Kernel Probe Probe.ConcurrencyCounterexamples
open Probe.Determinism (heldSame)

/-- The object the root context's statement names first, and the one beside. -/
def objA : ObjId := ([], 0)
def objB : ObjId := ([], 1)

/-- Go on from the objects the handles `a` and `b` name. -/
def bothOf (a : ActId) (x y : String) (k : ObjId → ObjId → Row Pt) : Row Pt :=
  .read (v a x) (handleOf fun o => .read (v a y) (handleOf fun p => k o p))

/-- A guard that is true where A's state is 0 and B's is 2. -/
def awaitsTwo : Test :=
  .read ⟨.state objA, []⟩ fun x => .read ⟨.state objB, []⟩ fun y =>
    .result (heldSame x (.owned (u8 0)) && heldSame y (.owned (u8 2)))

/-- The program of the module's comment: `guard` is the guard of the
statement on A, `written` the object its block writes, and `sets` what the
started context sets B's state to. The program ends with A's state. -/
def twoNamed (guard : Test) (written : ObjId := objA) (sets : Int := 2) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "b") (0, 2)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "a2") (0, 3))),
    fun a => .read (v a "b") (handleOf fun o => .finish (.share o (v a "b2") (0, 4))),
    fun a => .consume (v a "a2") fun h => .consume (v a "b2") fun k =>
      .finish (.start (1, 0) [("h", h), ("k", k)] none (0, 5)),
    fun a => bothOf a "a" "b" fun o p =>
      .finish (.atomicBegin o { beside := [p, p, o], test := fun _ => guard } (0, 6)),
    fun _ => .write ⟨.state written, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (0, 7))),
    fun _ => .finish (.join (0, 8)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 9))),
    fun a => .read (v a "a") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      .write (v a "seen") x (.finish (.atomicEnd (0, 10)))),
    fun a => .read (v a "seen") fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
      | _ => .outside "not a u8" ],
  [ fun a => .read (v a "k") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "k") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 sets)) (.finish (.atomicEnd (1, 2)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles), (v a "k", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

def unguarded : Script := twoNamed (.result true)

/-! ## One handle and one effect of each object -/

/-- The root context's steps up to its statement's begin, its effect, and its
completion, with no step of the started context. -/
def rootSteps (n : Nat) : Option (Machine Pt) := afterSteps unguarded {} (List.replicate n [])

/-- The events of the step after the first `n` that are of an atomic
statement. -/
def statementEvents (n : Nat) : Option (List EvKind) :=
  match rootSteps n, rootSteps (n + 1) with
  | some m, some m' => some <| (stepEvents m m').map (·.kind) |>.filter fun
    | .atomicBegin _ | .atomicEffect _ _ | .atomicEnd _ => true
    | _ => false
  | _, _ => none

def handlesAt (n : Nat) : Option (List (Option Nat)) :=
  (rootSteps n).map fun m => [objA, objB].map fun o => (m.obj? o).map (·.handles)

-- The statement begins once on each object, and its target comes first.
#guard statementEvents 5 == some [.atomicBegin objA, .atomicBegin objB]
#guard handlesAt 5 == some [some 2, some 2]
#guard handlesAt 6 == some [some 3, some 3]
-- It takes effect at one step, whose events name each object once, and only
-- the target's is the one shared event; the step takes one place in the order
-- of shared effects.
#guard statementEvents 6 == some [.atomicEffect objA true, .atomicEffect objB false]
#guard (rootSteps 6).map (·.shared) == some 0
#guard (rootSteps 7).map (·.shared) == some 1
#guard (rootSteps 7).map (fun m => m.trace.toList.countP Event.shared) == some 1
#guard (rootSteps 7).map (fun m => (m.strand? []).map (·.holding)) == some (some [objA, objB])
-- Its completion ends its handle of each.
#guard statementEvents 7 == some [.atomicEnd objA, .atomicEnd objB]
#guard handlesAt 8 == some [some 2, some 2]
#guard (rootSteps 8).map (fun m => (m.strand? []).map (·.holding)) == some (some [])

#guard exitOf (run unguarded) == some 1

/-! ## The order of shared effects -/

-- The statement takes one place, the started context's the next, and the
-- root's last statement the third.
#guard exitOf (run unguarded { inputs := { sharedOrder := [[], [0]] } }) == some 1
-- One place for each object it names is an order no execution has.
#guard exitOf (run unguarded { inputs := { sharedOrder := [[], [], [0]] } }) == none

/-! ## Waiting for each object -/

/-- The root starts the context, which begins its statement on B alone and
takes effect; the root then begins its own statement. -/
def whileBeside : List StrandId := List.replicate 5 [] ++ [[0], [0], []]

#guard (afterSteps unguarded {} whileBeside).map (fun m => waitsAtomic unguarded {} m []) == some true
-- Once the started context's statement completes, the root's takes effect.
#guard (afterSteps unguarded {} (whileBeside ++ [[0]])).map (fun m => waitsAtomic unguarded {} m []) ==
  some false
#guard (afterSteps unguarded {} (whileBeside ++ [[0], []])).isSome

/-! ## The guard -/

-- The guard is true only of both states: the root waits for the started
-- context to set B's, and its test reads A's state and B's.
#guard exitOf (run (twoNamed awaitsTwo)) == some 1
#guard [objA, objB].all fun o => (traceOf (run (twoNamed awaitsTwo))).toList.any fun e =>
  e.strand == [] && e.kind == .access { kind := .read, place := ⟨.state o, []⟩ }
-- Where the context sets another state, the statement never takes effect.
#guard exitOf (run (twoNamed awaitsTwo (sets := 3))) == none
#guard !stuckAt (run (twoNamed awaitsTwo (sets := 3))) []

/-! ## Writing through an object beside the target -/

-- A write of B's state in the statement's block is not defined.
#guard stuckAt (run (twoNamed (.result true) (written := objB))) []
#guard !stuckAt (run unguarded) []

/-! ## Keys -/

/-- The machine with other objects beside the target of each waiting
statement. -/
def renamed (beside : List ObjId) (m : Machine Pt) : Machine Pt :=
  { m with strands := m.strands.map fun st =>
      match st.mode with
      | .atomic o h seen next => { st with mode := .atomic o { h with beside } seen next }
      | _ => st }

#guard (rootSteps 6).map (fun m => m.sameKeyB (renamed [objB, objB, objA] m)) == some true
#guard (rootSteps 6).map (fun m => m.sameKeyB (renamed [] m)) == some false
#guard (rootSteps 6).map (fun m => m.sameKeyB (renamed [objB] m)) == some false

end Probe.StatementsOnSeveral
