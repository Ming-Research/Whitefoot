import Fixtures.Examples

/-!
# Scripts on the orders of an execution and on what counts as a handle

Each script drives the machine's own transitions with probe rows, as in
`Examples.lean`, and each `#guard` states the outcome a sentence of
`spec/next/kernel-spec.md` gives, named beside it. They cover:

- which steps are shared effects, ordered by the one total order of shared
  effects (SHARE-3, line 3, through EXEC-4 line 2 and EXEC-7 line 1), and
  where an atomic statement's one point falls in happens-before (SHARE-3,
  lines 1 and 2);
- when an atomic statement starts to count as a handle (EXEC-2, line 8);
- which of several ends of the execution executes first (EXEC-8, line 2);
- a write into the content of a consumed owner (EXEC-2, line 3; EXEC-5).
-/

namespace Probe.Orders

open Kernel

/-- The index of the first event of a list that `p` accepts, counting from
`n`. -/
def firstAt (p : Event → Bool) : List Event → Nat → Option Nat
  | [], _ => none
  | e :: es, n => if p e then some n else firstAt p es (n + 1)

/-- Whether the first event `p` accepts comes before the first `q` accepts. -/
def before (t : Array Event) (p q : Event → Bool) : Bool :=
  match firstAt p t.toList 0, firstAt q t.toList 0 with
  | some i, some j => decide (i < j)
  | _, _ => false

/-- A claim of a one-word cell's word by strand `s`. -/
def claimBy (s : StrandId) (e : Event) : Bool :=
  e.strand == s && (match e.kind with
    | .access a => a.claim
    | _ => false)

/-- The end of a handle of object `o` by strand `s`. -/
def handleEndBy (s : StrandId) (o : ObjId) (e : Event) : Bool :=
  e.strand == s && (match e.kind with
    | .handleEnd x => x == o
    | _ => false)

/-- The root context and context `[0]` each run one atomic statement on one
shared object, each multiplying the state by ten and adding its own digit; the
root reads the state in a third statement after the join. -/
def twoStatements : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 4))),
    fun a => .read (v a "a") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      match x with
      | .owned (.int _ _ c) =>
        .write ⟨.state o, []⟩ (.owned (u8 (c * 10 + 1))) (.finish (.atomicEnd (0, 5)))
      | _ => .outside "not a u8"),
    fun _ => .finish (.join (0, 6)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 7))),
    fun a => .read (v a "a") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      .write (v a "seen") x (.finish (.atomicEnd (0, 8)))),
    fun a => .read (v a "seen") fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
      | _ => .outside "not a u8" ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "h") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      match x with
      | .owned (.int _ _ c) =>
        .write ⟨.state o, []⟩ (.owned (u8 (c * 10 + 2))) (.finish (.atomicEnd (1, 2)))
      | _ => .outside "not a u8"),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

-- SHARE-3 line 1: an atomic statement takes effect at one point; line 3: the
-- shared effects are atomic statements, closes, and the reads and claims of
-- one-word cells, in one total order. EXEC-7 line 1 makes that order an input,
-- so the order "the root's statement, then [0]'s" names each statement once.
-- The root's statement makes the state 1, [0]'s makes it 12, and the root's
-- third statement, after the join, reads 12.
#guard exitOf (run twoStatements { inputs := { sharedOrder := [[], [0]] } }) == some 12
-- Under the other order [0]'s statement makes the state 2 and the root's 21.
#guard exitOf (run twoStatements { inputs := { sharedOrder := [[0], []] } }) == some 21
-- SHARE-3 line 2: each statement's reads and writes of the state take effect
-- at its point, and the points are in the one total order of shared effects,
-- so the two statements' accesses of the state do not race (EXEC-4).
#guard !races (traceOf (run twoStatements { inputs := { sharedOrder := [[], [0]] } }))
#guard !races (traceOf (run twoStatements { inputs := { sharedOrder := [[0], []] } }))

/-- While the root context executes an atomic statement on O, context `[0]`
writes the root's `x` through a reference, claims a one-word cell after the
statement's point, and ends its handle of O before the statement completes;
the root reads `x` after its statement. -/
def claimInsideStatement : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 2)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 3))),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 4))),
    fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 5))),
    fun a => .consume (v a "b") fun b => .consume (v a "w2") fun w =>
      .finish (.start (1, 0) [("h", b), ("w", w), ("r", .ref (v a "x"))] none (0, 6)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 7))),
    fun _ => .finish (.atomicEnd (0, 8)),
    fun a => .read (v a "x") fun _ => .finish (.goto (0, 9)),
    fun _ => .finish (.join (0, 10)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u8 2)) (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 2))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 3)),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The root's statement takes effect before `[0]`'s claim, and `[0]` ends
its handle of O before the statement completes. -/
def claimAfterPoint : Env :=
  { inputs := { sharedOrder := [[], [0]],
                handleEndOrder := fun o => if o == firstObject then [[0], []] else [] } }

-- SHARE-3 line 3: the statement is one shared effect, at its point, which
-- the inputs put before `[0]`'s claim; its completion is no shared effect.
-- Nothing orders `[0]`'s write of `x` before the root's read after the
-- statement, so the two race (EXEC-4).
#guard exitOf (run claimInsideStatement claimAfterPoint) == some 0
#guard before (traceOf (run claimInsideStatement claimAfterPoint))
  (fun e => e.strand == [] && e.kind == EvKind.atomicEffect firstObject true) (claimBy [0])
#guard before (traceOf (run claimInsideStatement claimAfterPoint))
  (claimBy [0]) (fun e => e.strand == [] && e.kind == EvKind.atomicEnd firstObject)
#guard races (traceOf (run claimInsideStatement claimAfterPoint))

/-- The root context begins an atomic statement on O, reading its handle `a`;
before the statement takes effect, context `[0]` releases the root's `a`
through a reference. A claim and a read of a one-word cell by `[0]` take the
first two places of the shared order, so `[0]`'s release comes between the
statement's begin and the point where it takes effect. -/
def statementFromItsBegin : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 1)),
    fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .consume (v a "w2") fun h =>
      .finish (.start (1, 0) [("w", h), ("r", .ref (v a "a"))] none (0, 4)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 5))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (1, 1))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .finish (.scopeExit [] [(p, Owned.handles)] (1, 2))
      | _ => .outside "not a reference",
    fun a => .read (v a "w") (handleOf fun o => .read ⟨.word o, []⟩ fun _ => .finish (.goto (1, 3))),
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ]
]⟩

-- EXEC-2 line 8: an atomic statement on an object counts as one handle of it
-- from the step that begins the statement until the step that completes it;
-- SHARE-3 line 1: it takes effect at one point after it begins; SHARE-2
-- line 4: it reads its handle when it begins, before it holds the state. So
-- `[0]`'s release of `a` is not the last end of O, the statement takes effect
-- and completes, its end is the last, and the root returns 0.
#guard exitOf (run statementFromItsBegin { inputs := { sharedOrder := [[0], [0], []] } }) == some 0

/-- The root context writes `x` after starting context `[0]` and then closes
its only handle of O; `[0]` claims a one-word cell and then writes the root's
`x` through a reference. -/
def closeIsShared : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 2)),
    fun a => .read (v a "w") (handleOf fun o => .finish (.share o (v a "w2") (0, 3))),
    fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 4))),
    fun a => .consume (v a "w2") fun h =>
      .finish (.start (1, 0) [("w", h), ("r", .ref (v a "x"))] none (0, 5)),
    fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 6))),
    fun a => .finish (.close (v a "o") (v a "got") (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "w") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 2) fun _ => .finish (.goto (1, 1))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u8 2)) (.finish (.goto (1, 2)))
      | _ => .outside "not a reference",
    fun a => .finish (.scopeExit [] [(v a "w", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

-- SHARE-3 line 3: a close is a shared effect. EXEC-4 line 2: the one total
-- order of shared effects is one of the five orders of happens-before. The
-- root's write of `x` comes before its close in its strand, the close before
-- `[0]`'s claim in the shared order, and the claim before `[0]`'s write: the
-- two writes are ordered, so there is no race.
#guard !races (traceOf (run closeIsShared))
-- EXEC-7 line 1: the one total order of shared effects is an input; under the
-- order "[0]'s claim, then the root's close", the claim executes first.
#guard before (traceOf (run closeIsShared { inputs := { sharedOrder := [[0], []] } }))
  (claimBy [0]) (handleEndBy [] firstObject)

/-- The racing control of `Examples.lean` with a creation of a one-word cell
in each strand between the two writes: the root creates one after its write,
and `[0]` creates one before its write. -/
def createIsNotShared : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "x"))] none (0, 2)),
    fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 3))),
    fun a => .finish (.create .word Owned.handles (u8 0) (v a "w") (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "c") (1, 1)),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u8 2)) (.finish (.goto (1, 2)))
      | _ => .outside "not a reference",
    fun a => .finish (.scopeExit [] [(v a "c", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ]
]⟩

-- SHARE-3 line 3 lists the shared effects exactly: atomic statements, closes,
-- and the reads and claims of one-word cells. The creation of an object is a
-- step of EXEC-2 (line 9), not a read or a claim, so it is in no shared order,
-- and nothing orders the two writes of `x` (EXEC-4): they race.
#guard races (traceOf (run createIsNotShared))

/-- The root context starts context `[0]`, and both end the execution, with
statuses 3 and 4. -/
def twoEnds : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [u8 3] (status 3)) ],
  [ fun _ => .finish (.endExecution "exit_now" [u8 4] (status 4)) ]
]⟩

-- EXEC-8 line 2: when several contexts end the execution, the first end to
-- execute ends it, with the status it carries; EXEC-7 line 1: which end
-- executes first is an input.
#guard exitOf (run twoEnds { inputs := { firstEnd := [[0]] } }) == some 4
#guard exitOf (run twoEnds { inputs := { firstEnd := [[]] } }) == some 3

/-- A write into the content of an owner whose value a release consumed. -/
def writeIntoConsumed : Script := ⟨[[
  fun a => .write (v a "x") (.owned (Owned.agg true 0 (.full (u8 1) .nil))) (.finish (.goto (0, 1))),
  fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 2)),
  fun a => .write ⟨.binding a "x", [0]⟩ (.owned (u8 2)) (.finish (.goto (0, 3))),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

/-- The same write with no release before it. -/
def writeIntoOwned : Script := ⟨[[
  fun a => .write (v a "x") (.owned (Owned.agg true 0 (.full (u8 1) .nil))) (.finish (.goto (0, 1))),
  fun a => .write ⟨.binding a "x", [0]⟩ (.owned (u8 2)) (.finish (.goto (0, 2))),
  fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 3)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

-- CHAPTERS-1-2.md, "A second release is stuck": a write into the content of a
-- consumed owner is stuck, since a proper prefix of its place holds no value
-- and the place does not exist [EXEC-2 line 3, EXEC-5 line 2, EXEC-8 line 1].
-- The same write into an owner that holds its value is defined.
#guard stuckAt (run writeIntoConsumed) []
#guard exitOf (run writeIntoOwned) == some 0

end Probe.Orders
