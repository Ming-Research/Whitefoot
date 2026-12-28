import Fixtures.CleanupTransfer

/-!
# A final execution an order stopped in a cleanup, after its strand's step showed

`TakenReordersToSerial` asks of a final execution that ended or in which no
strand owes a step a serial one at whose last machine no strand that is not
late has a step left. A final execution may also be one an order of handle ends stopped in the middle of a frozen object's
cleanup [EXEC-7]. In serial order the strand that owes that cleanup may end a
handle that is not the last, owe nothing and go on. `hostAfter`
(`CleanupTransfer.lean`) can still be stopped before its release. Below, the
same step also ends the last handle of a shared object, whose state is then
gone at the final machine, so the serial execution has to take that step and
has nothing to stop it at after it. The statement asked this of every final
execution before.
-/

namespace Probe.CleanupCutByOrder

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.CleanupTransfer

/-- Puts the values of the bindings `x` and `y` into one binding `both`. -/
def bundles (x y : String) (next : Pt) (a : ActId) : Row Pt :=
  .consume (v a x) fun h => .consume (v a y) fun k =>
    match h, k with
    | .owned p, .owned q =>
      .write (v a "both") (.owned (Owned.agg false 0 (.full p (.full q .nil)))) (.finish (.goto next))
    | _, _ => .outside "not values"

/-- From point `(n, i)`: releases `both` and makes a host call. -/
def endsBoth (n i : Nat) : List (ActId → Row Pt) :=
  [ fun a => .finish (.scopeExit [] [(v a "both", Owned.handles)] (n, i + 1)),
    fun a => .finish (.host "write" [] false (v a "y") [] (n, i + 2)),
    fun _ => .finish (.ret []) ]

/-- The first member creates a shared object of its own and releases its one
handle with its handle of the members' frozen object, in one value. -/
def memberEndsBoth : Script := ⟨[
  nestedRoot .frozen,
  [ fun a => .finish (.create .shared Owned.handles (u8 8) (v a "s") (1, 1)),
    bundles "s" "h" (1, 2) ] ++ endsBoth 1 2,
  releases 2 ]⟩

/-- Context `[0]` has a value that holds the last handle of a shared object and
one of the frozen object whose other handle the second member has. The first
member makes a host call, whose turn the orders below never give it. -/
def contextEndsBoth : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "p") (0, 1)),
    fun a => .consume (v a "p") fun h =>
      match h with
      | .owned x => .finish (.create .frozen Owned.handles x (v a "o") (0, 2))
      | _ => .outside "not a value",
    fun a => .finish (.create .shared Owned.handles (u8 8) (v a "s") (0, 3)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 4))),
    bundles "s" "o" (0, 5),
    fun a => .consume (v a "both") fun h => .finish (.start (3, 0) [("both", h)] none (0, 6)),
    fun a => .consume (v a "o2") fun k => .finish (.overlap [((1, 0), []), ((2, 0), [("h", k)])] [] (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.host "write" [] false (v a "y") [] (1, 1)),
    fun _ => .finish (.ret []) ],
  releases 2, endsBoth 3 0 ]⟩

/-- The second member's end of the outer handle comes first and `last`'s
second; no strand has its turn to end the inner one. `last` ends the one
handle of `own` and is given the first host call; no strand has the turn of
the second. -/
def stoppedInCleanup (own : ObjId) (last second : StrandId) : Env :=
  { inputs := {
      hostOrder := [last, [9]],
      handleEndOrder := fun o =>
        if o == outer then [second, last] else if o == inner then [[9]] else if o == own then [last] else [] },
    overlap := fun _ _ => true }

def memberOwn : ObjId := ([0], 0)
def memberEnv : Env := stoppedInCleanup memberOwn [0] [1]
def contextOwn : ObjId := ([], 2)
def contextEnv : Env := stoppedInCleanup contextOwn [0] [2]

/-- `c` stops in the frozen object's cleanup, the state of `own` gone and no
host call made. -/
def stopsAfter (c : Script) (env : Env) (own : ObjId) : Bool :=
  everyFinal c env fun m => takenFaithfulB pathJudges (oneSite noAccess) c env m && m.ended.isNone &&
    !owesNothingB m && (m.obj? own).any (!·.live) && (m.store.root? (.state own)).isNone && (hostArgs m).isEmpty

-- The premises the pieces take hold, and the execution is one such.
#guard stopsAfter memberEndsBoth memberEnv memberOwn
#guard stopsAfter contextEndsBoth contextEnv contextOwn

/-- At every serial machine past the release of `own`'s state and before a host
call, strand `s` has a step that ends no handle, so that no order of handle ends
stops it. Its host call has the turn in the order `stoppedInCleanup` gives, and
in each that `MemberReordering` admits; the orders of the other effects are
empty. -/
def neverStops (c : Script) (own : ObjId) (s : StrandId) : Bool :=
  let ms := (pathsBy c takeAll serialOk 40 (Machine.start c)).map (·.2)
  let past := ms.filter fun m => (m.obj? own).any (!·.live) && (m.store.root? (.state own)).isNone && (hostArgs m).isEmpty
  !past.isEmpty && past.all fun m =>
    match stepStrand c takeAll m s with
    | .next _ effs => effs.all fun e => !(e matches .handleEnd _)
    | _ => false

#guard neverStops memberEndsBoth memberOwn [0]
#guard neverStops contextEndsBoth contextOwn [0]

-- The conclusions of the three simulation statements hold of both.
#guard everyFinal memberEndsBoth memberEnv fun m => simulationAt memberEndsBoth memberEnv m 40
#guard everyFinal contextEndsBoth contextEnv fun m => simulationAt contextEndsBoth contextEnv m 40

-- No rearrangement leaves the serial part without a step, so the statement
-- cannot ask it here.
#guard [(memberEndsBoth, memberEnv), (contextEndsBoth, contextEnv)].all fun (c, env) =>
  everyFinal c env fun m =>
    let rs := reorderingsAt c env m 40
    !rs.isEmpty && rs.all fun (env', _, m₁, _, _) => !noSerialStepB c env' m₁ m₁

-- So do the pieces, whose premises both meet.
#guard everyFinal memberEndsBoth memberEnv fun m => piecesAt memberEndsBoth memberEnv m 40
#guard everyFinal contextEndsBoth contextEnv fun m => piecesAt contextEndsBoth contextEnv m 40

/-! ## Finals that owe nothing after the cleanup moved -/

/-- `memberEndsBoth`, the first member making a second host call, whose turn
`goesThrough` gives to no strand. -/
def memberThenWaits : Script := ⟨[
  nestedRoot .frozen,
  [ fun a => .finish (.create .shared Owned.handles (u8 8) (v a "s") (1, 1)),
    bundles "s" "h" (1, 2),
    fun a => .finish (.scopeExit [] [(v a "both", Owned.handles)] (1, 3)),
    fun a => .finish (.host "write" [] false (v a "y") [] (1, 4)),
    fun a => .finish (.host "write" [] false (v a "y") [] (1, 5)),
    fun _ => .finish (.ret []) ],
  releases 2 ]⟩

/-- As `stoppedInCleanup`, the inner object's order naming `last`, so that its
cleanup and its host call go through. The order of host calls names no strand
that runs after that call. -/
def goesThrough (own : ObjId) (last second : StrandId) : Env :=
  { inputs := {
      hostOrder := [last, [9]],
      handleEndOrder := fun o =>
        if o == outer then [second, last] else if o == inner || o == own then [last] else [] },
    overlap := fun _ _ => true }

/-- `c` stops for good before the members' join, no strand owing a step, `last`
having cleaned up the members' object, released the state of `own` and made its
host call. -/
def stopsOwingNothing (c : Script) (env : Env) (own : ObjId) (last : StrandId) : Bool :=
  everyFinal c env fun m => takenFaithfulB pathJudges (oneSite noAccess) c env m && m.ended.isNone &&
    owesNothingB m && !settledB m && (m.store.root? (.state own)).isNone && (hostArgs m).length == 1 &&
    m.trace.toList.any fun e => e.strand == last && (e.kind matches .endOfLife ([], 1) _)

#guard stopsOwingNothing memberThenWaits (goesThrough memberOwn [0] [1]) memberOwn [0]
#guard stopsOwingNothing contextEndsBoth (goesThrough contextOwn [0] [2]) contextOwn [0]

-- The last clause of `TakenReordersToSerial` still asks that no serial step be
-- left, since no strand owes one, though in order another strand cleans up.
#guard everyFinal memberThenWaits (goesThrough memberOwn [0] [1]) fun m =>
  piecesAt memberThenWaits (goesThrough memberOwn [0] [1]) m 40 &&
    simulationAt memberThenWaits (goesThrough memberOwn [0] [1]) m 40
#guard everyFinal contextEndsBoth (goesThrough contextOwn [0] [2]) fun m =>
  piecesAt contextEndsBoth (goesThrough contextOwn [0] [2]) m 40 &&
    simulationAt contextEndsBoth (goesThrough contextOwn [0] [2]) m 40

end Probe.CleanupCutByOrder
