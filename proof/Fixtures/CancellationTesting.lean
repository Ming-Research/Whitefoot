import Fixtures.OwnershipAtomicTesting
import Fixtures.StopReasons

/-!
# Cancellation handles as handles of a shared object (#1896)

`std::time`'s cancellation functions, written as bodies of the events every
shared object has: a creation, a further handle, a scope exit and an atomic
statement. The reference is the text of [PRE-2]: `cancel_source` creates the
state unfired, `cancel_share`, `cancel_watch` and `cancel_state` give handles
of that state, `cancel_fire` makes the transition in an atomic statement, a
close drops one handle and fires nothing, and `cancel_never` gives a watch of
a state whose source has ended.

The program waits for the state a started context fires. One run of it is
checked: the relation holds at every step and it ends with status 0. Each
control changes one thing and must be refused, or must not reach the end.
-/

namespace OwnCancel

open Kernel OwnFixture

def state (b : Bool) : Src T := .agg false 0 [lit (bool b)]

/-- The handle a source or a watch holds, through a reference to it. -/
def held (r : String) : RPlace T := via r [.field 0]

/-- A function that returns another handle of the state, in `wrap` or bare. -/
def further (param handle result : T) (wrap : Bool) : Body T :=
  { params := [("from", param, .ref)], locals := [("one", handle, .own)], result := some result,
    row := [rowReads "from"],
    nodes := [
      nd [.handle "one" (held "from")] [1],
      nd [.ret (some (if wrap then .agg false 0 [mv (B "one")] else .leaf (mv (B "one")))) none] []] }

def cancelSource : Body T :=
  { locals := [("one", "Shared<CancelState>", .own)], result := some "CancelSource",
    nodes := [
      nd [.share "one" (state false) "CancelState"] [1],
      nd [.ret (some (.agg false 0 [mv (B "one")])) none] []] }

def cancelShare := further "CancelSource" "Shared<CancelState>" "CancelSource" true
def cancelWatch := further "CancelSource" "SharedRead<CancelState>" "CancelWatch" true
def cancelState := further "CancelWatch" "SharedRead<CancelState>" "SharedRead<CancelState>" false

/-- `cancel_fire`, on a parameter of the given type. -/
def cancelFire (param : T := "CancelSource") : Body T :=
  { params := [("source", param, .ref)], locals := [("v", "CancelState", .ref)], row := [rowReads "source"],
    nodes := [
      nd [.atomicBegin "v" (held "source") {}] [1],
      nd [.assign (via "v" [.field 0]) (.leaf (lit (bool true))), .scopeExit []] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [retUnit] []] }

/-- A close; `drops` whether it ends the handle. -/
def close (param : T) (drops : Bool := true) : Body T :=
  { params := [("handle", param, .own)],
    nodes := [nd (if drops then [.scopeExit [["handle"]]] else []) [1], nd [retUnit] []] }

/-- `cancel_never`: a source, a watch of it and the end of the source. -/
def cancelNever : Body T :=
  { locals := [("source", "CancelSource", .own), ("watch", "CancelWatch", .own)], result := some "CancelWatch",
    nodes := [
      nd [.call 1 [] [] (some "source") false] [1],
      nd [.call 3 [.ref (B "source")] [] (some "watch") false] [2],
      nd [.scopeExit [["source"]]] [3],
      nd [.ret (some (.leaf (mv (B "watch")))) none] []] }

/-- The started context: it fires, if `fires`, and closes its source. -/
def firing (fires : Bool := true) : Body T :=
  { params := [("source", "CancelSource", .own)],
    nodes := [
      nd (if fires then [.call 5 [.ref (B "source")] [B "source"] none false] else []) [1],
      nd [.call 6 [.own (mv (B "source"))] [] none false] [2],
      nd [retUnit] []] }

/-- The row of a statement whose handle is read-only. -/
def readOnlyBegin (node : Nat) : Pt × (Row Pt → Row Pt) :=
  ((0, node), patchRow (fun _ v => v) fun
    | .atomicBegin o header next => .atomicBegin o { header with readOnly := true } next
    | ctl => ctl)

/-- `main`: makes a source, another and a watch, starts the context that
fires with the second, and waits for the state through a view of the watch. -/
def waits (fires : Bool := true) (closeWatch := close "CancelWatch") : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("source", "CancelSource", .own), ("other", "CancelSource", .own), ("watch", "CancelWatch", .own),
          ("view", "SharedRead<CancelState>", .own), ("s", "CancelState", .ref)],
        nodes := [
          nd [.call 1 [] [] (some "source") false] [1],
          nd [.call 2 [.ref (B "source")] [] (some "other") false] [2],
          nd [.call 3 [.ref (B "source")] [] (some "watch") false] [3],
          nd [.call 6 [.own (mv (B "source"))] [] none false] [4],
          nd [.start 8 [mv (B "other")] none] [5],
          nd [.call 4 [.ref (B "watch")] [] (some "view") false] [6],
          nd [.atomicBegin "s" (B "view") { guard := [via "s" [.field 0]] }] [7],
          nd [.atomicEnd "s"] [8],
          nd [.scopeExit [["s"]]] [9],
          nd [.join] [10],
          nd [.call 7 [.own (mv (B "watch"))] [] none false] [11],
          nd [.scopeExit [["view"]]] [12],
          nd [retStatus 0] []] },
      cancelSource, cancelShare, cancelWatch, cancelState, cancelFire, close "CancelSource", closeWatch, firing fires]
    guards := [((0, "s"), fun hs => hs.all fun h => (OwnFixture.ownedOf h).isTrue)]
    patch := [readOnlyBegin 6] }

/-- `main`: makes a watch by `cancel_never`, closes it and waits through a
view of it until the state's `fired` is `fired`. -/
def never (fired : Bool) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("watch", "CancelWatch", .own), ("view", "SharedRead<CancelState>", .own), ("s", "CancelState", .ref)],
        nodes := [
          nd [.call 8 [] [] (some "watch") false] [1],
          nd [.call 4 [.ref (B "watch")] [] (some "view") false] [2],
          nd [.call 7 [.own (mv (B "watch"))] [] none false] [3],
          nd [.atomicBegin "s" (B "view") { guard := [via "s" [.field 0]] }] [4],
          nd [.atomicEnd "s"] [5],
          nd [.scopeExit [["s"]]] [6],
          nd [.scopeExit [["view"]]] [7],
          nd [retStatus 0] []] },
      cancelSource, cancelShare, cancelWatch, cancelState, cancelFire, close "CancelSource", close "CancelWatch",
      cancelNever]
    guards := [((0, "s"), fun hs => hs.all fun h => (OwnFixture.ownedOf h).isTrue == fired)]
    patch := [readOnlyBegin 3] }

/-- `main`: makes a source and a watch, fires through a reference to the one
of `param`'s type, and closes both. -/
def firesThrough (param : T) : Lowered :=
  { prog := [
      { result := some "Status",
        locals := [("source", "CancelSource", .own), ("watch", "CancelWatch", .own)],
        nodes := [
          nd [.call 1 [] [] (some "source") false] [1],
          nd [.call 3 [.ref (B "source")] [] (some "watch") false] [2],
          nd [.call 5 [.ref (B (if param == "CancelSource" then "source" else "watch"))] [] none false] [3],
          nd [.call 6 [.own (mv (B "source"))] [] none false] [4],
          nd [.call 7 [.own (mv (B "watch"))] [] none false] [5],
          nd [retStatus 0] []] },
      cancelSource, cancelShare, cancelWatch, cancelState, cancelFire param, close "CancelSource",
      close "CancelWatch"] }

/-- The premises the program misses. -/
def missed (L : Lowered) : List String :=
  [("accepted", accepted cells L.pr L.prog), ("programFormed", programFormed cells L.pr L.prog),
   ("callsTyped", callsTyped cells L.prog), ("readOnlyStatesKept", readOnlyStatesKept cells L.pr L.prog),
   ("closed", L.prog.all (·.atomicsClosed)), ("releases", programReleasesOwners cells L.pr L.prog)].filterMap
    fun (n, ok) => if ok then none else some n

/-- One run of the code, with the checks of every step: what it finds, the
status it ends with, if it ends, and whether it released each value once. -/
def run (L : Lowered) : String :=
  let r := checkRun L 120
  s!"{r.findings.take 4}, {r.exit}, {r.releasedOnce}"

#eval expectNone "the premises of a program that is cancelled" (missed waits)
#eval expectEq "its run" (run waits) s!"[], {some 0}, true"

-- A context that only closes its source leaves the guard false: the run does not end.
#eval expectEq "a close fires nothing" (missed (waits false), run (waits false))
  ([], s!"[], {(none : Option Nat)}, true")
-- A close that ends no handle leaves its parameter, an owner, to its return.
#eval expectEq "a close that ends no handle" (missed (waits (closeWatch := close "CancelWatch" false))) ["releases"]
-- A firing through a watch writes a state its handle may only read; the same
-- program that fires through its source misses nothing.
#eval expectEq "a firing through a watch" (missed (firesThrough "CancelWatch")) ["readOnlyStatesKept"]
#eval expectEq "a firing through a source" (missed (firesThrough "CancelSource"), run (firesThrough "CancelSource"))
  ([], s!"[], {some 0}, true")

-- The state of a `cancel_never` watch is unfired, and a wait for its firing never ends.
#eval expectEq "a watch that never fires" (missed (never false), run (never false)) ([], s!"[], {some 0}, true")
#eval expectEq "a wait for it" (missed (never true), run (never true)) ([], s!"[], {(none : Option Nat)}, true")

end OwnCancel
