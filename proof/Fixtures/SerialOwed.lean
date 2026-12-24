import Fixtures.NestingLevels
import Fixtures.ReplayQueues

/-! # Steps a strand owes, between two adjacent levels -/

namespace Probe.SerialOwed

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps Probe.NestingLevels

/-- Print what a walk gives, as an error so that the check lists it. -/
def tell (name : String) (r : Except String (List SerialKind)) : IO Unit :=
  throw <| IO.userError <| name ++ ": " ++ match r with
    | .ok met => s!"holds, {reprStr met}"
    | .error e => s!"FAILS, {e}"

/-- Each member writes the mark, releases the place it marked and marks it
again. -/
def markRelease : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C"))]), ((1, 0), [("c", .ref (v a "C"))])]
      [{ cell := v a "C", family := .mark (u8 9) }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .write p (.owned (u8 9)) (.finish (.scopeExit [] [(p, fun _ => [])] (1, 1)))
      | _ => .outside "not a reference",
    fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .write p (.owned (u8 9)) (.finish (.goto (1, 2)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- Each member keeps the cell's value in a binding, adds to the cell and
releases the binding, whose value differs in order from the taken one. -/
def releaseKept : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
       ((1, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
      [{ cell := v a "C", family := addFamily }] (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c => .read (v a "x") fun x =>
      match c, x with
      | .ref p _, .owned d => .read p fun w =>
        match w with
        | .owned u => .write (v a "t") (.owned u) (.write p (.owned (addCodes u d))
            (.finish (.scopeExit [] [(v a "t", fun _ => [])] (1, 1))))
        | _ => .outside "not a value"
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- A context and two members each hold one handle of an object and release
it, so any of the three ends the last one. -/
def besideContext (kind : ObjKind) : Script := ⟨[
  [ fun a => .finish (.create kind Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 2))),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o3") (0, 3))),
    fun a => .consume (v a "o3") fun h => .finish (.start (3, 0) [("h", h)] none (0, 4)),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 5)),
    fun _ => .finish (.join (0, 6)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  CleanupTransfer.releases 1, CleanupTransfer.releases 2, CleanupTransfer.releases 3 ]⟩

/-- The first member calls a function that owns a handle and replaces its own
activation, so its strand owes the handle's release and the drop. -/
def tailRelease : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 1)),
    fun a => .read (v a "o") (handleOf fun o => .finish (.share o (v a "o2") (0, 2))),
    fun a => .consume (v a "o") fun h => .consume (v a "o2") fun k =>
      .finish (.overlap [((1, 0), [("h", h)]), ((2, 0), [("h", k)])] [] (0, 3)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .consume (v a "h") fun h => .finish (.call (3, 0) [("h", h)] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  CleanupTransfer.releases 2,
  [ fun a => .finish (.tail (3, 1) [] [(v a "h", Owned.handles)]),
    fun _ => .finish (.ret []) ]
]⟩

#eval tell "releaseRewrite 1" (levelReport ReplayQueues.releaseRewrite takeAll 1)
#eval tell "releaseRewrite 0" (levelReport ReplayQueues.releaseRewrite takeAll 0)
#eval tell "markRelease" (levelReport markRelease takeAll 0)
#eval tell "releaseKept" (levelReport releaseKept takeAll 0)
#eval tell "besideContext frozen" (levelReport (besideContext .frozen) takeAll 0)
#eval tell "besideContext shared" (levelReport (besideContext .shared) takeAll 0)
#eval tell "tailRelease" (levelReport tailRelease takeAll 0)
#eval tell "nestedRoot shared" (levelReport (⟨[CleanupTransfer.nestedRoot .shared, CleanupTransfer.releases 1, CleanupTransfer.releases 2]⟩ : Script) takeAll 0)
#eval tell "views" (if addJudge.runPermits [accumulatorView, accumulatorView] &&
  premisesHold addJudges (oneSite [accumulatorView, accumulatorView]) releaseKept takeAll then .ok [] else .error "premises")

end Probe.SerialOwed
