import Fixtures.NestingLevels
import Fixtures.ReplayQueues

/-! # Steps a strand owes, between two adjacent levels -/

namespace Probe.SerialOwed

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps Probe.NestingLevels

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

-- The member's copy is empty between the release and the write that follows,
-- and in order the cell is.
#guard partsHold ReplayQueues.releaseRewrite takeAll 1 [.owed]
#guard partsHold ReplayQueues.releaseRewrite takeAll 0 [.owed]
#guard partsHold markRelease takeAll 0 [.owed]
#guard partsHold releaseKept takeAll 0 [.owed]
#guard choiceHoldsB addJudges (oneSite [accumulatorView, accumulatorView]) releaseKept takeAll
-- An object's last handle ended by a member or by a context beside the site.
#guard partsHold (besideContext .frozen) takeAll 0 [.owed]
#guard partsHold (besideContext .shared) takeAll 0 [.owed]
#guard partsHold tailRelease takeAll 0 [.owed]
#guard neverStuck markRelease takeAll && neverStuck markRelease {}
#guard [ObjKind.frozen, .shared].all fun k => neverStuck (besideContext k) takeAll && neverStuck (besideContext k) {}
#guard neverStuck tailRelease takeAll && neverStuck tailRelease {}

end Probe.SerialOwed
