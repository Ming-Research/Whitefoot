import Fixtures.NestingLevels

/-! # Calls and returns between two adjacent levels -/

namespace Probe.SerialCalls

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.ConcurrencyLemmas Probe.MemberSteps Probe.NestingLevels

/-- Print what a walk gives, as an error so that the check lists it. -/
def tell (name : String) (r : Except String (List SerialKind)) : IO Unit :=
  throw <| IO.userError <| name ++ ": " ++ match r with
    | .ok met => s!"holds, {reprStr met}"
    | .error e => s!"FAILS, {e}"

/-- Calls a function with `x`, adds its result to the cell and returns. The
function keeps the cell's value in a binding of its own, which differs in
order from the taken one. -/
def addsResult (callee : Nat) (self : Nat) : List (ActId → Row Pt) :=
  [ fun a => .read (v a "c") fun c => .read (v a "x") fun x =>
      .finish (.call (callee, 0) [("c", c), ("x", x)] [v a "d"] (self, 1)),
    fun a => .read (v a "c") fun c => .read (v a "d") fun d =>
      match c, d with
      | .ref p _, .owned e => .read p fun w =>
        match w with
        | .owned u => .write p (.owned (addCodes u e)) (.finish (.ret []))
        | _ => .outside "not a value"
      | _, _ => .outside "not a reference" ]

def keepsCell (self : Nat) : List (ActId → Row Pt) :=
  [ fun a => .read (v a "c") fun c =>
      match c with
      | .ref p _ => .read p fun w => .write (v a "t") w (.finish (.goto (self, 1)))
      | _ => .outside "not a reference",
    fun a => .read (v a "x") fun x =>
      match x with
      | .owned w => .finish (.ret [w])
      | _ => .outside "not a value" ]

/-- Calls `callee` with `x` and returns its result. -/
def passes (callee self : Nat) : List (ActId → Row Pt) :=
  [ fun a => .read (v a "x") fun x => .finish (.call (callee, 0) [("x", x)] [v a "y"] (self, 1)),
    fun a => .read (v a "y") fun y =>
      match y with
      | .owned w => .finish (.ret [w])
      | _ => .outside "not a value" ]

/-- Replaces its activation, then returns what it was passed. -/
def transfers (self : Nat) : List (ActId → Row Pt) :=
  [ fun a => .read (v a "x") fun x => .finish (.tail (self, 1) [("z", x)] []),
    fun a => .read (v a "z") fun z =>
      match z with
      | .owned w => .finish (.ret [w])
      | _ => .outside "not a value" ]

def twoAdds (a : ActId) (member : Nat) (next : Pt) : Control Pt :=
  .overlap
    [((member, 0), [("c", .ref (v a "C")), ("x", .owned (u8 3))]),
     ((member, 0), [("c", .ref (v a "C")), ("x", .owned (u8 4))])]
    [{ cell := v a "C", family := addFamily }] next

/-- A context calls, transfers and returns its result while the entry's
members run, each calling a function that returns a value. -/
def contextCalls : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (3, 0) [("x", .owned (u8 5))] (some (v a "r")) (0, 2)),
    fun a => .finish (twoAdds a 1 (0, 3)),
    fun a => .finish (.joinOne (v a "r") (0, 4)),
    fun a => exitWith (v a "C") ],
  addsResult 2 1, keepsCell 2, passes 4 3, transfers 4 ]⟩

/-- The entry calls and transfers while the members of a context's site run. -/
def entryCalls : Script := ⟨[
  [ fun _ => .finish (.start (3, 0) [] none (0, 1)),
    fun a => .finish (.call (4, 0) [("x", .owned (u8 5))] [v a "r"] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun a => exitWith (v a "r") ],
  addsResult 2 1, keepsCell 2,
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (3, 1))),
    fun a => .finish (twoAdds a 1 (3, 2)),
    fun _ => .finish (.ret []) ],
  transfers 4 ]⟩

/-- Each member moves the cell's value out, passes it to a function and writes
the result back, so the member's copy is empty through a call and a return. -/
def movedThroughCall : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (twoAdds a 1 (0, 2)),
    fun a => exitWith (v a "C") ],
  [ fun a => .read (v a "c") fun c => .read (v a "x") fun x =>
      match c with
      | .ref p _ => .consume p fun w => .finish (.call (2, 0) [("w", w), ("x", x)] [v a "d"] (1, 1))
      | _ => .outside "not a reference",
    fun a => .read (v a "c") fun c => .read (v a "d") fun d =>
      match c with
      | .ref p _ => .write p d (.finish (.ret []))
      | _ => .outside "not a reference" ],
  [ fun a => .read (v a "w") fun w => .read (v a "x") fun x =>
      match w, x with
      | .owned u, .owned d => .finish (.ret [addCodes u d])
      | _, _ => .outside "not a value" ] ]⟩

/-- A context returns a handle no binding receives, so its last return owes the
result's release, while the members of the entry's site run. -/
def discardedHandle : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "o") (0, 2)),
    fun a => .consume (v a "o") fun h =>
      .finish (.start (3, 0) [("h", h)] none (0, 3) (some Owned.handles)),
    fun a => .finish (twoAdds a 1 (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun a => exitWith (v a "C") ],
  addsResult 2 1, keepsCell 2,
  [ fun a => .consume (v a "h") fun h =>
      match h with
      | .owned w => .finish (.ret [w])
      | _ => .outside "not a value" ] ]⟩

#eval tell "contextCalls" (levelReport contextCalls takeAll 0 200)
#eval tell "entryCalls 1" (levelReport entryCalls takeAll 1 200)
#eval tell "entryCalls 0" (levelReport entryCalls takeAll 0 200)
#eval tell "movedThroughCall" (levelReport movedThroughCall takeAll 0 200)
#eval tell "discardedHandle" (levelReport discardedHandle takeAll 0 200)
#eval tell "finals" (.error (reprStr
  [(finals contextCalls takeAll).map (·.ended.isSome), (finals entryCalls takeAll).map (·.ended.isSome),
   (finals movedThroughCall takeAll).map (·.ended.isSome), (finals discardedHandle takeAll).map (·.ended.isSome)]))

end Probe.SerialCalls
