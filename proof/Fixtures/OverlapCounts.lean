import Fixtures.RaceParts

/-!
# Counts and event order across a taken launch

The scripts use the interpreter's own steps. Each member reads the frozen
value through its handle, contributes to C and ends the handle. The starter
can keep a third handle across the reduction. The two malformed variants
change only the launch row.
-/

namespace Probe.OverlapCounts

open Kernel Probe.Concurrency Probe.ConcurrencyPremises Probe.RaceParts

def x : StrandId := [0]
def y : StrandId := [1]
def target := v ([], 0) "C"
def frozenValue : Place := ⟨.frozen firstObject, []⟩

inductive Launch where
  | move | duplicate | omitCell
  deriving DecidableEq

def script (keep nested : Bool) (how : Launch := .move) : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => if keep then
        .read (v a "a") (handleOf fun o => .finish (.share o (v a "k") (0, 3)))
      else .finish (.goto (0, 3)),
    fun a => .write (v a "C") (.owned (u8 5)) (.finish (.goto (0, 4))),
    fun a =>
      let member := fun h d => [("h", h), ("c", Held.ref (v a "C")), ("x", .owned (u8 d))]
      let launch : Held → Row Pt := fun h => Row.consume (v a "b") fun b =>
        .finish (.overlap
          [((1, if nested then 0 else 1), member h 3), ((1, 1), member b 4)]
          (if how == .omitCell then [] else [{ cell := v a "C", family := .op (u8 0) addCodes }]) (0, 5))
      if how == .duplicate then .read (v a "a") launch else .consume (v a "a") launch,
    fun a => .finish (.scopeExit [] (if keep then [(v a "k", Owned.handles)] else []) (0, 6)),
    fun a => exitWith (v a "C") ],
  [ fun a => .finish (.overlap [((2, 0), [("r", .ref (v a "h"))]), ((2, 1), [])] [] (1, 1)),
    fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 2))),
    fun a => accumulateBy addCodes a (1, 3),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 4)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r => match r with
      | .ref p _ => .read p (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.ret []))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

def choice (order : List StrandId) : Env := { endOrder order with overlap := fun _ _ => true }

def launchTurns : List StrandId := List.replicate 5 []

def counted (m : Machine Pt) : Bool :=
  handlesCountedAt m && placesCounted m firstObject &&
    (m.obj? firstObject).all fun ob => !ob.live || ob.handles == (holders m firstObject).length

def ordered (s : Step Pt) : Bool :=
  handlesOrdered s && conflictsOrdered (fun _ => true) s && !races s.after.trace

def checked (s : Step Pt) : Bool := counted s.after && ordered s

def views : Sites :=
  let view := fun name => { accumulatorView with accesses :=
    [rd ["F"], { use := .consume, place := some [name] }] ++ accumulatorView.accesses }
  { oneSite [view "a", view "b"] with
    place := fun _ _ _ q => if q == ["F"] then some frozenValue else rootPlace q }

def fits (c : Script) (s : Step Pt) : Bool :=
  sitesAtChoice (choice [x, y]) (pathJudges (identities := ["add"])) views c s.before

/-- The launch without a move leaves the old root holding a third handle.
With no copies, the second accumulation reads the first member's write. -/
def control (how : Launch) (turns : List StrandId) : Option (Bool × Bool × Bool) := do
  let c := script false false how
  let steps ← stepsAlong c (choice [x, y]) (launchTurns ++ turns)
  let last ← steps.getLast?
  let launch ← steps[4]?
  guard ((steps.dropLast.all checked) && !races last.before.trace)
  return (fits c launch, counted last.after, ordered last)

def contributions := [x, y, x, y]

#guard control .move contributions == some (true, true, true)
#guard control .duplicate [] == some (true, true, true)
#guard control .omitCell contributions == some (true, true, true)

end Probe.OverlapCounts
