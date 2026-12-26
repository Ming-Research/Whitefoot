import Fixtures.Examples
import Fixtures.Lowering
import Whitefoot.OwnProofs.Common
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.Store

/-!
# The value of a frozen object in the ownership analysis (#2121)

A program reads the value of a frozen object without an atomic statement
[EXEC-2, SHARE-1]. Each program below makes such a read and runs to its end on
the machine: directly, through a reference to a part of the value, and through
a second handle that lies in the value.
-/

namespace Probe.FrozenContents

open Kernel Probe

/-- The root of a frozen object's value. -/
def objectRoot : Root → Bool
  | .frozen _ => true
  | _ => false

section
variable {C P : Type} [Code C P]

/-- Whether the root context's next row makes an access into a frozen value. -/
def contentStep (c : C) (m : Machine P) : Bool :=
  match m.strand? [] with
  | some st =>
    match st.frames with
    | f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ evs _ => (RowEvent.accesses evs).any fun a => objectRoot a.place.root
      | .stuck _ => false
    | [] => false
  | none => false

/-- The first machine on the root context's steps whose next row does so. -/
def contentAt (c : C) : Nat → Machine P → Option (Machine P)
  | 0, _ => none
  | k + 1, m => if contentStep c m then some m else (stepAt c {} m (.strand [])).bind (contentAt c k)

end

/-- `f = frozen_new(7); x = f.inner`: a read of the frozen value. -/
def readsFrozen : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "f") (0, 1)),
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ fun x =>
      .write (v a "x") x (.finish (.goto (0, 2)))),
    fun a => .read (v a "x") fun x =>
      match x with
      | .owned (.int _ _ n) => .finish (.scopeExit ["f", "x"] [(v a "f", Owned.handles)] (0, if n == 7 then 3 else 4))
      | _ => .outside "not a u8",
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- `f = frozen_new(Pair(3, 7)); r = &f.inner.second; x = r^`: a read through a
reference to a part of the frozen value. -/
def readsThroughReference : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (.agg false 0 (.full (u8 3) (.full (u8 7) .nil))) (v a "f") (0, 1)),
    fun a => .read (v a "f") (handleOf fun o => .write (v a "r") (.ref ⟨.frozen o, [1]⟩) (.finish (.goto (0, 2)))),
    fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .read p fun x => .write (v a "x") x (.finish (.goto (0, 3)))
      | _ => .outside "not a reference",
    fun a => .read (v a "x") fun x =>
      .finish (.scopeExit ["f", "r", "x"] [(v a "f", Owned.handles)] (0, if x == .owned (u8 7) then 4 else 5)),
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- `g = frozen_new(7); f = frozen_new(move g); x = f.inner.inner`: a read
through a handle that lies in a frozen value. -/
def readsNested : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 7) (v a "g") (0, 1)),
    fun a => .consume (v a "g") fun g =>
      match g with
      | .owned g => .finish (.create .frozen Owned.handles g (v a "f") (0, 2))
      | _ => .outside "not a handle",
    fun a => .read (v a "f") (handleOf fun o => .read ⟨.frozen o, []⟩ (handleOf fun i =>
      .read ⟨.frozen i, []⟩ fun x => .write (v a "x") x (.finish (.goto (0, 3))))),
    fun a => .read (v a "x") fun x =>
      .finish (.scopeExit ["g", "f", "x"] [(v a "f", Owned.handles)] (0, if x == .owned (u8 7) then 4 else 5)),
    fun _ => .finish (.ret [statusOwned 0]),
    fun _ => .finish (.ret [statusOwned 1]) ] ]⟩

/-- The contrast: the same frame reads its own binding. -/
def readsBinding : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 7)) (.finish (.goto (0, 1))),
    fun a => .read (v a "x") fun _ => .finish (.goto (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ] ]⟩

-- Each program runs to its end, and each but the contrast reaches such a step.
#guard [readsFrozen, readsThroughReference, readsNested, readsBinding].all fun c => exitOf (run c) == some 0
#guard [readsFrozen, readsThroughReference, readsNested].all fun c => (contentAt c 8 (Machine.start c)).isSome
#guard (contentAt readsBinding 8 (Machine.start readsBinding)).isNone

end Probe.FrozenContents
