import Fixtures.ReadBodyRows

/-!
# The rows that read held offsets

A statement that moves a field holds the offsets and range endpoints of its other operands
before it releases the owner. Its second row reads each where the place is formed, and the
binding that holds it stays until the statement's exit. A whole operand, and the field
itself, are moved out of the bindings that hold them. Every step of each run is compared
with the node read for its point.

The control takes the offsets instead. The node lists a read of each, so the accesses of
such a row are not the node's.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open Kernel.Modules.Fixtures.Forms (headText)
open OwnFixture (expectEq expectNone)

local instance heldTyDecEq : DecidableEq Ty := Ty.decEq

private def types := "struct Pair { n: u64; h: Shared<u64>; } struct Spots { lo: u64; hi: u64; k: u64; } "

private def look := "fn look(at: &u64, h: Shared<u64>) -> result: u64 reads(at) { return at^; } "
private def peek := "fn peek(run: &[u64], h: Shared<u64>) -> result: u64 reads(run) { return 7_u64; } "
private def take := "fn take(n: u64, h: Shared<u64>) -> result: u64 pure { return n; } "

/-- The offsets are of `s`, and the field that is moved is of `q`. -/
private def heldOffset (fn call : String) : String := withMain (types ++ fn)
  ("let v = array_filled::<u64, 4>(value: 1_u64); let a = shared_new::<u64>(value: 1_u64); " ++
   "let q = Pair(n: 1_u64, h: move a); let s = Spots(lo: 0_u64, hi: 3_u64, k: 1_u64); " ++ call)

/-- A call for each way to spell offsets, and how many held offsets its second row reads. -/
private def heldOffsetCalls : List (String × String × Nat) := [
  ("a literal offset", heldOffset look "let r = look(at: &v[1_u64], h: move q.h);", 0),
  ("an offset", heldOffset look "let r = look(at: &v[s.k], h: move q.h);", 1),
  ("a lower endpoint", heldOffset peek "let r = peek(run: &v[s.lo..3_u64], h: move q.h);", 1),
  ("an upper endpoint", heldOffset peek "let r = peek(run: &v[0_u64..s.hi], h: move q.h);", 1),
  ("both endpoints", heldOffset peek "let r = peek(run: &v[s.lo..s.hi], h: move q.h);", 2),
  ("an element of a run", heldOffset look "let r = look(at: &v[s.lo..s.hi][s.k], h: move q.h);", 3),
  ("an element by value", heldOffset take "let r = take(n: v[s.k], h: move q.h);", 0),
  ("a whole operand", heldOffset take "let r = take(n: s.k, h: move q.h);", 0),
  ("a result list", heldOffset
    "fn both(v: &Array<u64, 4>, s: Spots, q: Pair) -> (x: u64, h: Shared<u64>) reads(v) { return v^[s.k], move q.h; } "
    "let (x, h) = both(v: &v, s: s, q: move q);", 0)]

#eval expectNone "rows that read held offsets and differ from their nodes" <|
  heldOffsetCalls.flatMap fun (what, text, _) => (compared text).map fun d => s!"{what}: {d}\n"

private def heldInstance : String := withMain
  (types ++ look ++ "fn pass<T: drop>(v: &Array<u64, 4>, s: Spots, q: Pair, x: T) -> (n: u64, x: T) reads(v) " ++
    "{ let n = look(at: &v^[s.k], h: move q.h); return n, move x; } ")
  ("let v = array_filled::<u64, 4>(value: 1_u64); let a = shared_new::<u64>(value: 1_u64); " ++
   "let q = Pair(n: 1_u64, h: move a); let s = Spots(lo: 0_u64, hi: 3_u64, k: 1_u64); " ++
   "let (n, x) = pass::<u64>(v: &v, s: s, q: move q, x: 5_u64);")

#eval expectNone "a held offset in an instance" (comparedInstance heldInstance (Modules.Fixtures.prim "u64"))

/-- For each second row of a moved field: how many held bindings it reads, whether its accesses are
the node's, and whether they are with each of those reads a consumption. -/
private def takenInstead (whole : String) : List (Nat × Bool × Bool) :=
  match inputsFrom (headText ++ whole) with
  | none => []
  | some inp => match readBodies inp with
    | .error _ => []
    | .ok r => (alongRun (.int 64 false) inp r id fun n code m st =>
        match st.frames with
        | f :: _ =>
          if f.point.phase != afterPartMove then [] else
          match n.nodeOf f.point with
          | none => []
          | some (fn, j) =>
            let v := n.values m f
            match nodeAt? n.cells n.prog n.answers fn j, execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
            | some (c, a, node), .ok _ evs ctl =>
              let accs := RowEvent.accesses evs
              let held := fun (x : Access) => x.kind == .read && match x.place.root with
                | .binding _ y => y.startsWith "#held"
                | _ => false
              let same := fun (as : List Access) => accessesMatch c.tc v m.store (rowStoreBefore code m st f) f.act
                ctl.pendingDest as (nodeAccesses (keyWidths v) c a node.evs)
              [((accs.filter held).length, same accs,
                same (accs.map fun x => if held x then { x with kind := .consume } else x))]
            | _, _ => []
        | [] => []).2.1

#eval expectEq "the held offsets each second row reads, and those rows with the offsets taken"
  (heldOffsetCalls.map fun (what, text, _) => (what, takenInstead text))
  (heldOffsetCalls.map fun (what, _, n) => (what, [(n, true, n == 0)]))

end Kernel.ReadBodies.Fixtures
