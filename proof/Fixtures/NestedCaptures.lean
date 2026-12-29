import Fixtures.OwnershipCounterexamples

/-! # A continuing path through an inner backedge (REF-1)

The outer loop has just one backedge, the earlier arm of a branch
in the inner loop. The other arm reaches it via the inner backedge.
The alias s is formed once per outer iteration. -/

namespace NestedCaptures

open Kernel OwnFixture OwnCounter

def body : Body T :=
  { locals := [("xs", "Array<u64>", .own), ("y", "u64", .own), ("i", "u64", .own),
      ("again", "bool", .own), ("r", "u64", .ref), ("s", "u64", .ref)]
    syms := [(7, "i")]
    nodes := [
      nd [.init "xs" (.leaf (lit (.fullArray [u 2, u 3]))), .init "y" (.leaf (lit (u 4))),
          .init "i" (.leaf (lit (u 0))), .init "again" (.leaf (lit (bool false))),
          .formRef "r" (B "y")] [1],
      nd [.formRef "s" (via "r")] [2],
      nd [.branch (B "again")] [3, 4],
      nd [.scopeExit [["s"]]] [] (some 1),
      nd [.formRef "r" (at_ "xs" [.index "Array<u64>" 7])] [5],
      nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [] (some 2)] }

def loop : Lowered := { prog := [body], nodeFacts := [((0, 4), .ltLen 7 (B "xs"))] }
def sym : Sym := .header 2 "r" (.binding "xs") [.index] 0
def candidate := at_ "xs" [.index "Array<u64>" sym]

#eval expectEq "rebindings" (reboundAt body 1, reboundAt body 2) (["s"], ["r"])
#eval expectEq "ownership" (rejectionsOf loop, premisesMissed loop) ([], [])
#guard programPremisesHold loop
#guard (analyzeBody cells (loop.pr 0) body).converged

def keeps (j : Nat) : Bool := Id.run do
  let some (a, rb) := entryAt cells loop 0 j | return false
  return !rb.contains "s" && a.holders.any fun s =>
    s.name == "s" && s.invalid.isNone && s.targets.any fun l => l.syms.contains sym

#guard [2, 4, 5].all keeps

def point (n : Nat) (k : Nat) : Bool :=
  let m := (checkRun loop n).machine
  stepsAt m (· == (0, 2)) && m.store.root? (.binding ([], 0) "r") ==
    some (.ref ((Place.binding ([], 0) "xs").below [Layout.slots, k])) &&
    m.store.root? (.binding ([], 0) "s") == some (.ref (Place.binding ([], 0) "y")) &&
    descriptor m.store (Place.binding ([], 0) "xs") == some (2, 0, 2) &&
    match entryAt cells loop 0 2 with
    | none => false
    | some (a, rb) => rb.contains "r" && a.holders.any fun r =>
      r.name == "r" && r.invalid.isNone && r.targets == [.path (B "y"), .path candidate] &&
        holderSelected cells (fun _ => k) m.store ([], 0) r

def traceAt (n : Nat) :=
  let m := (checkRun loop n).machine
  ((rootFrame m).map fun (_, f) => (f.point, f.act), stepsAt m (· == (0, 2)),
    descriptor m.store (Place.binding ([], 0) "xs"),
    (m.store.root? (.binding ([], 0) "r")).bind Held.targets |>.map (·.map (·.path)),
    m.store.root? (.binding ([], 0) "s") == some (.ref (Place.binding ([], 0) "y")))

#eval expectEq "prefix" (checkRun loop 13).findings []
#eval expectEq "steps" ((List.range 13).map traceAt) []
#eval expectEq "targets" ((locationsAt loop 2 "r").map fun l =>
  (l == .path (B "y"), l == .path candidate, l.syms.map toString)) []
#eval expectEq "arrivals" (point 5 0, point 8 1) (true, true)

end NestedCaptures
