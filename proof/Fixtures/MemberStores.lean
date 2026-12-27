import Fixtures.ArgumentRuns
import Whitefoot.WalkClosure

/-! # The stores a proof of typed member writes compares [EXEC-2, PAR-1]

The same machine can be reached through different stores at a launch
and at a writing step. An address type alone also says too little about
the value the store holds on the way to the selected place.
-/

namespace ArgumentRuns.MemberStores

open Kernel
open Probe (Pt v)
open OwnFixture (cells u empty full)

def root := v ([], 0) "a"

/-- An outer member calls a function that launches two members. The
other calls a function that returns without recording any event. -/
def code : CaseCode := ⟨Probe.Dedup.Rows.ofFns [
  [initial (u 1), fun _ => .finish (.overlap
    [((1, 0), bound [("r", .ref root)]), ((2, 0), [])] [] (0, 2)), exit],
  [into "r" fun p => call 3 [("r", .ref p)] (1, 1), leave],
  [fun _ => call 4 [] (2, 1), leave],
  [into "r" fun p => .finish (.overlap
    [((5, 0), bound [("r", .ref p)]), ((6, 0), [])] [] (3, 1)), leave],
  [leave],
  [into "r" fun p => call 7 [("r", .ref p)] (5, 1), leave],
  [fun _ => call 4 [] (6, 1), leave],
  [into "r" fun p => .write p (.owned (u 7)) (.finish (.ret []))]], none⟩

def advance (m : Machine Pt) (s : StrandId) := stepAt code env m (.strand s)

/-- All machine fields, including the trace and the launch record. No
function-valued walk is present in these executions. -/
def same := Machine.compareWith (P := Pt)
  (Strand.compareWith (fun _ => Mode.sameB) Pending.sameB (fun a b => a.isNone && b.isNone))
  (fun a b => a.isEmpty && b.isEmpty)

def tryOrders : Option Bool := do
  let m ← advance (Machine.start code) []
  let m ← advance m []
  let m ← advance m [0]
  let early ← advance m [1]
  let late ← advance early [1]
  let launchAndCall := fun n => (advance n [0]).bind fun n' => advance n' [0, 0]
  let a ← launchAndCall early
  let b ← launchAndCall late
  let a' ← advance a [0, 0]
  let b' ← advance b [0, 0]
  let endA ← advance a' [1]
  return decide (early.store ≠ late.store) && decide (a.store ≠ b.store) &&
    decide (early.trace = late.trace) && decide (a.trace = b.trace) &&
    a.store.get? root == some (.owned (u 1)) && b.store.get? root == some (.owned (u 1)) &&
    b'.store.get? root == some (.owned (u 7)) && !races b'.trace && same endA b'

#guard tryOrders == some true

/-- The outer slot must exist to type the inner one. The inner slot
itself can be vacant. -/
def types (outer : Owned) : Option String × Option String :=
  let st : Store := { roots := [(root.root, .owned outer)], acts := [([], 0)] }
  let ty := "Ring<Slots<u64>>"
  let path := Layout.slotPath 0 ++ Layout.slotPath 0
  (RowEdit.addressTy cells st (fun _ => some ty) (root.below path), typeAtPath cells ty outer path)

#guard types (empty 1) == (some "u64", none)
#guard types (full [empty 1]) == (some "u64", some "u64")

end ArgumentRuns.MemberStores
