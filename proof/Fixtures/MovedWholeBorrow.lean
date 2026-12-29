import Fixtures.OwnershipHostTesting
import Fixtures.PartialRowsTesting
import Fixtures.UnreachedReads

/-!
# A borrow of a whole binding that holds nothing (#2226)

`placeExists` asks of a whole binding only that its activation is there. The
row of `f(a: &c, b: 0_u64)`, run after `c` was moved out, forms the reference
without an access, and the place exists although nothing is held there. No path
of the state leads there, for `RefTarget.given` takes the content of the
version even where the path is empty. `Store.borrowedThere` asks for that
content, and the statements about a direct borrow use it.

The body below borrows `out` at that operand, and every comparison of the rows
passes, as in #2231. So the content of the binding is no consequence of the
place's existence together with these comparisons. A body that names `c` is
refused.
-/

namespace MovedWholeBorrow

open Kernel OwnFixture OwnHost OwnStopsTesting PartialRowsTesting

def written : Option (Source × List Tree) := do
  let (src, _, s, _) ← UnreachedReads.reading false "f(a: &c, b: 0_u64);"
  let call ← s.stmt.own.find? (·.prod == "call")
  return (src, (callArgs call.kids).map (·.2))

/-- The host function writes through no parameter. -/
def target : CallTarget :=
  { name := "f", copy := true, waits := true, kind := .host "f" [] false, params := [("a", .ref), ("b", .owned)] }

def callRow : Row Pt :=
  match written with
  | some (src, args) =>
    targetRow (fun _ _ => (0, 4)) Fixture.params src ([], 0) [("c", "c")] 60 target args (at0 "got") (some (0, 4))
  | none => .outside "no source"

def firstOperand (next : Held → Row Pt) : Row Pt :=
  match written with
  | some (src, a :: _) => withAtom Fixture.params src ([], 0) [("c", "c")] 60 a next
  | _ => .outside "no source"

/-- `c` is initialized and moved to `kept`. The call follows, whose first
operand is `operand` in the body. -/
def program (operand : RPlace T) : Lowered :=
  { prog := [
      { results := ["Status"],
        locals := [("out", "u64", .own), ("c", "Slots<u64>", .own), ("kept", "Slots<u64>", .own), ("got", "u64", .own)],
        nodes := [
          nd [.init "out" (.leaf (lit (u 0)))] [1],
          nd [.init "c" (.leaf (lit (storage 2 2 0 [some (u 1), some (u 2)])))] [2],
          nd [.init "kept" (.leaf (mv (B "c")))] [3],
          nd [.call 1 [.ref operand, .own (lit (u 0))] [] ["got"] false] [4],
          nd [.scopeExit [["out", "c", "kept", "got"]]] [5],
          nd [retStatus 0] []] },
      { params := [("a", "u64", .ref), ("b", "u64", .own)], results := ["u64"], host := some ⟨"f", true⟩ }],
    patch := [((0, 3), fun _ => callRow)] }

def other : Lowered := program (B "out")

def same : Lowered := program (B "c")

/-- The place the borrow gives, whether it exists, and whether a reference
can be formed to it. -/
def borrowed : Option (Place × Bool × Bool) := do
  let x ← (sitesOf other).find? (·.frame.point == (0, 3))
  let .ok s [] (.endExecution _ _ (.ref p _)) :=
    execRow x.strand.reach (firstOperand fun h => .finish (.endExecution "" [] h)) x.machine.store [] | none
  return (p, s.placeExists p, s.borrowedThere p)

#guard borrowed == some (at0 "c", true, false)
#guard accepted cells other.pr other.prog
#guard firstRefusal other nine == []
#guard !accepted cells same.pr same.prog

/-! ## The condition

A pair whose binding holds both parts, whose first part was moved out, and
which was moved whole. A binding of a reference holds one too. -/

def pair (parts : Parts) : Store :=
  ({ acts := [([], 0)] } : Store).setRoot (.binding ([], 0) "pair") (some (.owned (.agg false 0 parts)))

def full : Store := pair (.full (u 0) (.full (u 1) .nil))

def partMoved : Store := pair (.vacant (.full (u 1) .nil))

def movedWhole : Store := { acts := [([], 0)] }

/-- The root holds a reference, which has no value of its own to refer to. -/
def referring : Store :=
  ({ acts := [([], 0)] } : Store).setRoot (.binding ([], 0) "pair") (some (.ref (at0 "other") []))

def whole : Place := at0 "pair"

#guard full.borrowedThere whole
-- A value that lacks a part is still a value of its root.
#guard partMoved.borrowedThere whole
#guard movedWhole.placeExists whole && !movedWhole.borrowedThere whole
#guard referring.placeExists whole && referring.holds whole && !referring.borrowedThere whole
-- The slot of the part that was moved is a place still.
#guard partMoved.borrowedThere (whole.below [0]) && !partMoved.holds (whole.below [0])
#guard !movedWhole.borrowedThere (whole.below [0]) && !partMoved.borrowedThere (whole.below [2])

/-- Of a place below its root the condition is that it exists. -/
example (s : Store) (p : Place) (steps : p.path ≠ []) : s.borrowedThere p = s.placeExists p :=
  PlaceFrame.borrowed_of_steps steps

/-! ## The act -/

open UnreachedReads in
/-- Whether the acts are formed from the entry of `pick`, and whether they are
taken there. -/
def acts (as : List (Act nested)) : Bool × Bool :=
  let entry := stateAtEntry nested sig
  (entry.actsFormed as, (StatementInstances.takeActs (valuation 0) entry as (start 0) (valuation 0)).isSome)

open UnreachedReads in
def form : Act nested := .form "r" "c" [] (RelProbe.T.ref array) none

#guard acts [form] == (true, true)
-- The state admits the act after the move, and no execution takes it.
#guard acts [.write "c" [] .consumed "c1", form] == (true, false)
-- The move alone is taken, so it is the formation that is not.
#guard acts [.write "c" [] .consumed "c1"] == (true, true)

end MovedWholeBorrow
