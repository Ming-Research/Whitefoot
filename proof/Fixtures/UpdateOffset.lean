import Fixtures.OwnershipCases
import Whitefoot.Attempts

/-!
# An offset in the direct borrow after an update take

The borrowed element is in a separate array. Only the choice of the update
target distinguishes the two descriptions. Check the same judgments
available to the proof that a later argument can still be evaluated.
-/

namespace UpdateOffset
open Kernel OwnFixture

private def admitted (target : String) : Bool :=
  let src := at_ "s" [.field 0]
  let b : Body T := {
    locals := [("s", "Box<u64>", .own), ("j", "Box<u64>", .own), ("a", "Slots<u64>", .own)]
    offsets := #[some (src, .bare)] }
  let c := ctxAt cells (fun _ q => q == .ltLen 0 (B "a")) b 0
  let st : AState T := { live := ["s", "j", "a"], scope := ["s", "j", "a"] }
  let arg := Arg.ref (at_ "a" [.index "Slots<u64>" 0])
  let e := Ev.update (B target) 1 [arg] []
  targetConsumed c (B target) && (evStep c st e).2.isEmpty &&
    (laterArgumentRejections c st e).isEmpty && argumentsApart c st e && operandsNamed c st e

#eval expectEq "a direct borrow cannot read a field of an earlier take"
  (["j", "s"].map admitted) [true, false]

end UpdateOffset
