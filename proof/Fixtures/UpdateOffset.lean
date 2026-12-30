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

/- Trial of the existing path judgment on the selector's own source.
   This tests the local question alone, with explicit derivation answers. -/
private def available (target src : RPlace T) (facts : List (Query T) := []) : Bool :=
  let b : Body T := {
    params := [("p", "Box<u64>", .ref), ("q", "Box<u64>", .ref)]
    locals := [("s", "Box<u64>", .own), ("j", "Box<u64>", .own), ("v", "Slots<Box<u64>>", .own),
      ("h", "Shelves", .own), ("a", "Slots<u64>", .own), ("r", "Slots<Box<u64>>", .ref)]
    offsets := #[none, none, some (src, .bare)] }
  let c := ctxAt cells (fun _ q => facts.contains q) b 0
  let st : AState T := { live := ["s", "j", "a", "v", "h"] }
  let st := ((st.bindRef "r" [.path (B "v")]).bindRef "p" [.path ⟨.refParam "p", []⟩]).bindRef
    "q" [.path ⟨.refParam "q", []⟩]
  let arg := at_ "a" [.index "Slots<u64>" 2]
  !targetConsumed c target || (arg.innerPlaces b).all fun u =>
    (resolve st target).all fun t => (resolve st u).all fun v => !overlapsLoc cells c.proves t v

private def examples : List Bool :=
  let field := at_ "s" [.field 0]
  let slot := StepR.index "Slots<Box<u64>>" 0
  let other := StepR.index "Slots<Box<u64>>" 1
  let target := at_ "v" [slot]
  let source := via "r" [other, .field 0]
  let par := via "q" [.field 0]
  [available (B "j") field, available (B "s") field, available field field,
   available (at_ "h" [.field 0]) (at_ "h" [.field 1, .measure Layout.len]),
   available target (via "r" [slot, .field 0]), available target source,
   available target source [.ne 0 1], available target (via "r" [.measure Layout.len]),
   available (via "p") par,
   available (via "p") par [.apart ⟨.refParam "p", []⟩ ⟨.refParam "q", [.field 0]⟩]]

#eval expectEq "selector sources after a take" examples
  [true, false, true, true, false, false, true, true, false, true]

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
