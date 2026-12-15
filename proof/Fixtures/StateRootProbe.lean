import Fixtures.OwnershipCounterexamples

/-!
# A probe of the state root before #1223, reverted in the next commit

A shared object's handle `h`, a reference `r` formed to its state, rooted at
the handle's binding as the model names a state root before #1223, then the
handle moved into `g`. With the state given the type `u64` its creation names,
the probe reports, as an error of the `proof` check, whether the root frame
agrees on entry to the node after the formation (`n2`) and after the move
(`n3`), and the reference findings of the run (`s`).
-/

namespace OwnCounter

open Kernel OwnFixture

/-- `h` shared, `r = &h.state`, then `h` moved into `g`. -/
def movedHandleBefore : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.formRef "r" ⟨.state "h", []⟩] [2],
      nd [.init "g" (.leaf (mv (B "h")))] [3],
      nd [.scopeExit [["r"]]] [4],
      nd [.scopeExit [["h", "g"]]] [5],
      nd [retStatus 0] []] }] }

/-- The roots' types of the strand, with an object's state given `u64`. -/
def stateTyped (frames : List (Frame Pt)) (r : Root) : Option T :=
  match r with
  | .state _ => some "u64"
  | r => stackRootTy movedHandleBefore.prog (fun p => some p) frames r

#eval show IO Unit from
  throw (IO.userError (s!"PROBE2 n2 {trailAt movedHandleBefore (0, 2) stateTyped} " ++
    s!"n3 {trailAt movedHandleBefore (0, 3) stateTyped} " ++
    s!"s {(checkRun movedHandleBefore).of "StaticValidityIsRefValid"}"))

end OwnCounter
