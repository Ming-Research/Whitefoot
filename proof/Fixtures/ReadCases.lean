import Fixtures.ReadBodies
import Fixtures.OwnershipCases

/-!
# The cases of chapter 7, read from their own files

Each case that `Fixtures/OwnershipCases.lean` transcribes from the manifest is
read here from its file. Its verdict has to be the manifest's, or its bodies
have to be unread for the forms listed. `lake exe runs` gives the files' texts
(`RunChecks/Ownership.lean`).
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel.Modules.Fixtures (prim)

local instance caseTyDecEq : DecidableEq Ty := Ty.decEq

/-- A case with what its file does not say: the declarations that stand in for
the prelude's functions it calls (`inputsWith`), the actuals of its generic
functions, and whether every question chapter 7 asks holds. A stand-in whose
result no body can build loops for ever. `unread` lists the forms that keep
the case from a verdict. -/
structure OwnCase where
  id : String
  stands : List String := []
  actuals : List (String × List Modules.TyRef) := []
  answer : Bool := true
  unread : List Unread := []

def boxNew : String := "fn box_new_at(value: u64) -> result: Box<u64> pure { loop { } }"
def boxSlots : String := "fn box_slots_new_at(capacity: u64) -> result: Box<Slots<u8>> pure { loop { } }"
def releaseSlots : String := "fn release_at(value: Box<Slots<u8>>) -> result: unit pure { return unit; }"
def fromArray : String := "fn slots_from_array_at(values: Array<u8, 4>) -> result: Slots<u8, 4> pure { loop { } }"
def slotsNew (elem : String) (n : Nat) : String :=
  s!"fn slots_new_at() -> result: Slots<{elem}, {n}> pure " ++ "{ loop { } }"
def placeBack (window elem : String) : String :=
  s!"fn place_back_at(window: &{window}, value: {elem}) -> result: unit writes(window) " ++ "{ loop { } }"

def ownCases : List OwnCase := [
  { id := "view1-neg-a-move-of-a-shared-view" },
  { id := "own1-neg-move-of-copy" },
  { id := "own1-neg-use-after-release", stands := [boxSlots, releaseSlots] },
  { id := "continue-neg-carried-owner", stands := [boxNew] },
  { id := "liv1-neg-branches-disagree-on-liveness", stands := [fromArray] },
  { id := "prov6-neg-linear-value-partially-consumed", stands := [fromArray, slotsNew "Token" 2] },
  { id := "win3-neg-move-out-of-window-slot",
    stands := [slotsNew "Box<u64>" 2, boxNew, placeBack "Slots<Box<u64>, 2>" "Box<u64>"] },
  { id := "win3-neg-overwrite-linear-place" },
  { id := "ref1-neg-reference-to-reference-variable" },
  { id := "ref2-neg-use-after-move" },
  { id := "reject-own10-dangle" },
  { id := "ref4-neg-paged-range-bound", answer := false },
  { id := "pre1-pos-release-box", stands := [boxSlots, placeBack "Slots<u8>" "u8", releaseSlots] },
  { id := "own1-pos-explicit-affine-call", stands := [slotsNew "u8" 1, placeBack "Slots<u8, 1>" "u8"] },
  { id := "own17-pos-a-whole-assignment-revives-a-dead-binding" },
  { id := "liv1-pos-loop-moves-and-restores-an-outer-binding", stands := [fromArray] },
  { id := "win3-pos-affine-set-target-releases-old-value" },
  { id := "type10-pos-owned-bytes-field-test-undecided", stands := [boxNew] },
  { id := "ref2-pos-content-write-keeps-validity-test-deleted" },
  { id := "view1-pos-array-view-domain-1" },
  { id := "x-borrow-two-shared-reads-run" },
  { id := "ref3-pos-index-result" },
  { id := "eff5-pos-contract-disjoint-fields" },
  { id := "ent5-pos-disjoint-symbolic-index-write", stands := [slotsNew "u8" 8] },
  { id := "fn10-pos-self-transfer", stands := [boxNew], actuals := [("rotate", [prim "u64"])] },
  { id := "op11-pos-swap-same-place-admission",
    stands := [slotsNew "Box<u64>" 2, boxNew, placeBack "Slots<Box<u64>, 2>" "Box<u64>"] }]

-- every transcribed case of the manifest is read, and no other
#guard (OwnFixture.cases.filterMap (·.id)).eraseDups == ownCases.map (·.id)

/-- How a case read from its text differs from the rules the manifest rejects
it by. -/
def OwnCase.differs (c : OwnCase) (text : String) (rules : List String) : List String :=
  match inputsWith text (" ".intercalate c.stands) c.actuals with
  | none => [s!"{c.id}: no program"]
  | some inp =>
    match readBodies inp with
    | .error us =>
      if (us.map (·.why)).eraseDups == c.unread then [] else [s!"{c.id}: unread, {showUnread us}"]
    | .ok _ =>
      if !c.unread.isEmpty then [s!"{c.id}: read, where a form of it is listed as unread"] else
      let got := (judged (some inp) c.answer).take 1
      if got == rules then [] else [s!"{c.id}: its bodies give {got}, the manifest {rules}"]

end Kernel.ReadBodies.Fixtures
