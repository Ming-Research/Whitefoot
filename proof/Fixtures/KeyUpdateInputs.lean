import Fixtures.KeyFixture

/-! # What an update's later arguments read of the taken target -/

namespace KeyUpdateInputs
open Kernel OwnFixture OwnCounter KeyFixture

private def test (target input : RPlace T) (ref : Bool) (different := false) :=
  let b : Body T := { offsets := operands [(5, input)] }
  let c := ctxAt cells (fun _ q => match q with | .ne 1 2 => different | _ => false) b 0
  let entry := at_ "table" [.key 5]
  updateSourcesLive c {} target [if ref then .ref entry else .own (bare entry)]

private def field (n : Nat) := at_ "w" [.field n, .field 0, .range "Array<u8>" 7 8]
private def slot (n : Sym) := at_ "v" [.index "Slots<Box<u64>>" n]
private def key (n : Sym) := (slot n).extend [.field 0, .range "Array<u8>" 7 8]
private def checks (ref : Bool) :=
  [test (at_ "w" [.field 0]) (field 0) ref,
   test (at_ "w" [.field 0]) (field 1) ref,
   test (slot 1) (key 1) ref, test (slot 1) (key 2) ref,
   test (slot 1) (key 2) ref true,
   test (B "v") (key 2) ref true]

-- OWN-17 refuses a value read only where it is certainly of the taken place.
-- EFF-5's comparison of by-value arguments refuses the slot not proved distinct.
#eval expectEq "taken field or slot, sibling field and distinct slot"
  ([false, true].map checks)
  [[false, true, false, true, true, false], [false, true, false, false, true, false]]

-- The bytes of a nested operand can supply the only overlap.
private def indirect (source : String) :=
  let b : Body T := { offsets := operands [(4, at_ source [.range "Array<u8>" 7 8]),
      (5, at_ "other" [.key 4, .field 0, .range "Array<u8>" 1 2])] }
  updateSourcesLive (ctxAt cells (fun _ _ => false) b 0) {} (B "taken") [.ref (at_ "table" [.key 5])]

#eval expectEq "the inner bytes are read" [indirect "taken", indirect "bytes"] [false, true]

private def endpoint := at_ "v" [.index "Slots<u8>" 1, .measure Layout.len]
private def names := at_ "names" [.range "Array<u8>" 3 4]
private def b : Body T := {
  params := [("m", "map", .ref)]
  syms := [(1, "j")]
  offsets := operands [(4, endpoint), (5, names)] }
private def order (width : Nat) :=
  let reads := resolveAccesses ⟨fun _ => width, false⟩ (ctxAt cells (fun _ _ => false) b 0) {} (at_ "m" [.deref, .key 5])
  let expected := [bindingLoc "m"] :: (symRead b 1).map (·.locs) ++
    [resolve {} endpoint] ++ List.replicate width (resolve {} names)
  decide (reads.map (·.locs) = expected)

#eval expectEq "map, slot index, length, then bytes" ([0,1,2].map order) [true,true,true]

end KeyUpdateInputs
