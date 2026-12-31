import Fixtures.OwnershipCounterexamples

namespace KeyUpdateInputs
open Kernel OwnFixture OwnCounter

private def test (target input : RPlace T) (saved ref : Bool) (different := false) :=
  let b : Body T := {
    syms := if saved then [(5, "k")] else [],
    directKeys := if saved then [] else [(5, input)] }
  let c := ctxAt cells (fun _ q => match q with | .ne 1 2 => different | _ => false) b 0
  let st : AState T := { holders := [{ name := "k", targets := [.path input] }] }
  let entry := at_ "table" [.key 5]
  laterKeysApart c st target [if ref then .ref entry else .own (bare entry)]

private def field (n : Nat) := at_ "w" [.field n, .field 0, .range "Array<u8>" 7 8]
private def slot (n : Sym) := at_ "v" [.index "Slots<Box<u64>>" n]
private def key (n : Sym) := (slot n).extend [.field 0, .range "Array<u8>" 7 8]
private def checks (saved ref : Bool) :=
  [test (at_ "w" [.field 0]) (field 0) saved ref,
   test (at_ "w" [.field 0]) (field 1) saved ref,
   test (slot 1) (key 1) saved ref, test (slot 1) (key 2) saved ref,
   test (slot 1) (key 2) saved ref true,
   test (B "v") (key 2) saved ref true]

#eval expectEq "taken field or slot, sibling field and distinct slot"
  ([false,true].flatMap fun s => [false,true].map (checks s))
  (List.replicate 4 [false,true,false,false,true,false])

-- An endpoint read and the bytes of a nested operand can each
-- supply the only overlap.
private def indirect (offset source : String) :=
  let b : Body T := {
    syms := [(7, offset)]
    directKeys := [(4, at_ source [.range "Array<u8>" 7 8]),
      (5, at_ "other" [.key 4, .field 0, .range "Array<u8>" 1 2])] }
  let c := ctxAt cells (fun _ _ => false) b 0
  laterKeysApart c {} (B "taken") [.ref (at_ "table" [.key 5])]

#eval expectEq "the inner offset and the inner bytes are both read"
  [indirect "taken" "bytes", indirect "lo" "taken", indirect "lo" "bytes"]
  [false, false, true]

end KeyUpdateInputs

namespace OffsetOrder
open Kernel OwnCounter OwnFixture
private def endpoint := at_ "v" [.index "Slots<u8>" 1, .measure Layout.len]
private def b : Body T := {
  params := [("m", "map", .ref)]
  syms := [(1,"j")]
  inlineOffsets := [(7, endpoint)]
  directKeys := [(5, at_ "names" [.range "A" 6 7])] }
private def c := ctxAt cells (fun _ _ => false) b 0
private def order (width : Nat) :=
  let reads := resolveInputs ⟨fun _ => width, false⟩ c {} (at_ "m" [.deref, .key 5])
  let initial := symRead b 1
  let expected := [bindingLoc "m"] :: initial.map (·.locs) ++
    [resolve {} endpoint] ++ List.replicate width (resolve {} (at_ "names" [.range "A" 6 7]))
  decide (reads.map (·.locs) = expected)

#eval expectEq "map, slot index, length, then bytes" ([0,1,2].map order) [true,true,true]
end OffsetOrder
