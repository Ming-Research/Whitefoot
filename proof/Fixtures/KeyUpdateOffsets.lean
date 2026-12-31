import Fixtures.ReadBodies
import Whitefoot.ReadBodies.Unread

namespace Kernel.ReadBodies.Fixtures.KeyUpdateOffsets

local instance : DecidableEq Ty := Ty.decEq

private def program (endpoint : String) :=
  "fn keeps(old: Slots<u8, 2>, seen: &Option<u8>) -> result: Slots<u8, 2> pure {
     return move old;
   }
   fn turn(m: &ConcurrentHashMap<u8>, names: Array<u8, 2>, v: Array<Slots<u8, 2>, 2>,
       i: u64, j: u64) -> result: unit pure contract {
     requires i < 2_u64;
     requires j < 2_u64;
   } {
     if i != j {
       let n = v[j].len;
       set v[i] = keeps(old: move v[i], seen: &m^[&names[0_u64.." ++ endpoint ++ "]]);
     }
     return unit;
   }"

#eval OwnFixture.expectEq "literal and previously read endpoints pass ownership"
  (["1_u64", "n"].map fun ep => verdictOf (program ep)) [[], []]

#eval show IO Unit from do
  for ep in ["v[i].len", "v[j].len"] do
    let some inp := inputsOf (program ep) | throw (IO.userError "no program")
    OwnFixture.expectEq "the inline endpoint is reached after the map binding"
      ((unreadBodies inp).map (·.why == .order)) [true]

-- The fixture's provisional prelude uses one signature per operation.
-- Only inspect the source spans where the reader reports an order gap.
private def stands :=
  "fn slots_new_at() -> result: Slots<Slots<u8, 2>, 2> pure { loop { } }
   fn place_back_at(window: &Slots<Slots<u8, 2>, 2>, value: Slots<u8, 2>) -> result: unit
     writes(window) { loop { } }"

#eval show IO Unit from do
  let text ← IO.FS.readFile "../tests/conformance/cases/own1-pos-update-reads-offsets-of-another-slot-for-later-arguments.wf"
  let some inp := inputsWith text stands [] | throw (IO.userError "no program")
  let gaps := (unreadBodies inp).filterMap fun u => do
    guard (u.why == .order)
    let (a, b) ← u.span inp.src
    return String.ofList ((text.toList.drop a).take (b - a))
  OwnFixture.expectEq "computed offsets of a later key and an ordinary index"
    gaps ["set v[i] = keeps(old: move v[i], seen: &m^[&names[0_u64..v[j].len]]);",
          "set v[i] = picked(old: move v[i], seen: &codes[v[j].len]);"]

end Kernel.ReadBodies.Fixtures.KeyUpdateOffsets

namespace Kernel.ReadBodies.Fixtures.KeyUpdateFields
private def program (field : String) :=
  "nocopy struct Bytes { data: Array<u8, 2>; count: u64; }
   nocopy struct Holder { bytes: Bytes; other: Bytes; }
   fn keep(old: Bytes, seen: Option<u8>) -> result: Bytes pure { return move old; }
   fn turn(m: &ConcurrentHashMap<u8>, w: Holder) -> result: unit reads(m) {
     set w.bytes = keep(old: move w.bytes, seen: m^[&w." ++ field ++ ".data[0_u64..2_u64]]);
     return unit;
   }"
#eval OwnFixture.expectEq "the taken field and its sibling"
  (["bytes", "other"].map fun f => verdictOf (program f)) [["OWN-17"], []]
end Kernel.ReadBodies.Fixtures.KeyUpdateFields

namespace Kernel.ReadBodies.Fixtures.KeyUpdateSlots

private def program (j : String) :=
  "fn find(old: Box<Array<u8, 2>>, seen: &Option<u8>) -> result: Box<Array<u8, 2>> pure {
     return move old;
   }
   fn turn(m: &ConcurrentHashMap<u8>, v: Slots<Box<Array<u8, 2>>, 2>,
       i: u64, j: u64) -> result: unit pure contract {
     requires i < v.len;
     requires j < v.len;
   } {
     if i != j {
       set v[i] = find(old: move v[i], seen: &m^[&v[" ++ j ++ "].inner[0_u64..2_u64]]);
     }
     return unit;
   }"

local instance : DecidableEq Ty := Ty.decEq

private def check (j : String) (distinct : Bool) : List String := Id.run do
  let some inp := inputsOf (program j) | return ["parse"]
  let .ok r := readBodies inp | return ["unread"]
  let pr := fun (fn _ : Nat) (query : Query Ty) =>
    let syms := (r.prog[fn]?.map (·.syms)).getD []
    match query with
    | .ne x y => distinct && syms.lookup x == some "i" && syms.lookup y == some "j"
    | .lt _ _ => false
    | _ => true
  return (checkOwnership inp.tc pr r.prog).map (·.rule)

#eval OwnFixture.expectEq "only a proved distinct slot can supply the key"
  [check "i" true, check "j" false, check "j" true] [["OWN-17"], ["OWN-17"], []]
end Kernel.ReadBodies.Fixtures.KeyUpdateSlots
