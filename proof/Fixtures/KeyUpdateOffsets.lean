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

private def judgeOffsets (inp : Inputs Ty) (distinct : Bool) : List String := Id.run do
  let .ok r := readBodies inp | return [showUnread (unreadBodies inp)]
  let pr := fun (fn _ : Nat) (query : Query Ty) =>
    let syms := (r.prog[fn]?.map (·.syms)).getD []
    match query with
    | .ne x y => distinct && syms.lookup x == some "i" && syms.lookup y == some "j"
    | .lt _ _ => false
    | .le x y => (syms.lookup x).isNone || syms.lookup x == syms.lookup y
    | _ => true
  return (checkOwnership inp.tc pr r.prog).map (·.rule)

#eval show IO Unit from do
  for ep in ["v[i].len", "v[j].len"] do
    let some inp := inputsOf (program ep) | throw (IO.userError "no program")
    OwnFixture.expectEq "only a proved distinct slot may supply the endpoint"
      ([false,true].map (judgeOffsets inp))
      [["OWN-17"], if ep == "v[i].len" then ["OWN-17"] else []]

-- The fixture's provisional prelude uses one signature per operation.
-- The comparisons below concern the later arguments of the updates.
private def stands :=
  "fn slots_new_at() -> result: Slots<Slots<u8, 2>, 2> pure { loop { } }
   fn place_back_at(window: &Slots<Slots<u8, 2>, 2>, value: Slots<u8, 2>) -> result: unit
     writes(window) { loop { } }"

#eval show IO Unit from do
  let text ← IO.FS.readFile "../tests/conformance/cases/own1-pos-update-reads-offsets-of-another-slot-for-later-arguments.wf"
  let some inp := inputsWith text stands [] | throw (IO.userError "no program")
  OwnFixture.expectEq "inline offsets in both updates are readable" (showUnread (unreadBodies inp)) ""
  OwnFixture.expectEq "the later argument reads the other slot" (judgeOffsets inp true) []
  let same := text.replace "&names[0_u64..v[j].len]" "&names[0_u64..v[i].len]"
  let some bad := inputsWith same stands [] | throw (IO.userError "no same-slot program")
  OwnFixture.expectEq "the endpoint reads the taken slot" (judgeOffsets bad true) ["OWN-17"]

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
    | .le x y => (syms.lookup x).isNone || syms.lookup x == syms.lookup y
    | _ => true
  return (checkOwnership inp.tc pr r.prog).map (·.rule)

#eval OwnFixture.expectEq "only a proved distinct slot can supply the key"
  [check "i" true, check "j" false, check "j" true] [["OWN-17"], ["OWN-17"], []]
end Kernel.ReadBodies.Fixtures.KeyUpdateSlots

/-! An inline offset is read when its argument is evaluated. Its place has
to hold a value then, also where the update's own target is only read. -/
namespace Kernel.ReadBodies.Fixtures.KeyUpdateArguments
private def program (before gone : String) :=
  "fn pick(old: u64, gone: Array<Box<u64>, 2>, seen: &Option<u8>) -> result: u64 pure { return old; }
   fn turn(m: &ConcurrentHashMap<u8>, names: Array<u8, 2>, v: Array<Box<u64>, 2>,
       w: Array<Box<u64>, 2>, x: u64) -> result: unit pure {
     " ++ before ++ "
     set x = pick(old: x, gone: move " ++ gone ++ ", seen: &m^[&names[0_u64..v.len]]);
     return unit;
   }"
#eval OwnFixture.expectEq "an endpoint in a dead owner, in one an earlier argument moves, and in a live one"
  [verdictOf (program "let old = move v;" "w"), verdictOf (program "" "v"), verdictOf (program "" "w")]
  [["OWN-17"], ["OWN-17"], []]
end Kernel.ReadBodies.Fixtures.KeyUpdateArguments
