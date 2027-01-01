import Fixtures.SuppliedCallStates
import Fixtures.StartedArguments

/-!
# Returning the results of an operation and a waiting host call (#2192)

The first item keeps the original byte. The operation adds one to it and
the host changes the byte itself while the first two slots must survive.
Inspect each delivery before the packing row consumes the slots.
-/

namespace ListCalls

open Kernel Fixture CallForms SuppliedCallStates

private def program : Prog where
  what := "two calls in a result list"
  text := FirstCaseCorners.textOf ([
    "fn three(n: u8) -> (a: u8, b: u8, c: u8) pure waits {",
    "  return n, wrapped(a: n, b: 1_u8), std::probe::settle(old: n, into: &n);",
    "}", ""] ++ mainOf ["  let (x, y, z) = three(n: 3_u8);", "  let xy = x +wrap y;",
      "  let sum = xy +wrap z;", exits "sum"] " waits")
  env := ends 0 14 [codeV 7] [.owned (codeV 50)]

private def delivered (ms : List (Machine SourcePt)) (phase : Nat) : Option (ActId × Store) :=
  ms.findSome? fun m => (readyOf m).findSome? fun (_, f) =>
    if f.point.fn == "three" && f.point.phase == phase then some (f.readAct, m.store) else none

private def check (act : ActId) (before after : Store) (i : Nat) : Bool × Bool :=
  ((List.range i).all fun j => after.get? (listSlot act j) == before.get? (listSlot act j),
   (after.get? (listSlot act i)).any fun h => typedHeld program.setting h (MT.owned (.int 8 false)))

private def results : Option (List (Bool × Bool)) := do
  let l ← link program.text (env := program.env) (typed := fun prm =>
    { prm with callee := fun src path => if path == ["wrapped"] then .operation "+wrap" else prm.callee src path })
  let ms := program.run l
  guard ((ms.getLast?.bind (·.ended)).bind resultStatus == some 14)
  let cases ← [1, 2].mapM fun i => do
    let (act, before) ← delivered ms (afterListed 3 (i - 1))
    let (same, after) ← delivered ms (afterListed 3 i)
    guard (same == act && after.get? (listSlot act i) == some (.owned (codeV (if i == 1 then 4 else 7))))
    let changed ← after.put (listSlot act (i - 1)) (some (.owned (codeV 99)))
    let wrong ← after.put (listSlot act i) (some (.owned .unit))
    return [check act before after i, check act before changed i, check act before wrong i]
  return cases.flatten

#eval StartedArguments.expect "the old slots and the new item's type" results
  (some [(true, true), (false, true), (true, false), (true, true), (false, true), (true, false)])

end ListCalls
