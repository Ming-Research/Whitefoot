import Fixtures.HeldSubscripts
import Fixtures.ExchangeWalks

namespace Review2416Origin
open Kernel HeldSubscripts

-- Model the syntax at collection of a staged return. Restoring the
-- whole statement can recover the typed exchange even though no
-- changed suffix belongs to a row evaluated during collection.
private def staged : Option (Bool × Bool × Bool × Bool) := do
  let src ← sourceOf (DeclaredPlaces.program (String.intercalate "\n" [
    "nocopy struct Token { number: u64; }",
    "nocopy struct Owner { index: u64; part: Token; }",
    "fn use_part(part: Token) -> n: u64 pure { return part.number; }",
    "fn pair() -> (a: unit, b: u64) pure {",
    "  let v = array_filled::<u64, 4>(value: 7_u64);",
    "  let x = Token(number: 1_u64);",
    "  let s = Owner(index: 0_u64, part: move x);",
    "  return swap(first: &v[s.index], second: &v[1_u64]), use_part(part: move s.part);",
    "}", ""]) ["  let (a, b) = pair();"])
  let fn ← src.fn? "pair"
  let (pos,_) ← (typedExprs fn).find? fun x => (tokensOf x.2).startsWith "swap "
  let prm := DeclaredPlaces.params
  let phase := afterListed 2 1
  let [whole] := heldMoves prm src fn pos phase | none
  let e :: _ := rowExprs whole.stmt | none
  let [.node "call" ck] := e.kids | none
  let (first, _) ← exchangedPlaces ck
  let some suffix := first.kids.getLast? | none
  let rows := heldRows prm src fn pos
  return ((typedExprs fn).any fun x => x.1 == pos && x.2.same (whole.written e),
    (match resolveCall prm src (.node "call" ck) with | .exchange => true | _ => false),
    !(whole.written suffix).same suffix,
    rows.any fun row => row.1.all (· == phase) && (heldSteps row.2).any (·.same suffix))

#guard staged == some (true,true,true,false)

open RelProbe StateProbe StateCounter.CallPremises

-- Execute the whole machine row with a consumed index in its second
-- operand. The source spelling here only probes the model.
private def consumed : Option (List Access × Bool × Bool) := do
  let second := Tree.node "place" [.node "pbase" [wordLeaf "p"], .node "psuffix" [wordLeaf "^"],
    .node "psuffix" [wordLeaf "[", moveOf "j", wordLeaf "]"]]
  let arg := Tree.node "fieldinit" [wordLeaf "second", wordLeaf ":",
    .node "atom" [.node "borrow_expr" [wordLeaf "&", second]]]
  let e := Tree.node "expr" [.node "call" [.node "callee" [wordLeaf "swap"],
    .node "fieldinit_list" [ExchangeWalks.operand "first" "i", arg]]]
  let row : Row Unit := withExpr Fixture.params default act0 [("p","p"),("i","i"),("j","j")] 20 e
    fun _ => .finish (.goto ())
  let .ok final records _ := execRow {} row ((exchanging 0 2).2.1.store.beginActivation act0) [] | none
  return (RowEvent.accesses records, (final.get? (pl "j")).isNone,
    final.get? (pl "xs") == exchanged 0 2)

#guard consumed == some ((ExchangeWalks.expected 0 2).set 3 {kind := .consume, place := pl "j"}, true, true)
end Review2416Origin
