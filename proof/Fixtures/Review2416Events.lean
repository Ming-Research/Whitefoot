import Fixtures.ExchangeEvents
import Fixtures.ExchangeWalks

namespace Review2416Events

open Kernel OwnFixture OwnCounter ExchangeEvents

-- The position still matches when one target is wrong. The separate
-- comparison of attempted accesses must reject the patched row.
#guard stands (numbers [.swap (B "x") (B "x")]) (0,1) == some (false,true)
#guard stands (numbers [.swap (B "y") (B "x")]) (0,1) == some (false,true)
#guard stands (numbers [.swap (B "x") (B "y")]) (0,1) == some (true,true)
#guard stands othersInstead (0,1) == some (true,false)

-- A node with two exchanges and intervening reads.
private def positions : Option (List Nat) := do
  let evs : List (Ev T) := [.read (B "x"), .swap (B "x") (B "y"),
    .read (B "y"), .swap (B "y") (B "y"), .read (B "x")]
  let L := numbers evs
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 1
  return (List.range 12).filter fun n =>
    exchangeNext (keyWidths Sym.own) c n 0 0 a node.evs

#guard positions == some [1,6]

-- The equations impose equality only. They alone cannot supply existence.
#guard ExchangeWalks.examples.all fun c => ExchangeWalks.passes c none none
#guard ExchangeWalks.agrees 2 0 (ExchangeWalks.expected 2 0) [9,8,7]
#guard !ExchangeWalks.agrees 2 0 (ExchangeWalks.expected 0 2) [9,8,7]

end Review2416Events
