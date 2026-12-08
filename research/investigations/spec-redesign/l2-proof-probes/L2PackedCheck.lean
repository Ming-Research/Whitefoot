import Fixtures.L2Packed

/-!
# The packed analysis against the model's tables

A probe of item 504: what `Fixtures/L2Packed.lean` computes is what the model
computes.
-/

namespace L2P

open Kernel

def flag (b : Bool) : String := if b then "1" else "0"

def report (s : String) : IO Unit := throw (IO.userError s)

#eval
  let first := firstP rulesM
  let follow := first.bind (followP rulesM startsM)
  report ("Q1 sizes " ++ flag (wLa == nLa && nNt == ntNames.length && endIx == eofIndex) ++
    " unflat " ++ flag (unflat flatRules.length flatRules == rulesM) ++
    " first " ++ flag ((first.map fun t => agrees t first2).getD false) ++
    " follow " ++ flag ((follow.map fun t => agrees t follow2).getD false) ++
    " strong " ++ flag (strongP rulesM startsM ovM) ++
    " pairs " ++ toString ((List.range nNt).foldl (fun n a =>
      let k := (rulesM.filter (·.1 == a)).length
      n + k * (k - 1) / 2) 0) ++
    " ovExtra " ++ toString ((List.range wLa).foldl (fun n i =>
      n + ((List.range wLa).filter fun j => j != i && Nat.testBit (ovM.getD i 0) j).length) 0))

-- The check finds a conflict it is given: two equal arms added to one nonterminal.
#eval
  let doubled : RulesP := rulesM ++ [(0, [0]), (0, [0])]
  report ("Q2 doubled arm found " ++ flag (!strongP doubled startsM ovM))

end L2P
