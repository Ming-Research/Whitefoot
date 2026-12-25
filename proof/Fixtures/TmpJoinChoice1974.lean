import Fixtures.DerivationStatementChecks

namespace DerStatementCheck

open Kernel.Der

-- Atoms: 0 the selector, 1 x, 2 y. One join of three cases passes
-- (0, 3), (3, 0) and (2, 2), and `x + 2y <= 6` holds in each.
def twoValues : Problem :=
  { facts := [],
    bounds := [ofCmp .le (v 1) 3, ofCmp .le (v 2) 3],
    joins := [{ id := 7, sel := 0, cases := [[], [], []],
                values := [(1, [some 0, some 3, some 2]), (2, [some 3, some 0, some 2])] }],
    goal := .rel (ofCmp .le (v 1 + sc 2 (v 2)) 6), next := 3 }

#guard decide twoValues.WellFormed
#guard orders.all (fun s => derive s twoValues == .undecided [7])
#guard orders.all (fun s => derive s twoValues == .proved)

end DerStatementCheck
