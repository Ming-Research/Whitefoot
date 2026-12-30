import Fixtures.L2Strict

/-!
# How long the kernel takes on one part of the strict check

A probe of item 504: the rules and the tables are literal lists, evaluated as
the file is elaborated.
-/

set_option Elab.async false

namespace L2S

def flatLit : List Nat := nats% flatRules
def firstLit : List Nat := nats% (packTbl Kernel.first2)
def followLit : List Nat := nats% (packTbl Kernel.follow2)
def startsLit : List Nat := nats% startsM
def extraLit : List Nat := nats% extraM

#ms parse in
set_option maxHeartbeats 4000000 in
theorem parse : (rulesK 600 flatLit fun rules => unpackK firstLit fun first => rules.length == 564 && first.length == 289) = true := by
  decide +kernel

#ms sConflicts in
set_option maxHeartbeats 4000000 in
theorem sConflicts : checkConflicts flatLit firstLit followLit extraLit = true := by decide +kernel

end L2S
