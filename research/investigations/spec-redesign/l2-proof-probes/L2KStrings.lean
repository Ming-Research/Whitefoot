import Fixtures.L2Ms
import Whitefoot

/-!
# How long the kernel takes to compare the lowered rules' names with literals

A probe of item 504.
-/

set_option Elab.async false

namespace L2Str

open Kernel

def lhsLit : List String := strs% (bnf.map (·.lhs))
def atomsLit : List String := strs% fixedAtoms

#ms lhsNames in
set_option maxHeartbeats 4000000 in
theorem lhsNames : bnf.map (·.lhs) = lhsLit := by decide +kernel

#ms atomTokens in
set_option maxHeartbeats 4000000 in
theorem atomTokens : (atomsLit.all fun s =>
    match formSegment 0 (bytesOf s) with
    | .ok [_] => true
    | _ => false) = true := by decide +kernel

end L2Str
