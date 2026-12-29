import Fixtures.States
import Whitefoot.Safety

/-!
# A supplied declaration with the same wrong context on both sides (#2189)

Agreement of invariant positions alone lets both contexts treat the
function as having a source body. The trusted result meets an empty
contract and has type Pair, but its fields violate Pair's invariant.
The caller would assume that invariant if the reading omitted the
supplied flag. Only this flag differs between the two readings.
-/

namespace SuppliedInvariants

open Kernel RelProbe StateProbe

def signature (flag : Bool) : EntrySig stSetting :=
  { fn := "make", params := [],
    contract := { params := [], result := "w", requires := [], ensures := [] },
    ctx := { results := [("w", T.pair)], supplied := flag } }

def call (flag : Bool) : CallInfo stSetting :=
  { callee := "make", contract := (signature flag).contract, ctx := (signature flag).ctx,
    values := [], result := "made", resultTy := T.pair, site := "call make" }

def result : RootEntry stSetting.toRelSetting := entryOf "w" T.pair (.owned (pairV 5 3 0))

theorem meets (flag : Bool) :
    ResultMeets stSetting (signature flag) T.pair [] result.root {} {} ([] : List Root) result.held := by
  refine ⟨⟨pairV 5 3 0, rfl⟩, rfl, ?_⟩
  intro e he
  cases he

def guaranteed (flag : Bool) : Bool :=
  (call flag).carriedPosts.all (decideStated stSetting.toRelSetting
    (returnFrame stSetting [] result {} {} ([] : List Root)))

#guard (call false).clausesFormed && (call true).clausesFormed
#guard (call false).carriedPosts.length == 1 && !guaranteed false
#guard (call true).carriedPosts.isEmpty && guaranteed true

end SuppliedInvariants
