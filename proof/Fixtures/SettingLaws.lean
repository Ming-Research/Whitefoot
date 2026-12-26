import Fixtures.ReferenceCounterexamples
import Whitefoot.SecondCaseState

/-!
# What the two whole programs' settings lack of `StateLaws`

The settings of `FirstCaseState.lean` and `SecondCaseState.lean` meet neither
`ReadsTrace` nor `StateLaws`. Each law they fail has its control here, so a
setting filled from the chapters' definitions is built without the same faults:

- `same_ty`: `MT.agrees` answers true wherever one of the types does not read;
- `layout_stable`: the slot of an array reads how many slots the value has,
  which no path of `layoutPaths` names;
- `projection_slots`: a range's private projection has the array's own type,
  whose slots are not those of a plain sequence.

The last part is the other side of `ReadsTrace`: a reference an entry receives
is valid in the trace, for its binding is recorded (`bindEvents`).
-/

namespace SettingLaws

open Kernel RelProbe StateProbe

theorem firstCase_not_lawful : ¬ StateLaws firstCaseStateSetting := by
  intro laws
  have e : MT.unread true = MT.owned .unit :=
    laws.same_ty (MT.unread true) (MT.owned .unit) (show MT.agrees (.unread true) (.owned .unit) = true by decide +kernel)
  cases e

/-- The second case's setting with another answer to whether two types are
one, so that `same_ty` is not what it fails. -/
def withSame (same : MT → MT → Bool) : StateSetting := { secondCaseStateSetting with sameTy := same }

def oneByte : MT := .owned (arrayTy (.int 8 false) 1)

/-- An array of one element, and a value with its words and no slot. -/
def whole : Owned := .arrayParts 1 (.full (.int 8 false 5) .nil)
def hollow : Owned := .arrayParts 1 .nil

theorem slots_differ (same : MT → MT → Bool) :
    (withSame same).slot oneByte whole 0 = some 0 ∧ (withSame same).slot oneByte hollow 0 = none :=
  show secondCaseRelSetting.slot oneByte whole 0 = some 0 ∧ secondCaseRelSetting.slot oneByte hollow 0 = none by
    decide +kernel

theorem layout_not_stable (same : MT → MT → Bool) : ¬ StateLaws (withSame same) := by
  intro laws
  have stable := laws.layout_stable oneByte whole hollow (.slot 0) rfl rfl
    fun p mem => nomatch (show p ∈ ([] : List Path) from mem)
  have e : (withSame same).slot oneByte whole 0 = (withSame same).slot oneByte hollow 0 := stable.2
  rw [(slots_differ same).1, (slots_differ same).2] at e
  cases e

theorem projection_not_plain (same : MT → MT → Bool) :
    ¬ ∀ ps : Parts, ((withSame same).slot ((withSame same).projectionTy oneByte) (.agg false 0 ps) 0).isSome =
      decide (0 < ps.length) := by
  intro plain
  have e := plain (.full (.int 8 false 5) .nil)
  have none : (secondCaseRelSetting.slot oneByte (.agg false 0 (.full (.int 8 false 5) .nil)) 0).isSome = false := by
    decide +kernel
  exact absurd (none.symm.trans e) (by decide)

/-! ## The references an entry receives -/

/-- The trace of an entry that receives a reference and a range. -/
def received : Array Event :=
  ((bindEvents act0 [("r", .ref (pl "x") []), ("s", .range (pl "x") [pl "x"] []), ("n", .owned (u 1))]).map
    fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray

#guard refValid received (.binding act0 "r") && refValid received (.binding act0 "s")
#guard !refValid received (.binding act0 "n")
-- Without the entry's bindings no reference it receives is valid.
#guard !refValid #[] (.binding act0 "r")

end SettingLaws
