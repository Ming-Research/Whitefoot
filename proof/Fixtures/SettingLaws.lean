import Whitefoot.ChapterSettingLaws
import Fixtures.ReferenceCounterexamples
import Whitefoot.WholeCaseSettings

/-!
# Settings of the whole programs that fail a law of `StateLaws`

`WholeCaseSettings.lean` proves the laws the settings of the two whole
programs meet. Each control here changes one field to a form that looks like
the right one and shows the law it breaks:

- `same_ty`: `MT.agrees` answers true wherever one of the types does not read;
- `layout_stable`: a slot that reads how many slots an array has reads a word
  that no path of `layoutPaths` names;
- `projection_slots`: a range's private projection that keeps the array's own
  type has the slots of the array and not those of the elements selected;
- `referent_plain`: bounds for the type of a reference leave no reference a
  value of it.

The last part is the other side of `ReadsTrace`: a reference an entry receives
is valid in the trace, for its binding is recorded (`bindEvents`).
-/

namespace SettingLaws

open Kernel RelProbe StateProbe

/-- The first program's setting with types that do not read taken for any. -/
def agreeing : StateSetting := { firstCaseStateSetting with sameTy := MT.agrees }

theorem agreeing_not_lawful : ¬ StateLaws agreeing := by
  intro laws
  have e : MT.unread true = MT.owned .unit :=
    laws.same_ty (MT.unread true) (MT.owned .unit) (show MT.agrees (.unread true) (.owned .unit) = true by decide +kernel)
  cases e

-- The setting's own answer tells the two apart.
#guard !firstCaseStateSetting.sameTy (MT.unread true) (MT.owned .unit)
#guard !secondCaseStateSetting.sameTy (MT.unread true) (MT.owned .unit)

def oneByte : MT := .owned (arrayTy (.int 8 false) 1)

/-- An array of one element, and a value with its words and no slot. -/
def whole : Owned := .arrayParts 1 (.full (.int 8 false 5) .nil)
def hollow : Owned := .arrayParts 1 .nil

/-- A slot map that asks an array for all its slots. -/
def countedSlot (t : MT) (w : Owned) (z : Int) : Option Nat :=
  match arrayOf? t, w.arraySlots with
  | some (_, n), some ps => if decide (0 ≤ z) && decide (z < (n : Int)) && ps.length == n then some z.toNat else none
  | _, _ => none

def counting : StateSetting := { secondCaseStateSetting with slot := countedSlot }

theorem counting_not_lawful : ¬ StateLaws counting := by
  intro laws
  have stable := laws.layout_stable oneByte whole hollow (.slot 0) rfl rfl
    fun p mem => nomatch (show p ∈ ([] : List Path) from mem)
  have e : countedSlot oneByte whole 0 = countedSlot oneByte hollow 0 := stable.2
  exact absurd e (by decide +kernel)

/-- The second program's setting with no type of its own for a projection. -/
def unprojected : StateSetting := { secondCaseStateSetting with projectionTy := id }

theorem unprojected_not_lawful : ¬ StateLaws unprojected := by
  intro laws
  have e := (laws.projection_slots oneByte (MT.owned (.int 8 false)) rfl).2.2.2 .nil 0
  have e' : some ([Layout.slots, 0] : Path) = none := e
  cases e'

/-- The second program's setting with the bounds of a `u64` for every reference:
no reference would be a value of its own type. -/
def bounded : StateSetting :=
  { secondCaseStateSetting with range := fun t => match t with | .ref _ => some (0, 1) | t => MT.range t }

theorem bounded_not_lawful : ¬ StateLaws bounded := by
  intro laws
  have e := (laws.referent_plain (.ref (.one (.int 8 false))) (MT.owned (.int 8 false)) rfl).1
  cases e

/-! ## The references an entry receives -/

/-- The trace of an entry that receives a reference and a range. -/
def received : Array Event :=
  ((bindEvents act0 [("r", .ref (pl "x") []), ("s", .range (pl "x").run [pl "x"] []), ("n", .owned (u 1))]).map
    fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray

#guard refValid received (.binding act0 "r") && refValid received (.binding act0 "s")
#guard !refValid received (.binding act0 "n")
-- Without the entry's bindings no reference it receives is valid.
#guard !refValid #[] (.binding act0 "r")

/-- The two original measure obligations predate the extra link relations.
Check the projection to the original facts without assuming a link. -/
theorem measureNames : ChapterLaw fun σ =>
    ∀ (ty : σ.Ty) (m : String) (x y : Term), ∀ rel ∈ σ.measureFacts ty m x y,
      ∀ z ∈ rel.names, z ∈ x.names ∨ z ∈ y.names := by
  intro I lawful ty m x y r hr
  exact chapterMeasureFactsNames I lawful ty m x y r (List.mem_append.mpr (.inl hr))

theorem measureStable : ChapterLaw fun σ =>
    ∀ (ty : σ.Ty) (m : String) (x y : Term),
      x.stable = true → y.stable = true → ∀ rel ∈ σ.measureFacts ty m x y, rel.stable = true := by
  intro I lawful ty m x y hx hy r hr
  exact chapterMeasureFactsStable I lawful ty m x y hx hy r (List.mem_append.mpr (.inl hr))

#print axioms measureNames
#print axioms measureStable

end SettingLaws
