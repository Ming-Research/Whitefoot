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

/-! ## The second program's own setting -/

/-- An array whose element type is the sequence a range refers to. -/
def ofRuns : MT := .owned (arrayTy (.run false (.int 8 false)) 1)

/-- Its elements would be their own slot sequence. -/
theorem secondCase_runs_not_lawful : ¬ StateLaws secondCaseStateSetting := by
  intro laws
  exact laws.part_slots ofRuns (.owned (.run false (.int 8 false))) (.inr (.inr rfl)) rfl rfl

/-- One more element than a `u64` counts. -/
def tooMany : Nat := 18446744073709551616

def zeros (n : Nat) : Parts := Parts.ofList (List.replicate n (some (.int 8 false 0)))

theorem zeros_length (n : Nat) : (zeros n).length = n := by
  rw [zeros, StateProof.ofList_length, List.length_replicate]

theorem zeros_typed (n : Nat) : partsTyped (.int 8 false) (zeros n).toList = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (mtTyped (.int 8 false 0) (.owned (.int 8 false)) && partsTyped (.int 8 false) (zeros n).toList) = true
    rw [ih]
    decide +kernel

theorem zeros_value (n : Nat) :
    secondCaseTyped (.arrayParts n (zeros n)) (.owned (arrayTy (.int 8 false) n)) = true := by
  have slots : (Owned.arrayParts n (zeros n)).arraySlots = some (zeros n) := by
    simp [Owned.arrayParts, Owned.arraySlots, zeros_length]
  show ((Owned.arrayParts n (zeros n)).arraySlots.any fun ps =>
    ps.length == n && partsTyped (.int 8 false) ps.toList) = true
  rw [slots]
  show ((zeros n).length == n && partsTyped (.int 8 false) (zeros n).toList) = true
  rw [zeros_length, zeros_typed]
  simp

/-- The laws would make the length of any array a `u64`. The length is a
variable here, so that no check unfolds an array of `tooMany` elements. -/
theorem length_fits (laws : StateLaws secondCaseStateSetting) (n : Nat) :
    inTypeRange secondCaseStateSetting (.owned (.int 64 false (Int.ofNat n)))
      (secondCaseStateSetting.int 64 false) = true := by
  obtain ⟨z, found, fits⟩ := laws.measure_present (.owned (arrayTy (.int 8 false) n)) "len"
    (.arrayParts n (zeros n)) (zeros_value n) rfl
  have eq : some (Int.ofNat n) = some z := found
  rw [← Option.some.inj eq] at fits
  exact fits

/-- Its length would be no `u64`. -/
theorem secondCase_length_not_lawful : ¬ StateLaws secondCaseStateSetting := fun laws =>
  absurd (length_fits laws tooMany) (by decide +kernel)

/-! ## The references an entry receives -/

/-- The trace of an entry that receives a reference and a range. -/
def received : Array Event :=
  ((bindEvents act0 [("r", .ref (pl "x") []), ("s", .range (pl "x").run [pl "x"] []), ("n", .owned (u 1))]).map
    fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray

#guard refValid received (.binding act0 "r") && refValid received (.binding act0 "s")
#guard !refValid received (.binding act0 "n")
-- Without the entry's bindings no reference it receives is valid.
#guard !refValid #[] (.binding act0 "r")

end SettingLaws
