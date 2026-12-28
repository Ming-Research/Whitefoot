import Fixtures.ReferenceCounterexamples
import Whitefoot.ChapterSettingLaws
import Whitefoot.WholeCaseSettings

/-!
# Settings of the whole programs that fail a law of `StateLaws`

`WholeCaseSettings.lean` proves the laws the settings of the two whole
programs meet, and `SecondCaseLaws.lean` more of the second's. Each control but
those of rows changes one field to a form that looks like
the right one and shows the law it breaks:

- `same_ty`: `MT.agrees` answers true wherever one of the types does not read;
- `layout_stable`: a slot that reads how many slots an array has reads a word
  that no path of `layoutPaths` names;
- `projection_slots`: a range's private projection that keeps the array's own
  type has the slots of the array and not those of the elements selected;
- `referent_plain`: bounds for the type of a reference leave no reference a
  value of it;
- `part_slots` and `measure_present`: an array of runs, and an array longer
  than a `u64` counts;
- `row_cmp` and `row_query`: rows at operands of two types, which break `row_cmp`
  of the chapters' own setting too.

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

/-! ## Arrays of runs, and arrays longer than a `u64` counts

`arrayOf?` reads neither. Each setting here reads one of them. -/

/-- An array whose element type is the sequence a range refers to. -/
def ofRuns : MT := .owned (arrayTy (.run false (.int 8 false)) 1)

/-- The second program's setting with the elements of every array. -/
def nested : StateSetting :=
  { secondCaseStateSetting with
    element := fun t => match t with
      | .owned (.named (.prelude "Array") [e] [.lit _] _) => some (MT.owned e)
      | t => secondCaseStateSetting.element t }

/-- Its elements would be their own slot sequence. -/
theorem nested_not_lawful : ¬ StateLaws nested := by
  intro laws
  exact laws.part_slots ofRuns (.owned (.run false (.int 8 false))) (.inr (.inr rfl)) rfl rfl

#guard (arrayOf? ofRuns).isNone && (secondCaseStateSetting.element ofRuns).isNone
#guard arrayOf? oneByte == some (.int 8 false, 1)

/-- One more element than a `u64` counts. -/
def tooMany : Nat := 18446744073709551616

/-- The second program's setting with a measure `len` of `n` for every value. -/
def long (n : Nat) : StateSetting :=
  { secondCaseStateSetting with
    hasMeasure := fun _ m => m == "len"
    measure := fun _ m _ => if m == "len" then some (Int.ofNat n) else none }

/-- The laws would make the length a `u64`. -/
theorem length_fits (n : Nat) (laws : StateLaws (long n)) :
    inTypeRange (long n) (.owned (.int 64 false (Int.ofNat n))) ((long n).int 64 false) = true := by
  obtain ⟨z, found, fits⟩ := laws.measure_present (.owned .unit) "len" .unit rfl rfl
  have eq : some (Int.ofNat n) = some z := found
  rw [← Option.some.inj eq] at fits
  exact fits

theorem long_not_lawful : ¬ StateLaws (long tooMany) := fun laws =>
  absurd (length_fits tooMany laws) (by decide +kernel)

#guard (arrayOf? (.owned (arrayTy (.int 8 false) tooMany))).isNone
#guard (arrayOf? (.owned (arrayTy (.int 8 false) (tooMany - 1)))).isSome

/-! ## Comparison and query rows at operands of two types

`StateLaws.row_cmp` and `StateLaws.row_query` ask nothing of the operands' types,
while the operation table's rows answer at values of any. A relation compares
integers by their mathematical values, and `==` compares their widths too, so the
two differ at integers of two widths. A query in a relation takes its operands'
types from their terms. No such row is formed of a source, whose operands have
one type [OP-16], but the laws speak of every operand. -/

def narrow : Owned := .int 8 false 3
def wide : Owned := .int 64 false 3

/-- A frame with nothing in it. -/
def nothing (σ : StateSetting) (h : σ.History) : RelFrame σ.toRelSetting :=
  { entry := {}, now := {}, history := h, roots := [] }

/-- `==` states the equality of its operands, which holds of 3 and 3. -/
theorem equals_by_width {σ : StateSetting} (h : σ.History) (cmp : σ.rowCmp "==" = some .eq)
    (app : σ.apply "==" [narrow, wide] = some (Owned.bool false)) : ¬ StateLaws σ := by
  intro laws
  obtain ⟨t, ht, hz⟩ := laws.row_cmp "==" .eq narrow wide _ (.lit 8 false 3) (.lit 64 false 3) (nothing σ h) cmp app
    (by simp [evalVal, narrow, Val.ofOwned]) (by simp [evalVal, wide, Val.ofOwned])
  have holds : t = true := by
    simpa [evalRel, evalVal, Cmp.eval] using ht.symm
  subst holds
  exact absurd hz (by decide +kernel)

/-- The chapters' setting breaks `row_cmp` as it stands, whatever its program. -/
theorem chapters_equals (I : ChapterInput) : ¬ StateLaws I.chapterSetting :=
  equals_by_width (σ := I.chapterSetting) (ValidityDigest.ofTrace #[]) rfl
    (show (tableOperation (rowKeyParts "==").1 (rowKeyParts "==").2 [narrow, wide]).toOption =
      some (Owned.bool false) by decide +kernel)

/-- So does the second program's. -/
theorem secondCase_equals : ¬ StateLaws secondCaseStateSetting :=
  equals_by_width (σ := secondCaseStateSetting) (ValidityDigest.ofTrace #[]) rfl (by decide +kernel)

/-- Whether a sum is defined, answered at two `u64`s and asked of terms of `u8`. -/
theorem secondCase_query : ¬ StateLaws secondCaseStateSetting := by
  intro laws
  obtain ⟨t, ht, hz⟩ := laws.row_query "+defined" [.int 64 false 200, .int 64 false 100] (Owned.bool true)
    (.cons (.lit 8 false 200) (.cons (.lit 8 false 100) .nil))
    (nothing secondCaseStateSetting (ValidityDigest.ofTrace #[])) (by decide +kernel) (by decide +kernel)
    (by simp [evalVals, evalVal, Val.ofOwned])
  have no : evalRel secondCaseStateSetting.toRelSetting (nothing secondCaseStateSetting (ValidityDigest.ofTrace #[]))
      (.bare (.row "+defined" [] (.cons (.lit 8 false 200) (.cons (.lit 8 false 100) .nil)))) = some false := by
    decide +kernel
  have eq : t = false := Option.some.inj (ht.symm.trans no)
  subst eq
  exact absurd hz (by decide +kernel)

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
