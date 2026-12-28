import Whitefoot.ChapterSettingLaws
import Whitefoot.SecondCaseState
import Whitefoot.StateProof.Basics

/-!
# Rows at operands of two types

The operation table's rows take operands of the types it gives them [OP-17],
while a value alone answers a row at any. `==` compares two integers' widths
too, and a relation their numbers alone; and a query in a relation takes its
operands' types from their terms. So each law that ties a row to what a relation
says of it is stated of typed operands:

- `CmpOfAny` and `QueryOfAny` are the two laws without the types. The chapters'
  setting meets the first for no program, and the second program's meets
  neither.
- `reads_same`: a row whose operands each hold a value of their type reads the
  contents it read before the types were asked.
- An operand of another width than its type leaves the row no value, and a
  comparison of two types is not formed. The comparisons of a program, whose
  operands have one type and hold values of it, are formed and give the edge of
  a branch its relation, in both directions.
-/

namespace RowOperands

open Kernel

/-! ## The laws without the operands' types -/

def CmpOfAny (σ : StateSetting) : Prop :=
  ∀ (r : String) (op : Cmp) (x y z : Owned) (a b : Term) (f : RelFrame σ.toRelSetting),
    σ.rowCmp r = some op → σ.apply r [x, y] = some z →
    evalVal σ.toRelSetting f a = some (Val.ofOwned x) → evalVal σ.toRelSetting f b = some (Val.ofOwned y) →
    ∃ t, evalRel σ.toRelSetting f (.cmp op a b) = some t ∧ z = Owned.bool t

def QueryOfAny (σ : StateSetting) : Prop :=
  ∀ (r : String) (ws : List Owned) (z : Owned) (args : Terms) (f : RelFrame σ.toRelSetting),
    σ.rowQuery r = true → σ.apply r ws = some z → evalVals σ.toRelSetting f args = some (ws.map Val.ofOwned) →
    ∃ t, evalRel σ.toRelSetting f (.bare (.row r [] args)) = some t ∧ z = Owned.bool t

def narrow : Owned := .int 8 false 3
def wide : Owned := .int 64 false 3

/-- A frame with nothing in it. -/
def nothing (σ : StateSetting) (h : σ.History) : RelFrame σ.toRelSetting :=
  { entry := {}, now := {}, history := h, roots := [] }

/-- `==` states the equality of its operands, which holds of 3 and 3. -/
theorem equals_by_width {σ : StateSetting} (h : σ.History) (cmp : σ.rowCmp "==" = some .eq)
    (app : σ.apply "==" [narrow, wide] = some (Owned.bool false)) : ¬ CmpOfAny σ := by
  intro law
  obtain ⟨t, ht, hz⟩ := law "==" .eq narrow wide _ (.lit 8 false 3) (.lit 64 false 3) (nothing σ h) cmp app
    (by simp [evalVal, narrow, Val.ofOwned]) (by simp [evalVal, wide, Val.ofOwned])
  have holds : t = true := by
    simpa [evalRel, evalVal, Cmp.eval] using ht.symm
  subst holds
  exact absurd hz (by decide +kernel)

/-- Whatever the program, the chapters' setting does not meet it. -/
theorem chapters_equals (I : ChapterInput) : ¬ CmpOfAny I.chapterSetting :=
  equals_by_width (σ := I.chapterSetting) (ValidityDigest.ofTrace #[]) rfl
    (show (tableOperation (rowKeyParts "==").1 (rowKeyParts "==").2 [narrow, wide]).toOption =
      some (Owned.bool false) by decide +kernel)

theorem secondCase_equals : ¬ CmpOfAny secondCaseStateSetting :=
  equals_by_width (σ := secondCaseStateSetting) (ValidityDigest.ofTrace #[]) rfl (by decide +kernel)

/-- Whether a sum is defined, answered at two `u64`s and asked of terms of `u8`. -/
theorem secondCase_query : ¬ QueryOfAny secondCaseStateSetting := by
  intro law
  obtain ⟨t, ht, hz⟩ := law "+defined" [.int 64 false 200, .int 64 false 100] (Owned.bool true)
    (.cons (.lit 8 false 200) (.cons (.lit 8 false 100) .nil))
    (nothing secondCaseStateSetting (ValidityDigest.ofTrace #[])) (by decide +kernel) (by decide +kernel)
    (by simp [evalVals, evalVal, Val.ofOwned])
  have no : evalRel secondCaseStateSetting.toRelSetting (nothing secondCaseStateSetting (ValidityDigest.ofTrace #[]))
      (.bare (.row "+defined" [] (.cons (.lit 8 false 200) (.cons (.lit 8 false 100) .nil)))) = some false := by
    decide +kernel
  have eq : t = false := Option.some.inj (ht.symm.trans no)
  subst eq
  exact absurd hz (by decide +kernel)

/-! ## What a row reads -/

/-- Operands that hold values of their types are read as their contents are. -/
theorem reads_same {σ : StateSetting} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    (args : List String) (typed : ∀ x ∈ args, ∀ w, contentValue memo x = some w →
      ∃ ty, tyOf x = some ty ∧ σ.typed w ty = true) :
    args.mapM (operandValue σ memo tyOf) = args.mapM (contentValue memo) := by
  refine StateProof.listMapM_congr args fun x hx => ?_
  cases h : contentValue memo x with
  | none =>
    unfold operandValue
    rw [h]
    rfl
  | some w =>
    obtain ⟨ty, known, held⟩ := typed x hx w h
    exact StateProof.operandValue_of h known held

abbrev St := State secondCaseStateSetting

def u8 : secondCaseStateSetting.Ty := MT.owned (.int 8 false)
def u64 : secondCaseStateSetting.Ty := MT.owned (.int 64 false)
def bool : secondCaseStateSetting.Ty := MT.owned Ty.bool

/-- Three of `u8`, three of `u64`, four of `u8`, and `x` of `u8`, whose value the
valuation gives. -/
def st : St := ({} : St).applyAll
  [.lit "a" narrow u8, .lit "w" wide u64, .lit "b" (.int 8 false 4) u8, .own "x" u8,
    .row "same" "==" ["a", "x"] bool, .row "less" "<" ["x", "b"] bool, .row "more" ">=" ["x", "b"] bool]

/-- The valuation that gives `x` a value. -/
def holding (x : Owned) : SValuation :=
  { base := fun _ => none, own := fun n => if n == "x" then some (.owned x) else none, took := fun _ => none,
    place := fun _ => none }

def content (x : Owned) (name : String) : Option Owned :=
  contentValue (evalAll secondCaseStateSetting (holding x) st) (st.canon name)

-- At a value of the operand's type the rows give what the table does.
#guard content narrow "same" == some (Owned.bool true)
#guard content narrow "less" == some (Owned.bool true)
#guard content narrow "more" == some (Owned.bool false)
#guard content (.int 8 false 4) "same" == some (Owned.bool false)

-- At a value of another width the operand has a content still and the rows none,
-- where they would answer that 3 is not 3.
#guard content wide "x" == some wide
#guard secondCaseStateSetting.apply "==" [narrow, wide] == some (Owned.bool false)
#guard (content wide "same").isNone && (content wide "less").isNone

-- A comparison is formed of two operands of one type, and of no two others.
#guard st.WellFormed
#guard ["==", "!=", "<", "<=", ">", ">="].all fun r =>
  (Act.row "c" r ["a", "b"] bool : Act secondCaseStateSetting).formedIn st &&
    !(Act.row "c" r ["a", "w"] bool : Act secondCaseStateSetting).formedIn st

/-- Whether every fact holds after the edge a row's result takes. -/
def edgeHolds (name : String) (truth : Bool) : Bool :=
  let after := st.perform (.branch name truth "edge")
  after.facts.length > st.facts.length && after.facts.all fun f =>
    decideStated secondCaseStateSetting.toRelSetting
      (frameOf secondCaseStateSetting after (evalAll secondCaseStateSetting (holding narrow) after) {} {}
        (ValidityDigest.ofTrace #[])) f.stated

-- The branch gives each edge taken its relation, and it is false of the other.
#guard edgeHolds "same" true && edgeHolds "less" true && edgeHolds "more" false
#guard !edgeHolds "same" false && !edgeHolds "less" false && !edgeHolds "more" true

end RowOperands
