import Whitefoot.DescribeProof.HeldReferences.Parts

/-! # Selecting entries of a map inside a run parameter

A reference to the map reached by `tables^[i]` knows the projection of
the run parameter. Compare selecting entries there with selecting from
a local map. The projection is independent of how many keys are selected.
-/

namespace EntryProjection
open Kernel DescribeProof.HeldReferences

private def parent (σ : StateSetting) (formal : Bool) : State σ :=
  { roots := [("tables", "v")]
    known := if formal then
      [("tables", ⟨"tables", "input", some .run, [], [], "result", [], [], [], []⟩)]
    else [] }

private def table : RefTarget :=
  { cond := [], root := "tables", ver := "v", path := [.index "i"], projection := some "input" }

private def selected : RefTarget :=
  { table with capture := .entries "table" "set", projection := none }

example (σ : StateSetting) :
    (parent σ true).entriesTarget "table" "set" table = some { selected with projection := some "input" } := rfl

example (σ : StateSetting) :
    (parent σ false).entriesTarget "table" "set" { table with projection := none } =
      some selected ∧ selected.projection = (parent σ false).projectionOf selected.root :=
  ⟨rfl, rfl⟩

example (σ : StateSetting) (v : SValuation) (h : Held) (ty : σ.Ty) :
    ¬ Fixed σ (parent σ true) v selected h ty := by
  intro fixed
  rcases fixed.proj with ⟨⟨_, eq⟩, _⟩ | eq
  · cases eq
  · change (none : Option String) = some "input" at eq
    cases eq

end EntryProjection

namespace EntryProjection
open Kernel

private def ownCount : HeaderLoc :=
  { root := "grid", steps := [.run .entries, .place (.field "len")] }

private def innerCount : HeaderLoc :=
  { ownCount with steps := .place (.index "*") :: ownCount.steps }

-- Each exact location works on its own.
example : (ownCount.takesIn ownCount && innerCount.takesIn innerCount) = true := rfl

/-- One location covering both shapes cannot pass the projected length
test of HeaderInfo.describesInput on the first iteration. -/
theorem mixed_impossible {σ : StateSetting} (l : HeaderLoc) (t : RefTarget) (st : State σ)
    (own : t.entriesLength = true) (here : t.path = [])
    (formal : (st.projectionOf t.root).isSome = true)
    (first : l.takesIn ownCount = true) (next : l.takesIn innerCount = true) :
    (!l.cover || !t.entriesLength || (st.projectionOf t.root).isNone || !t.path.isEmpty) = false := by
  cases h : l.cover with
  | true =>
    cases e : st.projectionOf t.root <;> simp [own, here, e] at formal ⊢
  | false =>
    simp only [HeaderLoc.takesIn, h, Bool.false_eq_true, ite_false, Bool.and_eq_true,
      beq_iff_eq] at first next
    have bad := first.2.2.symm.trans next.2.2
    cases bad

end EntryProjection
