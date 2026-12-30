import Whitefoot.Prelude.LinkedLayout

/-! # Execution of a reader's resolved calls

Selection, including the caller and token, has already happened in the
reader. Retain the sites and host targets it chose. Refresh supplied
targets from the same table as the rows so their walks see this run's
release order. A missing resolution stays missing.
-/

namespace Kernel.Reader
open Prelude

def executionCode (R : Reader) (src : SourceProgram) (inv : Inventory)
    (apps : List Application) (inputs : Inputs) : Option LinkedSites := do
  let definitions ← sourceDefinitions inv inputs apps
  let sites := R.code src
  let params := linkedParams sites.base.params (executionCells inv inputs) apps (definitions.map (·.fn)) []
  return { sites := { sites with base := { sites.base with params } }, definitions }

variable {R : Reader} {src : SourceProgram} {inv : Inventory} {apps : List Application}
  {inputs : Inputs} {c : LinkedSites}

theorem execution_parts (prepared : R.executionCode src inv apps inputs = some c) :
    sourceDefinitions inv inputs apps = some c.definitions ∧
    c.sites.base.source = R.source src ∧ c.sites.sites = R.sites src ∧
    (∀ start, startWith c start = R.startOf src start) ∧
    ∀ caller token, c.sites.base.params.target caller token =
      ((R.params src).target caller token).bind
        (inheritedTarget (executionCells inv inputs) apps (c.definitions.map (·.fn))) := by
  unfold executionCode at prepared
  obtain ⟨defs, linked, prepared⟩ := Option.bind_eq_some_iff.mp prepared
  cases Option.some.inj prepared
  exact ⟨linked, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem execution_missing (prepared : R.executionCode src inv apps inputs = some c)
    {caller : String} {token : Nat} (absent : (R.params src).target caller token = none) :
    c.sites.base.params.target caller token = none := by
  rw [(execution_parts prepared).2.2.2.2, absent]
  rfl

theorem execution_available (prepared : R.executionCode src inv apps inputs = some c)
    (other : Inputs) : ∃ d, R.executionCode src inv apps other = some d := by
  have phases := linkDefinitions_phases inv inputs other apps suppliedPt resumePt
  have linked := (execution_parts prepared).1
  unfold sourceDefinitions at linked
  rw [linked] at phases
  unfold executionCode sourceDefinitions
  cases h : linkDefinitions inv other apps suppliedPt resumePt with
  | none => rw [h] at phases; cases phases
  | some defs => exact ⟨_, rfl⟩

/-- Only the code and its walks change with the inputs. In particular
an unsuccessful link cannot be made successful by changing the map
choices. The two projections retain the reader's original site list. -/
theorem execution_projection (R : Reader) (src : SourceProgram) (inv : Inventory)
    (apps : List Application) (left right : Inputs) :
    let view := fun (c : LinkedSites) =>
      (c.sites.base.source, c.sites.sites, c.layout (R.layout src))
    (R.executionCode src inv apps left).map view =
      (R.executionCode src inv apps right).map view := by
  cases l : R.executionCode src inv apps left with
  | none =>
    cases r : R.executionCode src inv apps right with
    | none => rfl
    | some d =>
      obtain ⟨_, existsLeft⟩ := execution_available r left
      rw [l] at existsLeft
      cases existsLeft
  | some b =>
    obtain ⟨d, r⟩ := execution_available l right
    obtain ⟨bl, bs, bp, _⟩ := execution_parts l
    obtain ⟨dl, ds, dp, _⟩ := execution_parts r
    have layout := LinkedSites.same_layout (c := b) (other := d) bl dl (R.layout src)
    simp only [r, Option.map_some, bs, bp, ds, dp, layout]

end Kernel.Reader
