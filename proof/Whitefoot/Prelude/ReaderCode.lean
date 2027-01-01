module

public import Whitefoot.Prelude.LinkedLayout

/-! # Execution of a reader's resolved calls

Selection, including the caller and token, has already happened in the
reader. Retain the sites and host targets it chose. Refresh supplied
targets from the same table as the rows so their walks see this run's
release order. A missing resolution stays missing.
-/

@[expose] public section


namespace Kernel.Reader
open Prelude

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

/-- An existing host choice keeps its external name and write list.
Only supplied choices are looked up in the definition table. -/
theorem execution_host (prepared : R.executionCode src inv apps inputs = some c)
    {caller : String} {token : Nat} {t : CallTarget} {fn : HostFn} {writes : List String} {ends : Bool}
    (resolved : (R.params src).target caller token = some t) (host : t.kind = .host fn writes ends) :
    c.sites.base.params.target caller token = some t := by
  rw [(execution_parts prepared).2.2.2.2, resolved, Option.bind_some]
  simp [inheritedTarget, host]

/-- Relate a refreshed target to the reader's choice at this caller
and token. A valid index alone cannot justify changing the old name. -/
theorem execution_entry (prepared : R.executionCode src inv apps inputs = some c)
    {caller : String} {token : Nat} {old t : CallTarget} {pt : SourcePt}
    (resolved : (R.params src).target caller token = some old)
    (supplied : old.kind = .supplied pt)
    (actual : c.sites.base.params.target caller token = some t) :
    ∃ i app sel orig, pt = suppliedPt i ∧ apps[i]? = some app ∧
      old.name = app.id ∧ t.name = old.name ∧ t.kind = old.kind ∧
      specializationOf app.name app.types app.consts inv = some sel ∧
      supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some (orig : Definition SourcePt) ∧
      t = suppliedTarget (executionCells inv inputs) app i { sel.fn with name := app.id } ∧
      (c.layout (R.layout src)).entry old.name = some pt ∧
      (c.layout (R.layout src)).supplied pt = some old.name ∧
      ∀ a, Code.rowAt c pt a = orig.first a := by
  obtain ⟨linked, _, _, _, targets⟩ := execution_parts prepared
  rw [targets, resolved, Option.bind_some] at actual
  simp only [inheritedTarget, supplied] at actual
  split at actual
  · rename_i i point
    have same : pt = suppliedPt i := suppliedPoint?_eq.mp point
    obtain ⟨new, index, ok⟩ := Option.bind_eq_some_iff.mp actual
    have kept : new.name = old.name := by
      by_cases eq : new.name = old.name
      · exact eq
      · simp [guard, eq, show (failure : Option Unit) = none from rfl] at ok
    have eq : new = t := by simpa [guard, kept] using ok
    subst new
    obtain ⟨app, sel, orig, found, chosen, built, target, kind, row⟩ := indexedTarget_entry linked index
    have id : old.name = app.id := kept.symm.trans (by rw [target]; rfl)
    refine ⟨i, app, sel, orig, same, found, id, kept, ?_, chosen, built, target, ?_, ?_, ?_⟩
    · rw [supplied, same, kind]
    · rw [id, same]
      exact LinkedSites.entry_at (c := c) linked found _
    · simp only [LinkedSites.layout, same, row, Option.map_some, kept]
    · rw [same]
      exact LinkedSites.rowAt_supplied row
  · cases actual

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

theorem codeFor_origin (prepared : R.codeFor src inputs = some c) :
    c.indirect = (R.library src).indirect := by
  unfold codeFor executionCode at prepared
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp prepared
  cases Option.some.inj eq
  rfl

/-- The operation and operand order come from the indexed definition.
Only the saved caller determines whether it was named directly. -/
theorem codeFor_window (prepared : R.codeFor src inputs = some c)
    {i : Nat} {d : Definition SourcePt} (found : c.definitions[i]? = some d)
    (caller : SourcePt) :
    Code.windowEntry c (suppliedPt i) caller =
      d.windowEntry (!(R.library src).indirect caller) := by
  change (c.definitions[i]?.bind fun defn => defn.windowEntry (!c.indirect caller)) = _
  rw [found, Option.bind_some, codeFor_origin prepared]

/-- An input change can neither invalidate the link nor move an entry
or continuation. The static choice of call form is shared as well. -/
theorem codeFor_inputs (prepared : R.codeFor src inputs = some c) (other : Inputs) :
    ∃ d, R.codeFor src other = some d ∧
      d.layout (R.layout src) = c.layout (R.layout src) ∧
      d.indirect = c.indirect ∧ d.sites.base.source = c.sites.base.source ∧
      d.sites.sites = c.sites.sites := by
  obtain ⟨d, right⟩ := execution_available prepared other
  obtain ⟨cl, cs, cp, _⟩ := execution_parts prepared
  obtain ⟨dl, ds, dp, _⟩ := execution_parts right
  have linked : R.codeFor src other = some d := right
  exact ⟨d, linked, LinkedSites.same_layout (c := d) (other := c) dl cl _,
    (codeFor_origin linked).trans (codeFor_origin prepared).symm,
    ds.trans cs.symm, dp.trans cp.symm⟩

end Kernel.Reader
