module

public import Whitefoot.ReadProgram.CloseHandback
public import Whitefoot.ReadProgram.Released
public import Whitefoot.Prelude.LinkedLayout

/-! # Identify a shared close from the reader's static target -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem closingTarget {b : Built} {o : Outer} {sel : Selected}
    {caller : String} {offset : Nat} {t : CallTarget}
    (lookup : (rowInputs b o sel).target caller offset = some t)
    (closes : t.closes = true) :
    ∃ i app, (o.apps.map Prod.fst)[i]? = some app ∧ app.id = t.name ∧ app.name = "shared_close" := by
  simp only [rowInputs, linkedParams] at lookup
  split at lookup
  · rename_i j _
    obtain ⟨app, fn, idx, _, named, rfl⟩ := targetAtIndex_origin lookup
    change (app.name == "shared_close") = true at closes
    exact ⟨j, app, idx, named, eq_of_beq closes⟩
  · cases lookup
    cases closes
  · cases lookup
    cases closes
  · cases lookup

/-- The static close flag identifies an instance in the same table that
supplies the running entry. The original parameter survives specialization. -/
theorem closeInstance {R : Reader} {src : SourceProgram} {inputs : Inputs} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    {fn : String} {pt : SourcePt}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (targets : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src inputs = some c)
    (closes : R.Closes src fn) (entry : (c.layout (R.layout src)).entry fn = some pt) :
    ∃ i app sel p, pt = suppliedPt i ∧ (R.library src).applications[i]? = some app ∧
      specializationOf app.name app.types app.consts (R.library src).inventory = some sel ∧
      sel.fn.name = "shared_close" ∧ sel.fn.boundary.params = [p] ∧
      p.name = "shared" ∧ p.mode = .owned := by
  obtain ⟨caller, offset, t, lookup, rfl, flag⟩ := closes
  obtain ⟨tc, releases⟩ := Laws.releases read
  rw [targets, releases] at lookup
  obtain ⟨i, app, idx, name, original⟩ :=
    closingTarget (b := r.built) (o := r.outer) (sel := selectedOf r.built) lookup flag
  have index : (R.library src).applications[i]? = some app := by rw [library]; exact idx
  have linked := (Reader.execution_parts prepared).1
  have location := LinkedSites.entry_at (c := c) linked index (R.layout src)
  rw [name, entry] at location
  have bound : i < c.definitions.length := by
    rw [linkDefinitions_length linked]
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp index
    exact lt
  obtain ⟨a, sel, _, found, chosen, _, _⟩ :=
    linkDefinitions_at linked (List.getElem?_eq_getElem bound)
  have same : a = app := Option.some.inj (found.symm.trans index)
  subst a
  obtain ⟨close, p, params, named, mode⟩ := LinkedSites.close_boundary chosen original
  exact ⟨i, app, sel, p, Option.some.inj location, index, chosen, close, params, named, mode⟩

#print axioms closeInstance

end Kernel.ReadProgram.Parallel

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude StrandLocal

/-- Apply the handback proof directly to the close predicate in CloseReturnsFor. -/
theorem handbackOfCloses {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {c : LinkedSites} {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
    {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
    {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {before later : List (Machine SourcePt)}
    {r : ReadProgram.Parallel} {g : ReadProgram.Given} {formal : String → Nat → Option String}
    {store : Store} {evs : List RowEvent} {rs : List Owned}
    (h : SuppliedRunsFor (R := R) src env start c (c.layout (R.layout src))
      m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    (formed : start.Formed) (prepared : R.codeFor src env.inputs = some c)
    (history : Execution (⟨c, start, formed⟩ : Started LinkedSites) env (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f)
    (read : ReadProgram.readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (targets : (R.params src).target = r.code.base.params.target)
    (closes : R.Closes src fn)
    (returned : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret rs))
    {o : ObjId} {vs : List String} {state : (R.setting src).Ty} {H Z : Root → Prop}
    (installed : m₀.store.get? (st₀.reached (Place.binding f₀.act "shared")) =
      some (.owned (.handle o)))
    (handle : ∃ e ∈ R.enteredWith src sig m₀ s₀ f₀, e.held = .owned (.handle o))
    (apart : (st₀.reached (Place.binding f₀.act "shared")).overlaps
      (st₀.reached (resultPlace f₀.act)) = false)
    (binding : H (st₀.reached (Place.binding f₀.act "shared")).root)
    (root : Z (st₀.reached (resultPlace f₀.act)).root)
    (keepHandle : ∀ u v past src',
      (m₀ :: before) <:+ (u :: past) → (v :: u :: past) <:+ (m :: later) →
      stepAt c env u src' = some v → u.strand? s₀ = some st₀ →
      src' ≠ .strand s₀ → src' ≠ .host s₀ → SameOn H u.store v.store)
    (keepResult : ∀ u v past src' z fs i,
      (m₀ :: before) <:+ (u :: past) → (v :: u :: past) <:+ (m :: later) →
      stepAt c env u src' = some v → u.strand? s₀ = some z →
      z.frames = { f₀ with point := resumePt i } :: fs → z.mode = .run → z.pending = [] →
      src' ≠ .strand s₀ → src' ≠ .host s₀ → SameOn Z u.store v.store)
    (counted : ∀ x : Machine SourcePt, Reaches (⟨c, start, formed⟩ : Started LinkedSites)
      env (startWith c start) x → HandlesCountedIn x)
    (shared : ∀ x : Machine SourcePt, Reaches (⟨c, start, formed⟩ : Started LinkedSites)
      env (startWith c start) x → ∀ ob, x.obj? o = some ob → ob.kind = .shared)
    (variants : (R.setting src).variants ty = some vs)
    (tag : (packResults rs).tag? = some 1) (someIndex : indexIn "Some" vs = some 1)
    (field : (R.setting src).payloadField ty "Some" "value" = some (0, state)) :
    ∃ n prior, HandedBack (R.setting src).toRelSetting (R.enteredWith src sig m₀ s₀ f₀)
      (m₀ :: before) (m :: later) (packResults rs) ty o n prior := by
  obtain ⟨i, app, sel, p, point, index, chosen, name, params, named, _⟩ :=
    ReadProgram.Parallel.closeInstance read library targets prepared closes h.entry
  rw [← named] at installed apart binding
  exact h.closeHandback formed prepared history same point index chosen name params returned
    installed handle apart binding root keepHandle
    (fun u v past src' z fs => keepResult u v past src' z fs i)
    counted shared variants tag someIndex field

#print axioms handbackOfCloses

end Kernel.SuppliedRunsFor
