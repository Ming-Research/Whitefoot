module

public import Whitefoot.Prelude.ReaderCode
public import Whitefoot.ReadRecords.InstanceNamesProof
public import Whitefoot.TypeProof.ArgumentEncoding

/-! # The concrete instance supplying a PRE-1 row -/

@[expose] public section


namespace Kernel.Prelude
open ReadRecords

/-- At an OP-10 call the written type list is empty. Use the type
arguments inferred by the operand rule, in chapter 6's key format.
The checks on the operands themselves remain with the caller. -/
def implicitKey? (name : String) (operands : List Ty) : Option Modules.Inst := do
  guard (implicitHeader name)
  let ts ← operandTypes name operands
  return { fn := .prel name, tys := ts.map (Ty.toTyRef 0) }

/-- The name and the substituted arguments have a single source.
A PRE-1 declaration has no top-level function parameters. Functions
inside type arguments are read as part of their enclosing type. -/
def Application.ofKey (inv : Inventory) (entry key : Modules.Inst) : Option Application := do
  let .prel name := key.fn | none
  guard key.fns.isEmpty
  let f ← function? name
  let gs := f.header.generics
  let nt := (typeBinders gs).length
  guard (key.tys.length == nt + (constBinders gs).length)
  let (types, consts) ← instanceArgs inv nt key.tys
  return { id := unitName entry key, name, types, consts }

variable {inv : Inventory} {entry key : Modules.Inst} {app : Application}

theorem Application.key_origin (read : Application.ofKey inv entry key = some app) :
    app.id = unitName entry key ∧ key.fn = .prel app.name ∧ key.fns = [] ∧
    ∃ f, function? app.name = some f ∧
      instanceArgs inv (typeBinders f.header.generics).length key.tys = some (app.types, app.consts) := by
  unfold Application.ofKey at read
  split at read
  · rename_i name fn
    obtain ⟨_, empty, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨f, found, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨ts, cs⟩, args, read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    have noFns : key.fns = [] := by
      cases h : key.fns with
      | nil => rfl
      | cons => simp [h, guard, show (failure : Option Unit) = none from rfl] at empty
    exact ⟨rfl, fn, noFns, f, found, args⟩
  · cases read

/-- A caller that selected the instance by its name recovers the
very same arguments, even for distinct instances of one function. -/
theorem Application.same_key {other : Modules.Inst} {b : Application}
    (left : Application.ofKey inv entry key = some app)
    (right : Application.ofKey inv entry other = some b) (same : app.id = b.id) :
    key = other ∧ app = b := by
  have eq := unitName_injective ((key_origin left).1.symm.trans (same.trans (key_origin right).1))
  subst other
  exact ⟨rfl, Option.some.inj (left.symm.trans right)⟩

/-- Read back the type and const columns of the expanded FN-2 list. -/
theorem Application.of_expansion {name : String} {xs : List L3.Argument} {f : Function}
    (found : function? name = some f)
    (decls : L3.Declarations inv) (closed : L3.closedArgs xs = true)
    (applied : ∀ t ∈ L3.typeParts xs, L3.Applied inv t)
    (noFns : L3.fnActualsOf xs = [])
    (types : (typeBinders f.header.generics).length = (L3.typeParts xs).length)
    (consts : (constBinders f.header.generics).length = (L3.constants xs).length) :
    let k := L3.encoding.pack ⟨.prel name, xs⟩
    Application.ofKey inv entry k = some
      { id := unitName entry k, name, types := L3.typeParts xs, consts := L3.constants xs } := by
  have args := L3.key_readback decls closed applied
  have fs : L3.encodeFns xs = [] := by rw [L3.encoded_functions, noFns]; rfl
  have count : (L3.keyTys xs).length = (L3.typeParts xs).length + (L3.constants xs).length := by
    simp [L3.keyTys]
  simp [ofKey, L3.encoding, fs, found, types, consts, count, args, guard]

end Kernel.Prelude

namespace Kernel.Reader
open Prelude ReadRecords

/-- The ordered list contains the concrete PRE-1 instances only.
A malformed key fails the link instead of shifting later indices. -/
def executionOf (R : Reader) (src : SourceProgram) (inv : Inventory)
    (entry : Modules.Inst) (keys : List Modules.Inst) (inputs : Inputs) : Option LinkedSites := do
  let apps ← keys.mapM (Application.ofKey inv entry)
  R.executionCode src inv apps inputs

variable {R : Reader} {src : SourceProgram} {inv : Inventory} {inputs : Inputs}
  {entry : Modules.Inst} {keys : List Modules.Inst} {c : LinkedSites}

/-- The instance named by the caller must be the one that produced
the actual entry row. Only the common name is taken from the caller. -/
theorem execution_selection (prepared : R.executionOf src inv entry keys inputs = some c)
    {caller : String} {token : Nat} {old t : CallTarget} {pt : SourcePt} {key : Modules.Inst}
    (resolved : (R.params src).target caller token = some old)
    (supplied : old.kind = .supplied pt) (named : old.name = unitName entry key)
    (actual : c.sites.base.params.target caller token = some t) :
    ∃ apps i app sel orig, keys.mapM (Application.ofKey inv entry) = some apps ∧
      sourceDefinitions inv inputs apps = some c.definitions ∧ apps[i]? = some app ∧
      keys[i]? = some key ∧ pt = suppliedPt i ∧
      Application.ofKey inv entry key = some app ∧
      specializationOf app.name app.types app.consts inv = some sel ∧
      supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some (orig : Definition SourcePt) ∧
      t = suppliedTarget (executionCells inv inputs) app i { sel.fn with name := app.id } ∧
      (c.layout (R.layout src)).entry old.name = some pt ∧
      (c.layout (R.layout src)).supplied pt = some old.name ∧
      ∀ a, Code.rowAt c pt a = orig.first a := by
  unfold executionOf at prepared
  obtain ⟨apps, read, code⟩ := Option.bind_eq_some_iff.mp prepared
  obtain ⟨i, app, sel, orig, point, index, id, _, _, chosen, built, target, layout, mark, row⟩ :=
    execution_entry code resolved supplied actual
  obtain ⟨other, at_, decoded⟩ := link_mapM_at read i app index
  have same : key = other :=
    unitName_injective (named.symm.trans (id.trans (Application.key_origin decoded).1))
  subst other
  exact ⟨apps, i, app, sel, orig, read, (execution_parts code).1, index, at_, point, decoded, chosen, built, target, layout, mark, row⟩

theorem execution_selected (prepared : R.executionOf src inv entry keys inputs = some c)
    {caller : String} {token : Nat} {old t : CallTarget} {pt : SourcePt} {key : Modules.Inst}
    (resolved : (R.params src).target caller token = some old)
    (supplied : old.kind = .supplied pt) (named : old.name = unitName entry key)
    (actual : c.sites.base.params.target caller token = some t) :
    ∃ i app sel orig, keys[i]? = some key ∧ pt = suppliedPt i ∧
      Application.ofKey inv entry key = some app ∧
      specializationOf app.name app.types app.consts inv = some sel ∧
      supply (executionCells inv inputs) inputs sel.fn app.types sel.consts
        (suppliedPt i) (resumePt i) = some (orig : Definition SourcePt) ∧
      t = suppliedTarget (executionCells inv inputs) app i { sel.fn with name := app.id } ∧
      (c.layout (R.layout src)).entry old.name = some pt ∧
      (c.layout (R.layout src)).supplied pt = some old.name ∧
      ∀ a, Code.rowAt c pt a = orig.first a := by
  obtain ⟨_, i, app, sel, orig, _, _, _, rest⟩ :=
    execution_selection prepared resolved supplied named actual
  exact ⟨i, app, sel, orig, rest⟩

theorem executionOf_projection (R : Reader) (src : SourceProgram) (inv : Inventory)
    (entry : Modules.Inst) (keys : List Modules.Inst) (left right : Inputs) :
    let view := fun (c : LinkedSites) =>
      (c.sites.base.source, c.sites.sites, c.layout (R.layout src))
    (R.executionOf src inv entry keys left).map view =
      (R.executionOf src inv entry keys right).map view := by
  unfold executionOf
  -- Each side computes to `none` alone. Comparing them would first unfold
  -- the two links, which differ in their inputs.
  cases keys.mapM (Application.ofKey inv entry) with
  | none => exact Eq.trans (b := none) rfl rfl
  | some apps => exact execution_projection R src inv apps left right

end Kernel.Reader
