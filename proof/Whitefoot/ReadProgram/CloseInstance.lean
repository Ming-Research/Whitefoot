module

public import Whitefoot.ReadProgram.CloseHandback
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.ReadProgram.Released
public import Whitefoot.Prelude.LinkedLayout

/-! # Identify a shared close from the reader's static target -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem closingTarget {b : Built} {o : Outer} {sel : Selected}
    {caller : String} {offset : Nat} {t : CallTarget}
    (outer : o = outerOf b)
    (lookup : (rowInputs b o sel).target caller offset = some t)
    (closes : t.closes = true) :
    ∃ (i : Nat) (app : Application), (o.apps.map Prod.fst)[i]? = some app ∧ app.id = t.name ∧
      app.name = "shared_close" ∧ t.params = [("shared", .owned)] := by
  simp only [rowInputs, linkedParams] at lookup
  split at lookup
  · rename_i j _
    obtain ⟨app, fn, idx, atFn, named, rfl⟩ := targetAtIndex_origin lookup
    change (app.name == "shared_close") = true at closes
    have original := eq_of_beq closes
    refine ⟨j, app, idx, named, original, ?_⟩
    rw [List.getElem?_map] at idx atFn
    obtain ⟨⟨a, spec⟩, pair, eq⟩ := Option.map_eq_some_iff.mp idx
    change a = app at eq
    subst a
    rw [pair, Option.map_some] at atFn
    have same : spec.fn = fn := Option.some.inj atFn
    have mem := List.mem_of_getElem? pair
    rw [outer] at mem
    obtain ⟨_, z, chosen, boundary⟩ := application_member mem
    obtain ⟨_, p, params, arg, mode⟩ := LinkedSites.close_boundary chosen original
    change fn.boundary.params.map (fun p => (p.name, p.mode)) = _
    rw [← same, boundary, params]
    simp only [List.map_cons, List.map_nil, arg, mode]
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
  obtain ⟨i, app, idx, name, original, _⟩ :=
    closingTarget (b := r.built) (o := r.outer) (sel := selectedOf r.built)
      (parallelSource read).2.1 lookup flag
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

private theorem oneOwned {T : Type} {ps : List (String × T × Bool)}
    (names : ps.map Prod.fst = ["shared"]) (modes : ps.map (·.2.2) = [false]) :
    ∃ ty, ps = [("shared", ty, false)] := by
  cases ps with
  | nil => cases names
  | cons p ps =>
    obtain ⟨x, ty, ref⟩ := p
    cases ps with
    | cons => cases names
    | nil =>
      have name : x = "shared" := (List.cons.inj names).1
      have mode : ref = false := (List.cons.inj modes).1
      exact ⟨ty, by rw [name, mode]⟩

/-- The target's mode and name determine the reader's entry parameter
through the ordinary declaration agreement, including for renamed calls. -/
theorem closeSignature {R : Reader} {src : SourceProgram} {r : Parallel} {g : Given}
    {fn : String} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty}
    (read : readParallel g src = .ok r)
    (targets : (R.params src).target = r.code.base.params.target)
    (agree : DeclarationsAgree R src) (closes : R.Closes src fn)
    (declared : R.declaration src fn = some (sig, ty, written)) :
    ∃ argTy, sig.params = [("shared", argTy, false)] := by
  obtain ⟨caller, offset, t, lookup, rfl, flag⟩ := closes
  obtain ⟨sig', ty', written', d, decl, _, agrees⟩ := agree caller offset t lookup
  cases Option.some.inj (decl.symm.trans declared)
  obtain ⟨tc, releases⟩ := Laws.releases read
  rw [targets, releases] at lookup
  obtain ⟨_, _, _, _, _, params⟩ :=
    closingTarget (b := r.built) (o := r.outer) (sel := selectedOf r.built)
      (parallelSource read).2.1 lookup flag
  apply oneOwned
  · rw [agrees.params.1, params]; rfl
  · rw [agrees.modes, params]; rfl

#print axioms closeSignature
#print axioms closeInstance

end Kernel.ReadProgram.Parallel

namespace Kernel.SuppliedRunsFor
open FrameSlot Prelude StrandLocal

/-- The entry record for shared_close contains just the installed handle.
The supplied point reads its own activation. -/
theorem closeArgument {R : Reader} {src : SourceProgram} {sig : EntrySig (R.setting src)}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {i : Nat} {o : ObjId}
    {argTy : (R.setting src).Ty}
    (point : f.point = suppliedPt i)
    (signature : sig.params = [("shared", argTy, false)])
    (installed : m.store.get? (Place.binding f.act "shared") = some (.owned (.handle o))) :
    ∃ e, R.enteredWith src sig m s f = [e] ∧ e.held = .owned (.handle o) := by
  let a := arrivalRead (R.setting src) (R.history src) referentBinding none s f m
  have place : a.place "shared" = some (Place.binding f.act "shared") := by
    have act : f.readAct = f.act := by unfold Frame.readAct; rw [point]; rfl
    change placesAt m.store [] f.readAct referentBinding "shared" = _
    rw [act]
    rfl
  have get : a.store.get? (Place.binding f.act "shared") = some (.owned (.handle o)) := installed
  change ∃ e, (_root_.Kernel.entryFrame (R.setting src) sig a).roots = [e] ∧ e.held = .owned (.handle o)
  simp only [Kernel.entryFrame, signature, List.filterMap_cons, place, get, Option.map_some,
    List.filterMap_nil]
  exact ⟨_, rfl, rfl⟩

/-- Even a different witness of the handback must name the same object. -/
theorem closeObject {R : Reader} {src : SourceProgram} {sig : EntrySig (R.setting src)}
    {m n : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {i : Nat} {o other : ObjId}
    {argTy ty : (R.setting src).Ty} {first last prior : List (Machine SourcePt)} {v : Owned}
    (point : f.point = suppliedPt i)
    (signature : sig.params = [("shared", argTy, false)])
    (installed : m.store.get? (Place.binding f.act "shared") = some (.owned (.handle o)))
    (back : HandedBack (R.setting src).toRelSetting (R.enteredWith src sig m s f)
      first last v ty other n prior) : other = o := by
  obtain ⟨e, one, value⟩ := closeArgument (R := R) (src := src) (s := s) (sig := sig)
    point signature installed
  obtain ⟨x, mem, held⟩ := back.handle
  rw [one, List.mem_singleton] at mem
  subst x
  exact Owned.handle.inj (Held.owned.inj (held.symm.trans value))

#print axioms closeArgument
#print axioms closeObject

private theorem createdAlong {c : Started LinkedSites} {env : Env} {T : Type}
    {prog : OwnProgram T} {nodes : NodeMap SourcePt T} {m n : Machine SourcePt}
    {o : ObjId} {own : T} (path : Reaches c env m n)
    (birth : CreatedAs c env prog nodes m o own) : CreatedAs c env prog nodes n o own := by
  induction path with
  | refl => exact birth
  | step _ _ _ _ first _ ih => exact ih (CreatedAs.later birth first)

/-- Transfer the installed object's creation type to every handback cut.
Uniqueness is only needed at the running endpoint of the same history. -/
theorem closeTypeAt {R : Reader} {src : SourceProgram} {sig : EntrySig (R.setting src)}
    {c : Started LinkedSites} {env : Env} {nodes : NodeMap SourcePt R.BodyTy}
    {m₀ m n : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {i : Nat} {o other : ObjId}
    {argTy ty state : (R.setting src).Ty} {before later prior : List (Machine SourcePt)}
    {v : Owned} {own : R.BodyTy}
    (point : f.point = suppliedPt i)
    (signature : sig.params = [("shared", argTy, false)])
    (installed : m₀.store.get? (Place.binding f.act "shared") = some (.owned (.handle o)))
    (history : Execution c env (m :: later))
    (there : m₀.obj? o ≠ none)
    (birth : CreatedAs c env (R.bodies src) nodes m₀ o own)
    (unique : ∀ t, CreatedAs c env (R.bodies src) nodes m o t → t = own)
    (payload : R.ownType src state = some own)
    (back : HandedBack (R.setting src).toRelSetting (R.enteredWith src sig m₀ s f)
      (m₀ :: before) (m :: later) v ty other n prior) :
    n.obj? other ≠ none ∧ CreatedAs c env (R.bodies src) nodes n other own ∧
      (∀ t, CreatedAs c env (R.bodies src) nodes n other t → t = own) ∧
      R.ownType src state = some own := by
  have eq := closeObject (R := R) (src := src) (sig := sig) (s := s) point signature installed back
  subst other
  have cut := DescribeProof.execution_suffix _ _ _ history back.untilReturn
  have entry := DescribeProof.execution_suffix _ _ _ cut back.since
  have left := DescribeProof.ObjectsMade.reaches_between _ _ cut back.since
  have right := DescribeProof.ObjectsMade.reaches_between _ _ history back.untilReturn
  have inv := OtherStep.Inv.path (DescribeProof.newest_reached entry) (OtherStep.Inv.start c)
  exact ⟨DescribeProof.ObjectsMade.stays left inv there, createdAlong left birth,
    fun t ht => unique t (createdAlong right ht), payload⟩

#print axioms closeTypeAt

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
    {vs : List String} {state : (R.setting src).Ty} {H Z : Root → Prop}
    (agree : DeclarationsAgree R src)
    (localArg : st₀.reached (Place.binding f₀.act "shared") = Place.binding f₀.act "shared")
    (localResult : st₀.reached (resultPlace f₀.act) = resultPlace f₀.act)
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
    (shared : ∀ o, m₀.store.get? (Place.binding f₀.act "shared") = some (.owned (.handle o)) →
      ∀ x : Machine SourcePt, Reaches (⟨c, start, formed⟩ : Started LinkedSites)
      env (startWith c start) x → ∀ ob, x.obj? o = some ob → ob.kind = .shared)
    (variants : (R.setting src).variants ty = some vs)
    (tag : (packResults rs).tag? = some 1) (someIndex : indexIn "Some" vs = some 1)
    (field : (R.setting src).payloadField ty "Some" "value" = some (0, state)) :
    ∃ o n prior, HandedBack (R.setting src).toRelSetting (R.enteredWith src sig m₀ s₀ f₀)
      (m₀ :: before) (m :: later) (packResults rs) ty o n prior := by
  obtain ⟨i, app, sel, p, point, index, chosen, name, params, named, _⟩ :=
    ReadProgram.Parallel.closeInstance read library targets prepared closes h.entry
  obtain ⟨argTy, signature⟩ := ReadProgram.Parallel.closeSignature read targets agree closes h.declared
  have apart : (st₀.reached (Place.binding f₀.act "shared")).overlaps
      (st₀.reached (resultPlace f₀.act)) = false := by
    rw [localArg, localResult]
    apply Bool.eq_false_iff.mpr
    intro overlap
    rw [Place.overlaps, Bool.or_eq_true, StateProof.covers_iff, StateProof.covers_iff] at overlap
    have distinct : (Place.binding f₀.act "shared").root ≠ (resultPlace f₀.act).root := by
      intro eq
      exact (by decide : "shared" ≠ resultName) (Root.binding.inj eq).2
    exact overlap.elim (fun h => distinct h.1.symm) (fun h => distinct h.1)
  have direct : st₀.reached (Place.binding f₀.act p.name) = Place.binding f₀.act "shared" := by
    rw [named, localArg]
  have handle : ∀ o, m₀.store.get? (st₀.reached (Place.binding f₀.act p.name)) =
      some (.owned (.handle o)) → ∃ x ∈ R.enteredWith src sig m₀ s₀ f₀, x.held = .owned (.handle o) := by
    intro o installed
    rw [direct] at installed
    obtain ⟨e, one, held⟩ := closeArgument (R := R) (src := src) (sig := sig) (s := s₀)
      point signature installed
    exact ⟨e, by rw [one]; exact List.mem_singleton_self _, held⟩
  rw [← named] at apart binding
  obtain ⟨o, _, back⟩ := h.closeHandback formed prepared history same point index chosen name params
    returned handle apart binding root keepHandle
    (fun u v past src' z fs => keepResult u v past src' z fs i)
    counted (by rw [direct]; exact shared) variants tag someIndex field
  exact ⟨o, back⟩

#print axioms handbackOfCloses

end Kernel.SuppliedRunsFor
