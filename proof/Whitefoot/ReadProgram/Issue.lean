module

public import Whitefoot.ReadProgram.Installed
public import Whitefoot.ReadProgram.Released
public import Whitefoot.DescribeProof.EntryRows

/-! # Parameter order at a refreshed call or start -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem issuedIndex {b : Built} {o : Outer} {sel : Selected}
    {caller : String} {offset : Nat} {t : CallTarget} {i : Nat}
    (lookup : (rowInputs b o sel).target caller offset = some t)
    (kind : t.kind = .supplied (suppliedPt i)) :
    targetAtIndex b.relationInput.cells (o.apps.map Prod.fst)
      (o.apps.map (·.2.fn)) i = some t := by
  simp only [rowInputs, linkedParams] at lookup
  split at lookup
  · rename_i j _
    obtain ⟨_, _, _, _, _, eq⟩ := targetAtIndex_origin lookup
    rw [eq] at kind
    have index : [j] = [i] := congrArg SourcePt.pos (TargetKind.supplied.inj kind)
    cases index
    exact lookup
  · cases lookup
    cases kind
  · cases lookup
    cases kind
  · cases lookup

private theorem suppliedParams (tc : TypeCells Ty) (app : Application) (i : Nat)
    (fn : Fn Ty RelClause) :
    (suppliedTarget tc app i fn).params = fn.boundary.params.map (fun p => (p.name, p.mode)) := rfl

/-- Reading the static index picks the same specialization before any
execution cells are chosen. -/
private theorem indexedParams {b : Built} {o : Outer} {app : Application}
    {spec : Specialization} {i : Nat} {old : CallTarget} {tc : TypeCells Ty}
    (outer : o = outerOf b)
    (idx : (o.apps.map Prod.fst)[i]? = some app)
    (chosen : specializationOf app.name app.types app.consts b.parts.inv = some spec)
    (target : targetAtIndex tc (o.apps.map Prod.fst) (o.apps.map (·.2.fn)) i = some old) :
    old.params = spec.fn.boundary.params.map (fun p => (p.name, p.mode)) := by
  obtain ⟨a, fn, found, atFn, _, oldEq⟩ := targetAtIndex_origin target
  have id : app = a := Option.some.inj (idx.symm.trans found)
  subst a
  rw [List.getElem?_map] at idx atFn
  obtain ⟨⟨app', s⟩, pair, eq⟩ := Option.map_eq_some_iff.mp idx
  change app' = app at eq
  subst app'
  rw [pair, Option.map_some] at atFn
  have mem := List.mem_of_getElem? pair
  rw [outer] at mem
  obtain ⟨_, z, selection, same⟩ := application_exact mem
  have selected : z = spec := Option.some.inj (selection.symm.trans chosen)
  subst z
  have fnEq : s.fn = fn := Option.some.inj atFn
  rw [oldEq, suppliedParams, ← fnEq, same]

private theorem readIndex {r : Parallel} {g : Given} {src : SourceProgram}
    {caller : String} {offset : Nat} {old : CallTarget} {i : Nat}
    (read : readParallel g src = .ok r)
    (lookup : r.code.base.params.target caller offset = some old)
    (supplied : old.kind = .supplied (suppliedPt i)) :
    targetAtIndex r.built.relationInput.cells (r.outer.apps.map Prod.fst)
      (r.outer.apps.map (·.2.fn)) i = some old := by
  obtain ⟨tc, releases⟩ := Laws.releases read
  rw [releases] at lookup
  exact issuedIndex (b := r.built) (o := r.outer) (sel := selectedOf r.built) lookup supplied

/-- The refreshed target has the source target's ordered binding modes.
No equality of release walks across map inputs is required. -/
theorem issueBindings {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src env.inputs = some c)
    {caller : String} {offset : Nat} {target : CallTarget} {entry : SourcePt}
    (actual : c.sites.base.params.target caller offset = some target)
    (kind : target.kind = .supplied entry) :
    ∃ old, (R.params src).target caller offset = some old ∧ old.kind = .supplied entry ∧
      target.name = old.name ∧ target.params = old.params ∧
      ∀ args, target.Binds args ↔ old.Binds args := by
  obtain ⟨old, lookup, supplied, name, _⟩ := Reader.originalTarget prepared actual kind
  refine ⟨old, lookup, supplied, name, ?_⟩
  have run : R.executionCode src r.built.parts.inv (r.outer.apps.map Prod.fst) env.inputs = some c := by
    unfold Reader.codeFor at prepared
    rw [library] at prepared
    exact prepared
  obtain ⟨i, app, spec, _, point, idx, _, _, _, chosen, _, targetEq, _⟩ :=
    Reader.execution_entry run lookup supplied actual
  rw [params] at lookup
  rw [point] at supplied
  have staticParams := indexedParams (numbered read).2 idx chosen (readIndex read lookup supplied)
  have modes : target.params = old.params := by
    rw [targetEq, suppliedParams, staticParams]
  exact ⟨modes, fun args => by unfold CallTarget.Binds; rw [modes]⟩

#print axioms issueBindings

end Kernel.ReadProgram.Parallel

namespace Kernel.ReadProgram.Parallel
open Prelude DescribeProof

/-- Only a multiple-result return can require a comparison of list stages.
All other statements use their ordinary position under both readings. -/
def SameStage (prm old : RowParams) (src : Source) (p : SourcePt) : Prop :=
  ∀ f s, src.fn? p.fn = some f → stmtAt f.body p.pos = some s →
    listStage? prm src f.name s.stmt p.phase = listStage? old src f.name s.stmt p.phase

theorem ordinaryStage {prm old : RowParams} {src : Source} {p : SourcePt}
    {f : SourceFn} {s : Tree} (found : src.fn? p.fn = some f)
    (atStmt : stmtAt f.body p.pos = some s) (ordinary : s.stmt.prod ≠ "return_stmt") :
    SameStage prm old src p := by
  intro g t lookup placed
  cases Option.some.inj (found.symm.trans lookup)
  cases Option.some.inj (atStmt.symm.trans placed)
  simp [listStage?, ordinary]

/-- Recover the static callee and its ordered arguments directly from a
linked call or start. No second evaluation in the static machine is needed. -/
theorem issuedToken {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src env.inputs = some c)
    (accepts : R.Accepts src) (reads : R.Reads src)
    {p entry : SourcePt} (caller : p.caller = none) (outside : ¬ R.InSource src entry)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    (stages : SameStage c.sites.base.params (R.params src) (R.source src) p)
    {act : ActId} {reach : StrandReach} {store out : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt c p act) store [] = .ok out events ctl)
    (enters : EntryRows.Entering ctl entry args) :
    ∃ offset path t, EntryCalls.AtToken (R.params src) (R.source src) p offset path ∧
      (R.params src).target p.fn offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args := by
  have begins : ¬ BeginsNone 0 ctl := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fun no => no
  have row := EntryRows.siteSourceBegins caller begins (Reader.preparedIssue prepared ran enters).2
  rw [(Reader.execution_parts prepared).2.1] at row
  obtain ⟨f, hf, named, s, stands, _, edge, atPoint⟩ := Formed.point_edge accepts reads caller state
  have found : (R.source src).fn? p.fn = some f := by rw [named]; exact Formed.found_fn reads hf
  have live := List.ne_nil_of_mem (Formed.edge_from edge).1
  rw [atPoint] at live
  have fired := own_execRow_finishes reach
    (EntryCalls.sourceRow_fired (prm := c.sites.base.params) caller found named stands
      (fun h => CallEdges.symEdges_later stands live ((stages f s found stands).symm.trans h))) row
  obtain ⟨name, atEntry⟩ : ∃ name,
      EntryCalls.EntryAt c.sites.base.params (R.source src) p entry name args := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨_, entered, placed⟩ := fired
      obtain ⟨n, _, hit⟩ := EntryCalls.entry_at found named stands placed entered
      exact ⟨n, hit⟩
    · obtain ⟨_, entered, placed⟩ := fired
      obtain ⟨n, _, hit⟩ := EntryCalls.entry_at (p := p) found named stands (.inl placed) entered
      exact ⟨n, hit⟩
  rcases atEntry with ⟨fn, mem, eq, _⟩ | ⟨off, t, lookup, kind, _, binds, path, token⟩
  · exfalso
    apply outside
    show ((R.source src).fn? entry.fn).isSome = true
    rw [eq, (Formed.entry_point fn).1]
    exact Option.isSome_iff_exists.2 ⟨fn, Formed.found_fn reads mem⟩
  obtain ⟨old, target, supplied, _, _, same⟩ := issueBindings read library params prepared lookup kind
  obtain ⟨fn, raw, e, ks, callee, tok, hit, pos, placed, rest⟩ := token
  unfold EntryCalls.Placed at placed
  rw [stages fn raw hit pos] at placed
  exact ⟨off, path, old, ⟨fn, raw, e, ks, callee, tok, hit, pos, placed, rest⟩,
    target, supplied, (same args).mp binds⟩

#print axioms issuedToken

end Kernel.ReadProgram.Parallel
