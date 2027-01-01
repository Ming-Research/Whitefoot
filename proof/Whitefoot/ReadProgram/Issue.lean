module

public import Whitefoot.ReadProgram.Installed
public import Whitefoot.ReadProgram.Released
public import Whitefoot.DescribeProof.EntryRows

/-! # Parameter order at a refreshed call or start -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem issuedIndex {b : Built} {o : Outer} {sel : Selected}
    {caller : String} {offset : Nat} {t : CallTarget} {pt : SourcePt}
    (lookup : (rowInputs b o sel).target caller offset = some t)
    (kind : t.kind = .supplied pt) :
    ∃ i, pt = suppliedPt i ∧
    targetAtIndex b.relationInput.cells (o.apps.map Prod.fst)
      (o.apps.map (·.2.fn)) i = some t := by
  simp only [rowInputs, linkedParams] at lookup
  split at lookup
  · rename_i j _
    obtain ⟨_, _, _, _, _, eq⟩ := targetAtIndex_origin lookup
    rw [eq] at kind
    exact ⟨j, (TargetKind.supplied.inj kind).symm, lookup⟩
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
    {caller : String} {offset : Nat} {old : CallTarget} {pt : SourcePt}
    (read : readParallel g src = .ok r)
    (lookup : r.code.base.params.target caller offset = some old)
    (supplied : old.kind = .supplied pt) :
    ∃ i, pt = suppliedPt i ∧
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
  obtain ⟨j, pt, indexed⟩ := readIndex read lookup supplied
  have indices : [i] = [j] := congrArg SourcePt.pos (point.symm.trans pt)
  cases indices
  have staticParams := indexedParams (numbered read).2 idx chosen indexed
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

private theorem inheritedPresent {inv : Inventory} {inputs : Inputs} {apps : List Application}
    {defs : List (Definition SourcePt)} {tc : TypeCells Ty} {fns : List (Fn Ty RelClause)}
    {i : Nat} {old : CallTarget}
    (linked : sourceDefinitions inv inputs apps = some defs)
    (index : targetAtIndex tc apps fns i = some old) :
    (inheritedTarget (executionCells inv inputs) apps (defs.map (·.fn)) old).isSome = true := by
  obtain ⟨app, fn, located, _, named, rfl⟩ := targetAtIndex_origin index
  have bound : i < defs.length := by
    rw [linkDefinitions_length linked]
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp located
    exact h
  have hit := List.getElem?_eq_getElem bound
  obtain ⟨a, _, _, found, _, _, eq⟩ := linkDefinitions_at linked hit
  have same : a = app := Option.some.inj (found.symm.trans located)
  subst a
  have id : defs[i].fn.name = app.id := by rw [eq]
  let cells := executionCells inv inputs
  have refreshed : targetAtIndex cells apps (defs.map (·.fn)) i =
      some (suppliedTarget cells app i defs[i].fn) := by
    unfold targetAtIndex
    rw [located, List.getElem?_map, hit]
    simp [guard, id]
  have point : suppliedPoint? (suppliedPt i) = some (i, true) := suppliedPoint?_eq.mpr rfl
  have kind : (suppliedTarget tc app i fn).kind = .supplied (suppliedPt i) := rfl
  have name : (suppliedTarget cells app i defs[i].fn).name = (suppliedTarget tc app i fn).name :=
    id.trans named
  dsimp only [cells] at refreshed name
  simp [inheritedTarget, kind, point, refreshed, name, guard]

/-- Refreshing release walks preserves the domain of the target table.
In particular a call in a later result cannot disappear during linking. -/
theorem targetPresent {R : Reader} {src : SourceProgram} {inputs : Inputs} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src inputs = some c) (caller : String) (off : Nat) :
    (c.sites.base.params.target caller off).isSome = ((R.params src).target caller off).isSome := by
  unfold Reader.codeFor at prepared
  rw [library] at prepared
  change R.executionCode src r.built.parts.inv (r.outer.apps.map Prod.fst) inputs = some c at prepared
  cases lookup : (R.params src).target caller off with
  | none => rw [Reader.execution_missing prepared lookup]
  | some old =>
    cases k : old.kind with
    | host => rw [Reader.execution_host prepared lookup k]
    | supplied =>
      obtain ⟨linked, _, _, _, targets⟩ := Reader.execution_parts prepared
      rw [targets, lookup, Option.bind_some]
      rw [params] at lookup
      obtain ⟨_, _, index⟩ := readIndex read lookup k
      exact inheritedPresent linked index

private theorem sameCalls {prm old : RowParams} (callee : prm.callee = old.callee)
    (domain : ∀ caller off, (prm.target caller off).isSome = (old.target caller off).isSome)
    (src : Source) (caller : String) (e : Tree) :
    callsFunction prm src caller e = callsFunction old src caller e := by
  have atCall : ∀ t, (instanceAt prm caller t).isSome = (instanceAt old caller t).isSome := by
    intro t
    unfold instanceAt
    cases ((t.kids.find? fun x => x.prod == "callee").bind fun x => x.tokens.head?) with
    | none => rfl
    | some tok => exact domain caller tok.start
  have resolved : resolveCall prm src = resolveCall old src := by
    funext t
    simp only [resolveCall, callee]
  have inst : (instanceOf? prm src caller none e).isSome =
      (instanceOf? old src caller none e).isSome := by
    simp only [instanceOf?, resolved]
    split
    · split
      · rfl
      · split
        · rw [Option.isSome_map, Option.isSome_map, atCall]
        · rfl
    · rfl
  simp only [callsFunction, inst, callOf, resolved]

theorem preparedStage {R : Reader} {src : SourceProgram} {inputs : Inputs} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src inputs = some c) (p : SourcePt) :
    SameStage c.sites.base.params (R.params src) (R.source src) p := by
  have callee : c.sites.base.params.callee = (R.params src).callee := by
    unfold Reader.codeFor Reader.executionCode at prepared
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp prepared
    cases Option.some.inj eq
    rfl
  have calls := sameCalls callee (targetPresent read library params prepared)
  have resolved : resolveCall c.sites.base.params (R.source src) =
      resolveCall (R.params src) (R.source src) := by
    funext t
    simp only [resolveCall, callee]
  have objects : objectOf c.sites.base.params (R.source src) =
      objectOf (R.params src) (R.source src) := by
    funext e
    simp only [objectOf, resolved]
  intro f s _ _
  simp only [listStage?, calls, objects]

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
    {act : ActId} {reach : StrandReach} {store out : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt c p act) store [] = .ok out events ctl)
    (enters : EntryRows.Entering ctl entry args) :
    ∃ offset path t, EntryCalls.AtToken (R.params src) (R.source src) p offset path ∧
      (R.params src).target p.fn offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args := by
  have stages := preparedStage read library params prepared p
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

/-- Use the very table queried by windowAt, even when the reader supplies
different release walks for its symbolic parameters. -/
theorem issuedGive {R : Reader} {src : SourceProgram} {env : Env} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (source : R.source src = r.code.base.source)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src env.inputs = some c)
    (accepts : R.Accepts src) (reads : R.Reads src)
    {p entry : SourcePt} (caller : p.caller = none) (outside : ¬ R.InSource src entry)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {fn : SourceFn} {raw : Tree}
    (lookup : (R.source src).fn? p.fn = some fn) (placed : stmtAt fn.body p.pos = some raw)
    (give : raw.stmt.prod = "give_stmt") (phase : p.phase = 0)
    {act : ActId} {reach : StrandReach} {store out : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt c p act) store [] = .ok out events ctl)
    (enters : EntryRows.Entering ctl entry args) :
    ∃ offset path t, EntryCalls.AtToken (R.params src) (R.source src) p offset path ∧
      (R.params src).target p.fn offset = some t ∧ t.kind = .supplied entry ∧ t.Binds args ∧
      offset ∈ r.code.returnTokens { fn := p.fn, pos := p.pos, phase := 1 } := by
  obtain ⟨off, path, t, token, target, kind, binds⟩ :=
    issuedToken read library params prepared accepts reads caller outside state ran enters
  refine ⟨off, path, t, token, target, kind, binds, ?_⟩
  rw [source] at token lookup
  rw [params] at target
  exact SiteCode.giveToken (c := r.code) token lookup placed give phase target kind

#print axioms preparedStage
#print axioms issuedGive
#print axioms issuedToken

end Kernel.ReadProgram.Parallel

namespace Kernel.ReadProgram.Parallel
open Prelude

/-- A token recovered from an executing call names the same instance in
the layout, the static table and the table prepared for this input. -/
theorem issuedInstance {R : Reader} {src : SourceProgram} {inputs : Inputs} {c : LinkedSites}
    {r : Parallel} {g : Given} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (params : (R.params src).target = r.code.base.params.target)
    (prepared : R.codeFor src inputs = some c)
    {caller : String} {off : Nat} {old : CallTarget} {entry : SourcePt}
    (lookup : (R.params src).target caller off = some old) (kind : old.kind = .supplied entry) :
    ∃ i app sel, entry = suppliedPt i ∧ (r.outer.apps.map Prod.fst)[i]? = some app ∧
      old.name = app.id ∧
      specializationOf app.name app.types app.consts r.built.parts.inv = some sel ∧
      (c.layout (R.layout src)).entry old.name = some entry ∧
      (c.layout (R.layout src)).supplied entry = some old.name := by
  have present := targetPresent read library params prepared caller off
  rw [lookup] at present
  obtain ⟨actual, found⟩ := Option.isSome_iff_exists.mp present
  unfold Reader.codeFor at prepared
  rw [library] at prepared
  change R.executionCode src r.built.parts.inv (r.outer.apps.map Prod.fst) inputs = some c at prepared
  obtain ⟨i, app, sel, _, point, index, name, _, _, chosen, _, _, atEntry, marked, _⟩ :=
    Reader.execution_entry prepared lookup kind found
  exact ⟨i, app, sel, point, index, name, chosen, atEntry, marked⟩

#print axioms issuedInstance

end Kernel.ReadProgram.Parallel
