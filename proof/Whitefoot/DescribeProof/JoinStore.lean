import Whitefoot.DescribeProof.DeclaredCalls
import Whitefoot.ConcurrencyProof.OwedRows
import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.DescribeProof.StartsPrecede

/-!
# The caller's store at the join of a started call (part L8, #2187)

At a join the caller evaluates no arguments. The row that started the call
gives one list of parameters, and the names of the arguments still stand for
those values at the join under every valuation there. The start passes only
values, so the caller can keep the store of the join until it binds the
result. The child supplies that result even if it finished before the caller
began to wait.
-/

namespace Kernel.DescribeProof.JoinStore

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {sp : SourceStateParams σ} {prm : RowParams} {source : Source}

/-- The row of a value-only call has the same operands at the join.
Neither the roots of the parameters nor the stores have to be the same. -/
theorem executed_at_join {callee : String} {before after store : Store}
    {params actual : List (RootEntry σ.toRelSetting)} {result returned : RootEntry σ.toRelSetting}
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w)
    (values : params.map (fun e => (e.ty, e.held)) = actual.map (fun e => (e.ty, e.held)))
    (held : result.held = returned.held)
    (ran : rowExecuted σ callee actual returned before after = true) :
    rowExecuted σ callee params result store store = true := by
  have same : params.mapM (storeOperand σ store) = actual.mapM (storeOperand σ before) ∧
      windowPlaces params = [] ∧ windowPlaces actual = [] := by
    clear ran
    induction params generalizing actual with
    | nil =>
      cases actual with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons => cases values
    | cons p ps ih =>
      cases actual with
      | nil => cases values
      | cons q qs =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at values
        obtain ⟨w, hw⟩ := owned p List.mem_cons_self
        have hq := values.1.2.symm.trans hw
        obtain ⟨rest, left, right⟩ := ih (fun e he => owned e (List.mem_cons_of_mem _ he)) values.2
        have one : storeOperand σ store p = storeOperand σ before q := by
          simp only [storeOperand, hw, hq, values.1.1]
        refine ⟨by rw [List.mapM_cons, List.mapM_cons, one, rest], ?_, ?_⟩
        · simpa only [windowPlaces, List.filterMap_cons, hw] using left
        · simpa only [windowPlaces, List.filterMap_cons, hq] using right
  unfold rowExecuted storeGives at ran ⊢
  rw [same.2.2] at ran
  rw [same.1, held, same.2.1]
  simpa only [List.zip_nil_left, List.all_nil] using ran

/-- Both occurrences of the call are read from the same declaration.
The list of acts that computes its arguments is used only at the start. -/
theorem declared {caller : String} {rd : ActReads σ} {fuel : Nat} {t : Tree} {launch : String → String} {result site : String}
    {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp source caller rd fuel t launch result site = some (acts, info)) :
    CallEdges.Given sp acts info ∧ info.refs = [] ∧ ∃ args, startedCall? prm source caller t = some (info.callee, args) := by
  unfold startCall at h
  obtain ⟨⟨g, args⟩, spawn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, found, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨_, i⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, guarded, h⟩ := Option.bind_eq_some_iff.1 h
  have refs : i.refs = [] := by
    cases eq : i.refs with
    | nil => rfl
    | cons x xs => simp [guard, eq] at guarded
  cases h
  have given := CallEdges.given_of (dc := { callee := g, decl := d, args, way := .body }) found made
  exact ⟨⟨_, given⟩, refs, args, by rw [given.callee]; exact spawn⟩

/-- The type at the join comes from formation there. A name can have a
different canonical representative than it did at the start. -/
theorem value_type (laws : StateLaws σ) {info : CallInfo σ} {st : State σ}
    (formed : info.argumentsFormed st = true) {y x : String} {ty : σ.Ty}
    (param : (y, ty) ∈ info.ctx.params) (plain : σ.referent ty = none) (passed : info.values.lookup y = some x) :
    st.tyOf (st.canon x) = some ty := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, each⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have one := List.all_eq_true.1 each _ param
  simp only [plain, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, passed, Option.any_some,
    Bool.and_eq_true] at one
  have type := one.2
  cases found : st.tyOf (st.canon x) with
  | none =>
    rw [found] at type
    cases type
  | some t =>
    rw [found] at type
    exact congrArg some (laws.same_ty ty t type).symm

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {w : Witness R} {permits : HostPermits} {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
  {s : StrandId} {g : Frame SourcePt} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
  {inputs : SValuation → Prop}

/-- Use the start's row once, in the description of the machine where it ran.
Its parameters work for every valuation admitted at the join. -/
theorem parameters (h : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env entryStart n later)
    (within : (made :: earlier) <:+ prior) (state : R.stateAt src (SPt.of g.point) = some st)
    (formed : info.argumentsFormed st = true) {acts : List (Act (R.setting src))}
    (given : CallEdges.Given (R.stateParams src) acts info)
    (hold : R.StartedHold src (made :: earlier) s g inputs)
    {n0 : Machine SourcePt} {later0 : List (Machine SourcePt)} {g0 : Frame SourcePt}
    {args0 : List (String × Held)} {acts0 : List (Act (R.setting src))} {info0 : CallInfo (R.setting src)}
    (start : R.StartRow src (made :: earlier) s g.readAct n0 later0 g0 args0 acts0 info0)
    (reach : Reader.InReach (made :: earlier) s g.readAct later0 (SPt.of g0.point))
    (callee : info0.callee = info.callee) (values : info0.values = info.values) :
    ∃ params : List (RootEntry (R.setting src).toRelSetting), (∀ e ∈ params, ∃ x, e.held = .owned x) ∧
      params.map (fun e => (e.name, e.ty)) = info0.ctx.params ∧
      (∀ e ∈ params, (e.name, e.held) ∈ args0) ∧
      ∀ v, inputs v → ReturnArgs (R.setting src) st info v params := by
  obtain ⟨_, sub, _⟩ := start.before
  have sub0 := ((List.suffix_cons _ _).trans sub).trans within
  have described := so.before _ sub0
  obtain ⟨strand, store, events, entry, dest, next, rel, found, ran⟩ := start.row
  have ex := execution_suffix _ _ _ so.execution (sub0.trans (List.suffix_cons _ _))
  have plain := Others.ready_plain h free (newest_reached ex) start.ready
  obtain ⟨inputs0, traced, _⟩ := described.1 s g0 start.ready (SiteCode.has_of_ran h.contexts.sites plain ran)
  obtain ⟨st0, state0, formed0⟩ := StartsPrecede.start_formed h.accepts start.given
  have state0 : R.stateAt src (SPt.of g0.point) = some st0 := state0
  obtain ⟨a0, out, taken⟩ := ((calls _ _ sub0).starts described s g0 strand start.ready found acts0 info0 st0
    inputs0 start.given state0 traced store events entry args0 (some dest) next rel ran).2
  have owed : (SPt.of g0.point, acts0, info0) ∈ (R.symbolic src).owedCalls := List.mem_append_right _ start.given
  have transfer := EntryRows.owed_transfer h.reads owed state0
  obtain ⟨_, _, v0, hv0, cov0⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) state0 (traced_run traced) taken.1
  obtain ⟨params, original, passed⟩ := taken.2.2.2.2.2 v0 hv0 cov0
  obtain ⟨fn, _, edge, mem, _, began⟩ := StartsPrecede.start_listed h.accepts h.reads h.laws start.given
  obtain ⟨_, _, _, _, _, _, _, read⟩ := (start_edge (live_at _ _ _ fn mem).1 began).read
  obtain ⟨given0, refs, _⟩ := declared read
  obtain ⟨d, decl, contract, ctx, _⟩ := given.contract
  obtain ⟨d0, decl0, contract0, ctx0, _⟩ := given0.contract
  rw [callee, decl] at decl0
  cases decl0
  have owned : ∀ e ∈ params, ∃ x, e.held = .owned x := by
    intro e he
    rcases (original.2.2 e he).2 with ⟨_, x, _, hx, _⟩ | ⟨_, _, look, _⟩
    · exact ⟨x, hx⟩
    · rw [refs] at look
      cases look
  have names := original.1
  rw [ctx0, ← ctx] at names
  refine ⟨params, owned, original.1, passed, fun v hv => ⟨names, ?_, fun e he => ⟨(original.2.2 e he).1, .inl ?_⟩⟩⟩
  · rw [contract, ← contract0]
    exact original.2.1
  obtain ⟨plain, x, val, look, held, _⟩ := InPlaceCalls.value_passed formed0 original owned he
  have kept := hold _ _ _ _ _ _ start reach e.name x e.held (StateProof.mem_of_lookup _ look) (passed e he) st state v hv
  rw [values] at look
  exact ⟨x, val, look, held, kept, value_type h.laws formed (by rw [← names]; exact List.mem_map.2 ⟨e, he, rfl⟩)
    plain look⟩

/-- Compare the parameters in declaration order. The roots in the
entry frame are the child's bindings, not those used by the caller. -/
theorem entry_values {sig : EntrySig σ} {a : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)}
    (names : params.map (fun e => (e.name, e.ty)) = sig.params.map fun (x, ty, _) => (x, ty))
    (placed : ∀ e ∈ params, ∃ p, a.place e.name = some p ∧ a.store.get? p = some e.held) :
    params.map (fun e => (e.ty, e.held)) =
      (_root_.Kernel.entryFrame σ sig a).roots.map (fun e => (e.ty, e.held)) := by
  simp only [_root_.Kernel.entryFrame]
  generalize sig.params = ps at names ⊢
  induction params generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons => cases names
  | cons e es ih =>
    cases ps with
    | nil => cases names
    | cons p ps =>
      obtain ⟨x, ty, mode⟩ := p
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at names
      obtain ⟨⟨rfl, rfl⟩, tail⟩ := names
      obtain ⟨q, place, held⟩ := placed e List.mem_cons_self
      have rest := ih tail (fun b hb => placed b (List.mem_cons_of_mem _ hb))
      simp only [List.filterMap_cons, place, held, Option.map_some, List.map_cons, rest]

/-- The supplied entry used for the last row must have the arguments
of this start. A source function needs no such comparison. -/
def JoinedEntries (R : Reader) (src : SourceProgram) (env : Env) (entryStart : EntryStart)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ made earlier s (g : Frame SourcePt) t under n later k rs atEnd, (made :: earlier) <:+ prior →
    t ∈ g.children → FrameReturns R src prior t under n later k rs atEnd → under.frames = [k] →
    ∀ n0 later0 g0 args0 acts0 info0,
      R.StartRow src (made :: earlier) s g.readAct n0 later0 g0 args0 acts0 info0 →
      (∃ n', (n' :: n0 :: later0) <:+ (made :: earlier) ∧ n0.strand? t = none ∧ (n'.strand? t).isSome = true) →
      (R.setting src).rowOp info0.callee ≠ none →
      ∃ m₀ s₀ st₀ f₀ sig ty written,
        SuppliedRuns (R := R) src env entryStart m₀ s₀ st₀ f₀ n t under k info0.callee sig ty written ∧
        ∀ x v, (x, v) ∈ args0 → ∃ p,
          (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ m₀).place x = some p ∧
            m₀.store.get? p = some v

theorem joined_row (h : DescribePremises w permits src env entryStart received)
    {t : StrandId} {under : Strand SourcePt} {n atEnd : Machine SourcePt} {later : List (Machine SourcePt)}
    {k : Frame SourcePt} {rs : List Owned} {n0 : Machine SourcePt} {later0 : List (Machine SourcePt)}
    {g0 : Frame SourcePt} {args0 : List (String × Held)} {acts0 : List (Act (R.setting src))}
    {info0 : CallInfo (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting} {store : Store}
    (entries : JoinedEntries R src env entryStart prior) (before : (made :: earlier) <:+ prior)
    (child : t ∈ g.children) (ends : FrameReturns R src prior t under n later k rs atEnd)
    (alone : under.frames = [k])
    (start : R.StartRow src (made :: earlier) s g.readAct n0 later0 g0 args0 acts0 info0)
    (created : ∃ n', (n' :: n0 :: later0) <:+ (made :: earlier) ∧ n0.strand? t = none ∧ (n'.strand? t).isSome = true)
    (owned : ∀ e ∈ params, ∃ w, e.held = .owned w)
    (names : params.map (fun e => (e.name, e.ty)) = info0.ctx.params)
    (passed : ∀ e ∈ params, (e.name, e.held) ∈ args0)
    (held : result.held = Held.owned (packResults rs)) :
    rowExecuted (R.setting src) info0.callee params result store store = true := by
  by_cases noRow : (R.setting src).rowOp info0.callee = none
  · simp only [rowExecuted, noRow, Option.all_none]
  obtain ⟨fn, _, edge, mem, _, began⟩ := StartsPrecede.start_listed h.accepts h.reads h.laws start.given
  obtain ⟨_, _, _, _, _, _, _, read⟩ := (start_edge (live_at _ _ _ fn mem).1 began).read
  obtain ⟨given, _, _, spawn⟩ := declared read
  rcases started_cases spawn with ⟨f, source, callee⟩ | ⟨target, _, _, inst, callee, _⟩
  · unfold spawnOf at source
    split at source <;> try contradiction
    split at source <;> try contradiction
    obtain ⟨f', found, eq⟩ := Option.map_eq_some_iff.1 source
    cases eq
    exact (noRow (by rw [callee]; exact h.reads.rows.source _ (List.mem_of_find?_eq_some found))).elim
  obtain ⟨_, _, _, _, _, at_⟩ := startInstance_shape inst
  unfold instanceAt at at_
  obtain ⟨tok, _, found⟩ := Option.bind_eq_some_iff.1 at_
  obtain ⟨sig, ty, written, d, decl, declaredFn, agree⟩ := h.declarations _ tok.start target found
  obtain ⟨d', lookup, _, ctx, _⟩ := given.contract
  rw [callee, declaredFn] at lookup
  cases lookup
  obtain ⟨m₀, s₀, st₀, f₀, sig₀, _, _, runs, placed⟩ :=
    entries made earlier s g t under n later k rs atEnd before child ends alone
      n0 later0 g0 args0 acts0 info0 start created noRow
  have same := runs.declared
  rw [callee, decl] at same
  cases same
  rw [ctx, agree.types] at names
  obtain ⟨out, evs, ret, _⟩ := ends.row
  have ran := h.tableRows _ _ _ _ _ _ _ _ _ _ _ _ runs out evs rs ret
  refine executed_at_join (result := result) owned ?_ (by exact held) ran
  exact entry_values (sig := sig) (a := arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ m₀)
    names (fun e he => placed _ _ (passed e he))

/-- What the child gave the caller, before the caller binds the result.
There is no store comparison with the child's exit through a reference, and
no write in the callee's row that can reach the caller. -/
theorem kept (h : DescribePremises w permits src env entryStart received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (so : DescribedSoFar (R := R) src env entryStart received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env entryStart n later)
    (joins : JoinReachesStart R src env entryStart m prior)
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {dest : Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.joinOne dest next))
    {q : SPt} {after : List (Act (R.setting src))}
    (at_ : ArgumentsAt R src made earlier s g q [] info after st inputs (R.reading src made earlier s g) inputs)
    {caller : String} {rd : ActReads (R.setting src)} {fuel : Nat} {expr : Tree} {launch : String → String}
    {name site : String} {acts : List (Act (R.setting src))}
    (entries : JoinedEntries R src env entryStart prior)
    (read : startCall (R.params src) (R.stateParams src) (R.source src) caller rd fuel expr launch name site = some (acts, info))
    {t : StrandId} {under : Strand SourcePt} {n atEnd : Machine SourcePt} {later : List (Machine SourcePt)}
    {k : Frame SourcePt} {rs : List Owned} (child : t ∈ g.children)
    (ends : FrameReturns R src prior t under n later k rs atEnd)
    (alone : under.frames = [k]) (to_ : under.resultTo = some dest) :
    let a := R.reading src made earlier s g
    let result : RootEntry (R.setting src).toRelSetting :=
      ⟨info.contract.result, .binding g.readAct info.contract.result, .owned (packResults rs), info.resultTy⟩
    ∃ params, JoinKept R src (m :: prior) s made earlier g store events dest next st info a inputs a params result
      atEnd t under n later k rs := by
  intro a result
  obtain ⟨n0, later0, g0, args0, acts0, info0, start, created, reach, callee, values, _⟩ :=
    joins s f ready arrives made earlier g strand store events dest next row q [] info after at_.into
      t under n later k rs atEnd child ends alone to_
  have mem := into_mem at_.into fun _ _ is => nomatch is
  have reached : q ∈ topo (R.symbolic src).table :=
    (topo_spec _ (table_nodup R src h.reads)).2.2.2 _ mem fun d hd => table_fed R src h.accepts h.reads _ mem d hd
  have listed : (SPt.of g.point, [], info) ∈ (R.symbolic src).continuations :=
    List.mem_filterMap.2 ⟨q, reached, by rw [at_.into]⟩
  have formed : info.argumentsFormed st = true :=
    EntryRows.listed_formed h.accepts (List.mem_append_left _ listed) at_.state
  obtain ⟨given, refs, _⟩ := declared read
  obtain ⟨params, owned, names, passed, args⟩ := parameters h covered free so calls row.before at_.state formed given at_.started
    start reach callee values
  have entry : ParametersAtEntry k.act params := by
    intro e he ref
    obtain ⟨x, hx⟩ := owned e he
    exact absurd hx (ref x)
  obtain ⟨wf, folds, _⟩ := taken_covers covered R src h.accepts h.reads h.laws h.sound
    (acts := []) rfl at_.state (traced_run at_.traced) at_.taken
  have executed : rowExecuted (R.setting src) info.callee params result a.store a.store = true := by
    rw [← callee]
    exact joined_row h entries row.before child ends alone start created owned names passed rfl
  refine ⟨params, {
    same := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
    given := fun v hv _ => args v hv
    call := fun v hv cov reads => InPlaceCalls.returned_values (history := a.history) h.laws wf cov folds formed
      (InPlaceCalls.accesses_none given) (args v hv) owned executed reads
    ended := .joined dest next t under n later k rs child ends alone to_ entry
    history := rfl
    reads := fun e he _ p hp => by
      obtain ⟨x, hx⟩ := owned e he
      rw [hx] at hp
      cases hp
    written := fun _ _ _ _ hw => by
      rw [InPlaceCalls.places_none refs] at hw
      cases hw
    child := child
    ends := ends
    alone := alone
    into := to_
    atEntry := entry
    returned := rfl }⟩

end Kernel.DescribeProof.JoinStore
