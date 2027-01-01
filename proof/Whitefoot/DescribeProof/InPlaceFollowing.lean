module

public import Whitefoot.DescribeProof.InPlaceExit
public import Whitefoot.DescribeProof.InPlaceAssignment

/-!
# Operation results followed by an ordinary edge (#2192)

The concrete row and the symbolic edge apply the same block completion.
This identifies the destination before choosing any valuation of the arguments.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals

def FollowsAt (dst : SourcePt) (ctl : Control SourcePt) : Prop :=
  ctl = .goto dst ∨ ∃ names rel, ctl = .scopeExit names rel dst

theorem following_finishes {σ : StateSetting} {prm : RowParams} {fn : SourceFn} {pt : SourcePt}
    {dest : SPos} {names : List String} {k : Nat} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} {ed : SymEdge σ} (named : pt.fn = fn.name)
    (phase : pt.phase = 0)
    (mem : ed ∈ mkEdge fn pt names k (followingWith fn.body dest) acts call owns)
    (act : ActId) (rel : List (Place × (Owned → List ObjId))) :
    RowFinishes (FollowsAt ed.dst)
      (edge (fun q _ => q) prm posInfo fn act pt.pos 0 names (followingWith fn.body dest) rel) := by
  unfold mkEdge at mem
  rw [phase] at mem
  unfold edge
  cases h : (followingWith fn.body dest).map (throughCompletion fn.body pt.pos 0) with
  | none => exact .outside _
  | some q =>
    obtain ⟨⟨pos, ph⟩, passed⟩ := q
    rw [h] at mem
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at mem
    subst ed
    cases call <;> dsimp only <;> rw [named] <;> split
    all_goals first | exact .finish _ (.inl rfl) | exact .finish _ (.inr ⟨_, _, rfl⟩)

theorem assignment_finishes {σ : StateSetting} {prm : RowParams} {src : Source} {fn : SourceFn}
    {pt : SourcePt} {act : ActId} {p e : Tree} {fuel : Nat} {scope : List (String × String)} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {ed : SymEdge σ} (named : pt.fn = fn.name) (phase : pt.phase = 0)
    (mem : ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) acts call []) :
    RowFinishes (FollowsAt ed.dst)
      (withExpr prm src act scope fuel e fun h =>
        withPlace prm src act scope fuel p fun q =>
          assignmentRow (prm.displaced src pt act) act q.place h (assignmentEdge prm fn pt act)) := by
  refine RowFinishes.of_withExpr fun h => RowFinishes.of_withPlace fun q => ?_
  have next : ∀ rel, RowFinishes (FollowsAt ed.dst) (assignmentEdge prm fn pt act rel) :=
    following_finishes named phase mem act
  unfold assignmentRow
  split
  · exact .outside _
  · exact .write _ _ _ (next [])
  · exact .read _ _ fun _ => .write _ _ _ (.write _ _ _ (next _))

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

theorem following_point {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {dst : SourcePt} (caller : dst.caller = g.point.caller) (next : FollowsAt dst ctl) :
    dst = f.point := by
  rcases next with rfl | ⟨names, rel, rfl⟩
  · rw [(ListCalls.goto_arrival h free ex ready arrives row caller).1]
  · exact (ListCalls.exit_point h free ex ready arrives row).symm

open _root_.Kernel.DescribeProof.Formed (edge_live call_route walkLeaves)

/-- Use the caller trace supplied with these arguments. A different
trace at the same point need not admit the same valuations. -/
theorem here_at_arguments {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    {fn : SourceFn} {s0 : Tree} {initial : State (R.setting src)} {inputs domain args : SValuation → Prop}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a : ArrivalAt (R.setting src)}
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (at_ : ArgumentsAt R src made earlier s g q before info after initial domain a args)
    (follows : VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of g.point)
      (R.reading src made earlier s g) domain)
    (slots : R.SlotsHold src g (R.reading src made earlier s g) domain) :
    Here R src made earlier s g strand fn s0 initial domain := by
  obtain ⟨st, v, stateEq, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src)
    _ _ domain h.laws h.sound h.accepts.headers (formed R src h.accepts h.reads) (traced_run at_.traced)
  have coveredState := Option.some.inj (at_.state.symm.trans stateEq)
  subst st
  exact
    ⟨here.ready, here.at_, here.plain, here.mem, here.fn_, here.named, here.caller, here.own, here.stands,
      at_.state, here.wellFormed, here.formed, ⟨v, holds, covers⟩, at_.walked, follows, slots, at_.started,
      here.preparing, here.shape⟩

/-- Select the list edge before the caller supplies the argument walk.
Its input slots and version agreement must be those of that walk. -/
theorem listed_returns {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {fn : SourceFn} {s0 : Tree} {initial : State (R.setting src)} {inputs : SValuation → Prop}
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second))
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.goto { g.point with phase := afterListed xs.length i }))
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e fun value =>
        .write (listSlot f.readAct i) value (.finish (.goto { g.point with phase := afterListed xs.length i })))
    (sc : ScopePlain scope)
    {c : SymCall (R.setting src)}
    {d : SymEdge (R.setting src)}
    (edge : d ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (call : d.call = some c)
    (original : ∃ x, xs[i]? = some x ∧
      (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x).isSome = true)
    (others : OthersKeep R src env made earlier) :
    OperationReturns R src m prior s f made earlier g store events
      (.goto { g.point with phase := afterListed xs.length i }) := by
  have land := (CallLanding.stage_call_lands here.caller here.stands edge call stage original).1
  obtain ⟨hf, source, live⟩ := edge_live h.accepts h.reads here.caller here.state here.fn_ edge land.continues
  have into := (call_route h.accepts h.reads hf live call).1
  rw [source] at into
  have dst : d.dst = f.point := land.destination.trans
    (congrArg Frame.point (ListCalls.goto_arrival h free so.execution ready arrives row rfl).1).symm
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    rw [(SourcePt.reading_plain here.caller).2.1]
    apply Opening.opens_away h.reads hf here.named
    intro atomic _
    have kind := (EntryCalls.stage_facts stage).1
    simp only [Formed.prodAt, here.stands, Option.map_some, Option.some.injEq] at atomic
    exact absurd (kind.symm.trans atomic) (by decide)
  refine ⟨?_, _, _, _, _, into, ?_⟩
  · simp only [Control.evaluatesArguments, here.caller]
  intro state domain a args at_ follows slots given
  have stateIs := Option.some.inj (here.state.symm.trans at_.state)
  subst state
  have current := here_at_arguments h covered formed here at_ follows slots
  refine operation_goes_on h covered formed free known parts so reads ready arrives row ?_ ?_ ?_
    closed hf live source dst call at_ follows given
    (operation_list_receives h known free so.execution ready arrives stage row current read item shape sc
      live source edge call original at_ others)
  · intro _ _ _ _; nofun
  · intro _ _; nofun
  · intro _ _ _ _ _ _; nofun

/-- The same call point can be used at a live edge or an exit. Recover
the source edge without assuming which control the statement chose. -/
theorem operation_edge {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)}
    {inputs : SValuation → Prop} (reads : R.Reads src)
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point)) :
    ∃ d ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point,
      ∃ c, d.call = some c := by
  obtain ⟨_, _, _, _, into⟩ := passes
  obtain ⟨fn', mem, d, listed, from_, _, c, called, _⟩ := continuation_edge reads into
  obtain ⟨edge, named, plain⟩ := Formed.edge_from listed
  have source : d.src = g.point :=
    Formed.of_inj plain here.caller (congrArg SPt.fn from_).symm from_.symm
  rw [source] at edge named
  have same := Formed.same_of_nodup_map reads.functionKeys fn' mem fn here.mem (named.symm.trans here.named)
  subst fn'
  exact ⟨d, edge, c, called⟩

private theorem operation_list_row {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {pt : SourcePt} {pi : PosInfo} {xs : List Tree} {i : Nat} {second : Bool}
    {x e : Tree} {dc : DeclaredCall σ} (item : xs[i]? = some x)
    (listed : listedExpr pi.scope xs i second = some e)
    (decl : declaredCall? prm sp src pt.fn e = some dc) (inside : dc.endsRow = false) (act : ActId) :
    listRow (fun q _ => q) prm src pt act pi xs i second =
      withExpr prm src act (MovedRows.stageNames pi.scope pt.pos xs i) pi.fuel e fun v =>
        .write (listSlot act i) v (.finish (.goto { pt with phase := afterListed xs.length i })) := by
  obtain ⟨body, object, target⟩ := operation_path decl inside
  simp only [listedExpr, item, Option.bind_some] at listed
  simp only [listRow, MovedRows.stageNames, item, Option.bind_some]
  cases moved : partMove? pi.scope (.node "return_stmt" [x]) with
  | none =>
    simp only [moved, Option.some.injEq] at listed
    subst e
    simp only [body, target, object]
  | some move =>
    cases second with
    | false => simp [moved] at listed
    | true =>
      simp only [moved, ↓reduceIte, Option.some.injEq] at listed
      subst e
      simp only [↓reduceIte, body, target, object]

/-- A call edge excludes the holding stage. The expression on that edge
and the expression executed by the machine have the same declaration. -/
theorem stage_operation {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point))
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second))
    (ran : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    {tree : Tree} {names : List (String × String)} {n : Nat} {expr : Tree} {actualDC : DeclaredCall (R.setting src)}
    (actual : statementRead (R.params src) (R.source src) fn g.point = some (tree, names, n))
    (first : (rowExprs tree).head? = some expr)
    (real : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some actualDC)
    (inside : actualDC.endsRow = false) :
    ctl = .goto { g.point with phase := afterListed xs.length i } ∧
    ScopePlain names ∧
    Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct names n expr (fun value =>
        .write (listSlot g.readAct i) value (.finish (.goto { g.point with phase := afterListed xs.length i }))) ∧
    ∃ d ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point,
      (∃ c, d.call = some c) ∧ ∃ x, xs[i]? = some x ∧
        (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x).isSome = true := by
  obtain ⟨d, edge, c, call⟩ := operation_edge h.reads here passes
  obtain ⟨e, dc, listed, decl, _⟩ := (CallEdges.symEdges_stage here.stands stage edge).2.1 c call
  obtain ⟨x, item⟩ : ∃ x, xs[i]? = some x := by
    unfold listedExpr at listed
    obtain ⟨x, found, _⟩ := Option.bind_eq_some_iff.1 listed
    exact ⟨x, found⟩
  obtain ⟨returns, exprs, _⟩ := EntryCalls.stage_facts stage
  have inRow : x ∈ rowExprs s0.stmt := by
    rw [SourceStarts.return_rows returns, ← exprs]
    exact List.mem_of_getElem? item
  have written := RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)) inRow
  obtain ⟨original, declared⟩ := ListCalls.original_decl item written listed decl
  obtain ⟨pi, pos, scope, stmt⟩ : ∃ pi, posInfo fn g.point.pos = some pi ∧
      pi.scope = scopeAt fn g.point.pos ∧ pi.stmt = s0.stmt := by
    unfold posInfo
    rw [here.stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have plain := SourceNames.posInfo_plain (h.contexts.names.source _ here.mem) pos
  have atPoint := stage
  rw [← stmt, ← here.named] at atPoint
  rw [← scope] at listed
  obtain ⟨tree, _, read, head, sc, _, _⟩ := ListCalls.read_item pos plain atPoint item written declared listed
  cases read.symm.trans actual
  cases head.symm.trans first
  cases decl.symm.trans real
  have source := here.row ran ordinary
  have phase : g.point.phase ≠ 2 := by
    intro two
    simp [listStage?, two] at stage
  have shape := source.resolve_right (fun x => phase x.1)
  unfold sourceRowOf sourceRowWith at shape
  simp only [here.caller, here.fn_, pos, atPoint] at shape
  rw [← here.named] at decl
  have op := operation_list_row (pt := g.point) (pi := pi) item listed decl inside g.readAct
  have stageRow : Code.rowAt (R.code src) g.point g.act =
      listRow (fun q _ => q) (R.params src) (R.source src) g.point g.readAct pi xs i second := by
    rw [here.own]
    exact shape
  have actualRow := stageRow.trans op
  rw [actualRow] at ran
  have jump := own_execRow_finishes
    (Q := fun x => x = .goto { g.point with phase := afterListed xs.length i }) strand.reach
    (RowFinishes.of_withExpr fun v => .write _ v _ (.finish _ rfl)) ran
  exact ⟨jump, sc, actualRow, d, edge, ⟨c, call⟩, x, item, Option.isSome_iff_exists.2 ⟨original, declared⟩⟩

theorem stage_returns {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (expressions : EveryDescribed ExpressionsTake)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ host args waits dest writes next, ctl ≠ .host host args waits dest writes next)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point))
    (others : OthersKeep R src env made earlier)
    {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = some (xs, i, second)) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨_, _, _, _, _, _, _, _, _, read, head, decl, inside, _⟩ :=
    continuing_operation h covered formed free expressions so ready arrives row noCall noJoin noHost here passes
  have reach := newest_reached (soFar_before so row.before).execution
  obtain ⟨_, _, step, _, _⟩ := left_by (h.lands free so.execution) so.execution ready arrives row
  obtain ⟨jump, sc, actualRow, d, edge, ⟨c, call⟩, original⟩ :=
    stage_operation h here passes stage row.row (fun q eq =>
      here.ordinary (Others.plainReady (h.runsAt free (reach.tail (s := .strand s) step))) step (eq ▸ row.row))
      read head decl inside
  subst ctl
  refine listed_returns h covered formed free known parts so reads ready arrives stage row here read head ?_ sc
    edge call original others
  exact actualRow.trans (by rw [row.own])

/-- The result-taking part can use any argument valuation admitted by
the continuation. Its initial state is fixed by the point of the row.
A saved result may be waiting in a slot of the next row. -/
theorem saving_arrival {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    {ed : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (mem : ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (called : ed.call = some c)
    (noExit : ed.exit = none) (caller : ed.dst.caller = none)
    (away : Formed.prodAt fn.body g.point.pos = some "atomic_stmt" → g.point.phase ≠ 0)
    (next : FollowsAt ed.dst ctl)
    (take : ed ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn →
      ∀ {domain a args}, ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info
        (walkLeaves ed c.after).2 st domain a args →
      Here R src made earlier s g strand fn s0 st domain →
      Receives R src m prior s f made earlier g ed c st a args) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨hf, source, live⟩ := edge_live h.accepts h.reads here.caller here.state here.fn_ mem noExit
  have into := (call_route h.accepts h.reads hf live called).1
  rw [source] at into
  have dst := following_point h free so.execution ready arrives row (caller.trans here.caller.symm) next
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    rw [(SourcePt.reading_plain here.caller).2.1]
    exact Opening.opens_away h.reads hf here.named away
  have evaluates : ctl.evaluatesArguments = true := by
    rcases next with rfl | ⟨_, _, rfl⟩
    · simp only [Control.evaluatesArguments, caller]
    · rfl
  refine ⟨evaluates, _, _, _, _, into, ?_⟩
  intro state domain a args at_ initial slots given
  have stateIs := Option.some.inj (here.state.symm.trans at_.state)
  subst state
  have current := here_at_arguments h covered formed here at_ initial slots
  refine operation_goes_on h covered formed free known parts so reads ready arrives row ?_ ?_ ?_
    closed hf live source dst called at_ initial given (take live at_ current)
  all_goals rcases next with rfl | ⟨_, _, rfl⟩ <;> intros <;> exact fun eq => by cases eq

/-- The next row reads no saved value. -/
theorem following_arrival {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    {ed : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (mem : ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (called : ed.call = some c)
    (noExit : ed.exit = none) (caller : ed.dst.caller = none)
    (away : Formed.prodAt fn.body g.point.pos = some "atomic_stmt" → g.point.phase ≠ 0)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) ed.dst f.act) ed.dst f.act = [])
    (next : FollowsAt ed.dst ctl)
    (take : ed ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn →
      ∀ {domain a args}, ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info
        (walkLeaves ed c.after).2 st domain a args →
      Here R src made earlier s g strand fn s0 st domain →
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] →
      Receives R src m prior s f made earlier g ed c st a args) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have dst := following_point h free so.execution ready arrives row (caller.trans here.caller.symm) next
  refine saving_arrival h covered formed free known parts so reads ready arrives row here mem called noExit caller
    away next ?_
  intro live domain b vs at_ current
  refine take live at_ current ?_
  rw [dst] at caller empty
  have own : f.readAct = f.act := (SourcePt.reading_plain caller).1 _
  rw [own]
  exact empty

theorem following_returns {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (phase : g.point.phase = 0) (plain : s0.stmt.prod ≠ "atomic_stmt")
    {dest : SPos} (notReturn : s0.stmt.prod ≠ "return_stmt")
    (route : propagated? s0.stmt = none ∨ dest = g.point.pos)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    {ed : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (mem : ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (called : ed.call = some c)
    {names : List String} {before : List (Act (R.setting src))} {call : Option (SymCall (R.setting src))}
    (built : ed ∈ mkEdge fn g.point names 0 (followingWith fn.body dest) before call [])
    (next : FollowsAt ed.dst ctl)
    (take : ed ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn →
      ∀ {domain a args}, ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info
        (walkLeaves ed c.after).2 st domain a args →
      Here R src made earlier s g strand fn s0 st domain →
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] →
      Receives R src m prior s f made earlier g ed c st a args) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have noExit : ed.exit = none := by
    cases eq : ed.exit with
    | none => rfl
    | some x => cases continues_mk (allowed := none) ed built x eq
  have landed : Landed fn g.point ed := by
    refine mk_landed ?_ ed built
    intro a eq
    unfold throughCompletion
    split
    · exact .inr ⟨rfl, phase, .inr rfl⟩
    · exact .inl (following_came eq)
  have empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) ed.dst f.act) ed.dst f.act = [] := by
    rcases route with passed | rfl
    · exact plain_slots h.reads here.mem here.fn_ here.stands (fun _ => ⟨notReturn, passed, moved⟩) landed f.act
    · refine came_slots h.reads (d := ed.dst) landed.2.1 (fn := fn) (by rw [landed.1]; exact here.fn_) ?_ f.act
      unfold mkEdge at built
      obtain ⟨target, member, eq⟩ := List.mem_map.mp built
      obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 (Option.mem_toList.1 member))
      rw [Formed.stays here.stands (.inl found)] at eq
      obtain ⟨⟨pos, ph⟩, passed⟩ := q
      rw [← eq]
      cases call <;> exact following_came found
  refine following_arrival h covered formed free known parts so reads ready arrives row here mem called
    noExit landed.2.1 ?_ empty next take
  intro atomic _
  simp only [Formed.prodAt, here.stands, Option.map_some, Option.some.injEq] at atomic
  exact plain atomic

theorem chosen_assignment {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pt : SourcePt} {stmt p e : Tree} {rd : ActReads σ}
    {fuel : Nat} {dc : DeclaredCall σ} (phase : pt.phase = 0) (kind : stmt.prod = "set_stmt")
    (target : stmt.kids.find? (·.prod == "place") = some p)
    (expr : stmt.kids.find? (·.prod == "expr") = some e)
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt stmt rd fuel ≠ []) :
    ∃ ed ∈ stmtEdges prm sp src fn pt stmt rd fuel, ∃ c : SymCall σ, ed.call = some c ∧
      ∃ nm resultName site tag after,
        callInfoOf rd fuel dc nm resultName site = some (ed.acts, c.info) ∧
        targetActs rd fuel tag c.info.result p = some after ∧
        ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) ed.acts
          (some { info := c.info, after, applies := dc.applies }) [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  obtain ⟨before, info, after, built, writes, edges⟩ := assignment_edges kind target expr decl inside nonempty
  obtain ⟨ed, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  refine ⟨ed, mem, ?_⟩
  rw [edges] at mem
  obtain ⟨gone, call, _⟩ := resumed_edge mem
  have acts : ed.acts = before := by
    obtain ⟨⟨⟨q, k⟩, passed⟩, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
  let nm := fun (tag : String) => s!"{pos}.{0} {tag}"
  refine ⟨_, call, nm, s!"{pos}.0 {"result"}", s!"{pos}.0 {"call"}", nm "written", after, ?_, writes, ?_⟩
  · rw [acts]
    exact built
  · rw [acts]
    exact mem

theorem assignment_returns {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {fn : SourceFn} {s0 : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (phase : g.point.phase = 0) (kind : s0.stmt.prod = "set_stmt")
    {p e : Tree} (target : s0.stmt.kids.find? (·.prod == "place") = some p)
    (expr : s0.stmt.kids.find? (·.prod == "expr") = some e)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (kept : OthersKeep R src env made earlier)
    (expressions : ExpressionsTake R src env start made earlier)
    (writes : WritesTake R src env start made earlier) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨⟨_, read⟩, _, shape⟩ := assignment_row here.caller here.fn_ here.stands phase moved kind target expr decl inside g.act
  have edges := read.edges
  rw [(read.whole phase).1] at edges
  have nonempty := (here.listed h.accepts h.reads).1
  rw [edges] at nonempty
  obtain ⟨ed, mem, c, call, nm, resultName, site, tag, after, built, written, madeEdge⟩ :=
    chosen_assignment phase kind target expr decl inside nonempty
  rw [← edges] at mem
  have next : FollowsAt ed.dst ctl := by
    refine own_execRow_finishes strand.reach ?_ row.row
    rw [(here.row row.row ordinary).resolve_right (by simp [phase]), shape]
    exact assignment_finishes here.named phase madeEdge
  have passed : propagated? s0.stmt = none := by
    obtain ⟨ks, eq⟩ := RootTypes.node_of kind (by decide)
    obtain ⟨_, _, _, _, _, kids⟩ := set_kids (grown_at h.reads here.mem here.stands _ _ eq)
    rw [eq, kids]
    rfl
  refine following_returns h covered formed free known parts so reads ready arrives row here phase
    (by simp [kind]) (by simp [kind]) (.inl passed) moved mem call madeEdge next ?_
  intro live domain a args at_ _ empty
  exact receives_assignment h free known so.execution ready arrives row here kept live call at_ kind target expr
    decl phase moved inside expressions writes ordinary built written madeEdge empty

end Kernel.DescribeProof.InPlaceCalls
