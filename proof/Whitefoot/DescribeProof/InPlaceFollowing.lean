import Whitefoot.DescribeProof.InPlaceAssignment

/-!
# Operation results followed by an ordinary edge (#2192)

The concrete row and the symbolic edge apply the same block completion.
This identifies the destination before choosing any valuation of the arguments.
-/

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
    {pt : SourcePt} {act : ActId} {p e : Tree} {fuel : Nat} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {ed : SymEdge σ} (named : pt.fn = fn.name) (phase : pt.phase = 0)
    (mem : ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) acts call []) :
    RowFinishes (FollowsAt ed.dst)
      (withExpr prm src act (scopeAt fn pt.pos) fuel e fun h =>
        withPlace prm src act (scopeAt fn pt.pos) fuel p fun q =>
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
    (others : OthersKeep R src env made earlier)
    (spent : ∀ x (move : PartMove) (name : String × String), xs[i]? = some x →
      partMove? (scopeAt fn g.point.pos) (.node "return_stmt" [x]) = some move →
      name ∈ move.names g.point.pos → Act.leave name.2 ∈ c.after →
      Unselected m.trace (.binding f.readAct name.2)) :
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
  obtain ⟨st, v, stateEq, holds, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src)
    _ _ domain h.laws h.sound h.accepts.headers (formed R src h.accepts h.reads) (traced_run at_.traced)
  have coveredState := Option.some.inj (at_.state.symm.trans stateEq)
  subst st
  have current : Here R src made earlier s g strand fn s0 initial domain :=
    ⟨here.ready, here.at_, here.plain, here.mem, here.fn_, here.named, here.caller, here.own, here.stands,
      at_.state, here.wellFormed, here.formed, ⟨v, holds, covers⟩, at_.traced, follows, slots, at_.started, here.shape⟩
  refine operation_goes_on h covered formed free known parts so reads ready arrives row ?_ ?_ ?_
    closed hf live source dst call at_ follows given
    (operation_list_receives h known free so.execution ready arrives stage row current read item shape sc
      live source edge call original at_ others spent)
  · intro _ _ _ _; nofun
  · intro _ _; nofun
  · intro _ _ _ _ _ _; nofun

/-- The result-taking part can use any argument valuation admitted by
the continuation. Its initial state is fixed by the point of the row. -/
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
    (notReturn : s0.stmt.prod ≠ "return_stmt") (passed : propagated? s0.stmt = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    {ed : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (mem : ed ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point)
    (called : ed.call = some c)
    {dest : SPos} {names : List String} {before : List (Act (R.setting src))} {call : Option (SymCall (R.setting src))}
    (built : ed ∈ mkEdge fn g.point names 0 (followingWith fn.body dest) before call [])
    (next : FollowsAt ed.dst ctl)
    (take : ed ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn →
      ∀ {domain a args}, ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info
        (walkLeaves ed c.after).2 st domain a args →
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] →
      Receives R src m prior s f made earlier g ed c st a args) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have noExit : ed.exit = none := by
    cases eq : ed.exit with
    | none => rfl
    | some x => cases continues_mk (allowed := none) ed built x eq
  obtain ⟨hf, source, live⟩ := edge_live h.accepts h.reads here.caller here.state here.fn_ mem noExit
  have into := (call_route h.accepts h.reads hf live called).1
  rw [source] at into
  have landed : Landed fn g.point ed := by
    refine mk_landed ?_ ed built
    intro a eq
    unfold throughCompletion
    split
    · exact .inr ⟨rfl, phase, .inr rfl⟩
    · exact .inl (following_came eq)
  have dst := following_point h free so.execution ready arrives row (landed.2.1.trans here.caller.symm) next
  have empty := plain_slots h.reads hf here.fn_ here.stands (fun _ => ⟨notReturn, passed, moved⟩) landed f.act
  have caller := landed.2.1
  rw [dst] at caller empty
  have own : f.readAct = f.act := (SourcePt.reading_plain caller).1 _
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    rw [(SourcePt.reading_plain here.caller).2.1]
    apply Opening.opens_away h.reads hf here.named
    intro atomic _
    simp only [Formed.prodAt, here.stands, Option.map_some, Option.some.injEq] at atomic
    exact plain atomic
  refine ⟨?_, _, _, _, _, into, ?_⟩
  · rcases next with rfl | ⟨_, _, rfl⟩
    · simp only [Control.evaluatesArguments, landed.2.1]
    · rfl
  intro state domain a args at_ initial _ given
  obtain rfl := Option.some.inj (here.state.symm.trans at_.state)
  refine operation_goes_on h covered formed free known parts so reads ready arrives row ?_ ?_ ?_
    closed hf live source dst called at_ initial given (take live at_ (by rw [own]; exact empty))
  all_goals rcases next with rfl | ⟨_, _, rfl⟩ <;> intros <;> exact fun eq => by cases eq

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
    (by simp [kind]) (by simp [kind]) passed moved mem call madeEdge next ?_
  intro live domain a args at_ empty
  exact receives_assignment h free known so.execution ready arrives row here kept live call at_ kind target expr
    decl phase moved inside expressions writes ordinary built written madeEdge empty

end Kernel.DescribeProof.InPlaceCalls
