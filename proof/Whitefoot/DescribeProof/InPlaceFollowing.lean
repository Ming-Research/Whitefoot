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
    {names : List String} {k : Nat} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} {ed : SymEdge σ} (named : pt.fn = fn.name)
    (phase : pt.phase = 0)
    (mem : ed ∈ mkEdge fn pt names k (followingWith fn.body pt.pos) acts call owns)
    (act : ActId) (rel : List (Place × (Owned → List ObjId))) :
    RowFinishes (FollowsAt ed.dst)
      (edge (fun q _ => q) prm posInfo fn act pt.pos 0 names (followingWith fn.body pt.pos) rel) := by
  unfold mkEdge at mem
  rw [phase] at mem
  unfold edge
  cases h : (followingWith fn.body pt.pos).map (throughCompletion fn.body pt.pos 0) with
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
    {names : List String} {before : List (Act (R.setting src))} {call : Option (SymCall (R.setting src))}
    (built : ed ∈ mkEdge fn g.point names 0 (followingWith fn.body g.point.pos) before call [])
    (next : FollowsAt ed.dst ctl)
    (take : ed ∈ Formed.liveEdges (R.params src) (R.stateParams src) (R.source src) fn →
      ∀ {domain a args}, ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info
        (walkLeaves ed c.after).2 st domain a args →
      hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
        (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [] →
      Receives R src m prior s f made earlier g ed c st a args) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨hf, source, live⟩ := edge_live h.accepts h.reads here.caller here.state here.fn_ mem (continues_mk ed built)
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
  · rcases next with rfl | ⟨_, _, rfl⟩ <;> rfl
  intro state domain a args at_ initial _ given
  obtain rfl := Option.some.inj (here.state.symm.trans at_.state)
  refine operation_goes_on h covered formed free known parts so reads ready arrives row ?_ ?_ ?_
    closed hf live source dst called at_ initial given (take live at_ (by rw [own]; exact empty))
  all_goals rcases next with rfl | ⟨_, _, rfl⟩ <;> intros <;> contradiction

end Kernel.DescribeProof.InPlaceCalls
