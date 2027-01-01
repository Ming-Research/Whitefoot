module

public import Whitefoot.DescribeProof.InPlaceWay
public import Whitefoot.DescribeProof.Forms.PlainTrees
public import Whitefoot.DescribeProof.Forms.Start

/-!
# Branching on an operation result (#2192)

Choose the edge from the walk's value before choosing any valuation.
Two branches can have the same destination, so the destination alone
does not identify the fact to add.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

/-- A successful test has no store changes or events after its condition.
All witnesses of the operation therefore give this same Boolean. -/
theorem test_walk {act : ActId} (row : CallRow R src prior s act made earlier g strand store events ctl)
    {fn : SourceFn} {stmt e : Tree} {scope : List (String × String)} {fuel : Nat}
    (named : (R.source src).fn? g.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e) {first other : Option Arrival}
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel e (branchRow g.point first other)) :
    ∃ (truth : Bool) (q : Arrival), (if truth then first else other) = some q ∧
      ctl = .goto { fn := g.point.fn, pos := q.1.1, phase := q.1.2 } ∧
      ∀ callee targs u own r, CalledInPlace R src made s g callee targs u own r →
        u = store ∧ own = events ∧ r = Owned.bool truth := by
  obtain ⟨fin, walk, _⟩ := ends_expr (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    g.readAct scope fuel e made.store
  have ran := row.row
  rw [shape] at ran
  cases fin with
  | stops why =>
    rw [walk (branchRow g.point first other) []] at ran
    cases ran
  | gives t es value =>
    have selected : ∃ (truth : Bool) (q : Arrival), value = Held.owned (Owned.bool truth) ∧
        (if truth then first else other) = some q ∧
        ctl = .goto { fn := g.point.fn, pos := q.1.1, phase := q.1.2 } ∧ t = store ∧ es = events := by
      rw [walk (branchRow g.point first other) [], List.nil_append] at ran
      unfold branchRow at ran
      split at ran
      · cases h : first with
        | none => rw [h, goOn, execRow] at ran; cases ran
        | some q =>
          rw [h, goOn, execRow] at ran
          cases ran
          exact ⟨true, q, rfl, rfl, rfl, rfl, rfl⟩
      · cases h : other with
        | none => rw [h, goOn, execRow] at ran; cases ran
        | some q =>
          rw [h, goOn, execRow] at ran
          cases ran
          exact ⟨false, q, rfl, rfl, rfl, rfl, rfl⟩
      · rw [execRow] at ran
        cases ran
    obtain ⟨truth, q, valueEq, target, goes, rfl, rfl⟩ := selected
    refine ⟨truth, q, target, goes, ?_⟩
    rintro callee targs u own r ⟨_, _, _, _, _, _, _, found, named', read', item', _, _, actual⟩
    cases row.running.symm.trans found
    cases named.symm.trans named'
    cases read.symm.trans read'
    cases item.symm.trans item'
    obtain ⟨saved, records, same⟩ := Walks.gives_same heldMark_names actual walk
    exact ⟨saved, records, Held.owned.inj (same.trans valueEq)⟩

/-- The selected branch adds its fact and keeps the operation's store,
including the versions of any reference parameters. -/
theorem test_result {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {next : SourcePt} (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (caller : next.caller = g.point.caller)
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a : ArrivalAt (R.setting src)}
    {args : SValuation → Prop} {truth : Bool} {site : String}
    (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (type : info.resultTy = (R.setting src).truth) (saved : store = a.store)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    let S := callContinuation (R.setting src) st info
    let b := { a with history := R.history src (made.afterRow s a.store events).trace }
    let vs := FromCall st info a b (.owned (Owned.bool truth)) args
    let d : Act (R.setting src) := .branch info.result truth site
    d.formedIn S = true →
    (∀ v, vs v → CoversUnder (R.setting src) S b v → versionsFollow (R.setting src) S v b = true) →
    ActsTaken (R.setting src) S [d] b b vs (FromAct S d b b vs) ∧
      R.Moment src m prior s f m.view [] ∧
      TakenResult R src m prior s f (S.applyAll [d]).readMeasures [] b (FromAct S d b b vs) := by
  intro S b vs d ok follow
  obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf formed
  have well := (StateProof.Extend.callContinuation_wf h.laws (StateProof.Extend.wellFormed_iff.1 wf) formed).2.wellFormed
  have all : S.actsFormed [d] = true := by simp only [State.actsFormed, ok, Bool.and_true]
  refine ⟨taken_branch (by unfold S; rw [canon, ty, type]) (fun _ hv _ => by unfold S; rw [canon]; exact hv.2.1),
    direct_result h free ex ready arrives row caller (acts_wellFormed h.laws well all) saved ?_
      (act_follows h.laws well ok rfl rfl follow) empty⟩
  apply valid_branch (acts := []) (st0 := S)
  intro r _
  dsimp only [b]
  rw [afterRow_events]
  exact (h.validity _ _).1

open _root_.Kernel.DescribeProof.Formed (walkLeaves early0)

/-- The test's continuation consists of just the branch. The test target
defers any scope cleanup to its own row. -/
theorem receives_test {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {next : SourcePt} (row : CallRow R src prior s f.readAct made earlier g strand store events (.goto next))
    (caller : next.caller = g.point.caller)
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)} {st : State (R.setting src)}
    {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts c.info (walkLeaves e c.after).2 st inputs a args)
    {truth : Bool} {site : String} (branch : c.after = [.branch c.info.result truth site])
    (type : c.info.resultTy = (R.setting src).truth)
    (selected : ∀ callee targs u own r, CalledInPlace R src made s g callee targs u own r →
      u = store ∧ own = events ∧ r = Owned.bool truth)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = []) :
    Receives R src m prior s f made earlier g e c st a args := by
  have split : walkLeaves e c.after = ([], [.branch c.info.result truth site]) := by rw [branch]; rfl
  obtain ⟨_, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have formed := (call_transfer h.accepts h.reads at_.into at_.state).2.2
  have all := transfers_formed R src h.accepts h.reads _ _ _ (after_listed at_)
  rw [split] at all
  unfold Receives
  rw [split]
  intro own r targs here
  obtain ⟨saved, rfl, rfl⟩ := selected _ _ _ _ _ here
  dsimp only
  intro _ _ _ _ _ follow
  obtain ⟨taken, moment, landed⟩ :=
    test_result h free ex ready arrives row caller (args := args) (site := site) (truth := truth)
      wf formed type saved.symm empty (by simpa only [State.actsFormed, Bool.and_true] using all) follow
  exact ⟨_, _, m.view, [], taken, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, moment, landed,
    fun _ _ _ _ ended => absurd ended List.not_mem_nil⟩

/-- The target chosen by the test already accounts for completion of a
block. Any roots to leave belong to a later row, even for an empty arm. -/
theorem test_edge {σ : StateSetting} {fn : SourceFn} {pt : SourcePt} {stmt : Tree}
    {established : List String} {k : Nat} {target : Option Arrival} {q : Arrival} {acts : List (Act σ)} {c : SymCall σ}
    (stays : leavesAtomic fn.body pt.pos pt.pos (leavePhase k) = false)
    (quiet : leavingRootsBy posInfo fn pt.pos pt.phase pt.pos (leavePhase k) established = [])
    (chosen : testTarget posInfo fn pt.pos pt.phase established stmt k target = some q) :
    ∃ e ∈ mkEdge fn pt established k (testTarget posInfo fn pt.pos pt.phase established stmt k target) acts (some c) [],
      e.dst = { fn := pt.fn, pos := q.1.1, phase := q.1.2 } ∧ e.call = some c ∧ e.exit = none := by
  have fixed := target_through stays chosen
  have empty := target_quiet quiet chosen
  obtain ⟨⟨pos, phase⟩, passed⟩ := q
  unfold mkEdge
  rw [chosen, Option.map_some, fixed]
  dsimp only at empty
  simp only [Option.toList_some, List.map_cons, List.map_nil, empty, List.append_nil, List.mem_singleton]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Ordinary and value conditionals use the same two lists of call edges.
A nonempty list supplies the argument acts, even when the other arm has
no normal successor. -/
theorem test_edges {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {name : String} {pos : SPos} {caller : Option SiteCaller}
    {stmt cond : Tree} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}
    (kind : testKind? stmt = some "if_stmt")
    (expr : ((valueForm? stmt).getD stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp src fn.name cond = some dc) (here : dc.endsRow = false)
    (existsEdge : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel ≠ []) :
    let pt : SourcePt := ⟨name, pos, 0, caller⟩
    let target := fun i => testTarget posInfo fn pos 0 [] stmt i
      (testEdge fn.body pos stmt (followingWith fn.body pos) i)
    ∃ (acts : List (Act σ)) (info : CallInfo σ), info.resultTy = dc.decl.resultTy ∧
      stmtEdges prm sp src fn pt stmt rd fuel =
        mkEdge fn pt [] 0 (target 0) acts
          (some { info, after := [.branch info.result true s!"{pos}.{0} {"true"}"], applies := dc.applies }) [] ++
        mkEdge fn pt [] 1 (target 1) acts
          (some { info, after := [.branch info.result false s!"{pos}.{0} {"false"}"], applies := dc.applies }) [] := by
  intro pt target
  cases found : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    apply False.elim
    apply existsEdge
    simp only [stmtEdges, early0, kind, Option.getD_some, expr, decl, here, Bool.false_eq_true, ↓reduceIte, found,
      List.append_nil]
  | some pair =>
    obtain ⟨acts, info⟩ := pair
    have names : info.result = s!"{pos}.0 {"result"}" ∧ info.resultTy = dc.decl.resultTy := by
      unfold callInfoOf callInfoBy at found
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 found
      cases eq
      exact ⟨rfl, rfl⟩
    refine ⟨acts, info, names.2, ?_⟩
    simp only [pt, target, stmtEdges, early0, kind, Option.getD_some, expr, decl, here, Bool.false_eq_true,
      ↓reduceIte, found, Nat.reduceBEq, List.append_nil, names.1]

def testArm (fn : SourceFn) (pos : SPos) (stmt : Tree) (i : Nat) : Option Arrival :=
  testTarget posInfo fn pos 0 [] stmt i (testEdge fn.body pos stmt (followingWith fn.body pos) i)

/-- Select by the Boolean, even when both arms go to the same point. -/
theorem chosen_test {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pt : SourcePt} {s0 cond : Tree}
    {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {truth : Bool} {q : Arrival}
    (phase : pt.phase = 0) (stands : stmtAt fn.body pt.pos = some s0)
    (form : (s0.stmt.prod = "if_stmt" ∨ (valueForm? s0.stmt).isSome = true) ∨ s0.stmt.prod = "value_if")
    (kind : testKind? s0.stmt = some "if_stmt")
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp src fn.name cond = some dc) (inside : dc.endsRow = false)
    (some_ : stmtEdges prm sp src fn pt s0.stmt rd fuel ≠ [])
    (target : (if truth then testArm fn pt.pos s0.stmt 0 else testArm fn pt.pos s0.stmt 1) = some q) :
    ∃ e ∈ stmtEdges prm sp src fn pt s0.stmt rd fuel,
      e.dst = { fn := pt.fn, pos := q.1.1, phase := q.1.2 } ∧ e.exit = none ∧
      ∃ c, e.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧
        ∃ site, c.after = [.branch c.info.result truth site] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  obtain ⟨acts, info, ty, edges⟩ := test_edges kind expr decl inside some_
  have quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k) [] = [] := by
    rcases form with usual | chained
    · exact test_quiet stands usual
    · exact choice_quiet stands (by simp [chained]) (by simp [chained])
  rw [edges]
  cases truth with
  | false =>
    let c : SymCall σ := { info, after := [.branch info.result false s!"{pos}.{0} {"false"}"], applies := dc.applies }
    obtain ⟨e, mem, dst, call, exit⟩ := test_edge (fn := fn) (pt := ⟨name, pos, 0, caller⟩) (k := 1)
      (stmt := s0.stmt) (target := testEdge fn.body pos s0.stmt (followingWith fn.body pos) 1)
      (acts := acts) (c := c) (Formed.own_stays stands _) (quiet 1) target
    exact ⟨e, List.mem_append.2 (.inr mem), dst, exit, c, call, ty, _, rfl⟩
  | true =>
    let c : SymCall σ := { info, after := [.branch info.result true s!"{pos}.{0} {"true"}"], applies := dc.applies }
    obtain ⟨e, mem, dst, call, exit⟩ := test_edge (fn := fn) (pt := ⟨name, pos, 0, caller⟩) (k := 0)
      (stmt := s0.stmt) (target := testEdge fn.body pos s0.stmt (followingWith fn.body pos) 0)
      (acts := acts) (c := c) (Formed.own_stays stands _) (quiet 0) target
    exact ⟨e, List.mem_append.2 (.inl mem), dst, exit, c, call, ty, _, rfl⟩

open _root_.Kernel.DescribeProof.Formed (liveEdges edge_live call_route)

/-- The actual jump determines a live continuation, with its branch
fact fixed before the arguments are interpreted. -/
theorem live_test (accepts : R.Accepts src) (reads : R.Reads src)
    {fn : SourceFn} {s0 cond : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
    {dc : DeclaredCall (R.setting src)} {truth : Bool} {q : Arrival}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (phase : g.point.phase = 0)
    (edges : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point =
      stmtEdges (R.params src) (R.stateParams src) (R.source src) fn g.point s0.stmt rd fuel)
    (form : (s0.stmt.prod = "if_stmt" ∨ (valueForm? s0.stmt).isSome = true) ∨ s0.stmt.prod = "value_if")
    (kind : testKind? s0.stmt = some "if_stmt")
    (expr : ((valueForm? s0.stmt).getD s0.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc)
    (inside : dc.endsRow = false)
    (target : (if truth then testArm fn g.point.pos s0.stmt 0 else testArm fn g.point.pos s0.stmt 1) = some q) :
    ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn,
      e.src = g.point ∧ e.dst = { fn := g.point.fn, pos := q.1.1, phase := q.1.2 } ∧
      ∃ c, e.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧
        (∃ site, c.after = [.branch c.info.result truth site]) ∧
        SymCode.into (R.symbolic src) e.callPoint =
          .continuation (SPt.of g.point) e.acts c.info (walkLeaves e c.after).2 := by
  have some_ := (here.listed accepts reads).1
  rw [edges] at some_
  obtain ⟨e, mem, dst, exit, c, call, ty, branch⟩ :=
    chosen_test phase here.stands form kind expr decl inside some_ target
  rw [← edges] at mem
  obtain ⟨hf, source, live⟩ := edge_live accepts reads here.caller here.state here.fn_ mem exit
  have into := (call_route accepts reads hf live call).1
  rw [source] at into
  exact ⟨e, live, source, dst, c, call, ty, branch, into⟩

end Kernel.DescribeProof.InPlaceCalls
