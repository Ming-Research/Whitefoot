module

public import Whitefoot.DescribeProof.InPlaceSuffix

/-!
# Testing an operation after a partial move

The Boolean determines the branch fact even when the two destinations
coincide. The local edge has no cleanup, but the actual edge still has
to remove the held operands.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial : State (R.setting src)} {inputs domain args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {move : PartMove} {ed e : SymEdge (R.setting src)}
  {c actual : SymCall (R.setting src)} {before : List (Act (R.setting src))}

theorem second_test_receives {truth : Bool} {site : String} {k : Nat} {q : Arrival}
    (branch : c.after = [.branch c.info.result truth site])
    (type : c.info.resultTy = (R.setting src).truth)
    (target : testArm fn g.point.pos move.stmt k = some q)
    (control : ctl = .goto { fn := g.point.fn, pos := q.1.1, phase := q.1.2 })
    (quiet : leavingRootsBy posInfo fn g.point.pos 0 g.point.pos (leavePhase k) [] = [])
    (selected : ∀ callee targs u own r, CalledInPlace R src made s g callee targs u own r →
      u = store ∧ own = events ∧ r = Owned.bool truth)
    (spent : SecondSpent made s g move events)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] k (testArm fn g.point.pos move.stmt k) before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    : Receives R src m prior s f made earlier g e actual initial a args := by
  refine second_receives h free known ex ready arrives row here kept writes mem lift live call at_ empty ?_
  intro own value ts operation b S vs origin _ _ _ _
  obtain ⟨saved, records, valueEq⟩ := selected _ _ _ _ _ operation
  subst value
  have within_ : Formed.Within c.after := by rw [branch]; exact Formed.within_one rfl
  obtain ⟨same, _, _⟩ := second_arguments mem lift call at_ within_
  let first : List (Act (R.setting src)) := [.branch actual.info.result truth site]
  have shape : c.after = first := by unfold first; rw [same, branch]
  rw [shape] at within_ ⊢
  refine ⟨?_, first, [], within_, Opening.closed_cons rfl Opening.closed_nil,
    (fun _ no => nomatch no), ?_⟩
  · intro name member
    simpa only [List.append_nil] using spent name member [] (fun _ h => nomatch h)
  obtain ⟨_, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have formed := (call_transfer h.accepts h.reads at_.into at_.state).2.2
  obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf formed
  have typed : S.tyOf (S.canon actual.info.result) = some (R.setting src).truth := by
    unfold S
    rw [canon, ty, same, type]
  have along := branch_along (after_call origin (show b.place = _ from at_.place))
    (taken_branch (st := S) (prior := vs) (a := b) (truth := truth) (site := site) typed (fun _ hv _ => by
      unfold S
      rw [canon]
      exact hv.2.1))
  have valid : ValidAs made s g.readAct own (S.applyAll first) b := by
    apply valid_branch (acts := []) (st0 := S) (v := actual.info.result) (truth := truth) (site := site)
    intro r _
    dsimp only [b]
    rw [afterRow_events]
    exact (h.validity _ _).1
  let es := mkEdge fn (opening g.point) [] k (testArm fn g.point.pos move.stmt k) first none []
  have finish := does_goOn_from (P := opening g.point) (stmt := move.stmt) (i := k) (k := k)
    (a := b) (st0 := S) (taken := []) (established := []) (fn := fn)
    (target := testEdge fn.body g.point.pos move.stmt (followingWith fn.body g.point.pos) k)
    (owns := []) (es := es) (Site := True) (r := strand.reach) (extra := []) (aside := [])
    (Formed.own_stays here.stands _) quiet within_ (congrFun (show b.place = _ from at_.place)) along
    (fun _ h => nomatch h) (fun _ h => nomatch h) (RowLeaves.same valid [])
    (fun d member => by simp only [List.append_nil, List.map_nil] at member; exact member)
  refine finish.1 _ _ _ ?_
  change execRow strand.reach (goOn (opening g.point) (testArm fn g.point.pos move.stmt k))
    a.store own = .ok store events ctl
  rw [target, saved, records, control]
  rfl

/-- Replacing operands keeps the conditional production. In a value
initializer, the test is the same child of the let on both rows. -/
private theorem original_value {x stmt v : Tree} {scope : List (String × String)}
    (root : RootTypes.Root stmt) (moved : partMove? scope stmt = some move)
    (kids : RowKids x stmt) (value : valueForm? move.stmt = some v) :
    ∃ u, valueForm? stmt = some u ∧ u.prod = v.prod ∧ u.kids.find? (·.prod == "expr") = some x := by
  have prod := Formed.partMove_prod moved
  have kind := prod.symm.trans (RootTypes.value_right value).1
  obtain ⟨g, shape, prods, _⟩ := let_moved root moved kind
  rw [shape] at value
  change (stmt.kids.map g).find? (fun k => k.prod == "value_if" || k.prod == "value_match") = some v at value
  rw [List.find?_map] at value
  obtain ⟨u, found, rfl⟩ := Option.map_eq_some_iff.1 value
  have orig : valueForm? stmt = some u := by
    simpa only [valueForm?, kind, BEq.rfl, ↓reduceIte, Function.comp_def, prods] using found
  refine ⟨u, orig, (prods u).symm, ?_⟩
  have is : u.prod ≠ "" := by
    have right := (RootTypes.value_right orig).2.2
    intro empty
    rw [empty] at right
    exact (by decide : "" ∉ letRights) right
  have member := (RootTypes.value_right orig).2.1
  clear root moved prod shape orig found
  cases kids with
  | lets a b c tag cs _ read _ =>
    simp only [Tree.kids, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> first | exact read | exact (is rfl).elim
  | tests tag ks kinds _ =>
    change tag = "let_stmt" at kind
    simp [kind] at kinds
  | _ => simp [Tree.prod] at kind

private theorem original_test {x stmt : Tree} {scope : List (String × String)}
    (root : RootTypes.Root stmt) (moved : partMove? scope stmt = some move)
    (kids : RowKids x stmt)
    (form : (move.stmt.prod = "if_stmt" ∨ move.stmt.prod = "value_if") ∨
      formOf move.stmt = none ∧ ∃ v, valueForm? move.stmt = some v ∧ v.prod = "value_if") :
    ((stmt.prod = "if_stmt" ∨ (valueForm? stmt).isSome = true) ∨ stmt.prod = "value_if") ∧
    testKind? stmt = some "if_stmt" ∧
    ((valueForm? stmt).getD stmt).kids.find? (·.prod == "expr") = some x := by
  have prod := Formed.partMove_prod moved
  rcases form with direct | ⟨_, v, value, is⟩
  · have rows := kids.rows
    rw [prod] at direct
    have found : stmt.kids.find? (·.prod == "expr") = some x := by
      rcases direct with kind | kind <;> simp only [rowExprs, kind] at rows <;>
        cases eq : stmt.kids.find? (·.prod == "expr") <;> simp [eq] at rows <;> simp [rows]
    rcases direct with kind | kind <;> simp [testKind?, valueForm?, kind, found]
  obtain ⟨u, orig, same, found⟩ := original_value root moved kids value
  refine ⟨.inl (.inr (by rw [orig]; rfl)), by simp [testKind?, orig, same, is], ?_⟩
  rw [orig, Option.getD_some]
  exact found

theorem original_declaration {scope : List (String × String)} {stmt x cond : Tree} {dc : DeclaredCall (R.setting src)}
    (root : RootTypes.Root stmt) (moved : partMove? scope stmt = some move)
    (kids : RowKids x stmt) (item : (rowExprs move.stmt).head? = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc) :
    ∃ d, declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name x = some d ∧ d.decl = dc.decl := by
  have written := RootTypes.row_written root (e := x) (by rw [kids.rows]; exact List.mem_cons_self)
  have head : (rowExprs move.stmt).headD x = cond := by
    cases eq : rowExprs move.stmt <;> simp [eq] at item
    exact item
  exact ListCalls.moved_declaration (prm := R.params src) (sp := R.stateParams src)
    (src := R.source src) (caller := fn.name) (dc := dc) moved kids written (by rw [head]; exact decl)

/-- The rewritten scrutinee uses the original declaration and arm table.
The held names change the operands, leaving arm indices and patterns intact. -/
theorem second_match_table {x cond : Tree} {dc : DeclaredCall (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (kids : RowKids x s0.stmt) (item : (rowExprs move.stmt).head? = some cond)
    (is : Matches move.stmt cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc) :
    Matches s0.stmt x ∧ armsOf move.stmt = armsOf s0.stmt ∧
    ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf move.stmt) dc.decl.resultTy ∧
    ∀ v, (R.setting src).typed v dc.decl.resultTy = true →
      SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf move.stmt) dc.decl.resultTy v := by
  have root := RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)
  have original : Matches s0.stmt x := by
    have prod := Formed.partMove_prod moved
    rcases is with ⟨kind, _⟩ | ⟨kind, _, v, value, test, _⟩
    · have name := prod.symm.trans kind
      refine .inl ⟨name, ?_⟩
      have rows := kids.rows
      simp only [rowExprs, name] at rows
      cases eq : s0.stmt.kids.find? (·.prod == "expr") <;> simp [eq] at rows <;> simp [rows]
    · obtain ⟨u, orig, same, found⟩ := original_value root moved kids value
      have name := prod.symm.trans kind
      exact .inr ⟨name, kids.form name, u, orig, same.trans test, found⟩
  obtain ⟨d, old, same⟩ := original_declaration root moved kids item decl
  have arms := row_arms h.reads here.mem here.stands (by rw [RootTypes.rowStmt_some moved]; exact is.testKind)
  rw [RootTypes.rowStmt_some moved] at arms
  refine ⟨original, arms, ?_⟩
  rw [arms, ← same]
  exact (operation_arm_table h.reads h.laws here.mem (here.listed h.accepts h.reads).2.2 here.stands original old).2

/-- A conditional and a match use the same target rule. The local
phase determines any intervening leave point, even on a lifted edge. -/
private theorem second_target_slots {k : Nat} {q : Arrival} {names : List String}
    (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (ret : s0.stmt.prod ≠ "return_stmt") (passed : propagated? move.stmt = none)
    (chosen : testTarget posInfo fn g.point.pos 0 names move.stmt k
      (testEdge fn.body g.point.pos move.stmt (followingWith fn.body g.point.pos) k) = some q)
    (edge : SymEdge (R.setting src))
    (dst : edge.dst = { fn := g.point.fn, pos := q.1.1, phase := q.1.2 }) (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) edge.dst act) edge.dst act = [] := by
  refine taking_slots h.contexts.names.source h.reads here.mem here.fn_ here.stands ret
    (by rw [RootTypes.rowStmt_some moved]; exact passed) (e := edge) ?_ act
  rw [TakeLanded, dst]
  refine ⟨rfl, rfl, ?_⟩
  rcases target_lands (pt := opening g.point) here.stands rfl (established := names) (s := move.stmt)
    (k := k) (a := q) chosen with came | ⟨pos, _, ph⟩
  · exact .inl came
  · exact .inr (.inl ⟨pos, ph⟩)

/-- Select the local edge by the condition, then use its lifted call
and the original machine jump to follow the rest of the execution. -/
theorem second_test_returns {x cond : Tree} {dc : DeclaredCall (R.setting src)}
    {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (form : (move.stmt.prod = "if_stmt" ∨ move.stmt.prod = "value_if") ∨
      formOf move.stmt = none ∧ ∃ v, valueForm? move.stmt = some v ∧ v.prod = "value_if")
    (passed : propagated? move.stmt = none) (item : (rowExprs move.stmt).head? = some cond)
    (expr : ((valueForm? move.stmt).getD move.stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc)
    (inside : dc.endsRow = false)
    (kids : RowKids x s0.stmt)
    (op : CalledInPlace R src made s g dc.callee targs u own r)
    (spent : SecondSpent made s g move own) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨pi, rd, fuel, opened, statement, scope, read⟩ :=
    open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have root := RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)
  obtain ⟨original, kind, first⟩ := original_test root moved kids form
  obtain ⟨d, old, same⟩ := original_declaration root moved kids item decl
  have type : dc.decl.resultTy = (R.setting src).truth := by
    rw [← same]
    exact test_type h.reads here.mem (here.listed h.accepts h.reads).2.2 here.stands original kind first old
  have quiet : ∀ k, leavingRootsBy posInfo fn g.point.pos 0 g.point.pos (leavePhase k) [] = [] := by
    rcases original with usual | chained
    · exact test_quiet here.stands usual
    · exact choice_quiet here.stands (by simp [chained]) (by simp [chained])
  have facts : move.stmt.prod ≠ "return_stmt" ∧ testKind? move.stmt = some "if_stmt" := by
    rcases form with (is | is) | ⟨_, v, value, is⟩
    · simp [testKind?, valueForm?, is]
    · simp [testKind?, valueForm?, is]
    · exact ⟨by simp [(RootTypes.value_right value).1], by simp [testKind?, value, is]⟩
  have shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct (move.names g.point.pos ++ scopeAt fn g.point.pos)
        fuel cond (branchRow g.point (testArm fn g.point.pos move.stmt 0) (testArm fn g.point.pos move.stmt 1)) := by
    have sourceRow := (here.row row.row ordinary).resolve_right (by simp [phase, afterPartMove])
    have path := decl
    rw [← here.named] at path
    obtain ⟨call, object, library⟩ := operation_path path inside
    rw [sourceRow, opened.row, here.own]
    rcases form with direct | ⟨bound, v, value, test⟩
    · have none_ : valueForm? move.stmt = none := by rcases direct with is | is <;> simp [valueForm?, is]
      simp only [none_, Option.getD_none] at expr
      rcases direct with is | is <;>
        simp only [stmtRow, opening, Formed.early0, statement, is, expr, call, object, library, opened.next, scope,
          opened.fuels, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl
    · have is := (RootTypes.value_right value).1
      simp only [value, Option.getD_some] at expr
      simp only [stmtRow, opening, Formed.early0, statement, is, bound, value, test, expr, call, object, library,
        opened.next, scope, opened.fuels, BEq.rfl, Nat.reduceBEq, Bool.false_eq_true, List.append_nil, ↓reduceIte] <;> rfl
  obtain ⟨truth, q, target, control, selected⟩ := test_walk row here.fn_ read item shape
  have recorded := (selected _ _ _ _ _ op).2.1
  rw [recorded] at spent
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [statement] at nonempty
  obtain ⟨acts, info, ty, edges⟩ := test_edges (name := g.point.fn) (pos := g.point.pos)
    (caller := g.point.caller) facts.2 expr decl inside nonempty
  conv at edges => lhs; rw [← statement]
  have lifted := opened.edges _ edges (by
    intro d member
    rcases List.mem_append.1 member with mem | mem <;>
      obtain ⟨⟨⟨pos, ph⟩, pass⟩, _, eq⟩ := List.mem_map.mp mem <;> rw [← eq] <;>
        exact ⟨rfl, fun none_ => absurd none_ (Option.some_ne_none _)⟩)
  suffices take : ∀ (k : Nat) (site : String), testArm fn g.point.pos move.stmt k = some q →
      let c : SymCall (R.setting src) := { info, after := [.branch info.result truth site], applies := dc.applies }
      (∀ d ∈ mkEdge fn (opening g.point) [] k (testArm fn g.point.pos move.stmt k) acts (some c) [],
        leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) d ∈
          symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point) →
      OperationReturns R src m prior s f made earlier g store events ctl by
    cases truth
    · refine take 1 s!"{g.point.pos}.{0} {"false"}" target ?_
      intro d mem
      rw [lifted]
      exact List.mem_map.2 ⟨d, List.mem_append_right _ mem, rfl⟩
    · refine take 0 s!"{g.point.pos}.{0} {"true"}" target ?_
      intro d mem
      rw [lifted]
      exact List.mem_map.2 ⟨d, List.mem_append_left _ mem, rfl⟩
  intro k site chosen c member
  obtain ⟨d, mem, dst, call, exit⟩ := test_edge (fn := fn) (pt := opening g.point) (k := k)
    (stmt := move.stmt) (target := testEdge fn.body g.point.pos move.stmt (followingWith fn.body g.point.pos) k)
    (acts := acts) (c := c) (Formed.own_stays here.stands _) (quiet k) chosen
  let edge := leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) d
  have dest : edge.dst = d.dst := by simp only [edge, leaving, call]
  have empty := second_target_slots h here moved (by rw [← Formed.partMove_prod moved]; exact facts.1)
    passed (names := []) (k := k) chosen edge (dest.trans dst) f.act
  obtain ⟨actual, called⟩ : ∃ actual, edge.call = some actual := by simp [edge, leaving, call]
  have noExit : edge.exit = none := by simp only [edge, leaving, call, exit]
  have next : FollowsAt edge.dst ctl := .inl (by rw [dest, dst]; exact control)
  refine following_arrival h covered formed free known parts so reads ready arrives row here (member d mem)
    called noExit (congrArg SourcePt.caller (dest.trans dst)) (by simp [phase, afterPartMove]) empty next ?_
  intro live domain a args at_ current slots
  exact second_test_receives (c := c) (site := site) (truth := truth) rfl (ty.trans type) chosen control
    (quiet k) selected spent h free known so.execution ready arrives row current kept writes mem rfl live called at_ slots

/-- Dispatch on the operation selected after a partial move. The
source arm supplies the binding names. Only the lifted call includes
the final leaves of the held operands. -/
theorem second_match_returns {x cond : Tree} {dc : DeclaredCall (R.setting src)}
    {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (plain : made.Plain)
    (is : Matches move.stmt cond) (kids : RowKids x s0.stmt)
    (passed : propagated? move.stmt = none) (item : (rowExprs move.stmt).head? = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc)
    (inside : dc.endsRow = false) (op : CalledInPlace R src made s g dc.callee targs u own r)
    (typed : (R.setting src).typed r dc.decl.resultTy = true) (spent : SecondSpent made s g move own) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨depth, statement, shape, k, q, sel, target, control, off⟩ :=
    second_match_target here phase moved is item decl inside op spent ordinary row.row
  obtain ⟨original, sameArms, arms, fits⟩ := second_match_table h here moved kids item is decl
  obtain ⟨pi, rd, fuel, opened, stmt, _, _⟩ :=
    open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [stmt] at nonempty
  have ordinaryKind : s0.stmt.prod ≠ "give_stmt" ∧ s0.stmt.prod ≠ "return_stmt" := by
    rcases original with ⟨kind, _⟩ | ⟨kind, _⟩ <;> simp [kind]
  have binds : bindsIn move.stmt k = bindsIn s0.stmt k := by
    rw [arm_binds is.self is.kind.1 is.kind.2, arm_binds original.self original.kind.1 original.kind.2, sameArms]
  have stays := Formed.own_stays here.stands (leavePhase k)
  have quiet : leavingRootsBy posInfo fn g.point.pos 0 g.point.pos (leavePhase k)
      ((boundIn move.stmt k (g.point.pos ++ [k])).map (·.2)) = [] := by
    rw [boundIn, binds]
    exact arm_quiet here.stands original.kind.1 (choice_quiet here.stands original.kind.1 ordinaryKind.1 k)
  obtain ⟨info, pats, arm, steps, hold, drop, zs, ty, patterns, atArm, add,
    d, mem, dst, call, exit, before, built⟩ := selected_call_arm (pt := opening g.point) rfl is.testKind
      is.expr decl inside is.self is.kind.1 is.kind.2 nonempty (fits r typed) sel stays quiet target
  let saved := move.held.map fun z => binderName z.1 g.point.pos
  let edge := leaving g.point saved d
  have member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point := by
    obtain ⟨_, _, _, table⟩ := match_call_edges (name := g.point.fn) (pos := g.point.pos)
      (caller := g.point.caller) is.testKind is.expr decl inside nonempty
    rw [← stmt] at mem
    rw [opened.edges _ rfl ?_]
    · exact List.mem_map.2 ⟨d, mem, rfl⟩
    intro other found
    rw [stmt, opening, table] at found
    obtain ⟨⟨⟨_, _⟩, _⟩, _, inEdge⟩ := List.mem_flatMap.1 found
    obtain ⟨⟨⟨pos, ph⟩, pass⟩, _, eq⟩ := List.mem_map.mp inEdge
    rw [← eq]
    exact ⟨rfl, fun none_ => absurd none_ (Option.some_ne_none _)⟩
  let actual : SymCall (R.setting src) := { info, after := steps ++ saved.map Act.leave, applies := dc.applies }
  have called : edge.call = some actual := by simp only [edge, leaving, call, actual]
  have dest : edge.dst = d.dst := by simp only [edge, leaving, call]
  have from_ : edge.src = g.point := by simp only [edge, leaving, call]
  have noExit : edge.exit = none := by simp only [edge, leaving, call, exit]
  have empty := second_target_slots h here moved ordinaryKind.2 passed target edge (dest.trans dst) f.act
  have next : FollowsAt edge.dst ctl := .inl (by rw [dest, dst]; exact control)
  have fresh := operation_arm_fresh h.reads here.mem here.stands original (arm := arm) (k := k)
    (by rw [← sameArms]; exact atArm)
  refine following_arrival h covered formed free known parts so reads ready arrives row here member
    called noExit (congrArg SourcePt.caller (dest.trans dst)) (by simp [phase, afterPartMove]) empty next ?_
  intro live domain a args at_ current slots
  refine arm_receives (ph := 0) (tree := move.stmt) (c := actual)
    (localCall := { info, after := steps, applies := dc.applies }) h known plain free so.execution ready arrives
    row current kept writes statement item shape op ?_ patterns ?_ sel atArm add fresh stays quiet live built
    call from_ dest saved (second_spent_names (move := move) (f := g) off) rfl called at_ slots
  · change ArmsRead _ _ _ _ info.resultTy
    rw [ty]
    exact arms
  · change SelectsArm _ _ _ _ info.resultTy r
    rw [ty]
    exact fits r typed

/-- The rewritten ordinary let has the same binder position. -/
private theorem held_let {stmt cond rhs : Tree} (kids : RowKids cond stmt)
    (kind : stmt.prod = "let_stmt") (direct : valueForm? stmt = none)
    (right : stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some cond) (fn : SourceFn) (pos : SPos) :
    ∃ x, BindsResult fn pos stmt cond x pos := by
  cases kids with
  | lets a b c tag cs _ _ form =>
    exact ⟨b.text, .ordinary (.leaf a) rhs b [.leaf c, .node tag cs] kind form direct rfl right expr⟩
  | tests tag ks kinds _ =>
    change tag = "let_stmt" at kind
    simp [kind] at kinds
  | _ => simp [Tree.prod] at kind

/-- Dispatch the ordinary second row. The assignment case exposes the
unchanged target and rewritten expression for the target walk. -/
theorem second_ordinary {x cond : Tree} {dc : DeclaredCall (R.setting src)}
    {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (phase : g.point.phase = afterPartMove)
    (listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = some move)
    (plain : made.Plain)
    (called : RowCall move.stmt cond) (kids : RowKids x s0.stmt)
    (ret : move.stmt.prod ≠ "return_stmt")
    (passed : propagated? move.stmt = none) (item : (rowExprs move.stmt).head? = some cond)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name cond = some dc)
    (inside : dc.endsRow = false) (op : CalledInPlace R src made s g dc.callee targs u own r)
    (typed : (R.setting src).typed r dc.decl.resultTy = true) (spent : SecondSpent made s g move own) :
    OperationReturns R src m prior s f made earlier g store events ctl ∨
      (move.stmt.prod = "set_stmt" ∧ (∃ p, move.stmt.kids.find? (·.prod == "place") = some p) ∧
        move.stmt.kids.find? (·.prod == "expr") = some cond) := by
  have root := RootTypes.root_of (RootTypes.stmt_derived h.reads here.mem here.stands)
  have written := RootTypes.row_written root (e := x) (by rw [kids.rows]; exact List.mem_cons_self)
  obtain ⟨ck, call, _⟩ := RootTypes.declared_decl decl
  obtain ⟨_, restated, _⟩ := restated_moved (R.params src) (R.source src) moved kids written
    (List.mem_of_head? item) call
  have shaped := restated.kids
  cases called with
  | tuple kind tuple _ =>
    rw [shaped.form kind] at tuple
    cases tuple
  | @value v _ kind value expr =>
    have tag := value
    unfold valueForm? at tag
    rw [ite_eq_left (by rw [kind]; rfl)] at tag
    have kinds := List.find?_some tag
    rcases Bool.or_eq_true_iff.1 kinds with test | matched
    · refine .inl (second_test_returns h covered formed free known parts so reads ready arrives row here kept
        writes ordinary phase listed moved (.inr ⟨shaped.form kind, v, value, eq_of_beq test⟩)
        passed item ?_ decl inside kids op spent)
      rw [value]
      exact expr
    · exact .inl (second_match_returns h covered formed free known parts so reads ready arrives row here kept
        writes ordinary phase listed moved plain (.inr ⟨kind, shaped.form kind, v, value, eq_of_beq matched, expr⟩)
        kids passed item decl inside op typed spent)
  | bound kind direct right expr =>
    obtain ⟨_, binds⟩ := held_let shaped kind direct right expr fn g.point.pos
    exact .inl (second_binding_returns h covered formed free known parts so reads ready arrives row here kept
      writes ordinary phase listed moved binds passed item decl inside op spent)
  | passed _ _ right expr =>
    unfold propagated? at passed
    rw [right, Option.bind_some, expr] at passed
    cases passed
  | tested kind expr =>
    rcases kind with test | matched | chained | invalid
    · exact .inl (second_test_returns h covered formed free known parts so reads ready arrives row here kept
        writes ordinary phase listed moved (.inl (.inl test)) passed item
        (by simpa [valueForm?, test] using expr) decl inside kids op spent)
    · exact .inl (second_match_returns h covered formed free known parts so reads ready arrives row here kept
        writes ordinary phase listed moved plain (.inl ⟨matched, expr⟩) kids passed item decl inside op typed spent)
    · exact .inl (second_test_returns h covered formed free known parts so reads ready arrives row here kept
        writes ordinary phase listed moved (.inl (.inr chained)) passed item
        (by simpa [valueForm?, chained] using expr) decl inside kids op spent)
    · simp [rowExprs, invalid] at item
  | assigned kind expr =>
    obtain ⟨p, _, read⟩ := set_second h.reads here.mem here.stands ((Formed.partMove_prod moved).symm.trans kind) moved
    exact .inr ⟨kind, ⟨p, read.target⟩, expr⟩
  | given kind expr =>
    cases init : enclosingInit fn.body g.point.pos with
    | some pair =>
      exact .inl (second_binding_returns h covered formed free known parts so reads ready arrives row here kept
        writes ordinary phase listed moved (.give pair.1 pair.2 kind init expr) passed item decl inside op spent)
    | none =>
      obtain ⟨_, _, _, opened, statement, _⟩ :=
        open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
          (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
      have test : testKind? move.stmt = none := by simp [testKind?, valueForm?, kind]
      apply False.elim
      apply opened.some_ (here.listed h.accepts h.reads).1
      rw [statement]
      simp only [stmtEdges, opening, Formed.early0, test, kind, init, Option.getD_none, ↓reduceIte]
  | alone kind shape =>
    exact .inl (second_discard_returns h covered formed free known parts so reads ready arrives row here kept
      writes ordinary phase listed moved kind shape decl inside op spent)
  | returned kind _ => exact (ret kind).elim

end Kernel.DescribeProof.InPlaceCalls
