module

public import Whitefoot.DescribeProof.HeldReferences.InPlaceTakes
public import Whitefoot.DescribeProof.Expressions.CallPoints
public import Whitefoot.DescribeProof.InPlaceDiscard

/-!
# Binding an operation result (#2192)

The declaration uses the result node of the call. It is the first act
of the continuation, before any scopes left by the ordinary edge.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (early0)

open RootTypes in
/-- A successful operation in a local opening cannot be a tuple call
or a destructuring of a place. This also applies to a rewritten row:
the phase here belongs to stmtRow, not to the arriving frame. -/
theorem operation_let_form {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pi : PosInfo} {pos : SPos} {caller : Option SiteCaller}
    {act : ActId} {e : Tree} {dc : DeclaredCall σ}
    (kind : pi.stmt.prod = "let_stmt") (one : (among letParts pi.stmt.kids).length ≤ 1)
    (called : RowCall pi.stmt e)
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (runs : ∀ why, stmtRow (fun q _ => q) prm src posInfo ⟨fn.name, pos, 0, caller⟩ act fn pi ≠ .outside why) :
    formOf pi.stmt = none := by
  cases form : formOf pi.stmt with
  | none => rfl
  | some pair =>
    obtain ⟨k, shape⟩ := pair
    exfalso
    rcases CallShape.let_form kind form with rfl | rfl
    · cases found : pi.stmt.kids.find? (·.prod == "call") with
      | none =>
        apply runs "a result list bound from no call"
        simp only [stmtRow, early0, kind, form, BEq.rfl, ↓reduceIte, found]
      | some c =>
        have expr := EntryCalls.rowCall_same (fun _ => one)
          (.tuple kind (by rw [form]; rfl) found) called
        obtain ⟨body, _, target⟩ := operation_path decl inside
        apply runs "a result list bound from no function"
        simp only [stmtRow, early0, kind, form, BEq.rfl, ↓reduceIte, found, Option.bind_some,
          expr, body, target]
    · cases found : pi.stmt.kids.find? (·.prod == "place") with
      | none =>
        apply runs "a destructuring of no place"
        simp only [stmtRow, early0, kind, form, ↓reduceIte, found]
      | some p => exact CallShape.no_place kind (fun _ => one) found called

/-- Identify the statement from the actual continuation and the
expression from the operation walk before eliminating the two forms. -/
theorem opening_let_form {R : Reader} {src : SourceProgram} {fn : SourceFn}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {sid : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {s0 stmt : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    {e : Tree} {dc : DeclaredCall (R.setting src)} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt}
    (here : Here R src m prior sid f strand fn s0 st inputs)
    (point : CallPoints.At R src f.point fn stmt rd fuel written)
    (kind : stmt.prod = "let_stmt") (called : RowCall stmt e)
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none) : formOf stmt = none := by
  obtain ⟨pi, rfl, _, _, row⟩ := point.row
  have source := (here.row ran ordinary).resolve_right fun h => by
    have phases := point.phase
    unfold afterPartMove at phases
    omega
  rw [source, row] at ran
  refine operation_let_form (fn := fn) (pi := pi) (pos := f.point.pos) (act := f.act) (caller := none)
    kind (point.one kind) called decl inside fun why outside => ?_
  rw [outside, execRow] at ran
  cases ran

/-- A direct binding continues after its own statement. A delivery
continues after the initializer that supplies the binding. -/
inductive BindsResult (fn : SourceFn) (pos : SPos) (stmt e : Tree) : String → SPos → Prop
  | ordinary (k rhs : Tree) (x : Tok) (rest : List Tree)
      (kind : stmt.prod = "let_stmt") (form : formOf stmt = none) (noValue : valueForm? stmt = none)
      (kids : stmt.kids = k :: .leaf x :: rest)
      (right : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : BindsResult fn pos stmt e x.text pos
  | give (q : SPos) (x : String) (kind : stmt.prod = "give_stmt")
      (init : enclosingInit fn.body pos = some (q, x))
      (expr : stmt.kids.find? (·.prod == "expr") = some e) : BindsResult fn pos stmt e x q

theorem BindsResult.kind {fn : SourceFn} {pos q : SPos} {stmt e : Tree} {x : String}
    (binds : BindsResult fn pos stmt e x q) : stmt.prod = "let_stmt" ∨ stmt.prod = "give_stmt" := by
  cases binds with
  | ordinary _ _ _ _ kind _ _ _ _ _ => exact .inl kind
  | give _ _ kind _ _ => exact .inr kind

def bindingEdge (prm : RowParams) (fn : SourceFn) (pt : SourcePt) (act : ActId) (dest : SPos) : Row SourcePt :=
  edge (fun q _ => q) prm posInfo fn act pt.pos 0 [] (followingWith fn.body dest) []

theorem binding_row {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {source : Source} {fn : SourceFn} {pt : SourcePt} {s0 : Tree} {dc : DeclaredCall σ}
    (caller : pt.caller = none) (named : source.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none)
    {e : Tree} {x : String} {dest : SPos}
    (binds : BindsResult fn pt.pos s0.stmt e x dest)
    (decl : declaredCall? prm sp source fn.name e = some dc)
    (inside : dc.endsRow = false) (act : ActId) :
    let fuel := s0.stmt.tokens.length * 4 + 8
    (∃ pi, ReadAt prm sp source fn pt s0 pi (actReads prm sp source fn pt) fuel id) ∧
    statementRead prm source fn pt = some (s0.stmt, scopeAt fn pt.pos, fuel) ∧
    sourceRowOf prm source posInfo pt act =
      withExpr prm source act (scopeAt fn pt.pos) fuel e fun value =>
        .write (Place.binding act (binderName x dest)) value (bindingEdge prm fn pt act dest) := by
  dsimp only
  have listed : listStage? prm source pt.fn s0.stmt pt.phase = none := by
    rcases binds.kind with kind | kind <;> simp [listStage?, kind]
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  refine ⟨statement_row caller named stands listed moved, ?_, ?_⟩
  · simp [statementRead, info, stmt, scope, listed, moved, fuels]
  have same : fn.name = pt.fn := by simpa using List.find?_some named
  rw [same] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  obtain ⟨spawn, noStart, _⟩ := operation_unmarked decl inside
  unfold sourceRowOf sourceRowWith
  simp only [caller, named, info, stmt, scope, listed, moved]
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  cases binds with
  | give _ _ kind init expr =>
    simp only [stmtRow, early0, stmt, kind, init, expr, call, object, library, scope, fuels,
      Nat.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | ordinary _ _ _ _ kind form noValue kids right expr =>
    simp only [stmtRow, early0, stmt, kind, form, noValue, kids, right, expr, call, spawn, object, library, noStart,
      next, scope, fuels, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] <;> rfl

theorem binding_edges {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
    {src : Source} {fn : SourceFn} {pt : SourcePt} {stmt : Tree}
    {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}
    (phase : pt.phase = 0) {e : Tree} {x : String} {dest : SPos}
    (binds : BindsResult fn pt.pos stmt e x dest)
    (passed : propagated? stmt = none)
    (decl : declaredCall? prm sp src fn.name e = some dc)
    (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt stmt rd fuel ≠ []) :
    ∃ (before : List (Act σ)) (info : CallInfo σ) (ver : String), stmtEdges prm sp src fn pt stmt rd fuel =
      mkEdge fn pt [] 0 (followingWith fn.body dest) before
        (some { info, after := [.declare x (binderName x dest) info.result ver], applies := dc.applies }) [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  have test : testKind? stmt = none := by
    cases binds with
    | ordinary _ _ _ _ kind _ noValue _ _ _ => simp [testKind?, noValue, kind]
    | give _ _ kind _ _ => simp [testKind?, valueForm?, kind]
  cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    refine absurd ?_ nonempty
    cases binds with
    | ordinary _ _ _ _ kind form _ kids right expr =>
      simp only [stmtEdges, early0, test, kind, form, passed, kids, right, expr, decl,
        Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte, built]
    | give _ _ kind init expr =>
      simp only [stmtEdges, early0, test, kind, init, expr, decl, Option.getD_none, ↓reduceIte, built]
  | some pair =>
    obtain ⟨before, info⟩ := pair
    refine ⟨before, info, s!"{pos}.{0} {"version"}", ?_⟩
    rw [(RootTypes.info_result built).1]
    cases binds with
    | ordinary _ _ _ _ kind form _ kids right expr =>
      simp only [stmtEdges, early0, test, kind, form, passed, kids, right, expr, decl, inside,
        Option.getD_none, Option.any_none, Option.bind_some, Bool.false_eq_true, ↓reduceIte, built]
    | give _ _ kind init expr =>
      simp only [stmtEdges, early0, test, kind, init, expr, decl, inside, Option.getD_none,
        Bool.false_eq_true, ↓reduceIte, built]

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

/-- Discharge a staged return before splitting on the source statement.
Otherwise retain the actual local reading and operation witness, also
when the frame is at the second row of a move. -/
theorem continuing_cases {w : Witness R} {permits : HostPermits} {env : Env}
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
    (others : OthersKeep R src env made earlier) :
    OperationReturns R src m prior s f made earlier g store events ctl ∨
      ((∀ q, ctl = .goto q → q.caller = none) ∧
       ∃ stmt rd fuel written e dc targs u own r,
         CallPoints.At R src g.point fn stmt rd fuel written ∧
         RowCall stmt e ∧ (rowExprs stmt).head? = some e ∧
         declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
         dc.endsRow = false ∧ CalledInPlace R src made s g dc.callee targs u own r ∧
         (R.setting src).typed r dc.decl.resultTy = true ∧
         (stmt.prod = "let_stmt" → formOf stmt = none)) := by
  obtain ⟨q, before, info, after, into⟩ := passes
  have pass : PassesCall (R.symbolic src) (SPt.of g.point) := ⟨q, before, info, after, into⟩
  rcases CallPoints.call_at h.reads here.caller into with five | listed | transfer | opening
  · have no := (row_in_place (h.lands free so.execution) covered so ready arrives row noJoin pass).1
    rw [SPt.of_plain here.caller] at no
    exact (no five).elim
  · obtain ⟨other, mem, _, ⟨named, _, t, xs, i, second, at_, stage⟩, _⟩ := listed
    have eq := Formed.same_of_nodup_map h.reads.functionKeys other mem fn here.mem (named.symm.trans here.named)
    subst other
    cases here.stands.symm.trans at_
    exact .inl (stage_returns h covered formed free known parts expressions so reads ready arrives row
      noCall noJoin noHost here pass others stage)
  · -- The expression of a transfer is no operation, which this row ran.
    obtain ⟨other, tree, _, _, _, e', _, call⟩ := transfer
    have eq := Option.some.inj (call.found.symm.trans here.fn_)
    subst other
    obtain ⟨_, _, read⟩ : ∃ names n, statementRead (R.params src) (R.source src) fn g.point = some (tree, names, n) := by
      rcases call.phase with ⟨at_, _⟩ | ⟨_, _, _, _, _, read⟩
      · obtain ⟨_, _, _, read, _⟩ := at_.row
        exact ⟨_, _, read⟩
      · exact ⟨_, _, read⟩
    obtain ⟨tree', _, _, e, _, _, _, _, _, actual, first, decl, _⟩ :=
      continuing_operation h covered formed free expressions so ready arrives row noCall noJoin noHost here pass
    have same : tree' = tree := congrArg Prod.fst (Option.some.inj (actual.symm.trans read))
    subst tree'
    obtain rfl : e' = e := by simpa [rowExprs, call.kind, call.sole] using first
    have plain := (tail_plain (sp := R.stateParams src) (CallEdges.declared_tail call.made).2.2.2 fn.name).2
    cases decl.symm.trans plain
  obtain ⟨other, stmt, rd, fuel, written, point, x, _, called, _⟩ := opening
  have eq := Option.some.inj (point.found.symm.trans here.fn_)
  subst other
  obtain ⟨_, _, _, read, _⟩ := point.row
  obtain ⟨tree, scope, n, e, dc, targs, u, own, r, actual, first, decl, inside, op, typed⟩ :=
    continuing_operation h covered formed free expressions so ready arrives row noCall noJoin noHost here pass
  have same := congrArg Prod.fst (Option.some.inj (actual.symm.trans read))
  change tree = stmt at same
  subst tree
  obtain ⟨_, kids, _⟩ := RootTypes.declared_decl decl
  have matched := HeldReferences.row_first point.one called first kids
  subst x
  have reach := newest_reached (soFar_before so row.before).execution
  obtain ⟨_, _, step, _, _⟩ := left_by (h.lands free so.execution) so.execution ready arrives row
  have ordinary : ∀ q, ctl = .goto q → q.caller = none := fun _ eq =>
    here.ordinary (Others.plainReady (h.runsAt free (reach.tail (s := .strand s) step))) step (eq ▸ row.row)
  exact .inr ⟨ordinary, stmt, rd, fuel, written, e, dc, targs, u, own, r, point, called, first,
    decl, inside, op, typed, fun kind => opening_let_form here point kind called decl inside row.row ordinary⟩

theorem binding_returns {w : Witness R} {permits : HostPermits} {env : Env}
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
    (phase : g.point.phase = 0) {e : Tree} {x : String} {dest : SPos}
    (binds : BindsResult fn g.point.pos s0.stmt e x dest)
    (passed : propagated? s0.stmt = none) (item : (rowExprs s0.stmt).head? = some e)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (inside : dc.endsRow = false)
    (moved : partMove? (scopeAt fn g.point.pos) s0.stmt = none)
    (ordinary : ∀ q, ctl = .goto q → q.caller = none)
    (writes : WritesTake R src env start made earlier)
    (kept : OthersKeep R src env made earlier) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  obtain ⟨⟨_, read⟩, statement, shape⟩ := binding_row (sp := R.stateParams src) here.caller here.fn_
    here.stands phase moved binds decl inside g.readAct
  have edges := read.edges
  rw [(read.whole phase).1] at edges
  have nonempty := (here.listed h.accepts h.reads).1
  rw [edges] at nonempty
  obtain ⟨before, info, ver, actual⟩ := binding_edges phase binds passed decl inside nonempty
  obtain ⟨ed, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have madeEdge := mem
  rw [actual] at madeEdge
  obtain ⟨gone, call, _⟩ := resumed_edge madeEdge
  rw [← edges] at mem
  have startRow : Code.rowAt (R.code src) g.point g.act =
      sourceRowOf (R.params src) (R.source src) posInfo g.point g.readAct := by
    rw [here.own]
    exact (here.row row.row ordinary).resolve_right (by simp [phase])
  rw [← startRow] at shape
  have next : FollowsAt ed.dst ctl := by
    refine own_execRow_finishes strand.reach ?_ row.row
    rw [shape]
    exact RowFinishes.of_withExpr fun _ => .write _ _ _ (following_finishes here.named phase madeEdge g.readAct [])
  refine following_returns h covered formed free known parts so reads ready arrives row here phase
    (by rcases binds.kind with kind | kind <;> simp [kind])
    (by rcases binds.kind with kind | kind <;> simp [kind]) (.inl passed) moved mem call madeEdge next ?_
  intro live domain a args at_ _ empty own r targs called b S vs T origin result typed held admits follow
  let first : List (Act (R.setting src)) := [.declare x (binderName x dest) info.result ver]
  have within_ : Formed.Within first := Formed.within_one rfl
  obtain ⟨taken, late, split, whole⟩ := split_call_leaves (e := ed) within_ gone
  have atWrite : ArgumentsAt R src made earlier s g ed.callPoint ed.acts info (first ++ taken) st domain a args := by
    have arg : ArgumentsAt R src made earlier s g ed.callPoint ed.acts info
        (Formed.walkLeaves ed (first ++ gone.map Act.leave)).2 st domain a args := at_
    rw [split] at arg
    exact arg
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ statement item shape called
  have ran := row.row
  rw [exec] at ran
  unfold vs at origin admits follow
  rw [← held] at origin admits follow ran stood
  have point := here.atPoint h.static read
  let post := WentCut R src made earlier s g S (FromCall (st.applyAll ed.acts) info a b result.held args)
    (some b) strand.reach (mkEdge fn g.point [] 0 (followingWith fn.body dest) first none []) first [] []
  have went : post store events ctl := by
    refine (after_binding (Post := post) (result := result) (x := x) (pos := dest) (ver := ver) (tail := taken)
      h.accepts h.reads h.laws writes here.ready here.at_ here.reach_plain atWrite origin rfl typed stood ?_).1 _ _ _ ran
    intro d out es more valid placed
    unfold bindingEdge
    rw [← phase]
    exact point.goesBy (k := 0) (target := followingWith fn.body dest) (owns := [])
      (first := []) (fun _ h => by cases h) within_ (congrFun (placed.trans at_.place)) more (.same valid [])
  obtain ⟨d, roots, aside, last, out, dst, _, ends, going⟩ := resumed_walk madeEdge call went (fun _ no => nomatch no)
  have endEq : first ++ gone.map Act.leave = first ++ roots.map Act.leave := ends
  have leaves := whole.trans (List.append_cancel_left endEq)
  have onEdge : FormsProof.OnEdge R src g S first := ⟨taken, after_listed atWrite⟩
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws atWrite.into atWrite.state
  have closed : Opening.Closed first := Opening.closed_cons (Opening.opening_binder _ _ _ _ _) Opening.closed_nil
  obtain ⟨same, follows⟩ := write_keeps h.accepts h.reads h.laws writes here.ready wf admits follow
    going.along onEdge within_ closed at_.place
  have source : ed.src = g.point ∧ ed.dst.caller = none := by
    obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp madeEdge
    rw [← eq]
    exact ⟨rfl, rfl⟩
  rw [held] at going
  exact operation_walk (extra := []) h free known so.execution ready arrives row here kept live source.1 dst
    (by rw [dst, source.2, here.caller]) call at_ split leaves (SlotsAfterLeaves.empty empty) going closed same follows

end Kernel.DescribeProof.InPlaceCalls
